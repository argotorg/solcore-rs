use hir::{
    anchor::DefId,
    ast::item::{AdtDef, ContractItem, Item, Module},
    diag::Diagnostic,
    nameres as hir_nameres,
};
use nameres::{LibraryId, module_id_for_source_file};
use parser::parse_file_to_hir;
use rustc_hash::FxHashSet;

use crate::{
    BuiltinTyCtor, ClassId, Db, Pred, Solution, TraitEnvId, Ty, TyCtor, TyKind, UserTyCtor,
    canonical_goal_with_allowed,
    solver::{
        MissingAbiDerivation, collect_ty_vars, definition_abi_derivation, generic_class_for_module,
    },
    support::{is_canonical_std_def_named, is_canonical_std_module_def_named},
};

use super::unit_values::{bare_unit_is_value, is_unit as is_unit_ty};

type AbiAdtStack<'db> = Vec<Ty<'db>>;

/// Consumer-visible evidence relevant to compiler-owned ADT ABI lowering.
///
/// Definition-side derivation is necessary but not sufficient: ordinary
/// instance visibility still decides whether generated dispatch can use the
/// concrete `ABIAttribs` and `ABIDecode` clauses.
pub(super) struct AbiAdtEvidence<'db> {
    manual_generic_adts: FxHashSet<DefId<'db>>,
    derived_abi_adts: FxHashSet<DefId<'db>>,
    repr: Option<AbiReprEvidence<'db>>,
}

/// The visible `ABIRepr` impls: the ADTs they are for, and the environment
/// that finds a representation for a concrete type.
pub(super) struct AbiReprEvidence<'db> {
    pub(super) class: DefId<'db>,
    pub(super) adts: FxHashSet<DefId<'db>>,
    /// The ADTs with a `Typedef<_, word>` impl.
    pub(super) word_adts: FxHashSet<DefId<'db>>,
    pub(super) trait_env: TraitEnvId<'db>,
}

impl<'db> AbiAdtEvidence<'db> {
    pub(super) fn new(
        manual_generic_adts: FxHashSet<DefId<'db>>,
        derived_abi_adts: FxHashSet<DefId<'db>>,
        repr: Option<AbiReprEvidence<'db>>,
    ) -> Self {
        Self {
            manual_generic_adts,
            derived_abi_adts,
            repr,
        }
    }

    /// The type `r` of the visible impl `ABIRepr<ty, r>`, which the external
    /// ABI uses in place of `ty`.
    fn repr_of(&self, db: &'db dyn Db, ty: Ty<'db>) -> Option<Ty<'db>> {
        let repr = self.repr.as_ref()?;
        let TyKind::Named {
            ctor: TyCtor::User(user),
            ..
        } = ty.kind(db)
        else {
            return None;
        };
        if !repr.adts.contains(&user.def) {
            return None;
        }
        let mut vars = FxHashSet::default();
        collect_ty_vars(db, ty, &mut vars);
        let var = vars.iter().max().map_or(0, |max| max + 1);
        let goal = Pred::in_class(db, ClassId::User(repr.class), ty, vec![Ty::bound(db, var)]);
        let goal = canonical_goal_with_allowed(db, goal, vec![var]);
        let Solution::Unique { subst, .. } = crate::solve(db, repr.trait_env, goal) else {
            return None;
        };
        subst
            .values
            .iter()
            .find_map(|(index, ty)| (*index == var).then_some(*ty))
    }

    fn is_word_typedef(&self, adt: DefId<'db>) -> bool {
        self.repr
            .as_ref()
            .is_some_and(|repr| repr.word_adts.contains(&adt))
    }

    fn has_manual_generic(&self, adt: DefId<'db>) -> bool {
        self.manual_generic_adts.contains(&adt)
    }

    fn has_derived_abi(&self, adt: DefId<'db>) -> bool {
        self.derived_abi_adts.contains(&adt)
    }
}

/// ABI parameter or tuple component.
#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct AbiParam {
    /// Parameter name. Outputs and tuple components use the empty name.
    pub name: String,
    /// Canonical ABI type.
    pub ty: AbiType,
    /// Tuple components, including when the tuple is an array element.
    pub components: Vec<AbiParam>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub enum AbiType {
    Uint256,
    Bool,
    String,
    Unit,
    Tuple,
    /// A single-constructor ADT: an ABI tuple of its fields, as a Solidity
    /// struct, with the ADT's name as its internal type.
    Struct(String),
    Array(Box<AbiType>),
    Named(String),
    Unsupported,
}

impl std::fmt::Display for AbiType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AbiType::Uint256 => f.write_str("uint256"),
            AbiType::Bool => f.write_str("bool"),
            AbiType::String => f.write_str("string"),
            AbiType::Unit => Ok(()),
            AbiType::Tuple | AbiType::Struct(_) => f.write_str("tuple"),
            AbiType::Array(element) => write!(f, "{element}[]"),
            AbiType::Named(name) => f.write_str(name),
            AbiType::Unsupported => f.write_str("<unsupported>"),
        }
    }
}

impl AbiType {
    /// The JSON `internalType`: `struct <Name>` for a single-constructor ADT,
    /// the ABI type otherwise.
    pub fn internal_type(&self) -> String {
        match self {
            Self::Struct(name) => format!("struct {name}"),
            Self::Array(element) => format!("{}[]", element.internal_type()),
            other => other.to_string(),
        }
    }

    pub(super) fn has_tuple_components(&self) -> bool {
        match self {
            Self::Tuple | Self::Struct(_) => true,
            Self::Array(element) => element.has_tuple_components(),
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, salsa::SalsaValue)]
pub struct AbiSelector(pub [u8; 4]);

impl AbiSelector {
    pub fn to_hex(self) -> String {
        format!(
            "0x{:02x}{:02x}{:02x}{:02x}",
            self.0[0], self.0[1], self.0[2], self.0[3]
        )
    }
}

/// Interned ABI signature preimage used as the selector query key.
#[salsa::interned(debug)]
pub struct AbiSignature<'db> {
    /// Canonical signature, e.g. `transfer(address,uint256)`.
    #[returns(ref)]
    pub text: String,
}

/// Computes the ABI selector for a canonical signature.
#[salsa::tracked(returns(clone))]
pub fn abi_selector<'db>(db: &'db dyn Db, signature: AbiSignature<'db>) -> AbiSelector {
    let hash = hir::keccak::keccak256(signature.text(db).as_bytes());
    AbiSelector([hash[0], hash[1], hash[2], hash[3]])
}

pub(super) fn method_signature_string<'db>(
    db: &'db dyn Db,
    name: &str,
    params: &[Ty<'db>],
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<String, String> {
    let mut out = String::new();
    out.push_str(name);
    out.push('(');
    for (index, param) in params.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        out.push_str(&signature_type_string(
            db,
            *param,
            &mut Vec::new(),
            abi_evidence,
            AbiValueContext::ByValue,
        )?);
    }
    out.push(')');
    Ok(out)
}

fn signature_type_string<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
    context: AbiValueContext,
) -> Result<String, String> {
    if is_unit_ty(db, ty) && context.admits_unit(db, ty) {
        return Ok("()".to_owned());
    }
    match ty.kind(db) {
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Word),
            args,
        } if args.is_empty() => Ok(AbiType::Uint256.to_string()),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Bool),
            args,
        } if args.is_empty() => Ok(AbiType::Bool.to_string()),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::String),
            args,
        } if args.is_empty() => Ok(AbiType::String.to_string()),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Unit),
            args,
        } if args.is_empty() => Err(unsupported_unit_product_member()),
        TyKind::Tuple(elems) => tuple_signature_string(db, elems, adt_stack, abi_evidence, context),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => tuple_signature_string(db, args, adt_stack, abi_evidence, context),
        TyKind::Named {
            ctor: TyCtor::User(user),
            args,
        } => {
            if args.len() == 1
                && is_canonical_std_module_def_named(db, user.def, "dispatch", "TupleValue")
            {
                return tuple_value_signature(db, args[0], adt_stack, abi_evidence, context);
            }
            if args.is_empty()
                && let Some(name) = canonical_user_abi_name(db, user)
            {
                return Ok(name);
            }
            if let Some(repr) = abi_evidence.repr_of(db, ty) {
                return abi_repr(db, ty, user.def, adt_stack, abi_evidence, |adt_stack| {
                    signature_type_string(db, repr, adt_stack, abi_evidence, context)
                });
            }
            if let Some(element) = canonical_array_element(db, user, args)? {
                return Ok(format!(
                    "{}[]",
                    abi_type_sig_string(db, element, adt_stack, abi_evidence)?
                ));
            }
            if let Some(name) = canonical_location_abi_name(db, user, args)? {
                return Ok(name);
            }
            reject_structural_std_abi_fallback(db, user, args)?;
            compiler_owned_generic_sig_string(db, user, args, adt_stack, abi_evidence)
        }
        TyKind::Error | TyKind::Unknown | TyKind::BoundVar(_) => Err(ty.display(db)),
        TyKind::Named { .. } | TyKind::Function { .. } | TyKind::Comptime(_) => Err(ty.display(db)),
    }
}

fn tuple_value_fields<'db>(db: &'db dyn Db, ty: Ty<'db>) -> Vec<Ty<'db>> {
    if is_unit_ty(db, ty) {
        return Vec::new();
    }
    super::unit_values::product_fields(db, ty).map_or_else(|| vec![ty], <[_]>::to_vec)
}

fn tuple_value_signature<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    stack: &mut AbiAdtStack<'db>,
    ev: &AbiAdtEvidence<'db>,
    context: AbiValueContext,
) -> Result<String, String> {
    let fields = tuple_value_fields(db, ty);
    tuple_signature_string(db, &fields, stack, ev, context)
}

fn tuple_signature_string<'db>(
    db: &'db dyn Db,
    elems: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
    context: AbiValueContext,
) -> Result<String, String> {
    let context = context.member();
    validate_product_members(db, elems, context)?;
    let mut parts = Vec::new();
    for elem in flatten_tuple(db, elems) {
        parts.push(signature_type_string(
            db,
            elem,
            adt_stack,
            abi_evidence,
            context,
        )?);
    }
    Ok(format!("({})", parts.join(",")))
}

pub(super) fn abi_params<'db>(
    db: &'db dyn Db,
    names: &[String],
    tys: &[Ty<'db>],
    diagnostics: &mut Vec<Diagnostic>,
    span: hir::span::Span<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Vec<AbiParam> {
    tys.iter()
        .enumerate()
        .map(|(index, ty)| {
            match abi_param(
                db,
                names.get(index).cloned().unwrap_or_default(),
                *ty,
                &mut Vec::new(),
                abi_evidence,
                AbiValueContext::ByValue,
            ) {
                Ok(param) => param,
                Err(err) => {
                    diagnostics.push(contract_diag_unsupported_abi_type(
                        db,
                        span,
                        "ABI parameter",
                        &err,
                    ));
                    AbiParam {
                        name: names.get(index).cloned().unwrap_or_default(),
                        ty: AbiType::Unsupported,
                        components: Vec::new(),
                    }
                }
            }
        })
        .collect()
}

pub(super) fn abi_outputs<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    diagnostics: &mut Vec<Diagnostic>,
    span: hir::span::Span<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Vec<AbiParam> {
    if is_unit_ty(db, ty) {
        return Vec::new();
    }
    let product = match ty.kind(db) {
        TyKind::Tuple(elems) => Some(elems),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => Some(args),
        _ => None,
    };
    if let Some(product) = product
        && let Err(err) = validate_product_members(db, product, AbiValueContext::ProductMember)
    {
        diagnostics.push(contract_diag_unsupported_abi_type(
            db,
            span,
            "ABI output",
            &err,
        ));
        return vec![AbiParam {
            name: String::new(),
            ty: AbiType::Unsupported,
            components: Vec::new(),
        }];
    }
    abi_output_items(
        db,
        &flatten_output_ty(db, ty),
        diagnostics,
        span,
        abi_evidence,
    )
}

pub(super) fn abi_output_items<'db>(
    db: &'db dyn Db,
    values: &[Ty<'db>],
    diagnostics: &mut Vec<Diagnostic>,
    span: hir::span::Span<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Vec<AbiParam> {
    if let [one] = values
        && is_unit_ty(db, *one)
    {
        return Vec::new();
    }
    values.iter().copied()
        .map(|ty| {
            if contains_canonical_calldata_array(db, ty) {
                diagnostics.push(contract_diag_unsupported_abi_type(
                    db,
                    span,
                    "ABI output",
                    &format!(
                        "{} (calldata<array<t>> is input-only; the target std has no ABIEncode evidence for it)",
                        ty.display(db)
                    ),
                ));
                return AbiParam {
                    name: String::new(),
                    ty: AbiType::Unsupported,
                    components: Vec::new(),
                };
            }
            match abi_param(
                db,
                String::new(),
                ty,
                &mut Vec::new(),
                abi_evidence,
                AbiValueContext::ByValue,
            ) {
                Ok(param) => param,
                Err(err) => {
                    diagnostics.push(contract_diag_unsupported_abi_type(
                        db,
                        span,
                        "ABI output",
                        &err,
                    ));
                    AbiParam {
                        name: String::new(),
                        ty: AbiType::Unsupported,
                        components: Vec::new(),
                    }
                }
            }
        })
        .collect()
}

fn abi_param<'db>(
    db: &'db dyn Db,
    name: String,
    ty: Ty<'db>,
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
    context: AbiValueContext,
) -> Result<AbiParam, String> {
    let (ty, components) = abi_value_type_of(db, ty, adt_stack, abi_evidence, context)?;
    Ok(AbiParam {
        name,
        ty,
        components,
    })
}

#[derive(Clone, Copy)]
enum AbiValueContext {
    ByValue,
    ProductMember,
    ArrayElement,
}

impl AbiValueContext {
    fn member(self) -> Self {
        match self {
            Self::ByValue => Self::ByValue,
            Self::ArrayElement | Self::ProductMember => Self::ProductMember,
        }
    }

    fn admits_unit(self, db: &dyn Db, ty: Ty<'_>) -> bool {
        matches!(self, Self::ArrayElement)
            || (matches!(self, Self::ByValue) && bare_unit_is_value(db, ty))
    }
}

// The external shape is independent of which dispatch declarations the source imports.
fn abi_value_type_of<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
    context: AbiValueContext,
) -> Result<(AbiType, Vec<AbiParam>), String> {
    if is_unit_ty(db, ty) {
        return if context.admits_unit(db, ty) {
            Ok((AbiType::Tuple, Vec::new()))
        } else {
            Err(unsupported_unit_product_member())
        };
    }
    match ty.kind(db) {
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Word),
            args,
        } if args.is_empty() => Ok((AbiType::Uint256, Vec::new())),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Bool),
            args,
        } if args.is_empty() => Ok((AbiType::Bool, Vec::new())),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::String),
            args,
        } if args.is_empty() => Ok((AbiType::String, Vec::new())),
        TyKind::Tuple(elems) => abi_tuple_type_of(db, elems, adt_stack, abi_evidence, context),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => abi_tuple_type_of(db, args, adt_stack, abi_evidence, context),
        TyKind::Named {
            ctor: TyCtor::User(user),
            args,
        } => {
            if args.len() == 1
                && is_canonical_std_module_def_named(db, user.def, "dispatch", "TupleValue")
            {
                return abi_tuple_type_of(
                    db,
                    &tuple_value_fields(db, args[0]),
                    adt_stack,
                    abi_evidence,
                    context,
                );
            }
            if args.is_empty()
                && let Some(name) = canonical_user_abi_name(db, user)
            {
                return Ok((AbiType::Named(name), Vec::new()));
            }
            if let Some(repr) = abi_evidence.repr_of(db, ty) {
                return abi_repr(db, ty, user.def, adt_stack, abi_evidence, |adt_stack| {
                    abi_value_type_of(db, repr, adt_stack, abi_evidence, context)
                });
            }
            if let Some(element) = canonical_array_element(db, user, args)? {
                let (element_ty, components) = abi_value_type_of(
                    db,
                    element,
                    adt_stack,
                    abi_evidence,
                    AbiValueContext::ArrayElement,
                )?;
                return Ok((AbiType::Array(Box::new(element_ty)), components));
            }
            if let Some(name) = canonical_location_abi_name(db, user, args)? {
                return Ok((AbiType::Named(name), Vec::new()));
            }
            reject_structural_std_abi_fallback(db, user, args)?;
            let name = compiler_owned_generic_source_name(db, user, args, adt_stack, abi_evidence)?;
            if let Some(components) =
                compiler_owned_struct_components(db, user, args, adt_stack, abi_evidence)?
            {
                return Ok((AbiType::Struct(name), components));
            }
            Ok((AbiType::Named(name), Vec::new()))
        }
        _ => Err(ty.display(db)),
    }
}

fn abi_tuple_type_of<'db>(
    db: &'db dyn Db,
    elems: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
    context: AbiValueContext,
) -> Result<(AbiType, Vec<AbiParam>), String> {
    let context = context.member();
    validate_product_members(db, elems, context)?;
    Ok((
        AbiType::Tuple,
        flatten_tuple(db, elems)
            .into_iter()
            .map(|elem| abi_param(db, String::new(), elem, adt_stack, abi_evidence, context))
            .collect::<Result<Vec<_>, _>>()?,
    ))
}

fn unsupported_unit_product_member() -> String {
    "() (an explicit unit component in this layout requires TupleValue<()>; a unit array element has zero size)".to_owned()
}

fn validate_product_members(
    db: &dyn Db,
    elems: &[Ty<'_>],
    context: AbiValueContext,
) -> Result<(), String> {
    for elem in elems {
        if is_unit_ty(db, *elem) && !context.admits_unit(db, *elem) {
            return Err(unsupported_unit_product_member());
        }
        match elem.kind(db) {
            TyKind::Tuple(nested) => validate_product_members(db, nested, context)?,
            TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
                args,
            } if args.len() == 2 => validate_product_members(db, args, context)?,
            _ => {}
        }
    }
    Ok(())
}

/// Returns the element of an externally supported array: the input-only
/// `calldata<array<t>>` or the memory array `memory<DynArray<t>>` (`T[]`).
fn canonical_array_element<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
) -> Result<Option<Ty<'db>>, String> {
    if let Some(element) = canonical_memory_array_element(db, user, args)? {
        return Ok(Some(element));
    }
    let element = canonical_calldata_array_element(db, user, args)?;
    if let Some(element) = element
        && let Some(fields) = super::unit_values::product_fields(db, element)
        && validate_product_members(db, fields, AbiValueContext::ProductMember).is_err()
    {
        return Err(format!(
            "write calldata<array<{}>> to mark the bare unit in this calldata array element",
            marked_array_element(db, element)
        ));
    }
    Ok(element)
}

/// Returns the element of the one externally supported calldata location:
/// `calldata<array<t>>`. Both wrappers must be the canonical definitions from
/// `std`; same-named user ADTs must not acquire ABI meaning by spelling alone.
fn canonical_calldata_array_element<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
) -> Result<Option<Ty<'db>>, String> {
    if !is_canonical_std_def_named(db, user.def, "calldata") {
        return Ok(None);
    }
    let [inner] = args else {
        return Err(format!(
            "calldata (expected one type argument, found {})",
            args.len()
        ));
    };
    let TyKind::Named {
        ctor: TyCtor::User(array),
        args: elements,
    } = inner.kind(db)
    else {
        return Err(format!(
            "{} (only calldata<array<t>> has canonical external ABI evidence)",
            inner.display(db)
        ));
    };
    if !is_canonical_std_def_named(db, array.def, "array") {
        return Err(format!(
            "{} (only the canonical std array supports calldata ABI decoding)",
            inner.display(db)
        ));
    }
    let [element] = elements.as_slice() else {
        return Err(format!(
            "array (expected one type argument, found {})",
            elements.len()
        ));
    };
    Ok(Some(*element))
}

/// Show the accepted source spelling without changing the lazy element layout.
fn marked_array_element(db: &dyn Db, ty: Ty<'_>) -> String {
    if is_unit_ty(db, ty) {
        return "TupleValue<()>".to_owned();
    }
    if let Some(fields) = super::unit_values::product_fields(db, ty) {
        let fields = fields
            .iter()
            .map(|field| marked_array_element(db, *field))
            .collect::<Vec<_>>();
        return format!("({})", fields.join(", "));
    }
    crate::display::display_ty_source(db, ty, &[])
}

/// Memory arrays use the canonical `DynArray` representation. Their element
/// codec and word-sized memory representation are checked by the generated
/// dispatch's `ABIEncode` obligation; this only describes the ABI value type.
fn canonical_memory_array_element<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
) -> Result<Option<Ty<'db>>, String> {
    if !is_canonical_std_def_named(db, user.def, "memory") {
        return Ok(None);
    }
    let [inner] = args else {
        return Ok(None);
    };
    let TyKind::Named {
        ctor: TyCtor::User(array),
        args: elements,
    } = inner.kind(db)
    else {
        return Ok(None);
    };
    if !is_canonical_std_def_named(db, array.def, "DynArray") {
        return Ok(None);
    }
    let [element] = elements.as_slice() else {
        return Err(format!(
            "DynArray (expected one type argument, found {})",
            elements.len()
        ));
    };
    Ok(Some(*element))
}

/// Mirrors the standard library's `MethodFields` signature spelling.
/// Products are comma-joined without adding a tuple wrapper, sums retain their
/// explicit `sum(l,r)` wrapper, and automatically derived ADTs recurse through
/// the signature shape of their declared constructor fields.
fn generic_sig_string<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<String, String> {
    match ty.kind(db) {
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Word),
            args,
        } if args.is_empty() => Ok("uint256".to_owned()),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Bool),
            args,
        } if args.is_empty() => Ok("bool".to_owned()),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::String),
            args,
        } if args.is_empty() => Ok("string".to_owned()),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Unit),
            args,
        } if args.is_empty() => Ok(String::new()),
        TyKind::Tuple(elems) => generic_product_sig_string(db, elems, adt_stack, abi_evidence),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => generic_product_sig_string(db, args, adt_stack, abi_evidence),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Sum),
            args,
        } if args.len() == 2 => Ok(format!(
            "sum({},{})",
            generic_sig_string(db, args[0], adt_stack, abi_evidence)?,
            generic_sig_string(db, args[1], adt_stack, abi_evidence)?
        )),
        TyKind::Named {
            ctor: TyCtor::User(user),
            args,
        } => {
            if args.len() == 1
                && is_canonical_std_module_def_named(db, user.def, "dispatch", "TupleValue")
            {
                return tuple_value_signature(
                    db,
                    args[0],
                    adt_stack,
                    abi_evidence,
                    AbiValueContext::ProductMember,
                );
            }
            if args.is_empty()
                && let Some(name) = canonical_user_abi_name(db, user)
            {
                return Ok(name);
            }
            if let Some(element) = canonical_array_element(db, user, args)? {
                return Ok(format!(
                    "{}[]",
                    abi_type_sig_string(db, element, adt_stack, abi_evidence)?
                ));
            }
            if let Some(name) = canonical_location_abi_name(db, user, args)? {
                return Ok(name);
            }
            reject_structural_std_abi_fallback(db, user, args)?;
            compiler_owned_generic_sig_string(db, user, args, adt_stack, abi_evidence)
        }
        TyKind::Error | TyKind::Unknown | TyKind::BoundVar(_) => Err(ty.display(db)),
        TyKind::Named { .. } | TyKind::Function { .. } | TyKind::Comptime(_) => Err(ty.display(db)),
    }
}

/// Mirrors `ABITypeString`: a product used as one ABI type has parentheses,
/// whereas `SigString` renders its fields as an argument list.
fn abi_type_sig_string<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<String, String> {
    if is_unit_ty(db, ty) {
        return Ok("()".to_owned());
    }
    let signature = generic_sig_string(db, ty, adt_stack, abi_evidence)?;
    match ty.kind(db) {
        TyKind::Tuple(elems) => {
            validate_product_members(db, elems, AbiValueContext::ProductMember)?;
            Ok(format!("({signature})"))
        }
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => {
            validate_product_members(db, args, AbiValueContext::ProductMember)?;
            Ok(format!("({signature})"))
        }
        _ => Ok(signature),
    }
}

/// Mirrors `SigString` and `MethodFields` of a pair: the head is one field
/// (`ABITypeString`, `MethodElement`), the last element the remaining fields.
fn generic_product_sig_string<'db>(
    db: &'db dyn Db,
    elems: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<String, String> {
    let Some((last, heads)) = elems.split_last() else {
        return Ok(String::new());
    };
    let mut parts = heads
        .iter()
        .map(|elem| abi_type_sig_string(db, *elem, adt_stack, abi_evidence))
        .collect::<Result<Vec<_>, _>>()?;
    parts.push(generic_sig_string(db, *last, adt_stack, abi_evidence)?);
    Ok(parts.join(","))
}

fn compiler_owned_generic_source_name<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<String, String> {
    compiler_owned_generic_sig_string(db, user, args, adt_stack, abi_evidence)?;
    if args.is_empty() {
        Ok(user
            .def
            .name(db)
            .unwrap_or_else(|| "<anonymous ADT>".to_owned()))
    } else {
        Ok(crate::display::display_ty_source(
            db,
            Ty::named(db, TyCtor::User(*user), args.to_vec()),
            &[],
        ))
    }
}

fn compiler_owned_generic_sig_string<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<String, String> {
    let name = user
        .def
        .name(db)
        .unwrap_or_else(|| "<anonymous ADT>".to_owned());
    let concrete = Ty::named(db, TyCtor::User(*user), args.to_vec());
    if adt_stack.contains(&concrete) {
        return Err(format!(
            "{name} (recursive ADTs have no finite external ABI signature)"
        ));
    }
    let module = parse_file_to_hir(db, user.def.file(db)).module(db);
    if abi_evidence.has_manual_generic(user.def)
        || generic_derivation_is_excluded(db, module, &name)
        || has_local_manual_generic_instance(db, module, user.def)
    {
        return Err(format!(
            "{name} (manual or excluded Generic representations are not canonical ABI layouts)"
        ));
    }
    let adt = find_adt_by_def(db, module, user.def)
        .ok_or_else(|| format!("{name} (definition is unavailable for ABI lowering)"))?;
    if adt.ty_param_elems(db).len() != args.len() {
        return Err(format!(
            "{name} (expected {} ABI type arguments, found {})",
            adt.ty_param_elems(db).len(),
            args.len()
        ));
    }
    let abi = definition_abi_derivation(db, module);
    let Some(generic) = generic_class_for_module(db, module) else {
        let imports = if matches!(abi, Err(MissingAbiDerivation::Marker)) {
            "`Generic` from std.Generic and `ABIDeriving` from std.ABIGeneric"
        } else {
            "`Generic` from std.Generic"
        };
        return Err(format!(
            "{name} (its defining module must import {imports})"
        ));
    };
    let plan = crate::solver::derived_generic_instance_plan(db, module, adt, generic).ok_or_else(
        || format!("{name} (cannot derive its compiler-owned Generic ABI representation)"),
    )?;
    match abi {
        Err(MissingAbiDerivation::Marker) => {
            return Err(format!(
                "{name} (its defining module must import `ABIDeriving` from std.ABIGeneric)"
            ));
        }
        Err(MissingAbiDerivation::StdItem(item)) => {
            return Err(format!(
                "{name} (compiler-owned ABI derivation requires std's `{item}`)"
            ));
        }
        Ok(()) => {}
    }
    if crate::solver::derived_abi_rep_mentions_adt(db, plan.rep, user.def) {
        return Err(format!(
            "{name} (recursive ADTs have no finite external ABI signature)"
        ));
    }
    if !abi_evidence.has_derived_abi(user.def) {
        return Err(format!(
            "{name} (compiler-owned ABIAttribs and ABIDecode evidence is not visible from the contract module; import the module that defines it)"
        ));
    }
    adt_stack.push(concrete);
    let result = args
        .iter()
        .try_for_each(|arg| generic_sig_string(db, *arg, adt_stack, abi_evidence).map(|_| ()))
        .and_then(|()| {
            method_shape_signature(
                db,
                plan.method_fields_shape(db),
                args,
                adt_stack,
                abi_evidence,
            )
        });
    adt_stack.pop();
    // A single-constructor ADT is one tuple of its fields, as a Solidity struct.
    if adt.ctors(db).len() == 1 {
        result.map(|fields| format!("({fields})"))
    } else {
        result
    }
}

/// The JSON components of a single-constructor ADT, following its signature's
/// field shape; `None` for any other ADT. The ADT has passed
/// `compiler_owned_generic_sig_string`.
fn compiler_owned_struct_components<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<Option<Vec<AbiParam>>, String> {
    let module = parse_file_to_hir(db, user.def.file(db)).module(db);
    let Some(adt) = find_adt_by_def(db, module, user.def) else {
        return Ok(None);
    };
    if adt.ctors(db).len() != 1 {
        return Ok(None);
    }
    let Some(generic) = generic_class_for_module(db, module) else {
        return Ok(None);
    };
    let Some(plan) = crate::solver::derived_generic_instance_plan(db, module, adt, generic) else {
        return Ok(None);
    };
    adt_stack.push(Ty::named(db, TyCtor::User(*user), args.to_vec()));
    let mut components = Vec::new();
    let result = method_shape_components(
        db,
        plan.method_fields_shape(db),
        args,
        adt_stack,
        abi_evidence,
        &mut components,
    );
    adt_stack.pop();
    result.map(|()| Some(components))
}

fn method_shape_components<'db>(
    db: &'db dyn Db,
    shape: crate::solver::MethodFieldsShape<'db>,
    args: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
    out: &mut Vec<AbiParam>,
) -> Result<(), String> {
    use crate::solver::MethodFieldsShape as Shape;
    match shape {
        Shape::Native(ty) => {
            // A unit here (no fields, or a type argument `()`) signs as nothing.
            let ty = substitute_bound_tys(db, ty, args);
            if !is_unit_ty(db, ty) {
                out.push(abi_param(
                    db,
                    String::new(),
                    ty,
                    adt_stack,
                    abi_evidence,
                    AbiValueContext::ProductMember,
                )?);
            }
            Ok(())
        }
        Shape::WrittenUnit => {
            out.push(AbiParam {
                name: String::new(),
                ty: AbiType::Tuple,
                components: Vec::new(),
            });
            Ok(())
        }
        Shape::Product(fields) => {
            // The head of a product is one field: a product there is a nested tuple.
            let count = fields.len();
            for (index, field) in fields.into_iter().enumerate() {
                if index + 1 < count && matches!(field, Shape::Product(_)) {
                    let mut components = Vec::new();
                    method_shape_components(
                        db,
                        field,
                        args,
                        adt_stack,
                        abi_evidence,
                        &mut components,
                    )?;
                    out.push(AbiParam {
                        name: String::new(),
                        ty: AbiType::Tuple,
                        components,
                    });
                } else {
                    method_shape_components(db, field, args, adt_stack, abi_evidence, out)?;
                }
            }
            Ok(())
        }
        Shape::Sum(..) => Err("a sum in a single-constructor ADT's fields".to_owned()),
    }
}

fn method_shape_signature<'db>(
    db: &'db dyn Db,
    shape: crate::solver::MethodFieldsShape<'db>,
    args: &[Ty<'db>],
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<String, String> {
    use crate::solver::MethodFieldsShape as Shape;
    let mut signature = |shape| method_shape_signature(db, shape, args, adt_stack, abi_evidence);
    match shape {
        Shape::Native(ty) => generic_sig_string(
            db,
            substitute_bound_tys(db, ty, args),
            adt_stack,
            abi_evidence,
        ),
        Shape::WrittenUnit => Ok("()".to_owned()),
        Shape::Product(fields) => {
            // The head of a product is one field: a product there is a nested tuple.
            let count = fields.len();
            fields
                .into_iter()
                .enumerate()
                .map(|(index, field)| {
                    let nested = index + 1 < count && matches!(field, Shape::Product(_));
                    signature(field).map(|text| if nested { format!("({text})") } else { text })
                })
                .collect::<Result<Vec<_>, _>>()
                .map(|fields| fields.join(","))
        }
        Shape::Sum(left, right) => Ok(format!("sum({},{})", signature(*left)?, signature(*right)?)),
    }
}

fn has_local_manual_generic_instance<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    adt: DefId<'db>,
) -> bool {
    let item_resolutions = abi_item_type_resolutions(db, module);
    module.items(db).iter().any(|item| {
        let Item::InstanceDef(instance) = item else {
            return false;
        };
        let head = instance.head(db);
        let class_is_generic = item_resolutions.preds.iter().any(|entry| {
            entry.pred == head
                && matches!(
                    &entry.resolution,
                    hir_nameres::Resolution::Def {
                        def,
                        kind: hir_nameres::DefResolutionKind::Class,
                    } if is_canonical_std_module_def_named(db, *def, "Generic", "Generic")
                )
        });
        if !class_is_generic {
            return false;
        }
        let main = head.kind(db).ty;
        item_resolutions.types.iter().any(|entry| {
            entry.ty == main
                && matches!(
                    &entry.resolution,
                    hir_nameres::Resolution::Def {
                        def,
                        kind: hir_nameres::DefResolutionKind::Adt,
                    } if *def == adt
                )
        })
    })
}

fn abi_item_type_resolutions<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
) -> hir_nameres::ItemResolutionFacts<'db> {
    let Some(module_id) = module_id_for_source_file(db, module.def_id_value(db).file(db)) else {
        return hir_nameres::resolve_item_type_facts(db, module);
    };
    let env = nameres::module_import_surface(db, module_id);
    let Some(scope) = env.item_scope.as_ref() else {
        return hir_nameres::resolve_item_type_facts(db, module);
    };
    hir_nameres::resolve_item_type_facts_with_imports(db, module, scope, &env)
}

fn is_std_def(db: &dyn Db, def: DefId<'_>) -> bool {
    module_id_for_source_file(db, def.file(db))
        .is_some_and(|module| module.library(db) == &LibraryId::Std)
}

/// Spells `ty` as its representation, rejecting a representation that
/// leads back to `ty`.
fn abi_repr<'db, T>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    adt: DefId<'db>,
    adt_stack: &mut AbiAdtStack<'db>,
    abi_evidence: &AbiAdtEvidence<'db>,
    spell: impl FnOnce(&mut AbiAdtStack<'db>) -> Result<T, String>,
) -> Result<T, String> {
    // Derived ABI evidence would take precedence over the ABIRepr codec, so
    // the wire format would no longer be the representation's.
    if abi_evidence.has_derived_abi(adt) {
        let name = adt.name(db).unwrap_or_default();
        return Err(format!(
            "{} (it has both an ABIRepr representation and a derived Generic ABI layout; add `pragma no-generic-instance-for {name};`)",
            crate::display::display_ty_source(db, ty, &[])
        ));
    }
    // So would std's single-word ABIAttribs fallback for word typedefs. std's
    // own such types, like handles, write their layout out instead.
    if abi_evidence.is_word_typedef(adt) && !is_std_def(db, adt) {
        return Err(format!(
            "{} (it has both an ABIRepr representation and a `Typedef<word>` impl, whose single-word ABI layout would compete with it)",
            crate::display::display_ty_source(db, ty, &[])
        ));
    }
    if adt_stack.contains(&ty) {
        return Err(format!(
            "{} (its ABIRepr representation contains the type itself)",
            crate::display::display_ty_source(db, ty, &[])
        ));
    }
    adt_stack.push(ty);
    let spelled = spell(adt_stack);
    adt_stack.pop();
    spelled
}

/// The ABI spelling of a function: its selector preimage, such as
/// `transfer(address,uint256)`, and the ABI types of its results.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct AbiShape {
    pub(super) signature: String,
    pub(super) results: Vec<String>,
}

/// Spells a function the way a caller sees it on the wire, so that two
/// functions with the same shape are interchangeable for callers.
pub(super) fn abi_shape<'db>(
    db: &'db dyn Db,
    name: &str,
    params: &[Ty<'db>],
    outputs: &[Ty<'db>],
    abi_evidence: &AbiAdtEvidence<'db>,
) -> Result<AbiShape, String> {
    let signature = method_signature_string(db, name, params, abi_evidence)?;
    let results = if matches!(outputs, [one] if is_unit_ty(db, *one)) {
        Vec::new()
    } else {
        outputs
            .iter()
            .copied()
            .map(|ty| {
                signature_type_string(
                    db,
                    ty,
                    &mut Vec::new(),
                    abi_evidence,
                    AbiValueContext::ByValue,
                )
            })
            .collect::<Result<_, _>>()?
    };
    Ok(AbiShape { signature, results })
}

fn canonical_user_abi_name(db: &dyn Db, user: &UserTyCtor<'_>) -> Option<String> {
    let name = user.def.name(db)?;
    let module = match name.as_str() {
        "uint256" | "address" | "bytes4" | "bytes32" => "std",
        "int8" | "int16" | "int32" | "int64" | "int128" | "int256" => "signed",
        "uint8" | "uint16" | "uint32" | "uint64" | "uint128" => "unsigned",
        _ => return None,
    };
    is_canonical_std_module_def_named(db, user.def, module, &name).then_some(name)
}

fn contains_canonical_calldata_array<'db>(db: &'db dyn Db, ty: Ty<'db>) -> bool {
    contains_canonical_calldata_array_inner(db, ty, &mut Vec::new())
}

fn contains_canonical_calldata_array_inner<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    adt_stack: &mut AbiAdtStack<'db>,
) -> bool {
    match ty.kind(db) {
        TyKind::Named {
            ctor: TyCtor::User(user),
            args,
        } => {
            if matches!(
                canonical_calldata_array_element(db, user, args),
                Ok(Some(_))
            ) || args
                .iter()
                .any(|arg| contains_canonical_calldata_array_inner(db, *arg, adt_stack))
            {
                return true;
            }

            let concrete = Ty::named(db, TyCtor::User(*user), args.to_vec());
            if adt_stack.contains(&concrete) {
                return false;
            }
            let module = parse_file_to_hir(db, user.def.file(db)).module(db);
            let Some(adt) = find_adt_by_def(db, module, user.def) else {
                return false;
            };
            let Some(generic) = generic_class_for_module(db, module) else {
                return false;
            };
            let Some(plan) = crate::solver::derived_generic_instance_plan(db, module, adt, generic)
            else {
                return false;
            };
            if crate::solver::derived_abi_rep_mentions_adt(db, plan.rep, user.def) {
                return false;
            }
            let rep = substitute_bound_tys(db, plan.rep, args);
            adt_stack.push(concrete);
            let found = contains_canonical_calldata_array_inner(db, rep, adt_stack);
            adt_stack.pop();
            found
        }
        TyKind::Named { args, .. } | TyKind::Tuple(args) => args
            .iter()
            .any(|arg| contains_canonical_calldata_array_inner(db, *arg, adt_stack)),
        TyKind::Function { params, ret } => {
            params
                .iter()
                .any(|param| contains_canonical_calldata_array_inner(db, *param, adt_stack))
                || contains_canonical_calldata_array_inner(db, *ret, adt_stack)
        }
        TyKind::Comptime(inner) => contains_canonical_calldata_array_inner(db, *inner, adt_stack),
        TyKind::Error | TyKind::Unknown | TyKind::BoundVar(_) => false,
    }
}

fn canonical_location_abi_name<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
) -> Result<Option<String>, String> {
    let Some(name) = user.def.name(db) else {
        return Ok(None);
    };
    if !matches!(name.as_str(), "memory" | "calldata" | "storage" | "mapping")
        || !is_canonical_std_def_named(db, user.def, &name)
    {
        return Ok(None);
    }
    if name != "memory" {
        return Err(format!(
            "{} ({name} values are not supported by the canonical external ABI)",
            Ty::named(db, TyCtor::User(*user), args.to_vec()).display(db)
        ));
    }
    let [inner] = args else {
        return Err(format!(
            "memory (expected one type argument, found {})",
            args.len()
        ));
    };
    let TyKind::Named {
        ctor: TyCtor::User(inner_user),
        args: inner_args,
    } = inner.kind(db)
    else {
        return Err(format!(
            "{} (only memory<string>, memory<bytes> and memory arrays `T[]` have canonical ABI evidence)",
            inner.display(db)
        ));
    };
    if !inner_args.is_empty() {
        return Err(format!(
            "{} (only memory<string>, memory<bytes> and memory arrays `T[]` have canonical ABI evidence)",
            inner.display(db)
        ));
    }
    let Some(inner_name) = inner_user.def.name(db) else {
        return Ok(None);
    };
    if matches!(inner_name.as_str(), "string" | "bytes")
        && is_canonical_std_def_named(db, inner_user.def, &inner_name)
    {
        return Ok(Some(inner_name));
    }
    Err(format!(
        "{} (only memory<string>, memory<bytes> and memory arrays `T[]` have canonical ABI evidence)",
        inner.display(db)
    ))
}

fn reject_structural_std_abi_fallback<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
) -> Result<(), String> {
    let is_std = module_id_for_source_file(db, user.def.file(db))
        .is_some_and(|module| module.library(db) == &LibraryId::Std);
    if !is_std {
        return Ok(());
    }
    let name = user
        .def
        .name(db)
        .unwrap_or_else(|| "<anonymous standard-library type>".to_owned());
    Err(format!(
        "{} (standard-library type `{name}` has no canonical external ABI evidence)",
        Ty::named(db, TyCtor::User(*user), args.to_vec()).display(db)
    ))
}

fn user_adt_product_fields<'db>(
    db: &'db dyn Db,
    user: &UserTyCtor<'db>,
    args: &[Ty<'db>],
    adt_stack: &mut Vec<DefId<'db>>,
) -> Result<Vec<Ty<'db>>, String> {
    if adt_stack.contains(&user.def) {
        return Err(format!(
            "{} (recursive ADTs have no finite canonical ABI tuple)",
            user.def
                .name(db)
                .unwrap_or_else(|| "<anonymous ADT>".to_owned())
        ));
    }
    let module = parse_file_to_hir(db, user.def.file(db)).module(db);
    let name = user
        .def
        .name(db)
        .unwrap_or_else(|| "<anonymous ADT>".to_owned());
    if generic_derivation_is_excluded(db, module, &name) {
        return Err(format!(
            "{name} (manual or excluded Generic representations are not canonical ABI layouts)"
        ));
    }
    let adt = find_adt_by_def(db, module, user.def).ok_or_else(|| {
        format!(
            "{} (definition is unavailable for ABI lowering)",
            user.def
                .name(db)
                .unwrap_or_else(|| "<anonymous ADT>".to_owned())
        )
    })?;
    let ctor = match adt.ctors(db).as_slice() {
        [ctor] => ctor,
        [] => {
            return Err(format!(
                "{name} (constructorless ADTs have no canonical ABI representation)"
            ));
        }
        [_, _, ..] => {
            return Err(format!(
                "{name} (multi-constructor ADTs have no canonical ABI representation)"
            ));
        }
    };
    if ctor.field_count == 0 {
        return Err(format!(
            "{name} (zero-field ADTs have no canonical ABI tuple representation)"
        ));
    }
    if adt.ty_param_elems(db).len() != args.len() {
        return Err(format!(
            "{name} (expected {} ABI type arguments, found {})",
            adt.ty_param_elems(db).len(),
            args.len()
        ));
    }
    let plan = crate::solver::derived_generic_plan(db, module, adt)
        .ok_or_else(|| format!("{name} (cannot derive its Generic ABI representation)"))?;
    let product_rep = plan
        .from_arms
        .first()
        .map(|arm| substitute_bound_tys(db, arm.product_rep, args))
        .ok_or_else(|| format!("{name} (cannot derive its constructor product representation)"))?;
    let fields = split_constructor_product(db, product_rep, ctor.field_count).ok_or_else(|| {
        format!(
            "{name} (its Generic product does not match the source constructor arity {})",
            ctor.field_count
        )
    })?;
    if fields.iter().any(|field| is_abi_tuple_shape(db, *field)) {
        return Err(format!(
            "{name} (tuple-typed constructor fields are unsupported because Generic erases their ABI tuple boundary)"
        ));
    }
    adt_stack.push(user.def);
    Ok(fields)
}

fn generic_derivation_is_excluded(db: &dyn Db, module: Module<'_>, adt_name: &str) -> bool {
    module.items(db).iter().any(|item| {
        let Item::Pragma(pragma) = item else {
            return false;
        };
        (*pragma.name(db).atom()).text(db) == "no-generic-instance-for"
            && pragma
                .items(db)
                .iter()
                .any(|item| (*item.atom()).text(db) == adt_name)
    })
}

fn find_adt_by_def<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    def: DefId<'db>,
) -> Option<AdtDef<'db>> {
    module.items(db).iter().find_map(|item| match item {
        Item::AdtDef(adt) if adt.def_id_value(db) == def => Some(*adt),
        Item::ContractDef(contract) => contract.items(db).iter().find_map(|item| match item {
            ContractItem::AdtDef(adt) if adt.def_id_value(db) == def => Some(*adt),
            _ => None,
        }),
        _ => None,
    })
}

fn substitute_bound_tys<'db>(db: &'db dyn Db, ty: Ty<'db>, args: &[Ty<'db>]) -> Ty<'db> {
    match ty.kind(db) {
        TyKind::BoundVar(var) => args.get(var.index as usize).copied().unwrap_or(ty),
        TyKind::Named { ctor, args: inner } => Ty::named(
            db,
            *ctor,
            inner
                .iter()
                .map(|ty| substitute_bound_tys(db, *ty, args))
                .collect(),
        ),
        TyKind::Function { params, ret } => Ty::function(
            db,
            params
                .iter()
                .map(|ty| substitute_bound_tys(db, *ty, args))
                .collect(),
            substitute_bound_tys(db, *ret, args),
        ),
        TyKind::Tuple(elems) => Ty::tuple(
            db,
            elems
                .iter()
                .map(|ty| substitute_bound_tys(db, *ty, args))
                .collect(),
        ),
        TyKind::Comptime(inner) => Ty::comptime(db, substitute_bound_tys(db, *inner, args)),
        TyKind::Error | TyKind::Unknown => ty,
    }
}

fn split_constructor_product<'db>(
    db: &'db dyn Db,
    mut product: Ty<'db>,
    arity: usize,
) -> Option<Vec<Ty<'db>>> {
    if arity == 0 {
        return None;
    }
    let mut fields = Vec::with_capacity(arity);
    for _ in 1..arity {
        let TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } = product.kind(db)
        else {
            return None;
        };
        if args.len() != 2 {
            return None;
        }
        fields.push(args[0]);
        product = args[1];
    }
    fields.push(product);
    Some(fields)
}

fn is_abi_tuple_shape(db: &dyn Db, ty: Ty<'_>) -> bool {
    match ty.kind(db) {
        TyKind::Tuple(_) => true,
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } => args.len() == 2,
        _ => false,
    }
}

pub(super) fn abi_type_contains_user_adt<'db>(
    db: &'db dyn Db,
    ty: Ty<'db>,
    target: DefId<'db>,
) -> bool {
    fn visit<'db>(
        db: &'db dyn Db,
        ty: Ty<'db>,
        target: DefId<'db>,
        adt_stack: &mut Vec<DefId<'db>>,
    ) -> bool {
        match ty.kind(db) {
            TyKind::Tuple(elems) => elems.iter().any(|elem| visit(db, *elem, target, adt_stack)),
            TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
                args,
            } if args.len() == 2 => args.iter().any(|elem| visit(db, *elem, target, adt_stack)),
            TyKind::Named {
                ctor: TyCtor::User(user),
                args,
            } if is_canonical_std_abi_container(db, user) && args.len() == 1 => {
                visit(db, args[0], target, adt_stack)
            }
            TyKind::Named {
                ctor: TyCtor::User(user),
                args,
            } if args.is_empty() && canonical_user_abi_name(db, user).is_some() => false,
            TyKind::Named {
                ctor: TyCtor::User(user),
                args,
            } => {
                if user.def == target {
                    return true;
                }
                let Ok(fields) = user_adt_product_fields(db, user, args, adt_stack) else {
                    return false;
                };
                let found = fields
                    .into_iter()
                    .any(|field| visit(db, field, target, adt_stack));
                adt_stack.pop();
                found
            }
            TyKind::Comptime(inner) => visit(db, *inner, target, adt_stack),
            TyKind::Error
            | TyKind::Unknown
            | TyKind::BoundVar(_)
            | TyKind::Named { .. }
            | TyKind::Function { .. } => false,
        }
    }

    visit(db, ty, target, &mut Vec::new())
}

fn flatten_output_ty<'db>(db: &'db dyn Db, ty: Ty<'db>) -> Vec<Ty<'db>> {
    match ty.kind(db) {
        TyKind::Tuple(elems) => flatten_tuple(db, elems),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => flatten_tuple(db, args),
        _ => vec![ty],
    }
}

/// A product's ABI fields: its right spine. A product in a head position is one
/// field, a nested ABI tuple; the last element continues the field list, so a
/// group written there is the flat tuple (`(A,(B,C))` is `(A,B,C)`).
fn flatten_tuple<'db>(db: &'db dyn Db, elems: &[Ty<'db>]) -> Vec<Ty<'db>> {
    let Some((last, heads)) = elems.split_last() else {
        return Vec::new();
    };
    let mut out = heads.to_vec();
    match last.kind(db) {
        TyKind::Tuple(nested) if !nested.is_empty() => out.extend(flatten_tuple(db, nested)),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => out.extend(flatten_tuple(db, args)),
        _ => out.push(*last),
    }
    out
}

fn is_canonical_std_location(db: &dyn Db, user: &UserTyCtor<'_>) -> bool {
    user.def.name(db).is_some_and(|name| {
        matches!(name.as_str(), "memory" | "calldata" | "storage" | "mapping")
            && is_canonical_std_def_named(db, user.def, &name)
    })
}

fn is_canonical_std_abi_container(db: &dyn Db, user: &UserTyCtor<'_>) -> bool {
    is_canonical_std_location(db, user)
        || is_canonical_std_def_named(db, user.def, "array")
        || is_canonical_std_def_named(db, user.def, "DynArray")
}

pub(super) fn contract_diag_unsupported_abi_type<'db>(
    db: &'db dyn Db,
    span: hir::span::Span<'db>,
    context: &str,
    ty: &str,
) -> Diagnostic {
    Diagnostic::error(format!("{context} cannot be represented in the ABI: {ty}"))
        .with_code("SC0231")
        .with_primary_label(db, span, Some("unsupported ABI type"))
}
