//! The description of an instantiated source type in the draft type format.
//!
//! One structural rule covers user data types: one constructor makes a struct,
//! two or more make a variant with one case for each constructor, numbered in
//! the order of the declaration, and none makes a variant without cases (see
//! `build_user_adt`). The draft's `variant` gives each case a discriminant and a
//! payload type and leaves where the bytes of either are to the location of a
//! value, so the case numbers are true of the type whatever the compiler stores
//! for a constructor. A short, closed list of std
//! types has a fixed meaning instead, because std defines them as one word and
//! the source language gives that word a meaning (a number, an address). A
//! type that the rules cannot describe has no description, and so has every
//! type that contains one: a wrong description is worse than none.
//!
//! This module decides which type is which and never spells JSON; the draft's
//! kinds and fields live in `ethdebug::draft_types`.

use std::collections::{HashMap, HashSet};

use ethdebug::draft_types::{Case, Definition, Member};
use ethdebug::{TypeDesc, TypeRef};
use hir::{
    anchor::DefId,
    ast::item::{AdtDef, ContractItem, Item, Module},
    nameres::ident_text,
    span::Span,
};
use hir_ty::{
    BuiltinTyCtor, Ty, TyCtor, TyKind, UserTyCtorKind, display_ty, is_canonical_std_def_named,
    is_canonical_std_module_def_named,
};
use hull::origin::SourceTable;
use parser::parse_file_to_hir;

/// What describing a type needs to know besides the type.
#[derive(Clone, Copy)]
pub struct Env<'a, 'db> {
    pub db: &'db dyn hir_ty::Db,
    /// Maps the file of a definition to the id its source has in the debug files.
    pub sources: &'a SourceTable,
}

/// The std unsigned integer types besides `uint256`, which live in `std/unsigned.sol`.
const UNSIGNED: [&str; 5] = ["uint8", "uint16", "uint32", "uint64", "uint128"];

/// The std signed integer types, which live in `std/signed.sol`.
const SIGNED: [&str; 6] = ["int8", "int16", "int32", "int64", "int128", "int256"];

/// What a table entry stands for. A constructor payload with several fields has
/// no type of its own in the language, so it is keyed by its constructor.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key<'db> {
    Ty(Ty<'db>),
    Payload(Ty<'db>, u32),
}

/// The type descriptions of one compilation, by deterministic id.
///
/// Every description is stored once and referred to by id, as the released
/// format recommends (`types` of `info/resources`, and `{"id": ...}` wherever
/// a type is given). A variable then names its type in a few bytes instead of
/// repeating the object, and a type that contains itself can be described
/// without unbounded expansion. Ids follow the order in which types are first
/// met, members depth first.
#[derive(Default)]
pub struct TypeTable<'db> {
    descs: Vec<TypeDesc>,
    ids: HashMap<Key<'db>, u32>,
    failed: HashSet<Key<'db>>,
    /// The ids of the elementary descriptions, by the JSON they are written as.
    elementary: HashMap<String, u32>,
}

enum Shape {
    /// A leaf with a fixed meaning. Types that read the same share one entry.
    Elementary(TypeDesc),
    /// Described by a table entry of its own.
    Complex,
    Undescribable,
}

impl<'db> TypeTable<'db> {
    /// The type descriptions; entry `n` has the id `n`.
    pub fn descriptions(&self) -> &[TypeDesc] {
        &self.descs
    }

    /// How `ty` is written where it is used, or `None` when it has no description.
    pub fn describe(&mut self, env: &Env<'_, 'db>, ty: Ty<'db>) -> Option<TypeRef> {
        match shape(env, ty) {
            Shape::Elementary(desc) => Some(self.elementary(desc)),
            Shape::Complex => self.entry(env, Key::Ty(ty)),
            Shape::Undescribable => None,
        }
    }

    /// The entry of an elementary description, added when it is the first of its
    /// kind.
    fn elementary(&mut self, desc: TypeDesc) -> TypeRef {
        let text = desc.to_json().to_string();
        if let Some(id) = self.elementary.get(&text) {
            return TypeRef::Id(*id);
        }
        let id = self.descs.len() as u32;
        self.descs.push(desc);
        self.elementary.insert(text, id);
        TypeRef::Id(id)
    }

    /// The id of the entry for `key`, adding it first if needed. A type under
    /// construction already has its id, so a member that names it needs no
    /// second description. When a description fails, everything added since it
    /// was started goes away, and the failure is remembered: it does not depend
    /// on where the type was met.
    fn entry(&mut self, env: &Env<'_, 'db>, key: Key<'db>) -> Option<TypeRef> {
        if let Some(id) = self.ids.get(&key) {
            return Some(TypeRef::Id(*id));
        }
        if self.failed.contains(&key) {
            return None;
        }
        let id = self.descs.len() as u32;
        self.descs.push(TypeDesc::Struct {
            label: None,
            definition: None,
            members: Vec::new(),
        });
        self.ids.insert(key, id);
        match self.build(env, key) {
            Some(desc) => {
                self.descs[id as usize] = desc;
                Some(TypeRef::Id(id))
            }
            None => {
                self.descs.truncate(id as usize);
                self.ids.retain(|_, kept| *kept < id);
                self.elementary.retain(|_, kept| *kept < id);
                self.failed.insert(key);
                None
            }
        }
    }

    fn build(&mut self, env: &Env<'_, 'db>, key: Key<'db>) -> Option<TypeDesc> {
        match key {
            Key::Ty(ty) => self.build_type(env, ty),
            Key::Payload(ty, ctor) => {
                let (def, args) = user_adt(env, ty)?;
                let view = adt_view(env.db, def, args)?;
                let members = self.members(env, &view.ctors.get(ctor as usize)?.fields, None)?;
                Some(TypeDesc::Struct {
                    label: None,
                    definition: None,
                    members,
                })
            }
        }
    }

    fn members(
        &mut self,
        env: &Env<'_, 'db>,
        fields: &[Ty<'db>],
        names: Option<&[String]>,
    ) -> Option<Vec<Member>> {
        fields
            .iter()
            .enumerate()
            .map(|(index, field)| {
                Some(Member {
                    name: names.map(|names| names[index].clone()),
                    ty: self.describe(env, *field)?,
                })
            })
            .collect()
    }

    fn build_type(&mut self, env: &Env<'_, 'db>, ty: Ty<'db>) -> Option<TypeDesc> {
        let db = env.db;
        let label = display_ty(db, ty);
        match ty.kind(db) {
            TyKind::Tuple(elems) => Some(TypeDesc::Struct {
                label: Some(label),
                definition: None,
                members: self.members(env, elems, None)?,
            }),
            TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Unit),
                ..
            } => Some(TypeDesc::Struct {
                label: Some(label),
                definition: None,
                members: Vec::new(),
            }),
            TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Sum),
                args,
            } => {
                let [left, right] = args.as_slice() else {
                    return None;
                };
                let case = |name: &str, discriminant, payload| Case {
                    name: name.to_owned(),
                    discriminant,
                    payload: Some(payload),
                };
                let inl = case("inl", 0, self.describe(env, *left)?);
                let inr = case("inr", 1, self.describe(env, *right)?);
                Some(TypeDesc::Variant {
                    label: Some(label),
                    definition: None,
                    cases: vec![inl, inr],
                })
            }
            TyKind::Function { params, ret } => {
                let parameters = params
                    .iter()
                    .map(|param| self.describe(env, *param))
                    .collect::<Option<Vec<_>>>()?;
                let returns = if is_unit(db, *ret) {
                    Vec::new()
                } else {
                    vec![self.describe(env, *ret)?]
                };
                Some(TypeDesc::Function {
                    label,
                    parameters,
                    returns,
                })
            }
            TyKind::Named { args, .. } => {
                let (def, _) = user_adt(env, ty)?;
                self.build_user_adt(env, ty, def, args, label)
            }
            _ => None,
        }
    }

    fn build_user_adt(
        &mut self,
        env: &Env<'_, 'db>,
        ty: Ty<'db>,
        def: DefId<'db>,
        args: &[Ty<'db>],
        label: String,
    ) -> Option<TypeDesc> {
        let db = env.db;
        if let [key, value] = args
            && is_canonical_std_def_named(db, def, "mapping")
        {
            return Some(TypeDesc::Mapping {
                label,
                key: self.describe(env, *key)?,
                value: self.describe(env, *value)?,
            });
        }
        if let [element] = args
            && (is_canonical_std_def_named(db, def, "array")
                || is_canonical_std_def_named(db, def, "DynArray"))
        {
            return Some(TypeDesc::Array {
                label,
                element: self.describe(env, *element)?,
            });
        }

        let view = adt_view(db, def, args)?;
        let definition = Some(definition(env, view.adt));
        match view.ctors.as_slice() {
            [] => Some(TypeDesc::Variant {
                label: Some(label),
                definition,
                cases: Vec::new(),
            }),
            [ctor] => Some(TypeDesc::Struct {
                label: Some(label),
                definition,
                members: self.members(env, &ctor.fields, ctor.field_names.as_deref())?,
            }),
            // The compiler stores constructor `n >= 2` as a tag of 1 around a
            // nested sum (`lower_injection`), so no word of a stored value need
            // read as the declaration index. The case number belongs to the
            // type and not to a location, which `variant` leaves open, and a
            // value of such a type is given no pointer (see `storage::fields`
            // and `locals`).
            ctors => {
                let cases = ctors
                    .iter()
                    .enumerate()
                    .map(|(index, ctor)| {
                        let payload = match ctor.fields.as_slice() {
                            [] => None,
                            [field] => Some(self.describe(env, *field)?),
                            _ => Some(self.entry(env, Key::Payload(ty, index as u32))?),
                        };
                        Some(Case {
                            name: ctor.name.clone(),
                            discriminant: index as u64,
                            payload,
                        })
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some(TypeDesc::Variant {
                    label: Some(label),
                    definition,
                    cases,
                })
            }
        }
    }
}

/// Which description a type gets, without describing its parts.
fn shape<'db>(env: &Env<'_, 'db>, ty: Ty<'db>) -> Shape {
    let db = env.db;
    let label = || display_ty(db, ty);
    match ty.kind(db) {
        TyKind::Named { ctor, args } => match ctor {
            TyCtor::Builtin(BuiltinTyCtor::Word) if args.is_empty() => {
                Shape::Elementary(TypeDesc::Bytes { label: label() })
            }
            TyCtor::Builtin(BuiltinTyCtor::Bool) if args.is_empty() => {
                Shape::Elementary(TypeDesc::Bool { label: label() })
            }
            TyCtor::Builtin(BuiltinTyCtor::Unit) if args.is_empty() => Shape::Complex,
            TyCtor::Builtin(BuiltinTyCtor::Sum) if args.len() == 2 => Shape::Complex,
            // The type of a string literal, the compile-time integer and the
            // binary product are not types a program value has at run time.
            TyCtor::Builtin(_) => Shape::Undescribable,
            TyCtor::User(user) if user.kind == UserTyCtorKind::Adt => {
                match std_leaf(env, user.def, args, label) {
                    Some(desc) => Shape::Elementary(desc),
                    None => Shape::Complex,
                }
            }
            // Contract types, and aliases that normalization left standing.
            TyCtor::User(_) => Shape::Undescribable,
        },
        TyKind::Tuple(_) | TyKind::Function { .. } => Shape::Complex,
        TyKind::Error | TyKind::Unknown | TyKind::BoundVar(_) | TyKind::Comptime(_) => {
            Shape::Undescribable
        }
    }
}

/// The std types whose meaning is fixed, each one word in std:
/// `uint256` (`std/std.sol`), `uint8` to `uint128` (`std/unsigned.sol`),
/// `int8` to `int256` (`std/signed.sol`), `address`, `bytes32`, and the `string`
/// and `bytes` that a reference such as `memory<string>` points to. The integer
/// types are described as numbers without a width: the draft takes the width
/// from the location that a value is read from, and reads a signed number in
/// two's complement.
fn std_leaf<'db>(
    env: &Env<'_, 'db>,
    def: DefId<'db>,
    args: &[Ty<'db>],
    label: impl FnOnce() -> String,
) -> Option<TypeDesc> {
    if !args.is_empty() {
        return None;
    }
    let db = env.db;
    let is = |name| is_canonical_std_def_named(db, def, name);
    if is("uint256")
        || UNSIGNED
            .iter()
            .any(|name| is_canonical_std_module_def_named(db, def, "unsigned", name))
    {
        Some(TypeDesc::Number {
            label: label(),
            signed: false,
        })
    } else if SIGNED
        .iter()
        .any(|name| is_canonical_std_module_def_named(db, def, "signed", name))
    {
        Some(TypeDesc::Number {
            label: label(),
            signed: true,
        })
    } else if is("address") {
        Some(TypeDesc::Address { label: label() })
    } else if is("bytes32") || is("bytes") {
        Some(TypeDesc::Bytes { label: label() })
    } else if is("string") {
        Some(TypeDesc::String { label: label() })
    } else {
        None
    }
}

/// The number of bytes at the low-order end of a 32-byte word (in storage or on
/// the stack) that a value of `ty` occupies, for the types that std represents
/// as one `rep` word: 1 for `bool`, `uint8` and `int8`, 2 for `uint16` and
/// `int16`, up to 16 for `uint128` and `int128`, 20 for `address` and 32 for
/// `word`, `uint256`, `int256` and `bytes32`. `None` for every other type.
///
/// Std stores and passes the whole `rep` word (`StorageType<word>` is `sstore`
/// and `sload` of it, with no mask) and keeps the value in the low bytes of it:
/// a `bool` is 0 or 1, an `address` has its 20 bytes at the low end, an unsigned
/// integer is at most its width, and a signed integer is its two's complement
/// value sign-extended to the word. Range-checked `fromInteger`, checked
/// arithmetic and the bit operations produce only such words, `frombool` gives
/// 0 or 1, and ABI decoding rejects any other. These build a word without a
/// check: `Typedef.abs`, the constructor of the type, `Num.fromWord` and
/// `Num.fromInteger` of the default `Num` instance (both call `Typedef.abs`),
/// and inline assembly that writes to the variable or slot. The word may then
/// have bits set above the width, or a negative signed value that is not
/// sign-extended. The range names only the low bytes, so a debugger shows those
/// and not the rest: an `int8` word that holds `0xff` is shown as -1 where the
/// contract compares 255.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ValueRepr {
    Unsigned(u8),
    Signed(u8),
    Bool,
}

impl ValueRepr {
    pub(super) fn width(self) -> u8 {
        match self {
            Self::Unsigned(width) | Self::Signed(width) => width,
            Self::Bool => 1,
        }
    }

    /// Whether `word` has canonical upper bytes (and for `bool`, low byte 0 or
    /// 1) so slicing its low `width()` bytes preserves the 256-bit value.
    pub(super) fn is_canonical(self, word: [u8; 32]) -> bool {
        match self {
            Self::Bool => word[..31].iter().all(|&b| b == 0) && word[31] <= 1,
            Self::Unsigned(width) => {
                let pad_len = 32 - usize::from(width);
                word[..pad_len].iter().all(|&b| b == 0)
            }
            Self::Signed(width) => {
                let pad_len = 32 - usize::from(width);
                if pad_len == 0 {
                    return true;
                }
                let pad = if word[pad_len] & 0x80 != 0 {
                    0xff
                } else {
                    0x00
                };
                word[..pad_len].iter().all(|&b| b == pad)
            }
        }
    }
}

pub(super) fn stored_repr<'db>(env: &Env<'_, 'db>, ty: Ty<'db>) -> Option<ValueRepr> {
    let db = env.db;
    let TyKind::Named { ctor, args } = ty.kind(db) else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    match ctor {
        TyCtor::Builtin(BuiltinTyCtor::Word) => Some(ValueRepr::Unsigned(32)),
        TyCtor::Builtin(BuiltinTyCtor::Bool) => Some(ValueRepr::Bool),
        TyCtor::User(user) if user.kind == UserTyCtorKind::Adt => {
            let def = user.def;
            if is_canonical_std_def_named(db, def, "uint256")
                || is_canonical_std_def_named(db, def, "bytes32")
            {
                Some(ValueRepr::Unsigned(32))
            } else if is_canonical_std_def_named(db, def, "address") {
                Some(ValueRepr::Unsigned(20))
            } else if let Some(at) = UNSIGNED
                .iter()
                .position(|name| is_canonical_std_module_def_named(db, def, "unsigned", name))
            {
                Some(ValueRepr::Unsigned(1 << at))
            } else {
                SIGNED
                    .iter()
                    .position(|name| is_canonical_std_module_def_named(db, def, "signed", name))
                    .map(|at| ValueRepr::Signed(1 << at))
            }
        }
        _ => None,
    }
}

pub(super) fn stored_width<'db>(env: &Env<'_, 'db>, ty: Ty<'db>) -> Option<u8> {
    stored_repr(env, ty).map(ValueRepr::width)
}

fn is_unit<'db>(db: &'db dyn hir_ty::Db, ty: Ty<'db>) -> bool {
    match ty.kind(db) {
        TyKind::Tuple(elems) => elems.is_empty(),
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Unit),
            args,
        } => args.is_empty(),
        _ => false,
    }
}

/// The definition and arguments of a user data type.
fn user_adt<'db>(env: &Env<'_, 'db>, ty: Ty<'db>) -> Option<(DefId<'db>, &'db [Ty<'db>])> {
    match ty.kind(env.db) {
        TyKind::Named {
            ctor: TyCtor::User(user),
            args,
        } if user.kind == UserTyCtorKind::Adt => Some((user.def, args)),
        _ => None,
    }
}

/// The source id, offset and length of `span`, when its file is one of the
/// program's sources.
pub(super) fn locate<'db>(env: &Env<'_, 'db>, span: Span<'db>) -> Option<(u32, u32, u32)> {
    let db = env.db;
    let span = span.resolve_to_absolute(db);
    let start = span.start.as_u32();
    let source = env.sources.id(span.file.url(db).as_str())?;
    Some((source, start, span.end.as_u32() - start))
}

/// The name of a type definition and where its source is.
fn definition<'db>(env: &Env<'_, 'db>, adt: AdtDef<'db>) -> Definition {
    let db = env.db;
    Definition {
        name: ident_text(db, &adt.name_elem(db)),
        location: locate(env, adt.span(db)),
    }
}

/// A data type with its type arguments filled in.
struct AdtView<'db> {
    adt: AdtDef<'db>,
    ctors: Vec<CtorView<'db>>,
}

struct CtorView<'db> {
    name: String,
    /// Written only when the source names every field, which a `struct` does.
    field_names: Option<Vec<String>>,
    fields: Vec<Ty<'db>>,
}

/// The constructors of `def` at `args`, from the representation plan that
/// Hull's layout uses, so that both agree on what a constructor's fields are.
fn adt_view<'db>(
    db: &'db dyn hir_ty::Db,
    def: DefId<'db>,
    args: &[Ty<'db>],
) -> Option<AdtView<'db>> {
    let module = parse_file_to_hir(db, def.file(db)).module(db);
    let adt = find_adt(db, module, def)?;
    if adt.ty_param_elems(db).len() != args.len() {
        return None;
    }
    let source = adt.ctors(db);
    if source.is_empty() {
        return Some(AdtView {
            adt,
            ctors: Vec::new(),
        });
    }
    let plan = hir_ty::derived_generic_plan(db, module, adt)?;
    let ctors = plan
        .from_arms
        .iter()
        .map(|arm| {
            let product = subst(db, arm.product_rep, args);
            let fields = split_product(db, product, arm.field_count as usize)?;
            let field_names = source
                .get(arm.ctor_index as usize)?
                .field_names
                .as_ref()
                .map(|names| {
                    names
                        .iter()
                        .map(|name| ident_text(db, name))
                        .collect::<Vec<String>>()
                })
                .filter(|names| names.len() == fields.len());
            Some(CtorView {
                name: arm.ctor_name.clone(),
                field_names,
                fields,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(AdtView { adt, ctors })
}

fn find_adt<'db>(
    db: &'db dyn hir_ty::Db,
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

/// Replaces bound variable `n` by `args[n]`; a variable without an argument stays.
fn subst<'db>(db: &'db dyn hir_ty::Db, ty: Ty<'db>, args: &[Ty<'db>]) -> Ty<'db> {
    match ty.kind(db) {
        TyKind::BoundVar(var) => args.get(var.index as usize).copied().unwrap_or(ty),
        TyKind::Named { ctor, args: inner } => Ty::named(
            db,
            *ctor,
            inner.iter().map(|arg| subst(db, *arg, args)).collect(),
        ),
        TyKind::Function { params, ret } => Ty::function(
            db,
            params.iter().map(|param| subst(db, *param, args)).collect(),
            subst(db, *ret, args),
        ),
        TyKind::Tuple(elems) => Ty::tuple(
            db,
            elems.iter().map(|elem| subst(db, *elem, args)).collect(),
        ),
        TyKind::Comptime(inner) => Ty::comptime(db, subst(db, *inner, args)),
        TyKind::Error | TyKind::Unknown => ty,
    }
}

/// The `arity` fields of a constructor's product: none for unit, the type
/// itself for one field, and for more the left sides of a right-nested pair.
fn split_product<'db>(
    db: &'db dyn hir_ty::Db,
    mut product: Ty<'db>,
    arity: usize,
) -> Option<Vec<Ty<'db>>> {
    if arity == 0 {
        return is_unit(db, product).then(Vec::new);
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
        let [head, tail] = args.as_slice() else {
            return None;
        };
        fields.push(*head);
        product = *tail;
    }
    fields.push(product);
    Some(fields)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use hir_ty::UserTyCtor;
    use serde_json::{Value, json};
    use solcore_test_utils::run_in_large_stack;

    use super::{super::test_support::lower, *};

    fn json_of(
        table: &mut TypeTable<'static>,
        env: &Env<'_, 'static>,
        ty: Ty<'static>,
    ) -> Option<Value> {
        table.describe(env, ty).map(|ty| ty.to_json())
    }

    /// The description of `ty` with every id replaced by the entry it names.
    fn leaf(
        table: &mut TypeTable<'static>,
        env: &Env<'_, 'static>,
        ty: Ty<'static>,
    ) -> Option<Value> {
        let described = table.describe(env, ty)?.to_json();
        Some(resolved(table, &described))
    }

    /// `value` with every `{"id": ...}` replaced by the entry it names.
    fn resolved(table: &TypeTable<'_>, value: &Value) -> Value {
        match value {
            Value::Object(object) => {
                // A type id is `t<N>`; a source id is also a string and is left as it is.
                if let (1, Some(Value::String(id))) = (object.len(), object.get("id"))
                    && let Some(n) = id
                        .strip_prefix('t')
                        .and_then(|rest| rest.parse::<usize>().ok())
                {
                    return resolved(table, &table.descs[n].to_json());
                }
                Value::Object(
                    object
                        .iter()
                        .map(|(key, value)| (key.clone(), resolved(table, value)))
                        .collect(),
                )
            }
            Value::Array(items) => Value::Array(items.iter().map(|v| resolved(table, v)).collect()),
            other => other.clone(),
        }
    }

    #[test]
    fn types_follow_the_mapping() {
        run_in_large_stack(|| {
            let (db, module, program) = lower();
            let sources = SourceTable::from_program(db, &program);
            let env = Env {
                db,
                sources: &sources,
            };
            let field = |name: &str| {
                let facts = &program.debug.contracts["Types"];
                facts.iter().find(|field| field.name == name).unwrap().ty
            };
            // A data type declared in the fixture, at the given arguments.
            let adt = |name: &str, args: Vec<Ty<'static>>| {
                let def = module
                    .items(db)
                    .iter()
                    .find_map(|item| match item {
                        Item::AdtDef(adt) if ident_text(db, &adt.name_elem(db)) == name => {
                            Some(adt.def_id_value(db))
                        }
                        _ => None,
                    })
                    .unwrap_or_else(|| panic!("no data type `{name}`"));
                let user = UserTyCtor {
                    def,
                    kind: UserTyCtorKind::Adt,
                };
                Ty::named(db, TyCtor::User(user), args)
            };
            let (word, bool_) = (Ty::word(db), Ty::bool(db));
            let mut table = TypeTable::default();
            let number = |label: &str| json!({"kind": "number", "label": label});

            // Elementary types enter the table too, and equal descriptions share
            // one entry.
            let word_ref = json_of(&mut table, &env, word).unwrap();
            assert!(word_ref.get("id").is_some(), "{word_ref}");
            assert_eq!(json_of(&mut table, &env, word), Some(word_ref.clone()));
            assert_eq!(
                leaf(&mut table, &env, field("small")),
                Some(number("uint8"))
            );
            assert_eq!(
                leaf(&mut table, &env, field("owner")),
                Some(json!({"kind": "address", "label": "address"}))
            );
            assert_eq!(
                leaf(&mut table, &env, field("hash")),
                Some(json!({"kind": "bytes", "label": "bytes32"}))
            );
            assert_eq!(
                leaf(&mut table, &env, field("flag")),
                Some(json!({"kind": "bool", "label": "bool"}))
            );
            assert_eq!(
                leaf(&mut table, &env, word),
                Some(json!({"kind": "bytes", "label": "word"}))
            );

            // Three constructors are a variant of three cases, and so is a type
            // that holds one (the cases are checked in the next test).
            let shape = adt("Shape", vec![]);
            assert!(json_of(&mut table, &env, shape).is_some());
            assert!(json_of(&mut table, &env, adt("Pair", vec![shape, word])).is_some());
            assert!(json_of(&mut table, &env, Ty::tuple(db, vec![word, shape])).is_some());

            // Everything else is an entry of the table. The entries are looked up
            // by their labels: the identifiers follow the order of the walk, which is
            // not what is tested.
            let tuple = Ty::tuple(db, vec![word, bool_]);
            let pair = adt("Pair", vec![bool_, field("small")]);
            let list = adt("List", vec![word]);
            let ids = [
                tuple,
                pair,
                list,
                adt("Never", vec![]),
                adt("Point", vec![]),
            ]
            .map(|ty| json_of(&mut table, &env, ty).unwrap());
            let index_of = |label: &str| -> usize {
                let found: Vec<usize> = (0..table.descs.len())
                    .filter(|&n| table.descs[n].to_json()["label"] == label)
                    .collect();
                assert_eq!(found.len(), 1, "entries labelled `{label}`");
                found[0]
            };
            let labels = [
                "(word, bool)",
                "Pair<bool, uint8>",
                "List<word>",
                "Never",
                "Point",
            ];
            assert_eq!(
                ids,
                labels.map(|label| json!({ "id": format!("t{}", index_of(label)) }))
            );
            let named = |label: &str| resolved(&table, &table.descs[index_of(label)].to_json());
            assert_eq!(
                named("(word, bool)"),
                json!({"kind": "struct", "label": "(word, bool)", "contains": [
                    {"type": {"kind": "bytes", "label": "word"}},
                    {"type": {"kind": "bool", "label": "bool"}},
                ]})
            );
            assert_eq!(named("Pair<bool, uint8>")["definition"]["name"], "Pair");
            assert_eq!(
                named("Pair<bool, uint8>")["contains"],
                json!([
                    {"type": {"kind": "bool", "label": "bool"}},
                    {"type": number("uint8")},
                ])
            );
            // A recursive type names itself by id instead of expanding. It has two
            // constructors, so its cases are numbered 0 and 1.
            let list_id = format!("t{}", index_of("List<word>"));
            let list = table.descs[index_of("List<word>")].to_json();
            assert_eq!(list["cases"][0], json!({"name": "Nil", "discriminant": 0}));
            let payload = list["cases"][1]["payload"]["type"]["id"].as_str().unwrap();
            assert_eq!(
                list["cases"][1],
                json!({"name": "Cons", "discriminant": 1, "payload": {"type": {"id": payload}}})
            );
            assert_ne!(payload, list_id);
            assert_eq!(
                table.descs[payload[1..].parse::<usize>().unwrap()].to_json(),
                json!({"kind": "struct", "contains": [
                    {"type": word_ref},
                    {"type": {"id": list_id}},
                ]})
            );
            // A type without constructors has no valid value.
            assert_eq!(named("Never")["cases"], json!([]));
            assert_eq!(named("Never")["definition"]["name"], "Never");
            // A struct names its members.
            assert_eq!(
                named("Point")["contains"],
                json!([
                    {"name": "x", "type": {"kind": "bytes", "label": "word"}},
                    {"name": "y", "type": {"kind": "bytes", "label": "word"}},
                ])
            );
            // A reference is a struct of one word, as std defines it.
            let text = table.describe(&env, field("text")).unwrap().to_json();
            let text = resolved(&table, &text);
            assert_eq!(text["label"], "memory<string>");
            assert_eq!(
                text["contains"],
                json!([{"type": {"kind": "bytes", "label": "word"}}])
            );
            let nested = table.describe(&env, field("nested")).unwrap().to_json();
            assert_eq!(
                resolved(&table, &nested),
                json!({"kind": "mapping", "label": "mapping(address => mapping(word => bool))",
                "contains": {
                    "key": {"type": {"kind": "address", "label": "address"}},
                    "value": {"type": {"kind": "mapping", "label": "mapping(word => bool)",
                        "contains": {
                            "key": {"type": {"kind": "bytes", "label": "word"}},
                            "value": {"type": {"kind": "bool", "label": "bool"}},
                        }}},
                }})
            );
            let words = table.describe(&env, field("words")).unwrap().to_json();
            assert_eq!(
                resolved(&table, &words),
                json!({"kind": "array", "label": "array<word>",
                    "contains": {"type": {"kind": "bytes", "label": "word"}}})
            );
        });
    }

    /// The data type `name` declared in the fixture module, at `args`.
    fn declared(
        db: &'static dyn hir_ty::Db,
        module: Module<'static>,
        name: &str,
        args: Vec<Ty<'static>>,
    ) -> Ty<'static> {
        let def = module
            .items(db)
            .iter()
            .find_map(|item| match item {
                Item::AdtDef(adt) if ident_text(db, &adt.name_elem(db)) == name => {
                    Some(adt.def_id_value(db))
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("no data type `{name}`"));
        let user = UserTyCtor {
            def,
            kind: UserTyCtorKind::Adt,
        };
        Ty::named(db, TyCtor::User(user), args)
    }

    #[test]
    fn a_type_of_three_or_more_constructors_is_a_variant_numbered_in_declaration_order() {
        run_in_large_stack(|| {
            let (db, module, program) = lower();
            let sources = SourceTable::from_program(db, &program);
            let env = Env {
                db,
                sources: &sources,
            };
            let ty = |name: &str| declared(db, module, name, vec![]);
            let word = Ty::word(db);
            let mut table = TypeTable::default();
            let resolve = |table: &mut TypeTable<'static>, ty| {
                let described = json_of(table, &env, ty).expect("a description");
                resolved(table, &described)
            };
            let number = |label: &str| json!({"kind": "number", "label": label});
            let case =
                |name: &str, discriminant: u64| json!({"name": name, "discriminant": discriminant});

            // No payload: three and five cases, with the source's names and order.
            let dir = resolve(&mut table, ty("Dir"));
            assert_eq!(dir["kind"], "variant");
            assert_eq!(dir["label"], "Dir");
            assert_eq!(dir["definition"]["name"], "Dir");
            assert_eq!(
                dir["cases"],
                json!([case("North", 0), case("East", 1), case("South", 2)])
            );
            let day = resolve(&mut table, ty("Day"));
            assert_eq!(
                day["cases"],
                json!([
                    case("Mon", 0),
                    case("Tue", 1),
                    case("Wed", 2),
                    case("Thu", 3),
                    case("Fri", 4)
                ])
            );

            // One field is the payload itself, several fields are a struct of their
            // own, and a constructor without fields has no payload.
            let shape = resolve(&mut table, ty("Shape"));
            assert_eq!(
                shape["cases"],
                json!([
                    {"name": "Dot", "discriminant": 0, "payload": {"type": number("uint256")}},
                    {"name": "Seg", "discriminant": 1, "payload": {"type": {
                        "kind": "struct",
                        "contains": [{"type": number("uint256")}, {"type": number("uint256")}],
                    }}},
                    case("Nothing", 2),
                ])
            );
            // Four cases with every kind of payload, one of them holding variants.
            let quad = resolve(&mut table, ty("Quad"));
            let cases = quad["cases"].as_array().unwrap();
            assert_eq!(cases.len(), 4);
            assert_eq!(cases[0], case("Empty", 0));
            assert_eq!(
                cases[1],
                json!({"name": "One", "discriminant": 1, "payload": {"type": number("uint256")}})
            );
            assert_eq!(
                cases[2],
                json!({"name": "Two", "discriminant": 2, "payload": {"type": {
                    "kind": "struct",
                    "contains": [
                        {"type": number("uint256")},
                        {"type": {"kind": "bool", "label": "bool"}},
                    ],
                }}})
            );
            let held = &cases[3]["payload"]["type"];
            assert_eq!(cases[3]["name"], "Held");
            assert_eq!(cases[3]["discriminant"], 3);
            assert_eq!(held["kind"], "struct");
            assert_eq!(held["contains"][0]["type"], dir);
            assert_eq!(held["contains"][1]["type"], day);
            assert_eq!(held["contains"][2]["type"], number("uint256"));

            // Inside a struct (members with their names), a tuple, a type argument,
            // a function type and a mapping value.
            let holder = resolve(&mut table, ty("Holder"));
            assert_eq!(holder["kind"], "struct");
            assert_eq!(
                holder["contains"],
                json!([
                    {"name": "d", "type": dir},
                    {"name": "n", "type": number("uint256")},
                ])
            );
            let tuple = resolve(&mut table, Ty::tuple(db, vec![word, ty("Dir")]));
            assert_eq!(tuple["contains"][1]["type"], dir);
            let argument = resolve(
                &mut table,
                declared(db, module, "Pair", vec![ty("Dir"), word]),
            );
            assert_eq!(argument["contains"][0]["type"], dir);
            let function = resolve(&mut table, Ty::function(db, vec![ty("Dir")], ty("Day")));
            assert_eq!(function["kind"], "function");
            assert_eq!(function["parameters"], json!([{"type": dir}]));
            assert_eq!(function["returns"], json!([{"type": day}]));
            let fields = &program.debug.contracts["Wide"];
            let field = |name: &str| fields.iter().find(|field| field.name == name).unwrap().ty;
            let mapping = resolve(&mut table, field("table"));
            assert_eq!(mapping["contains"]["value"]["type"], dir);
            let direct = resolve(&mut table, field("dir"));
            assert_eq!(direct, dir);

            // A type that holds itself names itself by id.
            let tree = ty("Tree");
            let id = json_of(&mut table, &env, tree).unwrap();
            let id = id["id"].as_str().unwrap().to_owned();
            let entry = table.descs[id[1..].parse::<usize>().unwrap()].to_json();
            assert_eq!(entry["kind"], "variant");
            let names: Vec<&str> = entry["cases"]
                .as_array()
                .unwrap()
                .iter()
                .map(|case| case["name"].as_str().unwrap())
                .collect();
            assert_eq!(names, ["Leaf", "Node", "Pending"]);
            assert_eq!(entry["cases"][2]["discriminant"], 2);
            let pending = &entry["cases"][2]["payload"]["type"];
            assert_eq!(pending, &json!({"id": id}));
            // `Node` has two fields, so its payload is a struct that names the
            // type twice.
            let node = entry["cases"][1]["payload"]["type"]["id"].as_str().unwrap();
            assert_eq!(
                table.descs[node[1..].parse::<usize>().unwrap()].to_json(),
                json!({"kind": "struct", "contains": [
                    {"type": {"id": id}},
                    {"type": {"id": id}},
                ]})
            );
        });
    }

    #[test]
    fn a_type_of_three_constructors_with_an_undescribable_part_leaves_no_trace() {
        run_in_large_stack(|| {
            let (db, module, program) = lower();
            let sources = SourceTable::from_program(db, &program);
            let env = Env {
                db,
                sources: &sources,
            };
            let mut table = TypeTable::default();
            let comptime = Ty::comptime(db, Ty::word(db));
            let dir = declared(db, module, "Dir", vec![]);
            // The first case of `Choice` holds `Dir` in a payload of two fields,
            // so `Dir` and the payload are in the table when the last case, which
            // has no description, fails.
            let choice = declared(db, module, "Choice", vec![Ty::word(db), comptime]);
            assert!(table.describe(&env, choice).is_none());
            assert!(table.descriptions().is_empty());
            // A type that holds it fails the same way, after `Dir` was met.
            assert!(
                table
                    .describe(&env, Ty::tuple(db, vec![dir, choice]))
                    .is_none()
            );
            assert!(table.descriptions().is_empty());
            // `Pair<Dir, comptime>` has one constructor and fails after `Dir` was
            // met, and so does a tuple holding it.
            let pair = declared(db, module, "Pair", vec![dir, comptime]);
            assert!(table.describe(&env, pair).is_none());
            assert!(table.describe(&env, Ty::tuple(db, vec![pair])).is_none());
            assert!(table.descriptions().is_empty());
            // `Dir` alone is still described, with the first id.
            assert_eq!(
                table.describe(&env, dir).map(|ty| ty.to_json()),
                Some(json!({"id": "t0"}))
            );
        });
    }

    #[test]
    fn a_type_with_an_undescribable_part_has_no_description_and_leaves_no_trace() {
        run_in_large_stack(|| {
            let (db, module, program) = lower();
            let sources = SourceTable::from_program(db, &program);
            let env = Env {
                db,
                sources: &sources,
            };
            let def = module
                .items(db)
                .iter()
                .find_map(|item| match item {
                    Item::AdtDef(adt) if ident_text(db, &adt.name_elem(db)) == "Pair" => {
                        Some(adt.def_id_value(db))
                    }
                    _ => None,
                })
                .unwrap();
            let user = UserTyCtor {
                def,
                kind: UserTyCtorKind::Adt,
            };
            let around = |args| Ty::named(db, TyCtor::User(user), args);
            let word = Ty::word(db);
            let comptime = Ty::comptime(db, word);
            let mut table = TypeTable::default();
            for hopeless in [
                comptime,
                Ty::unknown(db),
                Ty::error(db),
                Ty::bound(db, 0),
                Ty::integer(db),
                Ty::string(db),
                Ty::tuple(db, vec![word, comptime]),
                Ty::tuple(db, vec![word, Ty::tuple(db, vec![comptime])]),
                around(vec![word, comptime]),
                // Too few arguments for the data type.
                around(vec![word]),
                Ty::function(db, vec![comptime], word),
            ] {
                assert!(
                    table.describe(&env, hopeless).is_none(),
                    "{}",
                    hopeless.display(db)
                );
                assert!(table.descriptions().is_empty(), "{}", hopeless.display(db));
            }
            // The first type described afterwards has the first id.
            assert_eq!(
                table
                    .describe(&env, around(vec![word, word]))
                    .map(|ty| ty.to_json()),
                Some(json!({"id": "t0"}))
            );
        });
    }
    /// What describing the types of one program's fields and locals comes to.
    #[derive(Default)]
    struct Measured {
        /// The user data types met, by label and definition, each with whether
        /// it has three or more constructors and whether it would have had a
        /// description under the old rule (no variant of three or more cases
        /// anywhere in it).
        types: BTreeMap<String, (bool, bool)>,
        fields: usize,
        fields_described: usize,
        fields_new: usize,
        locals: usize,
        locals_described: usize,
        locals_new: usize,
    }

    /// Whether the description `ty` is, or reaches through the table, a variant
    /// of three or more cases.
    fn reaches_wide_variant(table: &TypeTable<'_>, ty: &Value) -> bool {
        let mut seen = HashSet::new();
        let mut pending = vec![ty.clone()];
        while let Some(value) = pending.pop() {
            match &value {
                Value::Object(object) => {
                    // A type id is `t<N>`; a source id is also a string and names no type.
                    if let (1, Some(Value::String(id))) = (object.len(), object.get("id"))
                        && let Some(n) = id
                            .strip_prefix('t')
                            .and_then(|rest| rest.parse::<usize>().ok())
                    {
                        if seen.insert(id.clone()) {
                            pending.push(table.descs[n].to_json());
                        }
                        continue;
                    }
                    if object.get("kind") == Some(&json!("variant"))
                        && object["cases"]
                            .as_array()
                            .is_some_and(|cases| cases.len() >= 3)
                    {
                        return true;
                    }
                    pending.extend(object.values().cloned());
                }
                Value::Array(items) => pending.extend(items.iter().cloned()),
                _ => {}
            }
        }
        false
    }

    fn measure_program<'db>(db: &'db dyn hir_ty::Db, program: &hull::Program<'db>) -> Measured {
        let sources = SourceTable::from_program(db, program);
        let env = Env {
            db,
            sources: &sources,
        };
        let mut table = TypeTable::default();
        let mut measured = Measured::default();
        let fields = program
            .debug
            .contracts
            .values()
            .flatten()
            .map(|f| (true, f.ty));
        let locals = program
            .debug
            .binders
            .iter()
            .map(|binder| (false, binder.ty));
        for (is_field, ty) in fields.chain(locals) {
            let described = table.describe(&env, ty).map(|ty| ty.to_json());
            let (total, now, new) = if is_field {
                (
                    &mut measured.fields,
                    &mut measured.fields_described,
                    &mut measured.fields_new,
                )
            } else {
                (
                    &mut measured.locals,
                    &mut measured.locals_described,
                    &mut measured.locals_new,
                )
            };
            *total += 1;
            if let Some(described) = described {
                *now += 1;
                if reaches_wide_variant(&table, &described) {
                    *new += 1;
                }
            }
        }
        for entry in table.descs.iter().map(TypeDesc::to_json) {
            let Some(definition) = entry.get("definition") else {
                continue;
            };
            let range = &definition["location"]["range"];
            let key = format!("{} {} {range}", entry["label"], definition["name"]);
            let wide = entry["cases"]
                .as_array()
                .is_some_and(|cases| cases.len() >= 3);
            let described_before = !reaches_wide_variant(&table, &entry);
            measured.types.insert(key, (wide, described_before));
        }
        measured
    }

    /// Prints how many user data types, fields and locals of `tests/ethdebug`
    /// and `tests/e2e` have a description now, and how many had one under the
    /// old rule, which described no type that holds a data type of three or more
    /// constructors. It lowers about two hundred programs, so it runs on request:
    /// `cargo test -p solcore-sonatina --lib debug::types::tests::measure -- --ignored --nocapture`.
    #[test]
    #[ignore = "lowers every program of tests/ethdebug and tests/e2e"]
    fn measure_the_descriptions_of_the_test_corpus() {
        use std::sync::{Arc, Mutex};

        let repo = solcore_test_utils::repo_root_from_manifest(env!("CARGO_MANIFEST_DIR"));
        let mut dirs: Vec<std::path::PathBuf> = Vec::new();
        for corpus in ["tests/ethdebug", "tests/e2e"] {
            let Ok(entries) = std::fs::read_dir(repo.join(corpus)) else {
                continue;
            };
            dirs.extend(
                entries
                    .map(|entry| entry.unwrap().path())
                    .filter(|path| path.join("main.sol").is_file()),
            );
        }
        dirs.sort();
        let queue = Arc::new(Mutex::new(dirs.clone()));
        type Results = Vec<(std::path::PathBuf, Option<Measured>)>;
        let results: Arc<Mutex<Results>> = Arc::default();
        let workers: Vec<_> = (0..6)
            .map(|_| {
                let (queue, results) = (queue.clone(), results.clone());
                std::thread::Builder::new()
                    .stack_size(256 * 1024 * 1024)
                    .spawn(move || {
                        loop {
                            let next = queue.lock().unwrap().pop();
                            let Some(dir) = next else { break };
                            let measured =
                                super::super::test_support::with_lowered(&dir, |db, program| {
                                    measure_program(db, program)
                                });
                            results.lock().unwrap().push((dir, measured));
                        }
                    })
                    .unwrap()
            })
            .collect();
        for worker in workers {
            worker.join().unwrap();
        }
        let mut results = results.lock().unwrap();
        results.sort_by(|a, b| a.0.cmp(&b.0));
        let mut total = Measured::default();
        let mut distinct: BTreeMap<String, (bool, bool)> = BTreeMap::new();
        let (mut programs, mut skipped, mut per_program_types) = (0, Vec::new(), 0);
        let mut per_program_wide = 0;
        for (dir, measured) in results.iter() {
            let Some(m) = measured else {
                skipped.push(dir.file_name().unwrap().to_string_lossy().into_owned());
                continue;
            };
            programs += 1;
            per_program_types += m.types.len();
            per_program_wide += m.types.values().filter(|(wide, _)| *wide).count();
            for (key, flags) in &m.types {
                distinct.insert(key.clone(), *flags);
            }
            total.fields += m.fields;
            total.fields_described += m.fields_described;
            total.fields_new += m.fields_new;
            total.locals += m.locals;
            total.locals_described += m.locals_described;
            total.locals_new += m.locals_new;
            if m.fields_new + m.locals_new > 0 {
                println!(
                    "{}: {} fields and {} locals newly described",
                    dir.strip_prefix(&repo).unwrap().display(),
                    m.fields_new,
                    m.locals_new
                );
            }
        }
        let before = |types: &BTreeMap<String, (bool, bool)>| {
            types.values().filter(|(_, described)| *described).count()
        };
        println!(
            "{programs} programs lowered ({} skipped: {})",
            skipped.len(),
            skipped.join(" ")
        );
        println!(
            "user data types, summed over programs: {per_program_types} met; {per_program_wide} of three or more constructors"
        );
        for (key, (wide, _)) in &distinct {
            if *wide {
                println!("three or more constructors: {key}");
            }
        }
        println!(
            "user data types, distinct by label and definition: {} met; {} of three or more constructors; {} had a description under the old rule, {} have one now",
            distinct.len(),
            distinct.values().filter(|(wide, _)| *wide).count(),
            before(&distinct),
            distinct.len()
        );
        println!(
            "contract fields: {} in all; {} described under the old rule; {} described now ({} of them newly)",
            total.fields,
            total.fields_described - total.fields_new,
            total.fields_described,
            total.fields_new
        );
        println!(
            "locals and parameters (one entry per specialized binding): {} in all; {} described under the old rule; {} described now ({} of them newly)",
            total.locals,
            total.locals_described - total.locals_new,
            total.locals_described,
            total.locals_new
        );
        assert!(total.fields_new <= total.fields_described);
        assert!(total.locals_new <= total.locals_described);
    }
}
