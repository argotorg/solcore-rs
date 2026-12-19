//! Exhaustiveness of a match whose labels are evaluated.
//!
//! The type checker sees a literal label by its spelling and cannot tell
//! which value of the scrutinee's type it stands for, so it leaves the
//! exhaustiveness of a match with a label to this check. After the labels of
//! an instance are evaluated, every arm is a structural pattern, and the arms
//! are analyzed over the instance's types.

use hir::{
    anchor::DefId,
    ast::{
        function::LitKind,
        item::{AdtDef, ContractItem, Item, Module},
    },
};
use hir_ty::{BuiltinTyCtor, Db, Ty, TyCtor, TyKind, UserTyCtorKind, derived_generic_plan};
use matchcov::{
    Arm, ConstructorFields, ConstructorOracle, ConstructorSpace, Exhaustiveness, Pattern, Witness,
};
use parser::parse_file_to_hir;

use super::value::BigInt;
use crate::ir::{MonoBuiltinCtor, MonoPat, MonoPatKind};

/// A constructor of a column's type, or a literal value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Head {
    /// The constructor at this index of the type's constructors, with the
    /// name a missing case is displayed by.
    Ctor(usize, String),
    Literal(String),
}

/// The values of a type, as the analysis splits them.
enum Space<'db> {
    /// Constructors in declaration order, each with its field types.
    Ctors {
        adt: String,
        ctors: Vec<(String, Vec<Ty<'db>>)>,
    },
    /// One constructor whose fields are the elements.
    Tuple(Vec<Ty<'db>>),
    /// Literals: `word`, `integer` and `string`.
    Open,
}

/// The missing case of `rows`, at the column types `tys`, if the rows do not
/// cover them. `None` when they cover them or the analysis cannot tell.
pub(super) fn missing_case<'db>(
    db: &'db dyn Db,
    tys: &[Ty<'db>],
    rows: &[Vec<MonoPat<'db>>],
) -> Option<String> {
    let mut oracle = Oracle { db };
    let arms = rows
        .iter()
        .map(|row| {
            row.iter()
                .map(|pat| oracle.pattern(pat))
                .collect::<Option<Vec<_>>>()
                .map(Arm::new)
        })
        .collect::<Option<Vec<_>>>()?;
    let analysis = matchcov::analyze(&mut oracle, tys, &arms).ok()?;
    let Exhaustiveness::NonExhaustive(witness) = analysis.exhaustiveness else {
        return None;
    };
    Some(
        witness
            .iter()
            .map(display_witness)
            .collect::<Vec<_>>()
            .join(", "),
    )
}

struct Oracle<'db> {
    db: &'db dyn Db,
}

impl<'db> Oracle<'db> {
    fn space(&self, ty: Ty<'db>) -> Option<Space<'db>> {
        let db = self.db;
        let builtin =
            |name: MonoBuiltinCtor, fields: Vec<Ty<'db>>| (name.name().to_owned(), fields);
        match ty.kind(db) {
            TyKind::Comptime(inner) => self.space(*inner),
            TyKind::Tuple(elems) => Some(Space::Tuple(elems.clone())),
            TyKind::Named {
                ctor: TyCtor::Builtin(ctor),
                args,
            } => match (ctor, args.as_slice()) {
                (BuiltinTyCtor::Word | BuiltinTyCtor::Integer | BuiltinTyCtor::String, []) => {
                    Some(Space::Open)
                }
                (BuiltinTyCtor::Bool, []) => Some(Space::Ctors {
                    adt: String::new(),
                    ctors: vec![
                        builtin(MonoBuiltinCtor::False, Vec::new()),
                        builtin(MonoBuiltinCtor::True, Vec::new()),
                    ],
                }),
                (BuiltinTyCtor::Unit, []) => Some(Space::Ctors {
                    adt: String::new(),
                    ctors: vec![builtin(MonoBuiltinCtor::Unit, Vec::new())],
                }),
                (BuiltinTyCtor::Pair, [lhs, rhs]) => Some(Space::Ctors {
                    adt: String::new(),
                    ctors: vec![builtin(MonoBuiltinCtor::Pair, vec![*lhs, *rhs])],
                }),
                (BuiltinTyCtor::Sum, [lhs, rhs]) => Some(Space::Ctors {
                    adt: String::new(),
                    ctors: vec![
                        builtin(MonoBuiltinCtor::Inl, vec![*lhs]),
                        builtin(MonoBuiltinCtor::Inr, vec![*rhs]),
                    ],
                }),
                _ => None,
            },
            TyKind::Named {
                ctor: TyCtor::User(user),
                args,
            } if matches!(user.kind, UserTyCtorKind::Adt) => self.adt_space(user.def, args),
            _ => None,
        }
    }

    /// An ADT's constructors at `args`, from the plan of its derived
    /// `Generic` instance, as Hull's layouts read them.
    fn adt_space(&self, def: DefId<'db>, args: &[Ty<'db>]) -> Option<Space<'db>> {
        let db = self.db;
        let module = parse_file_to_hir(db, def.file(db)).module(db);
        let adt = find_adt(db, module, def)?;
        let plan = derived_generic_plan(db, module, adt)?;
        let binders = plan.binder_args(db, args);
        let ctors = plan
            .from_arms
            .iter()
            .map(|arm| {
                let product = subst(db, arm.product_rep, &binders);
                Some((
                    arm.ctor_name.clone(),
                    product_fields(db, product, arm.field_count as usize)?,
                ))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Space::Ctors {
            adt: def.name(db).unwrap_or_else(|| "adt".to_owned()),
            ctors,
        })
    }

    fn pattern(&mut self, pat: &MonoPat<'db>) -> Option<Pattern<Head>> {
        match &pat.kind {
            MonoPatKind::Wildcard | MonoPatKind::Var(_) => Some(Pattern::Wildcard),
            MonoPatKind::Lit(lit) => Some(Pattern::constant(Head::Literal(
                self.literal_key(pat.ty.ty(), lit)?,
            ))),
            MonoPatKind::Con { ctor, args } => {
                let Space::Ctors { adt, ctors } = self.space(pat.ty.ty())? else {
                    return None;
                };
                let index = ctor_index(&ctor.name, &adt, &ctors)?;
                let fields = args
                    .iter()
                    .map(|arg| self.pattern(arg))
                    .collect::<Option<Vec<_>>>()?;
                Some(Pattern::constructor(
                    Head::Ctor(index, display_ctor(&adt, &ctors[index].0)),
                    fields,
                ))
            }
            MonoPatKind::Tuple(elems) => {
                let head = match self.space(pat.ty.ty())? {
                    Space::Tuple(_) => Head::Ctor(0, String::new()),
                    Space::Ctors { ctors, .. } if elems.is_empty() && ctors.len() == 1 => {
                        Head::Ctor(0, MonoBuiltinCtor::Unit.name().to_owned())
                    }
                    _ => return None,
                };
                let fields = elems
                    .iter()
                    .map(|elem| self.pattern(elem))
                    .collect::<Option<Vec<_>>>()?;
                Some(Pattern::constructor(head, fields))
            }
            // A label that did not evaluate: its failure is already reported.
            MonoPatKind::ComptimeLabel(_) | MonoPatKind::Error => None,
        }
    }

    /// Literals are equal by value: at `integer` exactly, at any other
    /// numeric type as 256-bit words.
    fn literal_key(&self, ty: Ty<'db>, lit: &LitKind) -> Option<String> {
        let exact = matches!(
            ty.kind(self.db),
            TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Integer),
                ..
            }
        );
        let value = match lit {
            LitKind::Number(text) => BigInt::from_decimal_str(text)?,
            LitKind::Hex(text) => BigInt::from_hex_str(text)?,
            LitKind::String(text) => return Some(format!("string:{text}")),
            LitKind::Error => return None,
        };
        let value = if exact { value } else { value.mod_word() };
        Some(format!("number:{}", value.to_decimal_string()))
    }
}

impl<'db> ConstructorOracle<Ty<'db>, Head> for Oracle<'db> {
    type Error = ();

    fn constructor_space(
        &mut self,
        ty: &Ty<'db>,
        seen: &[Head],
    ) -> Result<ConstructorSpace<Head>, Self::Error> {
        match self.space(*ty).ok_or(())? {
            Space::Open => Ok(ConstructorSpace::open()),
            Space::Tuple(_) => Ok(ConstructorSpace::from_finite(
                seen,
                [Head::Ctor(0, String::new())],
            )),
            Space::Ctors { adt, ctors } => Ok(ConstructorSpace::from_finite(
                seen,
                ctors
                    .iter()
                    .enumerate()
                    .map(|(index, (name, _))| Head::Ctor(index, display_ctor(&adt, name))),
            )),
        }
    }

    fn constructor_fields(
        &mut self,
        ty: &Ty<'db>,
        head: &Head,
    ) -> Result<ConstructorFields<Ty<'db>>, Self::Error> {
        match (head, self.space(*ty).ok_or(())?) {
            (Head::Literal(_), _) => Ok(ConstructorFields::Fields(Vec::new())),
            (Head::Ctor(_, _), Space::Tuple(elems)) => Ok(ConstructorFields::Fields(elems)),
            (Head::Ctor(index, _), Space::Ctors { ctors, .. }) => ctors
                .into_iter()
                .nth(*index)
                .map(|(_, fields)| ConstructorFields::Fields(fields))
                .ok_or(()),
            (Head::Ctor(_, _), Space::Open) => Err(()),
        }
    }
}

/// A constructor's name as a missing case shows it: `Bit.Zero` for a user
/// type's constructor, the builtin's own name otherwise.
fn display_ctor(adt: &str, ctor: &str) -> String {
    if adt.is_empty() {
        ctor.to_owned()
    } else {
        format!("{adt}.{ctor}")
    }
}

/// The constructor a pattern names, by Hull's rule: lowering spells a user
/// constructor `{Adt}_{Ctor}`, which is tried before a bare name.
fn ctor_index(actual: &str, adt: &str, ctors: &[(String, Vec<Ty<'_>>)]) -> Option<usize> {
    ctors
        .iter()
        .position(|(ctor, _)| actual == format!("{adt}_{ctor}"))
        .or_else(|| ctors.iter().position(|(ctor, _)| actual == ctor))
        .or_else(|| {
            ctors
                .iter()
                .position(|(ctor, _)| actual.ends_with(&format!("_{ctor}")))
        })
}

fn display_witness(witness: &Witness<Head>) -> String {
    match witness {
        Witness::Wildcard | Witness::OtherThan { .. } => "_".to_owned(),
        Witness::Constructor { head, arguments } => {
            let fields = arguments.iter().map(display_witness).collect::<Vec<_>>();
            match head {
                Head::Literal(_) => "_".to_owned(),
                Head::Ctor(_, name) if name.is_empty() => format!("({})", fields.join(", ")),
                Head::Ctor(_, name) if fields.is_empty() => name.clone(),
                Head::Ctor(_, name) => format!("{name}({})", fields.join(", ")),
            }
        }
    }
}

fn find_adt<'db>(db: &'db dyn Db, module: Module<'db>, def: DefId<'db>) -> Option<AdtDef<'db>> {
    module.items(db).iter().find_map(|item| match item {
        Item::AdtDef(adt) if adt.def_id_value(db) == def => Some(*adt),
        Item::ContractDef(contract) => contract.items(db).iter().find_map(|item| match item {
            ContractItem::AdtDef(adt) if adt.def_id_value(db) == def => Some(*adt),
            _ => None,
        }),
        _ => None,
    })
}

fn subst<'db>(db: &'db dyn Db, ty: Ty<'db>, args: &[Ty<'db>]) -> Ty<'db> {
    let all = |tys: &[Ty<'db>]| tys.iter().map(|ty| subst(db, *ty, args)).collect();
    match ty.kind(db) {
        TyKind::BoundVar(var) => args.get(var.index as usize).copied().unwrap_or(ty),
        TyKind::Named { ctor, args: inner } => Ty::named(db, *ctor, all(inner)),
        TyKind::Function { params, ret } => Ty::function(db, all(params), subst(db, *ret, args)),
        TyKind::Tuple(elems) => Ty::tuple(db, all(elems)),
        TyKind::Comptime(inner) => Ty::comptime(db, subst(db, *inner, args)),
        _ => ty,
    }
}

/// The fields of a constructor's product: `()` for none, nested pairs for
/// more than one.
fn product_fields<'db>(
    db: &'db dyn Db,
    mut product: Ty<'db>,
    arity: usize,
) -> Option<Vec<Ty<'db>>> {
    if arity == 0 {
        return matches!(
            product.kind(db),
            TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Unit),
                args,
            } if args.is_empty()
        )
        .then(Vec::new);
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
        let [field, rest] = args.as_slice() else {
            return None;
        };
        fields.push(*field);
        product = *rest;
    }
    fields.push(product);
    Some(fields)
}
