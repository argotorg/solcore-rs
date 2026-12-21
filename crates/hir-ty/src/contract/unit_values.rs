//! The optional ABI value interpretation of bare unit. Both metadata and
//! generated descriptors consult the same leaf policy in a by-value position.

use super::std_abi::StdAbiType;
use crate::{BuiltinTyCtor, Db, Ty, TyCtor, TyKind, support::is_canonical_std_module_def_named};

/// Bidirectional, by-value conversion used by a generated method adapter.
pub(crate) enum ValueConversion<'db> {
    Identity,
    Wrap {
        wire: Ty<'db>,
        fields: Box<Self>,
    },
    Product(Vec<Self>),
    Rewrap {
        native: Ty<'db>,
        wire: Ty<'db>,
        fields: Box<Self>,
    },
}

impl ValueConversion<'_> {
    pub(crate) fn is_identity(&self) -> bool {
        matches!(self, Self::Identity)
    }
}

pub(crate) fn is_unit(db: &dyn Db, ty: Ty<'_>) -> bool {
    matches!(ty.kind(db), TyKind::Tuple(fields) if fields.is_empty())
        || matches!(
            ty.kind(db),
            TyKind::Named {
                ctor: TyCtor::Builtin(BuiltinTyCtor::Unit),
                args,
            } if args.is_empty()
        )
}

pub(crate) fn product_fields<'db>(db: &'db dyn Db, ty: Ty<'db>) -> Option<&'db [Ty<'db>]> {
    match ty.kind(db) {
        TyKind::Named {
            ctor: TyCtor::Builtin(BuiltinTyCtor::Pair),
            args,
        } if args.len() == 2 => Some(args),
        TyKind::Tuple(fields) if !fields.is_empty() => Some(fields),
        _ => None,
    }
}

/// Leaf policy shared by metadata (including a manual main without dispatch
/// imports) and adapter generation. Returning false restores the original rule.
pub(crate) fn bare_unit_is_value(db: &dyn Db, native: Ty<'_>) -> bool {
    is_unit(db, native)
}

/// Project an admitted by-value unit to its dispatch marker. The empty result list
/// is handled by the caller. Existing array elements and Generic ADT fields
/// already have their own spelling and codec, so their representations are opaque.
pub(crate) fn unit_value_layout<'db>(
    db: &'db dyn Db,
    native: Ty<'db>,
) -> Option<(Ty<'db>, ValueConversion<'db>)> {
    if bare_unit_is_value(db, native) {
        let wire = StdAbiType::TupleValue.ty(db, vec![native])?;
        return Some((
            wire,
            ValueConversion::Wrap {
                wire,
                fields: Box::new(ValueConversion::Identity),
            },
        ));
    }
    if let Some(fields) = product_fields(db, native) {
        let mut wires = Vec::with_capacity(fields.len());
        let mut conversions = Vec::with_capacity(fields.len());
        for &field in fields {
            let (wire, conversion) =
                unit_value_layout(db, field).unwrap_or((field, ValueConversion::Identity));
            wires.push(wire);
            conversions.push(conversion);
        }
        if conversions.iter().all(ValueConversion::is_identity) {
            return None;
        }
        return Some((
            crate::lower::product_ty(db, wires),
            ValueConversion::Product(conversions),
        ));
    }
    if let TyKind::Named {
        ctor: TyCtor::User(user),
        args,
    } = native.kind(db)
        && is_canonical_std_module_def_named(db, user.def, "dispatch", "TupleValue")
        && let [fields] = args.as_slice()
        && !is_unit(db, *fields)
        && let Some((wire_fields, conversion)) = unit_value_layout(db, *fields)
    {
        let wire = Ty::named(db, TyCtor::User(*user), vec![wire_fields]);
        return Some((
            wire,
            ValueConversion::Rewrap {
                native,
                wire,
                fields: Box::new(conversion),
            },
        ));
    }
    None
}
