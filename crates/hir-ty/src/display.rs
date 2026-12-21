use hir::{
    Db as HirDb,
    ast::ty::{TypeRef, TypeRefKind},
    nameres::ident_text,
};

use crate::{
    ClassId, Db, Pred, PredKind, Ty, TyCtor, TyKind, support::is_canonical_std_module_def_named,
};

pub(crate) fn display_var_name(index: u32, names: &[String]) -> String {
    names
        .get(index as usize)
        .cloned()
        .unwrap_or_else(|| "_".to_owned())
}

pub(crate) fn display_ty_source<'db>(db: &'db dyn Db, ty: Ty<'db>, names: &[String]) -> String {
    match ty.kind(db) {
        TyKind::Error => "<error>".to_owned(),
        TyKind::Unknown => "_".to_owned(),
        TyKind::BoundVar(var) => display_var_name(var.index, names),
        TyKind::Named { ctor, args } => {
            if let Some(interface) = interface_of_handle(db, *ctor, args) {
                return interface;
            }
            let name = display_ty_ctor_source(db, *ctor);
            if args.is_empty() {
                name
            } else if name == "mapping" && args.len() == 2 {
                format!(
                    "mapping({} => {})",
                    display_ty_source(db, args[0], names),
                    display_ty_source(db, args[1], names)
                )
            } else {
                format!(
                    "{name}<{}>",
                    args.iter()
                        .map(|arg| display_ty_source(db, *arg, names))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        TyKind::Function { params, ret } => {
            let params = params
                .iter()
                .map(|param| display_ty_source(db, *param, names))
                .collect::<Vec<_>>()
                .join(", ");
            format!(
                "function({params}) returns ({})",
                display_ty_source(db, *ret, names)
            )
        }
        TyKind::Tuple(elems) => {
            if elems.is_empty() {
                "()".to_owned()
            } else {
                format!(
                    "({})",
                    elems
                        .iter()
                        .map(|elem| display_ty_source(db, *elem, names))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        TyKind::Comptime(inner) => {
            format!("comptime<{}>", display_ty_source(db, *inner, names))
        }
    }
}

/// The interface `I` whose handle type is `Handle<I$tag>`. Diagnostics show
/// the handle by the name its source wrote, not by the type it lowers to.
pub(crate) fn interface_of_handle<'db>(
    db: &'db dyn Db,
    ctor: TyCtor<'db>,
    args: &[Ty<'db>],
) -> Option<String> {
    let TyCtor::User(handle) = ctor else {
        return None;
    };
    let [tag] = args else {
        return None;
    };
    let TyKind::Named {
        ctor: TyCtor::User(tag),
        args: tag_args,
    } = tag.kind(db)
    else {
        return None;
    };
    if !tag_args.is_empty()
        || !is_canonical_std_module_def_named(db, handle.def, "external", "Handle")
    {
        return None;
    }
    tag.def.name(db)?.strip_suffix("$tag").map(str::to_owned)
}

fn display_ty_ctor_source<'db>(db: &'db dyn Db, ctor: TyCtor<'db>) -> String {
    match ctor {
        TyCtor::Builtin(ctor) => ctor.name().to_owned(),
        TyCtor::User(user) => user
            .def
            .name(db)
            .unwrap_or_else(|| format!("{:?}", user.def.kind(db))),
    }
}

pub(crate) fn display_class_source<'db>(db: &'db dyn Db, class: ClassId<'db>) -> String {
    match class {
        ClassId::Builtin(class) => class.name().to_owned(),
        ClassId::User(def) => def
            .name(db)
            .unwrap_or_else(|| format!("{:?}", def.kind(db))),
    }
}

pub(crate) fn display_pred_source<'db>(
    db: &'db dyn Db,
    pred: Pred<'db>,
    names: &[String],
) -> String {
    match pred.kind(db) {
        PredKind::InClass { class, main, args } => {
            let main = display_ty_source(db, *main, names);
            let class = display_class_source(db, *class);
            if args.is_empty() {
                format!("{main}: {class}")
            } else {
                let args = args
                    .iter()
                    .map(|arg| display_ty_source(db, *arg, names))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{main}: {class}<{args}>")
            }
        }
        PredKind::Eq { lhs, rhs } => format!(
            "{} ~ {}",
            display_ty_source(db, *lhs, names),
            display_ty_source(db, *rhs, names)
        ),
        PredKind::Error => "<error predicate>".to_owned(),
    }
}

pub(crate) fn display_type_ref_source<'db>(db: &'db dyn HirDb, ty: TypeRef<'db>) -> String {
    match ty.kind(db) {
        TypeRefKind::Named {
            qualifier,
            name,
            args,
        } => {
            let mut out = String::new();
            if let Some(qualifier) = qualifier {
                out.push_str(&ident_text(db, qualifier));
                out.push('.');
            }
            let name_text = ident_text(db, name);
            out.push_str(&name_text);
            if !args.atom().is_empty() {
                if name_text == "mapping" && args.atom().len() == 2 {
                    out.push('(');
                    out.push_str(&display_type_ref_source(db, args.atom()[0]));
                    out.push_str(" => ");
                    out.push_str(&display_type_ref_source(db, args.atom()[1]));
                    out.push(')');
                } else {
                    out.push('<');
                    out.push_str(
                        &args
                            .atom()
                            .iter()
                            .map(|arg| display_type_ref_source(db, *arg))
                            .collect::<Vec<_>>()
                            .join(", "),
                    );
                    out.push('>');
                }
            }
            out
        }
        TypeRefKind::Array { elem, .. } => format!("{}[]", display_type_ref_source(db, *elem)),
        TypeRefKind::Fn { params, ret } => format!(
            "function({}) returns ({})",
            params
                .atom()
                .iter()
                .map(|param| display_type_ref_source(db, *param))
                .collect::<Vec<_>>()
                .join(", "),
            display_type_ref_source(db, *ret)
        ),
        TypeRefKind::Comptime { inner, .. } => {
            format!("comptime<{}>", display_type_ref_source(db, *inner))
        }
        TypeRefKind::Tuple { elems } => {
            format!(
                "({})",
                elems
                    .atom()
                    .iter()
                    .map(|elem| display_type_ref_source(db, *elem))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        TypeRefKind::Resolved { ty, .. } => ty.display(db),
        TypeRefKind::Error { .. } => "<error type>".to_owned(),
    }
}
