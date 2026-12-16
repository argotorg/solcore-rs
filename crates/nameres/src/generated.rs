//! Diagnostics for code the compiler generates from a declaration.
//!
//! An interface lowers to code that calls `std.external`, and a contract to a
//! dispatch that calls `std.dispatch`. When the module does not import those
//! names, every generated reference fails to resolve at the declaration. One
//! diagnostic then names the missing names and the imports that provide them.

use super::*;

/// The std modules whose names generated code uses, in lookup order.
const GENERATED_CODE_STD_MODULES: [&str; 3] = ["dispatch", "external", "std"];

/// Replaces the failed lookups that `is_generated` attributes to the code
/// generated for `declaration` (such as "interface `I`") by one diagnostic at
/// `name_span`. The help imports `module`, which generated code is built on,
/// any other loaded std module that defines a missing name, and `std` itself
/// when `source` does not import it.
pub fn group_generated_lookup_diagnostics<'db>(
    db: &'db dyn Db,
    source: Module<'db>,
    diagnostics: &mut Vec<AnyDiagnostic>,
    declaration: &str,
    module: &str,
    name_span: LabelSpan,
    is_generated: impl Fn(&hir::diag::AbsoluteSpan) -> bool,
) {
    let mut names = Vec::<String>::new();
    diagnostics.retain(|diagnostic| {
        let AnyDiagnostic::Nameres(diagnostic) = diagnostic else {
            return true;
        };
        let Some((name, span)) = diagnostic.undefined_name() else {
            return true;
        };
        if !is_generated(&span.resolve_to_absolute(db)) {
            return true;
        }
        if !names.iter().any(|seen| seen == name) {
            names.push(name.to_owned());
        }
        false
    });
    if names.is_empty() {
        return;
    }
    names.sort_unstable();
    let mut modules = vec![module.to_owned()];
    if !imports_std_root(db, source) {
        modules.insert(0, "std".to_owned());
    }
    for name in &names {
        if let Some(module) = std_module_defining(db, name)
            && !modules.contains(&module)
        {
            modules.push(module);
        }
    }
    let listed = names
        .iter()
        .map(|name| format!("`{name}`"))
        .collect::<Vec<_>>()
        .join(", ");
    let diagnostic = Diagnostic::error(format!(
        "the code generated for {declaration} uses names that are not in scope"
    ))
    .with_code(DiagnosticCode::NAMERES_GENERATED_CODE_NAMES)
    .with_primary_label_span(name_span, Some("its generated code needs these names"))
    .with_note(format!("not in scope: {listed}"));
    let imports = modules
        .iter()
        .map(|module| format!("`import * from {module};`"))
        .collect::<Vec<_>>()
        .join(" and ");
    diagnostics.push(AnyDiagnostic::Module(
        diagnostic.with_help(format!("add {imports}")),
    ));
}

fn imports_std_root(db: &dyn Db, module: Module<'_>) -> bool {
    module_imports(db, module.def_id_value(db).file(db))
        .import_refs
        .iter()
        .any(|path| {
            path.external.is_none()
                && matches!(path.segments.as_slice(), [segment] if hir_nameres::ident_text(db, segment) == "std")
        })
}

/// The path of the loaded std module, among those generated code uses, that
/// defines `name`.
fn std_module_defining(db: &dyn Db, name: &str) -> Option<String> {
    GENERATED_CODE_STD_MODULES.iter().find_map(|module| {
        let key = ModuleKey {
            library: LibraryId::Std,
            logical_path: vec![(*module).to_owned()],
        };
        let file = db.module_file(module_id_from_key(db, &key))?;
        let defines = parse_file_to_hir(db, file)
            .module(db)
            .items(db)
            .iter()
            .any(|item| item_name(db, item).as_deref() == Some(name));
        defines.then(|| match *module {
            "std" => "std".to_owned(),
            module => format!("std.{module}"),
        })
    })
}

fn item_name(db: &dyn Db, item: &Item<'_>) -> Option<String> {
    let def = match item {
        Item::AdtDef(adt) => adt.def_id_value(db),
        Item::ClassDef(class) => class.def_id_value(db),
        Item::FunctionDef(function) => function.def_id_value(db),
        Item::TypeAlias(alias) => alias.def_id_value(db),
        _ => return None,
    };
    def.name(db)
}

/// Groups the failed lookups of the code generated for each interface of
/// `module`: generated nodes carry the span of the interface declaration or
/// of one of its function signatures, while source names carry their own.
pub(crate) fn group_interface_lookup_diagnostics<'db>(
    db: &'db dyn Db,
    module: Module<'db>,
    diagnostics: &mut Vec<AnyDiagnostic>,
) {
    for item in module.items(db) {
        let Item::ClassDef(class) = item else {
            continue;
        };
        if class.interface_kw(db).is_none() {
            continue;
        }
        let absolute = |span: Span<'db>| LabelSpan::from_span(db, span).resolve_to_absolute(db);
        let mut generated = vec![absolute(class.span(db))];
        generated.extend(class.methods(db).iter().map(|method| absolute(method.span)));
        let name = class.head(db).kind(db).class;
        let declaration = format!("interface `{}`", hir_nameres::ident_text(db, &name));
        group_generated_lookup_diagnostics(
            db,
            module,
            diagnostics,
            &declaration,
            "std.external",
            LabelSpan::from_span(db, name.span(db)),
            |span| generated.contains(span),
        );
    }
}
