//! Intra-module name resolution.
//!
//! This resolver builds lexical item/body scopes for one lowered module and
//! records what every type reference, predicate, expression, statement binder,
//! and pattern binder resolves to. Inter-module imports are injected through
//! the `ImportedNames` trait; this crate remains responsible for local language
//! semantics and builtin lookup.
//!
//! Solcore has distinct type and term namespaces. Type aliases, data types,
//! contracts, classes, type variables, and builtin type/class names live in the
//! type namespace. Functions, constructors, class methods, parameters, locals,
//! fields, modules used as qualifiers, and builtin values/functions live in the
//! term/module lookup surface. Constructor leaves are intentionally not
//! accepted unqualified when they would be ambiguous with the type that owns
//! them; callers must use qualified constructor syntax.
//!
//! Body scoping is represented explicitly in HIR:
//! - A `let` initializer is resolved before the `let` binder is inserted, so
//!   the initializer cannot refer to the binding being declared.
//! - Source blocks and conditional branches lower to lexical `Block` nodes.
//!   A loop has an enclosing block for its initializer and nested blocks for
//!   its body and post clause. `If` and `For` only express control flow; their
//!   statement sequences retain these explicit scope boundaries.
//! - Inside a contract, fields beat same-name functions for bare references,

use rustc_hash::{FxHashMap, FxHashSet};
use tracing::{Level, field};

use crate::{
    Db,
    anchor::DefId,
    arena::Id,
    ast::{
        Ident,
        function::{
            Expr, ExprKind, FuncBody, FuncParam, FuncSig, MatchArm, Pat, PatCtorHead, PatKind,
            Stmt, StmtKind,
        },
        item::{
            AdtDef, ClassDef, ContractDef, ContractItem, FieldDef, FunctionDef, InstanceDef, Item,
            Module, TypeAlias, interface_handle_alias,
        },
        ty::{PredRef, TypeRef, TypeRefKind},
    },
    diag::{AnchoredTextEdit, Applicability, Diagnostic, DiagnosticCode, LabelSpan, Suggestion},
    span::{Span, Spanned, SpannedElem},
};

mod body_resolver;
mod builtins;
mod diagnostic;
mod model;
mod queries;
mod scope;
mod type_resolver;
mod util;

use body_resolver::BodyResolver;
use builtins::{best_name_suggestion, builtin_term, builtin_type_or_class};
pub use diagnostic::{
    NameresDiagnostic, UndefinedNameHint, UndefinedNameKind, hidden_constructor_diagnostic,
    hidden_field_diagnostic,
};
use diagnostic::{
    duplicate_diagnostic, invalid_pattern, undefined_class, undefined_name, undefined_type_ctor,
    unqualified_constructor,
};
pub use model::*;
pub use queries::*;
use scope::ItemScopeBuilder;
use type_resolver::TypeResolver;
use util::{
    collect_constructor_type_candidates, expr_path, ident_text_str, in_type_position, param_name,
    path_span, qualify, record_body_fields, record_module_fields,
    unique_constructor_type_candidate,
};
pub use util::{
    ident_text, is_direct_call_resolution, param_bindings, type_var_bindings,
    type_var_bindings_from,
};
