//! The methods of an interface's handle instance, adapted to the ABI's fields.
//!
//! Lowering passes a call's arguments as their product and decodes the reply
//! at the result's native type. Dispatch wraps a tuple-typed parameter or
//! result in `TupleValue`, which keeps it one ABI value, and the caller has to
//! send and read the same fields. Which types are tuples is known once aliases
//! are resolved, so the wrapping is done here.

use super::*;
use hir::ast::item::INTERFACE_RECEIVER;

/// Returns `instance` with its methods adapted, or `instance` itself when it is
/// not a handle instance or no method needs a conversion.
pub(super) fn prepare<'db>(db: &'db dyn Db, instance: InstanceDef<'db>) -> InstanceDef<'db> {
    let methods = instance.methods(db);
    let Some(first) = methods.first() else {
        return instance;
    };
    if !matches!(first.sig(db).params.atom().first(), Some(FuncParam::Typed { name, .. })
        if ident_text(db, name) == INTERFACE_RECEIVER)
    {
        return instance;
    }
    let prepared = methods
        .iter()
        .map(|&method| adapt(db, method).unwrap_or(method))
        .collect::<Vec<_>>();
    if prepared == *methods {
        return instance;
    }
    InstanceDef::new(
        db,
        instance.def_id_value(db),
        instance.span(db),
        instance.leading_comments(db).clone(),
        instance.type_var_elems(db).clone(),
        instance.preds(db).clone(),
        instance.default_kw(db),
        instance.head(db),
        prepared,
    )
}

/// Wraps the arguments of the method's external call and unwraps its result
/// where their wire fields differ from the native ones.
fn adapt<'db>(db: &'db dyn Db, method: FunctionDef<'db>) -> Option<FunctionDef<'db>> {
    let body = method.body(db)?;
    let span = body.span(db);
    let sig = method.sig(db);
    let owner = method.def_id_value(db);
    let [stmt] = body.top_level_stmts(db).as_slice() else {
        return None;
    };
    let call = match body.stmts(db)[*stmt].kind {
        StmtKind::Return(Some(call)) | StmtKind::Expr(call) => call,
        _ => return None,
    };
    let params = explicit_param_types(&sig.params.atom()[1..])?;
    let fields = wire_fields(db, owner, span, &params, FieldPosition::Argument);
    let mut results = wire_fields(
        db,
        owner,
        span,
        sig.ret
            .as_ref()
            .map_or(&[], |ret| written_result_items(db, ret)),
        FieldPosition::Result,
    );
    let pack = fields.iter().any(|f| !f.conversion.is_identity());
    let unpack = results.iter().any(|f| !f.conversion.is_identity());
    if !pack && !unpack {
        return None;
    }

    let ExprKind::Call { callee, mut args } = body.exprs(db)[call].kind.clone() else {
        unreachable!("a handle method calls std.external")
    };
    let [_, _, arguments, proxy @ ..] = args.as_mut_slice() else {
        unreachable!("an external call takes a target, name and arguments")
    };
    let mut b = BodyBuilder::new(db, span);
    b.exprs = body.exprs(db).clone();
    let mut ret = if unpack {
        // Interface modules can import std.external without opening std.dispatch.
        for field in &mut results {
            if let ValueConversion::Wrap { wire, .. } = field.conversion {
                field.ty = TypeRef::new(db, TypeRefKind::Resolved { ty: wire, span });
            }
        }
        let ty = packed_fields(db, span, &results);
        b.exprs[proxy[0]].kind = ExprKind::Proxy { at: span, ty };
        let (pat, value) = convert_field(&mut b, &conversion(results), "$result", false);
        let ret = b.alloc_stmt(StmtKind::Return(Some(value)));
        b.match_one(call, pat, ret)
    } else {
        b.alloc_stmt(body.stmts(db)[*stmt].kind.clone())
    };
    if pack {
        let (pat, value) = convert_field(&mut b, &conversion(fields), "$arg", true);
        ret = b.match_one(*arguments, pat, ret);
        *arguments = value;
    }
    b.exprs[call].kind = ExprKind::Call { callee, args };
    let (stmts, exprs, pats) = b.finish();
    let body = FuncBody::new(db, body.def_id(db), span, vec![ret], stmts, exprs, pats);
    Some(FunctionDef::new(
        db,
        owner,
        method.span(db),
        method.kind(db),
        method.leading_comments(db).clone(),
        sig.clone(),
        Some(body),
    ))
}

fn conversion(mut fields: Vec<WireField<'_>>) -> ValueConversion<'_> {
    if fields.len() == 1 {
        fields.pop().unwrap().conversion
    } else {
        ValueConversion::Product(fields.into_iter().map(|f| f.conversion).collect())
    }
}
