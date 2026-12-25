//! Lowering of `interface` declarations.
//!
//! An interface introduces no new HIR concepts. `interface I { function f(..)
//! returns (r); }` lowers to ordinary items whose meaning is defined by
//! `std.external`:
//!
//! - a tag type `I$tag` that tells the handles of different interfaces apart;
//! - the handle type `Handle<I$tag>`, as an alias owned by the class (see
//!   [`item::interface_handle_alias`]);
//! - the class `I`, whose methods take the receiver as their first parameter;
//! - the instance of `I` for the handle, whose methods make the external call
//!   with `externalCall` or `externalCallUnit`;
//! - the function `I(a: address)`, which builds a handle.
//!
//! Every generated node carries a span of the interface declaration, so
//! diagnostics in generated code point at the source that produced it.

use hir::{
    anchor::{DefId, DefKind},
    arena::{Arena, Id},
    ast::{
        Ident, function,
        item::{self, INTERFACE_RECEIVER as RECEIVER},
        ty,
    },
    span::{AnchorId, Span, Spanned, SpannedElem},
};

use super::{
    context::LoweringCtx,
    items::{lower_func_sig, lower_source_comments},
    span::{lower_spanned_ident, span_from_absolute},
};
use crate::{Db, types::*};

/// Std names the generated code refers to. A module that declares an
/// interface imports them from `std` and `std.external`.
const HANDLE: &str = "Handle";
const ADDRESS: &str = "address";
const TO_ADDRESS: &str = "toAddress";
const EXTERNAL_CALL: &str = "externalCall";
const EXTERNAL_CALL_UNIT: &str = "externalCallUnit";
const TARGET: &str = "$target";

pub(super) fn lower_interface<'db>(
    ctx: &mut LoweringCtx<'db, '_>,
    span: LexSpan,
    leading_comments: Vec<ParsedSourceComment<'_>>,
    kw: LexSpan,
    name: SpannedStr<'_>,
    methods: Vec<ParsedClassMethod<'_>>,
) -> Vec<item::Item<'db>> {
    let class_def = ctx.alloc_def_with_location(DefKind::Class, Some(name.0), span.start);
    let alias_def = ctx.with_owner(class_def, |ctx| {
        ctx.alloc_def_with_location(
            DefKind::TypeAlias,
            Some(item::INTERFACE_HANDLE_ALIAS),
            span.start,
        )
    });
    debug_assert_eq!(alias_def, item::interface_handle_alias(ctx.db, class_def));

    let tag_name = format!("{}$tag", name.0);
    let tag = lower_tag(ctx, span, &tag_name);
    let alias = lower_handle_alias(ctx, alias_def, span, name.0, &tag_name);
    let class = lower_interface_class(ctx, class_def, span, leading_comments, kw, name, &methods);
    let instance = lower_handle_instance(ctx, span, name, &tag_name, methods);
    let ctor = lower_handle_ctor(ctx, span, name);
    vec![
        item::Item::AdtDef(tag),
        item::Item::TypeAlias(alias),
        item::Item::ClassDef(class),
        item::Item::InstanceDef(instance),
        item::Item::FunctionDef(ctor),
    ]
}

/// `enum I$tag { I$tag }`: a type with no runtime use, named after the interface.
fn lower_tag<'db>(
    ctx: &mut LoweringCtx<'db, '_>,
    span: LexSpan,
    tag_name: &str,
) -> item::AdtDef<'db> {
    let tag_def = ctx.alloc_def_with_location(DefKind::Adt, Some(tag_name), span.start);
    let anchor = AnchorId::def(ctx.db, tag_def);
    let at = span_from_absolute(anchor, span, span.start);
    let ctor = item::AdtCtor::new(
        ident(ctx.db, tag_name, at),
        SpannedElem::new(
            ty::TypeRef::new(
                ctx.db,
                ty::TypeRefKind::Tuple {
                    elems: SpannedElem::new(Vec::new(), at),
                },
            ),
            at,
        ),
        0,
    );
    item::AdtDef::new(
        ctx.db,
        tag_def,
        at,
        Vec::new(),
        None,
        Vec::new(),
        ident(ctx.db, tag_name, at),
        Vec::new(),
        vec![ctor],
        vec![Vec::new()],
    )
}

/// `type I$handle = Handle<I$tag>`.
fn lower_handle_alias<'db>(
    ctx: &mut LoweringCtx<'db, '_>,
    alias_def: DefId<'db>,
    span: LexSpan,
    interface: &str,
    tag_name: &str,
) -> item::TypeAlias<'db> {
    let anchor = AnchorId::def(ctx.db, alias_def);
    let at = span_from_absolute(anchor, span, span.start);
    item::TypeAlias::new(
        ctx.db,
        alias_def,
        at,
        Vec::new(),
        ident(
            ctx.db,
            &format!("{interface}{}", item::INTERFACE_HANDLE_ALIAS),
            at,
        ),
        Vec::new(),
        handle_ty(ctx.db, tag_name, at),
    )
}

/// `trait I<$self> { function f($self: $self, ..) returns (r); }`.
fn lower_interface_class<'db>(
    ctx: &mut LoweringCtx<'db, '_>,
    class_def: DefId<'db>,
    span: LexSpan,
    leading_comments: Vec<ParsedSourceComment<'_>>,
    kw: LexSpan,
    name: SpannedStr<'_>,
    methods: &[ParsedClassMethod<'_>],
) -> item::ClassDef<'db> {
    let anchor = AnchorId::def(ctx.db, class_def);
    let at = span_from_absolute(anchor, span, span.start);
    let receiver_ty = named_ty(ctx.db, RECEIVER, Vec::new(), at);
    let head = ty::PredRef::new(
        ctx.db,
        ty::PredRefKind {
            ty: receiver_ty,
            class: lower_spanned_ident(ctx.db, anchor, span.start, name),
            args: SpannedElem::new(Vec::new(), at),
        },
    );
    let (methods, method_comments) = methods
        .iter()
        .map(|method| {
            let sig = lower_func_sig(ctx.db, anchor, span.start, method.sig.clone(), true);
            (
                with_receiver(ctx.db, sig, receiver_ty, at),
                lower_source_comments(method.leading_comments.clone()),
            )
        })
        .unzip::<_, _, Vec<_>, Vec<_>>();
    item::ClassDef::new(
        ctx.db,
        class_def,
        at,
        lower_source_comments(leading_comments),
        vec![ident(ctx.db, RECEIVER, at)],
        Vec::new(),
        head,
        methods,
        method_comments,
        Some(span_from_absolute(anchor, kw, span.start)),
    )
}

/// `impl I<Handle<I$tag>> { function f($self: Handle<I$tag>, ..) returns (r) { .. } }`.
fn lower_handle_instance<'db>(
    ctx: &mut LoweringCtx<'db, '_>,
    span: LexSpan,
    name: SpannedStr<'_>,
    tag_name: &str,
    methods: Vec<ParsedClassMethod<'_>>,
) -> item::InstanceDef<'db> {
    let fingerprint = format!("{}<{HANDLE}<{tag_name}>>", name.0);
    let instance_def = ctx.alloc_def_with_fingerprint(
        DefKind::Instance,
        Some(name.0),
        Some(&fingerprint),
        span.start,
    );
    let anchor = AnchorId::def(ctx.db, instance_def);
    let at = span_from_absolute(anchor, span, span.start);
    let head = ty::PredRef::new(
        ctx.db,
        ty::PredRefKind {
            ty: handle_ty(ctx.db, tag_name, at),
            class: lower_spanned_ident(ctx.db, anchor, span.start, name),
            args: SpannedElem::new(Vec::new(), at),
        },
    );
    let methods = ctx.with_owner(instance_def, |ctx| {
        methods
            .into_iter()
            .map(|method| lower_external_call(ctx, tag_name, method))
            .collect()
    });
    item::InstanceDef::new(
        ctx.db,
        instance_def,
        at,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        None,
        head,
        methods,
    )
}

/// The instance method for one interface function: it calls the function on
/// the handle's address and, unless the function returns nothing, decodes its
/// result.
fn lower_external_call<'db>(
    ctx: &mut LoweringCtx<'db, '_>,
    tag_name: &str,
    method: ParsedClassMethod<'_>,
) -> item::FunctionDef<'db> {
    let sig_span = method.sig.span;
    let fn_name = method.sig.name.0;
    let returns_unit = method.sig.ret.as_ref().is_none_or(is_unit_ty);
    let method_def = ctx.alloc_def_with_location(DefKind::Function, Some(fn_name), sig_span.start);
    let anchor = AnchorId::def(ctx.db, method_def);
    let at = span_from_absolute(anchor, sig_span, sig_span.start);
    let sig = lower_func_sig(ctx.db, anchor, sig_span.start, method.sig, true);
    let sig = with_receiver(ctx.db, sig, handle_ty(ctx.db, tag_name, at), at);
    let ret = sig.ret;
    let args = sig.params.atom()[1..]
        .iter()
        .filter_map(|param| match param {
            function::FuncParam::Typed { name, .. } | function::FuncParam::Untyped { name, .. } => {
                Some(name.atom().text(ctx.db).to_owned())
            }
            function::FuncParam::Error { .. } => None,
        })
        .collect::<Vec<_>>();

    let body_def = ctx.with_owner(method_def, |ctx| {
        ctx.alloc_def_with_location(DefKind::FuncBody, Some(fn_name), sig_span.start)
    });
    let body_anchor = AnchorId::def(ctx.db, body_def);
    let mut body = BodyBuilder::new(
        ctx.db,
        span_from_absolute(body_anchor, sig_span, sig_span.start),
    );
    let receiver = body.ident(RECEIVER);
    let target = body.call_ident(TO_ADDRESS, vec![receiver]);
    let selector_name = body.string(fn_name);
    let arguments = body.arguments(&args);
    let stmt = if returns_unit {
        let call = body.call_ident(EXTERNAL_CALL_UNIT, vec![target, selector_name, arguments]);
        body.expr_stmt(call)
    } else {
        let ret = ret.expect("a function with a result has a return type");
        let proxy = body.proxy(ret);
        let call = body.call_ident(EXTERNAL_CALL, vec![target, selector_name, arguments, proxy]);
        body.return_stmt(call)
    };
    let body = body.finish(body_def, vec![stmt]);

    item::FunctionDef::new(
        ctx.db,
        method_def,
        at,
        item::FuncKind::Function,
        Vec::new(),
        sig,
        Some(body),
    )
}

/// `function I($target: address) returns (I) { return Handle($target); }`.
fn lower_handle_ctor<'db>(
    ctx: &mut LoweringCtx<'db, '_>,
    span: LexSpan,
    name: SpannedStr<'_>,
) -> item::FunctionDef<'db> {
    let fn_def = ctx.alloc_def_with_location(DefKind::Function, Some(name.0), span.start);
    let anchor = AnchorId::def(ctx.db, fn_def);
    let at = span_from_absolute(anchor, span, span.start);
    let sig = function::FuncSig {
        span: at,
        type_vars: Vec::new(),
        preds: Vec::new(),
        public: None,
        payable: None,
        name: lower_spanned_ident(ctx.db, anchor, span.start, name),
        params: SpannedElem::new(
            vec![function::FuncParam::Typed {
                comptime: None,
                name: ident(ctx.db, TARGET, at),
                ty: named_ty(ctx.db, ADDRESS, Vec::new(), at),
            }],
            at,
        ),
        ret: Some(named_ty(ctx.db, name.0, Vec::new(), at)),
    };
    let body_def = ctx.with_owner(fn_def, |ctx| {
        ctx.alloc_def_with_location(DefKind::FuncBody, Some(name.0), span.start)
    });
    let body_anchor = AnchorId::def(ctx.db, body_def);
    let mut body = BodyBuilder::new(ctx.db, span_from_absolute(body_anchor, span, span.start));
    let target = body.ident(TARGET);
    let handle = body.call_ident(HANDLE, vec![target]);
    let stmt = body.return_stmt(handle);
    let body = body.finish(body_def, vec![stmt]);
    item::FunctionDef::new(
        ctx.db,
        fn_def,
        at,
        item::FuncKind::Function,
        Vec::new(),
        sig,
        Some(body),
    )
}

/// Prepends the receiver parameter to an interface function's signature.
fn with_receiver<'db>(
    db: &'db dyn Db,
    mut sig: function::FuncSig<'db>,
    receiver_ty: ty::TypeRef<'db>,
    at: Span<'db>,
) -> function::FuncSig<'db> {
    let params_span = sig.params.span(db);
    let mut params = vec![function::FuncParam::Typed {
        comptime: None,
        name: ident(db, RECEIVER, at),
        ty: receiver_ty,
    }];
    params.extend(sig.params.atom().iter().cloned());
    sig.params = SpannedElem::new(params, params_span);
    sig
}

fn is_unit_ty(ty: &ParsedTy<'_>) -> bool {
    match &ty.kind {
        ParsedTyKind::Tuple { elems } => {
            elems.is_empty() || matches!(elems.as_slice(), [one] if is_unit_ty(one))
        }
        ParsedTyKind::Named {
            qualifiers,
            name,
            args,
            ..
        } => qualifiers.is_empty() && args.is_empty() && name.0 == "()",
        _ => false,
    }
}

fn handle_ty<'db>(db: &'db dyn Db, tag_name: &str, at: Span<'db>) -> ty::TypeRef<'db> {
    let tag = named_ty(db, tag_name, Vec::new(), at);
    named_ty(db, HANDLE, vec![tag], at)
}

fn named_ty<'db>(
    db: &'db dyn Db,
    name: &str,
    args: Vec<ty::TypeRef<'db>>,
    at: Span<'db>,
) -> ty::TypeRef<'db> {
    ty::TypeRef::new(
        db,
        ty::TypeRefKind::Named {
            qualifier: None,
            name: ident(db, name, at),
            args: SpannedElem::new(args, at),
        },
    )
}

fn ident<'db>(db: &'db dyn Db, name: &str, at: Span<'db>) -> SpannedElem<'db, Ident<'db>> {
    SpannedElem::new(Ident::new(db, name.to_owned()), at)
}

/// Builds the arenas of a generated body, giving every node one span.
struct BodyBuilder<'db> {
    db: &'db dyn Db,
    at: Span<'db>,
    stmts: Arena<function::Stmt<'db>>,
    exprs: Arena<function::Expr<'db>>,
}

impl<'db> BodyBuilder<'db> {
    fn new(db: &'db dyn Db, at: Span<'db>) -> Self {
        Self {
            db,
            at,
            stmts: Arena::new(),
            exprs: Arena::new(),
        }
    }

    fn expr(&mut self, kind: function::ExprKind<'db>) -> Id<function::Expr<'db>> {
        self.exprs.alloc(function::Expr {
            span: self.at,
            kind,
        })
    }

    fn stmt(&mut self, kind: function::StmtKind<'db>) -> Id<function::Stmt<'db>> {
        self.stmts.alloc(function::Stmt {
            span: self.at,
            kind,
        })
    }

    fn ident(&mut self, name: &str) -> Id<function::Expr<'db>> {
        let name = ident(self.db, name, self.at);
        self.expr(function::ExprKind::Ident(name))
    }

    fn call_ident(
        &mut self,
        name: &str,
        args: Vec<Id<function::Expr<'db>>>,
    ) -> Id<function::Expr<'db>> {
        let callee = self.ident(name);
        self.expr(function::ExprKind::Call { callee, args })
    }

    fn string(&mut self, text: &str) -> Id<function::Expr<'db>> {
        self.expr(function::ExprKind::Lit(function::LitKind::String(format!(
            "\"{text}\""
        ))))
    }

    /// The call arguments as one value: the parameter itself, a tuple of
    /// them, or `()`. Preparation wraps a tuple-typed parameter in `TupleValue`
    /// once aliases are resolved, so that the value matches the selector's
    /// parameter list.
    fn arguments(&mut self, names: &[String]) -> Id<function::Expr<'db>> {
        let mut elems = names
            .iter()
            .map(|name| self.ident(name))
            .collect::<Vec<_>>();
        if elems.len() == 1 {
            return elems.remove(0);
        }
        self.expr(function::ExprKind::Tuple(elems))
    }

    fn proxy(&mut self, ty: ty::TypeRef<'db>) -> Id<function::Expr<'db>> {
        self.expr(function::ExprKind::Proxy { at: self.at, ty })
    }

    fn expr_stmt(&mut self, expr: Id<function::Expr<'db>>) -> Id<function::Stmt<'db>> {
        self.stmt(function::StmtKind::Expr(expr))
    }

    fn return_stmt(&mut self, expr: Id<function::Expr<'db>>) -> Id<function::Stmt<'db>> {
        self.stmt(function::StmtKind::Return(Some(expr)))
    }

    fn finish(
        self,
        body_def: DefId<'db>,
        top_level_stmts: Vec<Id<function::Stmt<'db>>>,
    ) -> function::FuncBody<'db> {
        function::FuncBody::new(
            self.db,
            body_def,
            self.at,
            top_level_stmts,
            self.stmts,
            self.exprs,
            Arena::new(),
        )
    }
}
