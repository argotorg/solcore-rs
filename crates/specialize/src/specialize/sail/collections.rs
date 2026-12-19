//! Collection syntax uses the same std calls as in a handwritten body.
//! The copy of a compound assignment's target is an implicit read. Only that
//! expression can reuse the operands or reference evaluated for the store.
use super::*;
use crate::specialize::body::{
    memory_dyn_array_elem_is_memory, ty_is_calldata_array, ty_is_memory_dyn_array,
};

type Operand<'db> = (SailJson, Ty<'db>);

impl<'db> BodyWriter<'_, 'db> {
    pub(super) fn std_call(
        &self,
        name: &str,
        args: Vec<Operand<'db>>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let (args, types): (Vec<_>, Vec<_>) = args.into_iter().unzip();
        let ty = self.collection_ty(Ty::function(self.db(), types, ret));
        let callee = self.synthetic_std_function(name, ty)?;
        self.applied(callee, args, ret)
    }

    pub(super) fn applied(
        &self,
        callee: SailJson,
        args: Vec<SailJson>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        Ok(node(
            "call",
            vec![
                ("callee", callee),
                ("args", a(args)),
                ("ty", self.w.ty(ret)?),
            ],
        ))
    }

    fn operand(&mut self, body: FuncBody<'db>, id: Id<Expr<'db>>) -> R<Operand<'db>> {
        let ty = self.collection_ty(self.sem_ty(body, id)?);
        Ok((self.expr(body, id)?, ty))
    }

    fn collection_method(
        &self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
        class: &str,
        method: &str,
        arg: Operand<'db>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let class_def = self.w.std_class(class)?;
        let ty = self.collection_ty(Ty::function(self.db(), vec![arg.1], ret));
        let callee = match self
            .index
            .class_method_value_evidence
            .get(&(body, id, class_def))
        {
            Some(proof) => node(
                "method",
                vec![
                    ("trait", s(self.w.def_name(class_def))),
                    ("method", s(method)),
                    ("evidence", self.evidence(proof)?),
                    ("own", a(vec![])),
                    ("ty", self.w.ty(ty)?),
                ],
            ),
            None => self.field_method(class, method, ty)?,
        };
        self.applied(callee, vec![arg.0], ret)
    }

    pub(super) fn length(
        &mut self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
        base: Id<Expr<'db>>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let arg = self.operand(body, base)?;
        self.collection_method(body, id, "Length", "length", arg, ret)
    }

    pub(super) fn index_read(
        &mut self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
        base: Id<Expr<'db>>,
        index: Id<Expr<'db>>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let base = self.operand(body, base)?;
        let index = self.operand(body, index)?;
        if ty_is_calldata_array(self.db(), base.1) {
            let ty = Ty::named(
                self.db(),
                TyCtor::Builtin(BuiltinTyCtor::Pair),
                vec![base.1, index.1],
            );
            let pair = self.pair(base.0, base.1, index.0, index.1)?;
            self.collection_method(body, id, "RValueIdxAccess", "lookup", (pair, ty), ret)
        } else {
            self.std_call("ridx", vec![base, index], ret)
        }
    }

    pub(super) fn new_array(
        &mut self,
        body: FuncBody<'db>,
        len: Id<Expr<'db>>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let helper = if memory_dyn_array_elem_is_memory(self.db(), self.collection_ty(ret)) {
            "newNestedArray"
        } else {
            "newArray"
        };
        let len = self.operand(body, len)?;
        self.std_call(helper, vec![len], ret)
    }

    pub(super) fn slice(
        &mut self,
        body: FuncBody<'db>,
        base: Id<Expr<'db>>,
        start: Option<Id<Expr<'db>>>,
        end: Option<Id<Expr<'db>>>,
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let helper = match (start, end) {
            (Some(_), Some(_)) => "sliceRange",
            (Some(_), None) => "sliceFrom",
            (None, Some(_)) => "sliceTo",
            (None, None) => "sliceAll",
        };
        let args = std::iter::once(base)
            .chain(start)
            .chain(end)
            .map(|id| self.operand(body, id))
            .collect::<R<_>>()?;
        self.std_call(helper, args, ret)
    }

    // Synthetic array indices are small uint256 constants made directly from
    // words by the compiler. There is no source literal conversion to run.
    fn array_index(&self, value: usize, ctor: DefId<'db>, uint: Ty<'db>) -> R<Operand<'db>> {
        let word = Ty::word(self.db());
        let lit = node(
            "lit",
            vec![("int", s(value.to_string())), ("ty", self.w.ty(word)?)],
        );
        let ctor = self.w.ctor_node(ctor, 0, self.fn_ty(vec![word], uint)?);
        Ok((self.applied(ctor, vec![lit], uint)?, uint))
    }

    pub(super) fn array_literal(
        &mut self,
        body: FuncBody<'db>,
        elems: &[Id<Expr<'db>>],
        ret: Ty<'db>,
    ) -> R<SailJson> {
        let (ctor, uint) = self.w.std_adt_ty("uint256", vec![])?;
        let length = self.array_index(elems.len(), ctor, uint)?;
        let mut array = self.std_call("arrayLitNew", vec![length], ret)?;
        for (index, elem) in elems.iter().enumerate() {
            let index = self.array_index(index, ctor, uint)?;
            let value = self.operand(body, *elem)?;
            array = self.std_call("arrayLitInit", vec![(array, ret), index, value], ret)?;
        }
        Ok(array)
    }

    pub(super) fn index_target(
        &self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
    ) -> Option<(Id<Expr<'db>>, Id<Expr<'db>>, Id<Expr<'db>>)> {
        match body.exprs(self.db()).get(id).kind {
            ExprKind::Index { base, index } => Some((id, base, index)),
            ExprKind::TypeAnnot { expr, .. } => self.index_target(body, expr),
            _ => None,
        }
    }

    pub(super) fn keep(
        &mut self,
        key: LocalKey<'db>,
        name: &str,
        arg: Operand<'db>,
    ) -> R<(SailJson, Operand<'db>)> {
        let ty = self.w.ty(arg.1)?;
        let id = self.local(key);
        let bind = node(
            "let",
            vec![
                ("local", n(id)),
                ("name", s(name)),
                ("ty", ty.clone()),
                ("init", arg.0),
                ("comptime", SailJson::Bool(false)),
            ],
        );
        Ok((bind, (self.local_ref(key, name, ty), arg.1)))
    }

    pub(super) fn index_store(
        &mut self,
        body: FuncBody<'db>,
        place: Id<Expr<'db>>,
        base: Id<Expr<'db>>,
        index: Id<Expr<'db>>,
        rhs: Id<Expr<'db>>,
    ) -> R<SailJson> {
        let db = self.db();
        let base = self.operand(body, base)?;
        let index = self.operand(body, index)?;
        let memory = ty_is_memory_dyn_array(db, base.1);
        let elem = self.sem_ty(body, place)?;
        let reference = if memory {
            self.w.std_adt_ty("memref", vec![elem])?.1
        } else {
            let class = self.w.std_class("LValueIdxAccess")?;
            self.index
                .class_method_value_bindings
                .get(&(body, place))
                .into_iter()
                .flatten()
                .find_map(|(pred, _)| match pred.kind(db) {
                    PredKind::InClass {
                        class: ClassId::User(c),
                        args,
                        ..
                    } if *c == class => args.first().copied(),
                    _ => None,
                })
                .ok_or("an index assignment without its reference type")?
        };
        let exprs = body.exprs(db);
        let read = match exprs.get(rhs).kind {
            ExprKind::BinOp { lhs, .. } => Some(lhs),
            ExprKind::UnaryOp { expr, .. } => Some(expr),
            _ => None,
        }
        .filter(|id| exprs.get(*id).span == exprs.get(place).span);
        let mut stmts = Vec::new();
        let mut operands = vec![base, index];
        if read.is_some() && !memory {
            let mut saved = Vec::new();
            for ((key, name), arg) in [
                (LocalKey::SavedBase(body, place), "$base"),
                (LocalKey::IndexKey(body, place), "$index"),
            ]
            .into_iter()
            .zip(operands)
            {
                let (binder, var) = self.keep(key, name, arg)?;
                stmts.push(binder);
                saved.push(var);
            }
            operands = saved;
        }
        let cell = self.std_call("lidx", operands.clone(), reference)?;
        let mut cell = (cell, reference);
        if let Some(read) = read {
            let ty = self.sem_ty(body, read)?;
            let loaded = if memory {
                let (binder, var) = self.keep(LocalKey::Place(body, place), "$place", cell)?;
                stmts.push(binder);
                cell = var;
                let callee =
                    self.field_method("CanStore", "load", Ty::function(db, vec![reference], ty))?;
                self.applied(callee, vec![cell.0.clone()], ty)?
            } else {
                self.std_call("ridx", operands, ty)?
            };
            self.compound_reads.insert((body, read), loaded);
        }
        let value = self.operand(body, rhs)?;
        if let Some(read) = read {
            self.compound_reads.remove(&(body, read));
        }
        let store = self.std_call("assignRef", vec![cell, value], Ty::unit(db))?;
        let stmt = node("expr", vec![("e", store)]);
        if stmts.is_empty() {
            return Ok(stmt);
        }
        stmts.push(stmt);
        Ok(node("block", vec![("body", a(stmts))]))
    }
}
