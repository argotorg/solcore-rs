use super::*;
use hir_ty::infer::{MemberProjection, MemberWrite, MemberWriteValue};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Temporary {
    Old,
    Value,
    Parent(usize),
}

impl Temporary {
    fn name(self) -> String {
        match self {
            Self::Old => "$old".into(),
            Self::Value => "$value".into(),
            Self::Parent(i) => format!("$parent{i}"),
        }
    }
}

impl<'db> BodyWriter<'_, 'db> {
    pub(super) fn assign_binding(
        &mut self,
        resolution: Option<hir_nameres::Resolution<'db>>,
        name: String,
        value: SailJson,
    ) -> R<SailJson> {
        let mut members = match resolution {
            Some(hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Let { body, stmt })) => {
                vec![("local", n(self.local(LocalKey::Let(body, stmt))))]
            }
            Some(hir_nameres::Resolution::Local(hir_nameres::LocalBinding::Pattern {
                body,
                pat,
            })) => vec![("local", n(self.local(LocalKey::Pat(body, pat))))],
            Some(hir_nameres::Resolution::Param(param)) if param.body == self.root => {
                vec![("param", n(param.index.as_u32() as usize))]
            }
            Some(hir_nameres::Resolution::Param(param)) => vec![(
                "local",
                n(self.local(LocalKey::Param(param.body, param.index.as_u32()))),
            )],
            _ => return refuse("an assignment to a name that is not a local"),
        };
        members.push(("name", s(name)));
        members.push(("value", value));
        Ok(node("assign", members))
    }

    pub(super) fn saved_member_leaf(
        &self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
        ty: &SailJson,
    ) -> Option<SailJson> {
        let local = self
            .locals
            .get(&LocalKey::Member(body, id, Temporary::Old))?;
        Some(node(
            "local",
            vec![
                ("local", n(*local)),
                ("name", s("$old")),
                ("ty", ty.clone()),
            ],
        ))
    }

    fn member_temp(
        &mut self,
        body: FuncBody<'db>,
        id: Id<Expr<'db>>,
        role: Temporary,
        ty: SailJson,
        init: SailJson,
        stmts: &mut Vec<SailJson>,
    ) -> SailJson {
        let local = self.local(LocalKey::Member(body, id, role));
        let name = s(role.name());
        stmts.push(node(
            "let",
            vec![
                ("local", n(local)),
                ("name", name.clone()),
                ("ty", ty.clone()),
                ("init", init),
                ("comptime", SailJson::Bool(false)),
            ],
        ));
        node(
            "local",
            vec![("local", n(local)), ("name", name), ("ty", ty)],
        )
    }

    fn project_member(
        &self,
        field: &MemberProjection<'db>,
        parent: &SailJson,
        index: usize,
    ) -> R<SailJson> {
        Ok(node(
            "project",
            vec![
                ("base", parent.clone()),
                ("adt", s(self.w.def_name(field.adt))),
                ("ctor", n(0)),
                ("field", n(index)),
                ("ty", self.w.ty(field.field_tys[index])?),
            ],
        ))
    }

    pub(super) fn member_write(&mut self, write: &MemberWrite<'db>) -> R<SailJson> {
        let db = self.db();
        let body = write.body;
        let target = write.target;
        let ExprKind::Ident(name) = &body.exprs(db)[write.root].kind else {
            return refuse("a member write without its lexical root");
        };
        let name = ident_text(db, name);
        let root_ty = self.w.ty(self.sem_ty(body, write.root)?)?;
        let binding = self
            .binding(&write.binder, &name, root_ty.clone())
            .ok_or("a member write without its lexical binder")?;
        let leaf_ty = self.w.ty(self.sem_ty(body, target)?)?;
        let mut stmts = Vec::new();
        let value = match write.value {
            MemberWriteValue::Plain(expr) => self.expr(body, expr)?,
            MemberWriteValue::Compound { operator, old_leaf } => {
                let mut old = binding.clone();
                for field in &write.projections {
                    old = self.project_member(field, &old, field.field)?;
                }
                self.member_temp(
                    body,
                    old_leaf,
                    Temporary::Old,
                    leaf_ty.clone(),
                    old,
                    &mut stmts,
                );
                self.expr(body, operator)?
            }
        };
        let mut value =
            self.member_temp(body, target, Temporary::Value, leaf_ty, value, &mut stmts);
        let mut parents = vec![self.member_temp(
            body,
            target,
            Temporary::Parent(0),
            root_ty,
            binding,
            &mut stmts,
        )];
        let (_, ancestors) = write
            .projections
            .split_last()
            .ok_or("a member write without a field")?;
        for (depth, field) in ancestors.iter().enumerate() {
            let ty = field.field_tys[field.field];
            let child = self.project_member(field, &parents[depth], field.field)?;
            parents.push(self.member_temp(
                body,
                target,
                Temporary::Parent(depth + 1),
                self.w.ty(ty)?,
                child,
                &mut stmts,
            ));
        }
        for (field, parent) in write.projections.iter().zip(parents).rev() {
            let mut args = Vec::with_capacity(field.field_tys.len());
            for i in 0..field.field {
                args.push(self.project_member(field, &parent, i)?);
            }
            args.push(value);
            for i in field.field + 1..field.field_tys.len() {
                args.push(self.project_member(field, &parent, i)?);
            }
            let ctor = self.ctor_ref(
                field.adt,
                hir_nameres::CtorIndex::from_usize(0),
                self.fn_ty(field.field_tys.clone(), field.receiver_ty)?,
            );
            value = node(
                "call",
                vec![
                    ("callee", ctor),
                    ("args", a(args)),
                    ("ty", self.w.ty(field.receiver_ty)?),
                ],
            );
        }
        stmts.push(self.assign_binding(Some(write.binder.clone()), name, value)?);
        Ok(node("block", vec![("body", a(stmts))]))
    }
}
