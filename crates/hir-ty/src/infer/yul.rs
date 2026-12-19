use super::*;
use num_bigint::BigUint;
use std::collections::hash_map::Entry;

#[derive(Debug, Clone, PartialEq, Eq)]
struct YulFunctionSig<'db> {
    params: Vec<InferTy<'db>>,
    ret: InferTy<'db>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum YulLoopRegion {
    Init,
    Body,
    Post,
}

fn loop_region(scopes: &[YulScope<'_>]) -> Option<YulLoopRegion> {
    scopes
        .iter()
        .rev()
        .take_while(|scope| !scope.value_boundary)
        .find_map(|scope| scope.loop_region)
}

// These operands identify objects, immutables, libraries, or verbatim bytecode.
// The word-size restriction applies everywhere else, including other operands.
fn unbounded_string_operand(name: &str, index: usize) -> bool {
    match name {
        "dataoffset" | "datasize" | "loadimmutable" | "linkersymbol" => index == 0,
        "setimmutable" => index == 1,
        _ => index == 0 && is_verbatim_builtin(name),
    }
}

fn is_verbatim_builtin(name: &str) -> bool {
    let Some((inputs, outputs)) = name
        .strip_prefix("verbatim_")
        .and_then(|s| s.strip_suffix('o'))
        .and_then(|s| s.split_once("i_"))
    else {
        return false;
    };
    let arity = |s: &str| {
        s == "0"
            || (1..=2).contains(&s.len())
                && !s.starts_with('0')
                && s.bytes().all(|b| b.is_ascii_digit())
    };
    arity(inputs) && arity(outputs)
}

#[derive(Debug, Clone, Default)]
struct YulScope<'db> {
    values: FxHashSet<String>,
    functions: FxHashMap<String, YulFunctionSig<'db>>,
    value_boundary: bool,
    loop_region: Option<YulLoopRegion>,
    // Only the root records the source context, for diagnostics.
    enclosing_source_loop: bool,
}

impl<'db> InferCtx<'db> {
    pub(super) fn infer_yul_block(
        &mut self,
        source: FuncBody<'db>,
        body: &[YulStmt<'db>],
    ) -> InferTy<'db> {
        // Assembly can access surrounding Sail locals, but its declarations
        // belong only to this assembly block's Yul scope.
        let mut scopes = vec![YulScope {
            enclosing_source_loop: self.source_loop_body == Some(source),
            ..YulScope::default()
        }];
        self.infer_yul_block_scoped(body, &mut scopes)
    }

    fn infer_yul_block_scoped(
        &mut self,
        body: &[YulStmt<'db>],
        scopes: &mut Vec<YulScope<'db>>,
    ) -> InferTy<'db> {
        self.predeclare_yul_functions(body, scopes);
        let mut ty = self.unit();
        for stmt in body {
            ty = self.infer_yul_stmt(stmt, scopes);
        }
        ty
    }

    fn infer_yul_stmt(
        &mut self,
        stmt: &YulStmt<'db>,
        scopes: &mut Vec<YulScope<'db>>,
    ) -> InferTy<'db> {
        match &stmt.kind {
            YulStmtKind::Block(body) => {
                scopes.push(YulScope::default());
                self.infer_yul_block_scoped(body, scopes);
                scopes.pop();
                self.unit()
            }
            YulStmtKind::Let { names, init } => {
                if let Some(init) = init {
                    let init_ty = self.infer_yul_expr(init, scopes);
                    self.check_yul_assign_arity(stmt, init, names.len(), init_ty);
                }
                for name in names {
                    self.add_yul_local(scopes, (*name.atom()).text(self.db));
                }
                self.unit()
            }
            YulStmtKind::Assign { names, value } => {
                let value_ty = self.infer_yul_expr(value, scopes);
                self.check_yul_assign_arity(stmt, value, names.len(), value_ty);
                for name in names {
                    let text = (*name.atom()).text(self.db);
                    self.infer_yul_var(self.label_span(name.span(self.db)), text, scopes);
                }
                self.unit()
            }
            YulStmtKind::Expr(expr) => {
                let ty = self.infer_yul_expr(expr, scopes);
                if self.yul_call_halts(expr) {
                    // A standalone halt ends the source path, so the enclosing
                    // assembly statement can inhabit any source result type.
                    return self.engine.fresh_var();
                }
                let actual = self.yul_return_arity(ty.clone());
                if actual != 0 {
                    self.diagnostics
                        .push(TypeckDiagnostic::YulStatementReturnsValues {
                            span: self.yul_expr_label_span(expr),
                            actual,
                        });
                    return InferTy::Error;
                }
                ty
            }
            YulStmtKind::If { cond, body } => {
                self.check_yul_condition(cond, scopes);
                scopes.push(YulScope::default());
                self.infer_yul_block_scoped(body, scopes);
                scopes.pop();
                self.unit()
            }
            YulStmtKind::For {
                init,
                cond,
                post,
                body,
            } => {
                scopes.push(YulScope {
                    loop_region: Some(YulLoopRegion::Init),
                    ..YulScope::default()
                });
                self.infer_yul_block_scoped(init, scopes);
                self.check_yul_condition(cond, scopes);
                scopes.push(YulScope {
                    loop_region: Some(YulLoopRegion::Body),
                    ..YulScope::default()
                });
                self.infer_yul_block_scoped(body, scopes);
                scopes.pop();
                scopes.push(YulScope {
                    loop_region: Some(YulLoopRegion::Post),
                    ..YulScope::default()
                });
                self.infer_yul_block_scoped(post, scopes);
                scopes.pop();
                scopes.pop();
                self.unit()
            }
            YulStmtKind::Switch {
                expr,
                cases,
                default,
            } => {
                self.check_yul_condition(expr, scopes);
                let mut first = FxHashMap::default();
                for case in cases {
                    if let Some(word) = self.yul_literal_word(&case.lit, case.lit_span) {
                        match first.entry(word) {
                            Entry::Vacant(entry) => {
                                entry.insert(case.lit_span);
                            }
                            Entry::Occupied(entry) => {
                                self.diagnostics.push(TypeckDiagnostic::DuplicateYulCase {
                                    span: self.label_span(case.lit_span),
                                    first: self.label_span(*entry.get()),
                                })
                            }
                        }
                    }
                    scopes.push(YulScope::default());
                    self.infer_yul_block_scoped(&case.body, scopes);
                    scopes.pop();
                }
                if let Some(default) = default {
                    scopes.push(YulScope::default());
                    self.infer_yul_block_scoped(default, scopes);
                    scopes.pop();
                }
                self.unit()
            }
            YulStmtKind::FunctionDef {
                params, rets, body, ..
            } => {
                scopes.push(YulScope {
                    value_boundary: true,
                    ..YulScope::default()
                });
                for name in params.iter().chain(rets) {
                    self.add_yul_local(scopes, (*name.atom()).text(self.db));
                }
                self.infer_yul_block_scoped(body, scopes);
                scopes.pop();
                self.unit()
            }
            YulStmtKind::Break | YulStmtKind::Continue => {
                let label = match loop_region(scopes) {
                    Some(YulLoopRegion::Init) => Some("in this Yul for-loop initializer"),
                    Some(YulLoopRegion::Post) => Some("in this Yul for-loop post block"),
                    None => Some("no enclosing Yul for-loop body here"),
                    Some(YulLoopRegion::Body) => None,
                };
                if let Some(label) = label {
                    let keyword = if matches!(stmt.kind, YulStmtKind::Break) {
                        "break"
                    } else {
                        "continue"
                    };
                    self.misplaced_yul_control(stmt, scopes, keyword, label);
                }
                self.unit()
            }
            YulStmtKind::Leave => {
                if !self.yul_value_boundary_active(scopes) {
                    self.misplaced_yul_control(
                        stmt,
                        scopes,
                        "leave",
                        "no enclosing Yul function here",
                    );
                }
                self.unit()
            }
            YulStmtKind::Error => InferTy::Error,
        }
    }

    fn misplaced_yul_control(
        &mut self,
        stmt: &YulStmt<'db>,
        scopes: &[YulScope<'db>],
        keyword: &'static str,
        label: &'static str,
    ) {
        self.diagnostics
            .push(TypeckDiagnostic::MisplacedYulControl {
                span: self.yul_stmt_label_span(stmt),
                keyword,
                label,
                enclosing_source_loop: scopes[0].enclosing_source_loop,
            });
    }

    fn infer_yul_expr(
        &mut self,
        expr: &YulExpr<'db>,
        scopes: &mut Vec<YulScope<'db>>,
    ) -> InferTy<'db> {
        match &expr.kind {
            YulExprKind::Lit(lit) => match self.yul_literal_word(lit, expr.span) {
                None => InferTy::Error,
                Some(_) if matches!(lit, YulLitKind::String(_)) => self.string(),
                Some(_) => self.word(),
            },
            YulExprKind::Ident(name) => {
                let text = (*name.atom()).text(self.db);
                self.infer_yul_var(self.yul_expr_label_span(expr), text, scopes)
            }
            YulExprKind::Call { name, args } => {
                let text = (*name.atom()).text(self.db);
                let function = self.lookup_yul_function(scopes, text);
                let builtin = function.is_none();
                let arg_tys = args
                    .iter()
                    .enumerate()
                    .map(|(index, arg)| {
                        if builtin
                            && unbounded_string_operand(text, index)
                            && matches!(arg.kind, YulExprKind::Lit(YulLitKind::String(_)))
                        {
                            self.string()
                        } else {
                            self.infer_yul_expr(arg, scopes)
                        }
                    })
                    .collect::<Vec<_>>();
                let sig = function.or_else(|| self.yul_builtin_sig(text));
                let Some(sig) = sig else {
                    self.diagnostics.push(TypeckDiagnostic::UnknownYulName {
                        span: self.yul_expr_label_span(expr),
                        name: text.to_owned(),
                    });
                    return InferTy::Error;
                };
                if sig.params.len() != arg_tys.len() {
                    self.diagnostics.push(TypeckDiagnostic::WrongArity {
                        span: self.yul_expr_label_span(expr),
                        context: format!("Yul call `{text}`"),
                        expected: sig.params.len(),
                        actual: arg_tys.len(),
                        callee: None,
                    });
                }
                for ((expected, actual), arg) in sig.params.iter().cloned().zip(arg_tys).zip(args) {
                    let span = self.yul_expr_label_span(arg);
                    if builtin
                        && text == "memoryguard"
                        && !matches!(
                            arg.kind,
                            YulExprKind::Lit(YulLitKind::Number(_) | YulLitKind::Hex(_))
                        )
                    {
                        self.diagnostics
                            .push(TypeckDiagnostic::YulMemoryguardLiteral { span });
                    } else if self.yul_call_halts(arg) {
                        self.diagnostics
                            .push(TypeckDiagnostic::YulOperandArity { span, actual: 0 });
                    } else {
                        self.unify_at(span, expected, actual);
                    }
                }
                sig.ret
            }
            YulExprKind::Error => InferTy::Error,
        }
    }

    pub(super) fn yul_call_halts(&self, expr: &YulExpr<'db>) -> bool {
        matches!(&expr.kind, YulExprKind::Call { name, .. }
            if matches!(name.atom().text(self.db), "stop" | "invalid" | "return" | "revert" | "selfdestruct"))
    }

    fn check_yul_condition(&mut self, expr: &YulExpr<'db>, scopes: &mut Vec<YulScope<'db>>) {
        let ty = self.infer_yul_expr(expr, scopes);
        if ty != InferTy::Error {
            let actual = self.yul_return_arity(ty);
            if actual != 1 {
                self.diagnostics.push(TypeckDiagnostic::YulOperandArity {
                    span: self.yul_expr_label_span(expr),
                    actual,
                });
            }
        }
    }

    fn yul_literal_word(&mut self, lit: &YulLitKind, span: Span<'db>) -> Option<BigUint> {
        match lit {
            YulLitKind::Number(text) | YulLitKind::Hex(text) => {
                let (digits, radix, max_digits) =
                    match text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
                        Some(hex) => (hex, 16, 64),
                        None if matches!(lit, YulLitKind::Hex(_)) => (text.as_str(), 16, 64),
                        None => (text.as_str(), 10, 78),
                    };
                let digits = digits.trim_start_matches('0');
                if digits.is_empty() {
                    return Some(BigUint::default());
                }
                if digits.len() <= max_digits {
                    let word = BigUint::parse_bytes(digits.as_bytes(), radix)?;
                    if word.bits() <= 256 {
                        return Some(word);
                    }
                }
                self.diagnostics.push(TypeckDiagnostic::YulNumberTooLarge {
                    span: self.label_span(span),
                });
                None
            }
            YulLitKind::String(text) => {
                let value = hir::string_literal::decode_string_literal(text)?;
                let mut word = [0u8; 32];
                if value.len() > word.len() {
                    self.diagnostics.push(TypeckDiagnostic::YulStringTooLong {
                        span: self.label_span(span),
                        bytes: value.len(),
                    });
                    return None;
                }
                word[..value.len()].copy_from_slice(value.as_bytes());
                Some(BigUint::from_bytes_be(&word))
            }
            YulLitKind::Bool(value) => Some(BigUint::from(u8::from(*value))),
            YulLitKind::Error => None,
        }
    }

    fn add_yul_local(&self, scopes: &mut [YulScope<'db>], name: &str) {
        if let Some(scope) = scopes.last_mut() {
            scope.values.insert(name.to_owned());
        }
    }

    fn predeclare_yul_functions(&mut self, body: &[YulStmt<'db>], scopes: &mut [YulScope<'db>]) {
        for stmt in body {
            let YulStmtKind::FunctionDef {
                name, params, rets, ..
            } = &stmt.kind
            else {
                continue;
            };
            let fn_name = (*name.atom()).text(self.db).to_owned();
            if loop_region(scopes) == Some(YulLoopRegion::Init) {
                self.diagnostics
                    .push(TypeckDiagnostic::YulFunctionInLoopInit {
                        span: self.label_span(name.span(self.db)),
                    });
            }
            // Yul reserves builtin operation names. Allowing a source
            // function to reuse one also made the two backends disagree:
            // one resolved the call as a builtin, the other as this function.
            if self.yul_builtin_sig(&fn_name).is_some() {
                self.diagnostics
                    .push(TypeckDiagnostic::ReservedYulFunction {
                        span: self.label_span(name.span(self.db)),
                        name: fn_name.clone(),
                    });
            }
            let sig = YulFunctionSig {
                params: self.yul_word_tys(params.len()),
                ret: self.yul_return_ty(rets.len()),
            };
            if let Some(scope) = scopes.last_mut() {
                if scope.functions.contains_key(&fn_name) {
                    self.diagnostics
                        .push(TypeckDiagnostic::DuplicateYulFunction {
                            span: self.label_span(name.span(self.db)),
                            name: fn_name.clone(),
                        });
                }
                scope.functions.insert(fn_name, sig);
            }
        }
    }

    fn is_yul_local(&self, scopes: &[YulScope<'db>], name: &str) -> bool {
        for scope in scopes.iter().rev() {
            if scope.values.contains(name) {
                return true;
            }
            if scope.value_boundary {
                break;
            }
        }
        false
    }

    fn yul_value_boundary_active(&self, scopes: &[YulScope<'db>]) -> bool {
        scopes.iter().rev().any(|scope| scope.value_boundary)
    }

    fn lookup_yul_function(
        &self,
        scopes: &[YulScope<'db>],
        name: &str,
    ) -> Option<YulFunctionSig<'db>> {
        scopes
            .iter()
            .rev()
            .find_map(|scope| scope.functions.get(name).cloned())
    }

    fn infer_yul_var(
        &mut self,
        span: LabelSpan,
        name: &str,
        scopes: &[YulScope<'db>],
    ) -> InferTy<'db> {
        if self.is_yul_local(scopes, name) {
            return self.word();
        }
        if self.yul_value_boundary_active(scopes) {
            return self.unknown_yul_name(span, name);
        }
        let Some(ty) = self.lookup_sail_local(name) else {
            return self.unknown_yul_name(span, name);
        };
        let word = self.word();
        if self.can_unify(ty.clone(), word.clone()) {
            self.unify_at(span, ty, word.clone());
        } else {
            let actual = self.display_infer_ty(ty);
            self.diagnostics.push(TypeckDiagnostic::NonWordYulVar {
                span,
                name: name.to_owned(),
                actual,
            });
        }
        word
    }

    fn unknown_yul_name(&mut self, span: LabelSpan, name: &str) -> InferTy<'db> {
        self.diagnostics.push(TypeckDiagnostic::UnknownYulName {
            span,
            name: name.to_owned(),
        });
        InferTy::Error
    }

    fn check_yul_assign_arity(
        &mut self,
        stmt: &YulStmt<'db>,
        value: &YulExpr<'db>,
        expected: usize,
        actual_ty: InferTy<'db>,
    ) {
        if matches!(self.engine.resolve(actual_ty.clone()), InferTy::Error) {
            return;
        }
        let actual = self.yul_return_arity(actual_ty);
        if expected != actual {
            let assignment = matches!(stmt.kind, YulStmtKind::Assign { .. });
            if expected == 1 && self.yul_call_halts(value) {
                self.diagnostics
                    .push(TypeckDiagnostic::YulHaltAsInitializer {
                        span: self.yul_expr_label_span(value),
                        assignment,
                    });
                return;
            }
            let context = if assignment {
                "Yul assignment"
            } else {
                "Yul let"
            };
            self.diagnostics.push(TypeckDiagnostic::WrongArity {
                span: self.yul_stmt_label_span(stmt),
                context: context.to_owned(),
                expected,
                actual,
                callee: None,
            });
        }
    }

    fn yul_return_arity(&mut self, ty: InferTy<'db>) -> usize {
        let ty = self.normalize_aliases(ty);
        match self.engine.resolve(ty) {
            InferTy::Error => 0,
            InferTy::Tuple(elems) => elems.len(),
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Unit),
                args,
            } if args.is_empty() => 0,
            InferTy::Named {
                ctor: TyCtor::Builtin(crate::BuiltinTyCtor::Pair),
                args,
            } if args.len() == 2 => 1 + self.yul_return_arity(args[1].clone()),
            _ => 1,
        }
    }

    fn yul_word_tys(&mut self, count: usize) -> Vec<InferTy<'db>> {
        let word = self.word();
        vec![word; count]
    }

    fn yul_return_ty(&mut self, count: usize) -> InferTy<'db> {
        match count {
            0 => self.unit(),
            1 => self.word(),
            _ => InferTy::Tuple(self.yul_word_tys(count)),
        }
    }

    fn yul_builtin_sig(&mut self, name: &str) -> Option<YulFunctionSig<'db>> {
        let word = self.word();
        let string = self.string();
        let unit = self.unit();
        let word_params = |count: usize| vec![word.clone(); count];
        let sig = match name {
            "stop" | "invalid" => YulFunctionSig {
                params: Vec::new(),
                ret: unit.clone(),
            },
            "add" | "mul" | "sub" | "div" | "sdiv" | "mod" | "smod" | "exp" | "signextend"
            | "lt" | "gt" | "slt" | "sgt" | "eq" | "and" | "or" | "xor" | "byte" | "shl"
            | "shr" | "sar" | "keccak256" => YulFunctionSig {
                params: word_params(2),
                ret: word.clone(),
            },
            "addmod" | "mulmod" => YulFunctionSig {
                params: word_params(3),
                ret: word.clone(),
            },
            "iszero" | "not" | "clz" | "balance" | "calldataload" | "extcodesize"
            | "extcodehash" | "blockhash" | "blobhash" | "pop" | "mload" | "sload" | "tload"
            | "selfdestruct" => {
                let ret = if matches!(name, "selfdestruct" | "pop") {
                    unit.clone()
                } else {
                    word.clone()
                };
                YulFunctionSig {
                    params: word_params(1),
                    ret,
                }
            }
            "address" | "origin" | "caller" | "callvalue" | "calldatasize" | "codesize"
            | "gasprice" | "returndatasize" | "coinbase" | "timestamp" | "number"
            | "prevrandao" | "gaslimit" | "chainid" | "selfbalance" | "basefee" | "blobbasefee"
            | "msize" | "gas" => YulFunctionSig {
                params: Vec::new(),
                ret: word.clone(),
            },
            "calldatacopy" | "codecopy" | "returndatacopy" | "mstore" | "mstore8" | "sstore"
            | "tstore" | "mcopy" | "datacopy" => YulFunctionSig {
                params: word_params(3)
                    .into_iter()
                    .take(match name {
                        "mstore" | "mstore8" | "sstore" | "tstore" => 2,
                        _ => 3,
                    })
                    .collect(),
                ret: unit.clone(),
            },
            "extcodecopy" => YulFunctionSig {
                params: word_params(4),
                ret: unit.clone(),
            },
            "log0" => YulFunctionSig {
                params: word_params(2),
                ret: unit.clone(),
            },
            "log1" => YulFunctionSig {
                params: word_params(3),
                ret: unit.clone(),
            },
            "log2" => YulFunctionSig {
                params: word_params(4),
                ret: unit.clone(),
            },
            "log3" => YulFunctionSig {
                params: word_params(5),
                ret: unit.clone(),
            },
            "log4" => YulFunctionSig {
                params: word_params(6),
                ret: unit.clone(),
            },
            "create" => YulFunctionSig {
                params: word_params(3),
                ret: word.clone(),
            },
            "create2" => YulFunctionSig {
                params: word_params(4),
                ret: word.clone(),
            },
            "call" | "callcode" => YulFunctionSig {
                params: word_params(7),
                ret: word.clone(),
            },
            "delegatecall" | "staticcall" => YulFunctionSig {
                params: word_params(6),
                ret: word.clone(),
            },
            "return" | "revert" => YulFunctionSig {
                params: word_params(2),
                ret: unit.clone(),
            },
            "datasize" | "dataoffset" | "loadimmutable" | "linkersymbol" => YulFunctionSig {
                params: vec![string.clone()],
                ret: word.clone(),
            },
            "setimmutable" => YulFunctionSig {
                params: vec![word.clone(), string.clone(), word.clone()],
                ret: unit.clone(),
            },
            "memoryguard" => YulFunctionSig {
                params: word_params(1),
                ret: word.clone(),
            },
            _ => return None,
        };
        Some(sig)
    }
}
