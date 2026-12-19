import Solcore.Evm.Yul.Environment
import Solcore.Evm.Objects

/-! Structural evaluation up to the next function call or loop iteration. -/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Solcore.Core (Word)

abbrev Values := List Word × State
abbrev Control := Mode × Frame

structure Invocation where
  fn : Definition
  env : Functions
  args : List Word
  state : State

structure Iteration where
  env : Functions
  cond : Expr
  post : Block
  body : Block
  frame : Frame

/-- A continuation is resumed only after the corresponding operation finishes. -/
inductive Plan (α : Type) where
  | ok (value : α)
  | halt (reason : Halt) (state : State)
  | refused (why : Reason)
  | call (inv : Invocation) (next : Values → Plan α)
  | loop (iter : Iteration) (next : Control → Plan α)

variable {α β : Type}

@[simp] def Plan.bind (p : Plan α) (k : α → Plan β) : Plan β :=
  match p with
  | .ok a => k a
  | .halt h s => .halt h s
  | .refused r => .refused r
  | .call inv next => .call inv fun v => (next v).bind k
  | .loop iter next => .loop iter fun v => (next v).bind k

@[simp] def checked (x : Except Reason α) (k : α → Plan β) : Plan β :=
  match x with
  | .ok a => k a
  | .error e => .refused e

@[simp] def one (context : String) (p : Values) (k : Word → State → Plan α) : Plan α :=
  match p with
  | ([w], s) => k w s
  | (ws, _) => .refused (.arity context 1 ws.length)

@[simp] def opcodeResult : Result → Plan Values
  | .next w s => .ok (w.toList, s)
  | .halt h s => .halt h s
  | .refused op why => .refused (.opcode op why)

def invoke (env : Functions) (callee : Callee) (p : Values) : Plan Values :=
  match callee with
  | .opcode op => opcodeResult (op.run p.1 p.2)
  | .function n =>
    match env.lookup n with
    | none => .refused (.unknownFunction n)
    | some (fn, lexical) =>
      if fn.params.length != p.1.length then .refused (.arity n fn.params.length p.1.length)
      else .call ⟨fn, lexical, p.1, p.2⟩ .ok

/-- A labelled builtin called with a string literal at its label's position. The label is
not a word, so a name of any length reaches the builtin. -/
def isObjectName : Callee → Args → Bool
  | .opcode .dataoffset, .cons (.lit (.string _)) .nil
  | .opcode .datasize, .cons (.lit (.string _)) .nil
  | .opcode .loadimmutable, .cons (.lit (.string _)) .nil
  | .opcode .linkersymbol, .cons (.lit (.string _)) .nil
  | .opcode .setimmutable, .cons _ (.cons (.lit (.string _)) (.cons _ .nil)) => true
  | _, _ => false

def invokeObject (callee : Callee) (label : String) (args : List Word) (s : State) :
    Plan Values :=
  match callee with
  | .opcode op => opcodeResult (op.runSymbol label args s)
  | .function n => .refused (.unknownFunction n)

mutual
  @[simp] def Expr.eval (env : Functions) (f : Frame) : Expr → Plan Values
    | .lit l => checked l.toWord fun w => .ok ([w], f.state)
    | .var v => checked (f.read v) fun w => .ok ([w], f.state)
    | .call c args =>
      if isObjectName c args then args.evalObject env f c
      else (args.eval env f).bind (invoke env c)

  @[simp] def Args.eval (env : Functions) (f : Frame) : Args → Plan Values
    | .nil => .ok ([], f.state)
    | .cons e es =>
      (es.eval env f).bind fun (tail, s) =>
        (e.eval env { f with state := s }).bind (one "argument" · fun w t => .ok (w :: tail, t))

  /-- The operands of a labelled builtin. The label stays a string; the other operands are
  evaluated once each, the last first, as for every call. -/
  @[simp] def Args.evalObject (env : Functions) (f : Frame) (callee : Callee) : Args → Plan Values
    | .cons (.lit (.string label)) .nil => invokeObject callee label [] f.state
    | .cons base (.cons (.lit (.string label)) (.cons value .nil)) =>
      (value.eval env f).bind (one "argument" · fun v s =>
        (base.eval env { f with state := s }).bind (one "argument" · fun b t =>
          invokeObject callee label [b, v] t))
    | _ => .refused (.arity "labelled builtin" 1 0)
end

def writeValues (env : Functions) (f : Frame) (declare : Bool) (vs : List Var) (p : Values) :
    Plan Control :=
  checked (({ f with state := p.2 } : Frame).writeMany env declare
    (if declare then "let" else "assignment") vs p.1) fun g => .ok (.regular, g)

/-- Only the list of visible names needs restoring. Every new declaration initializes its word. -/
def withScope (b : Block) (env : Functions) (f : Frame) (k : Functions → Plan Control) :
    Plan Control :=
  checked (b.functions env f) fun inner =>
    (k inner).bind fun (mode, g) => .ok (mode, { g with names := f.names })

def loopTest (env : Functions) (cond : Expr) (post body : Block) (f : Frame) : Plan Control :=
  (cond.eval env f).bind (one "for condition" · fun w s =>
    let g := { f with state := s }
    if w = Word.zero then .ok (.regular, g)
    else .loop ⟨env, cond, post, body, g⟩ .ok)

mutual
  @[simp] def Stmt.eval (env : Functions) (f : Frame) : Stmt → Plan Control
    | .block b => withScope b env f fun inner => b.seq inner f
    | .let_ vs none => writeValues env f true vs (List.replicate vs.length Word.zero, f.state)
    | .let_ vs (some e) => (e.eval env f).bind (writeValues env f true vs)
    | .assign vs e => (e.eval env f).bind (writeValues env f false vs)
    | .expr e => (e.eval env f).bind fun (ws, s) =>
      if ws.isEmpty then .ok (.regular, { f with state := s })
      else .refused (.arity "expression statement" 0 ws.length)
    | .if_ cond b => (cond.eval env f).bind (one "if condition" · fun w s =>
      let g := { f with state := s }
      if w = Word.zero then .ok (.regular, g)
      else withScope b env g fun inner => b.seq inner g)
    | .switch e cases => (e.eval env f).bind (one "switch" · fun w s =>
      checked cases.validate fun _ => cases.eval env { f with state := s } w)
    | .for_ init cond post body =>
      if init.hasFunction then .refused .functionInLoopInit else
      withScope init env f fun inner =>
        (init.seq inner f).bind fun (mode, g) => match mode with
          | .regular => loopTest inner cond post body g
          | .leave => .ok (.leave, g)
          | m => .refused (.control "for init" m)
    | .function _ _ _ _ => .ok (.regular, f)
    | .leave => .ok (.leave, f)
    | .break_ => .ok (.break_, f)
    | .continue_ => .ok (.continue_, f)

  @[simp] def Block.seq (env : Functions) (f : Frame) : Block → Plan Control
    | .nil => .ok (.regular, f)
    | .cons stmt rest => (stmt.eval env f).bind fun (mode, g) => match mode with
      | .regular => rest.seq env g
      | m => .ok (m, g)

  @[simp] def Cases.eval (env : Functions) (f : Frame) (w : Word) : Cases → Plan Control
    | .nil => .ok (.regular, f)
    | .default_ b => withScope b env f fun inner => b.seq inner f
    | .cons lit b rest => checked lit.toWord fun v =>
      if w = v then withScope b env f fun inner => b.seq inner f else rest.eval env f w
end

def Block.eval (b : Block) (env : Functions) (f : Frame) : Plan Control :=
  withScope b env f fun inner => b.seq inner f

def Invocation.eval (i : Invocation) : Plan Values :=
  let f : Frame := { source := fun _ => none, state := i.state,
                     inFunction := true, hidden := i.fn.hidden }
  let vs := (i.fn.params ++ i.fn.rets).map Var.yul
  let ws := i.args ++ List.replicate i.fn.rets.length Word.zero
  checked (f.writeMany i.env true i.fn.name vs ws) fun g =>
    (i.fn.body.eval i.env g).bind fun (mode, h) => match mode with
      | .regular | .leave => .ok (i.fn.rets.map h.locals, h.state)
      | m => .refused (.control "function" m)

def Iteration.eval (i : Iteration) : Plan Control :=
  (i.body.eval i.env i.frame).bind fun (mode, f) => match mode with
    | .break_ => .ok (.regular, f)
    | .leave => .ok (.leave, f)
    | .regular | .continue_ =>
      (i.post.eval i.env f).bind fun (postMode, g) => match postMode with
        | .regular => loopTest i.env i.cond i.post i.body g
        | .leave => .ok (.leave, g)
        | m => .refused (.control "for post" m)

/-- Spend one unit globally for each call and each taken loop iteration. -/
@[simp] def Plan.finish (fuel : Nat) (p : Plan Control) : Outcome :=
  match p with
  | .ok (.regular, f) => .done f.source f.state
  | .ok (m, _) => .refused (.control "top level" m)
  | .halt h s => .halt h s
  | .refused r => .refused r
  | .call i k => match fuel with
    | 0 => .outOfFuel
    | n + 1 => (i.eval.bind k).finish n
  | .loop i k => match fuel with
    | 0 => .outOfFuel
    | n + 1 => (i.eval.bind k).finish n
termination_by structural fuel

def Block.run (fuel : Nat) (block : Block) (source : Source) (state : State) : Outcome :=
  (block.eval [] { source, state }).finish fuel

end Solcore.Evm.Yul
