import Solcore.Evm.Yul.Syntax

/-! Block and function environments for a running assembly statement. -/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Solcore.Core (Word)

abbrev Source := Nat → Option Word

inductive Mode where
  | regular | leave | break_ | continue_
  deriving Repr, DecidableEq

inductive Reason where
  | opcode (op : Opcode) (why : Refusal)
  | unknownVar (v : Var)
  | unknownFunction (name : String)
  | duplicate (v : Var)
  | sourceInFunction (binder : Nat)
  | arity (context : String) (expected actual : Nat)
  | control (context : String) (mode : Mode)
  | longString (bytes : Nat)
  | emptySwitch
  | duplicateCase (value : Word)
  | functionInLoopInit
  deriving Repr, DecidableEq

inductive Outcome where
  | done (source : Source) (state : State)
  | halt (reason : Halt) (state : State)
  | refused (why : Reason)
  | outOfFuel

def Literal.toWord : Literal → Except Reason Word
  | .word w => .ok w
  | .string s =>
    let bytes := s.toUTF8.data.toList
    if bytes.length ≤ 32 then .ok (wordOfBytes (bytes.rightpad 32 0))
    else .error (.longString bytes.length)

/-- Check every case literal, including those after a matching arm. -/
def Cases.validate (cases : Cases) : Except Reason Unit :=
  let rec go (seen : List Word) : Cases → Except Reason Unit
    | .nil | .default_ _ => .ok ()
    | .cons l _ cs => do
      let w ← l.toWord
      if w ∈ seen then .error (.duplicateCase w) else go (w :: seen) cs
  match cases with
  | .nil => .error .emptySwitch
  | cs => go [] cs

mutual
  def Block.hasFunction : Block → Bool
    | .nil => false
    | .cons st rest => st.hasFunction || rest.hasFunction

  def Stmt.hasFunction : Stmt → Bool
    | .function .. => true
    | .block b | .if_ _ b => b.hasFunction
    | .switch _ cs => cs.hasFunction
    | .for_ init _ post body => init.hasFunction || post.hasFunction || body.hasFunction
    | _ => false

  def Cases.hasFunction : Cases → Bool
    | .nil => false
    | .default_ b => b.hasFunction
    | .cons _ b rest => b.hasFunction || rest.hasFunction
end

structure Frame where
  source : Source
  state : State
  names : List String := []
  locals : String → Word := fun _ => Word.zero
  /-- Names reserved at the function definition, inaccessible in its body. -/
  hidden : List String := []
  inFunction : Bool := false

def Frame.read (f : Frame) (v : Var) : Except Reason Word :=
  match v with
  | .source i =>
    if f.inFunction then .error (.sourceInFunction i)
    else (f.source i).elim (.error (.unknownVar v)) .ok
  | .yul name =>
    if name ∈ f.names then .ok (f.locals name) else .error (.unknownVar v)

structure Definition where
  name : String
  params : List String
  rets : List String
  body : Block
  hidden : List String

abbrev Functions := List (List Definition)

/-- Returning the suffix records the lexical environment of the definition. -/
def Functions.lookup (name : String) : Functions → Option (Definition × Functions)
  | [] => none
  | scope :: outer => match scope.find? (·.name == name) with
    | some fn => some (fn, scope :: outer)
    | none => Functions.lookup name outer

def Block.definitions : Block → List String → List Definition
  | .nil, _ => []
  | .cons stmt tail, hidden => match stmt with
    | .function name ps rs body => ⟨name, ps, rs, body, hidden⟩ :: tail.definitions hidden
    | .let_ vs _ => tail.definitions (vs.foldr (fun v acc => match v with
        | .yul n => n :: acc | .source _ => acc) hidden)
    | _ => tail.definitions hidden

def Block.functions (b : Block) (outer : Functions) (f : Frame) : Except Reason Functions :=
  let defs := b.definitions (f.names ++ f.hidden)
  let rec check (seen : List String) : List Definition → Except Reason Functions
    | [] => .ok (defs :: outer)
    | d :: ds =>
      if d.name ∈ seen || (outer.lookup d.name).isSome then .error (.duplicate (.yul d.name))
      else check (d.name :: seen) ds
  if defs.isEmpty then .ok outer else check (f.names ++ f.hidden) defs

def Frame.write (f : Frame) (env : Functions) (declare : Bool) (v : Var) (w : Word) :
    Except Reason Frame :=
  match v with
  | .source i =>
    if f.inFunction then .error (.sourceInFunction i)
    else .ok { f with source := update f.source i (some w) }
  | .yul n =>
    if declare then
      if n ∈ f.names || n ∈ f.hidden || (env.lookup n).isSome then .error (.duplicate v)
      else .ok { f with names := n :: f.names, locals := update f.locals n w }
    else if n ∈ f.names then .ok { f with locals := update f.locals n w }
    else .error (.unknownVar v)

def Frame.writeMany (f : Frame) (env : Functions) (declare : Bool) (context : String)
    (vs : List Var) (ws : List Word) : Except Reason Frame :=
  if vs.length != ws.length then .error (.arity context vs.length ws.length)
  else
    let rec go (g : Frame) : List (Var × Word) → Except Reason Frame
      | [] => .ok g
      | (v, w) :: rest =>
        if rest.any (·.1 == v) then .error (.duplicate v)
        else (g.write env declare v w).bind fun next => go next rest
    go f (vs.zip ws)

end Solcore.Evm.Yul
