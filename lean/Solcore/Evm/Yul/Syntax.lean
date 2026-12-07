import Solcore.Evm.Opcode

/-! Resolved assembly syntax. Source binders share the enclosing function's numbering. -/

set_option autoImplicit false

namespace Solcore.Evm.Yul

open Solcore.Core (Word)

inductive Var where
  | source (binder : Nat)
  | yul (name : String)
  deriving Repr, DecidableEq, Inhabited

inductive Callee where
  | opcode (op : Opcode)
  | function (name : String)
  deriving Repr, DecidableEq

inductive Literal where
  | word (value : Word)
  | string (value : String)
  deriving Repr, DecidableEq, Inhabited

mutual
  inductive Expr where
    | lit (value : Literal)
    | var (name : Var)
    | call (callee : Callee) (args : Args)
    deriving Repr, DecidableEq, Inhabited

  inductive Args where
    | nil
    | cons (head : Expr) (tail : Args)
    deriving Repr, DecidableEq, Inhabited
end

mutual
  inductive Stmt where
    | block (body : Block)
    | let_ (names : List Var) (init : Option Expr)
    | assign (names : List Var) (value : Expr)
    | expr (e : Expr)
    | if_ (cond : Expr) (body : Block)
    | switch (value : Expr) (cases : Cases)
    | for_ (init : Block) (cond : Expr) (post body : Block)
    | function (name : String) (params rets : List String) (body : Block)
    | leave | break_ | continue_
    deriving Repr, DecidableEq, Inhabited

  inductive Block where
    | nil
    | cons (head : Stmt) (tail : Block)
    deriving Repr, DecidableEq, Inhabited

  inductive Cases where
    | nil
    | default_ (body : Block)
    | cons (lit : Literal) (body : Block) (tail : Cases)
    deriving Repr, DecidableEq, Inhabited
end

def Args.ofList (args : List Expr) : Args := args.foldr .cons .nil

def Block.ofList (stmts : List Stmt) : Block := stmts.foldr .cons .nil

theorem Block.beq_iff_eq (a b : Block) : (a == b) = true ↔ a = b := _root_.beq_iff_eq

end Solcore.Evm.Yul
