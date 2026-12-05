namespace Solcore.Frontend

/-- Select the declarations supplied by the frontend. The compiler profile serves
the staged compiler. Full-source checking takes std's ADTs and functions from source. -/
inductive SourceProfile where
  | compiler
  | fullSource
  deriving Repr, DecidableEq, BEq, Inhabited

end Solcore.Frontend
