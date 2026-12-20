import Solcore.Prove.Determinism.Terminal.CallCases

namespace Solcore.Prove.Determinism.Terminal
open Frontend Frontend.SourceInference SourceSemantics SourceSemantics.Dynamic Eval
private local instance expressionsPolicy : FormAdmission := .withFaults

theorem expressionStep_exact (sound : FormSound forms)
    (ih : ∀ fr ids f, FormExact fr ids f (forms fr ids f)) :
    ExprExact fr i (expressionStep fr (forms fr) i) := by
  intro h r k fault a
  simp only [expressionStep, EvalM.faults_bind, EvalM.faults_require, EvalM.returns_require,
    evalCoercions_faults, false_or, and_false, exists_false, or_false] at fault
  obtain ⟨n, _, ⟨mem, rfl⟩, ids, _, ⟨layout, rfl⟩, bad⟩ := fault
  have lo := ownedRequirements?_sound layout
  intro _ _ rival
  exact formOccurrence a (lookupExpression?_sound mem) ((sound ..).2 _ _ _ bad _ _ lo)
    (ih _ _ _ bad a lo (admittedForm_of_contains a.covered.source (lookupExpression?_sound mem))) rival

theorem expressionsStep_exact {args : Frame → List ExpressionId → EvalM (List Value)} (sound : ExpressionSound expr)
    (ih : ∀ fr i, ExprExact fr i (expr fr i)) (tail : ∀ fr is, ArgsExact fr is (args fr is)) :
    ArgsExact fr ids (expressionsStep (expr fr) (args fr) ids) := by
  intro h r k fault a
  cases ids with
  | nil => exact (EvalM.faults_pure.mp fault).elim
  | cons i is =>
    simp only [expressionsStep, EvalM.faults_bind, EvalM.faults_pure, and_false, exists_false, or_false] at fault
    intro _ _ other
    rcases fault with bad | ⟨v, mid, run, bad⟩
    · have dead := a.failedExpression ((sound ..).2 _ _ _ bad) (ih _ _ bad a)
      cases other with
      | head f => exact dead.agrees f
      | tail s _ => exact (dead.excludes s).elim
    · have head := (sound ..).1 _ _ _ run
      cases other with
      | head f => exact ((a.expression head).safe f).elim
      | tail s f => obtain ⟨rfl, rfl⟩ := (a.expression head).agrees s; exact tail _ _ bad (a.afterExpression head) f

local macro "unpackFault " f:ident : tactic =>
  `(tactic| simp only [formStep, EvalM.faults_bind, EvalM.faults_test, EvalM.faults_require,
    EvalM.returns_test, EvalM.returns_require, EvalM.faults_pure, EvalM.faults_refuse,
    evalIntegerLiteral_faults, evalReference_faults, copyEnvironment_faults, false_or, and_false,
    exists_false, or_false] at $f:ident)

theorem formStep_exact {invoke : Program → BodyInstance → EvidenceEnvironment → List Value → EvalM Value}
    {closure : Program → Closure → List Value → EvalM Value}
    (xs : ExpressionSound expr) (ls : ExpressionsSound args)
    (xi : ∀ f e, ExprExact f e (expr f e)) (li : ∀ f es, ArgsExact f es (args f es))
    (bi : ∀ p b d vs, BodyExact p b d vs (invoke p b d vs))
    (ci : ∀ p fn vs, ClosureExact p fn vs (closure p fn vs)) :
    FormExact fr own form
      (formStep fr (expr fr) (args fr) (invoke fr.program) (closure fr.program) own form) := by
  intro h r k fault a ids path lo ok
  have xfail {e} {h' r' k'} (a' : Ready fr h') (f : (expr fr e).Faults h' r' k') :=
    a'.failedExpression ((xs ..).2 _ _ _ f) (xi _ _ f a')
  have lfail {es} {h' r' k'} (a' : Ready fr h') (f : (args fr es).Faults h' r' k') :=
    a'.failedArguments ((ls ..).2 _ _ _ f) (li _ _ f a')
  intro _ _ rival
  cases form <;> try (unpackFault fault; done)
  case group inner =>
    unpackFault fault; obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault
    cases rival with | group _ f => exact xi _ _ bad a f
  case tuple es =>
    unpackFault fault; obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault
    cases rival with | tuple _ f => exact li _ _ bad a f
  case unary =>
    unpackFault fault; obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault; exact unaryChild (xfail a bad) rival
  case stringPrim =>
    unpackFault fault; obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault
    rcases bad with bad | ⟨_, _, run, bad⟩
    · exact stringArguments (lfail a bad) rival
    · exact stringHalt (a.arguments ((ls ..).1 _ _ _ run)) (applyStringPrim_faults bad) rival
  case binary =>
    unpackFault fault; obtain ⟨_, _, ⟨empty, rfl⟩, bad⟩ := fault
    cases List.isEmpty_iff.mp empty
    rcases bad with bad | ⟨_, _, run, bad⟩
    · exact binaryLeft (xfail a bad) rival
    · have left := (xs ..).1 _ _ _ run
      split at bad
      · exact (EvalM.faults_pure.mp bad).elim
      · unpackFault bad; obtain ⟨_, _, ⟨gate, rfl⟩, bad⟩ := bad
        rcases bad with bad | ⟨_, _, right, panic⟩
        · exact binaryRight (a.expression left) (evaluatesRight_sound gate) (xfail (a.afterExpression left) bad) rival
        · obtain ⟨_, code, rfl, rfl⟩ := applyBinary_faults panic
          exact binaryPanic lo (a.expression left) (evaluatesRight_sound gate)
            ((a.afterExpression left).expression ((xs ..).1 _ _ _ right)) (binaryPanic?_sound code) rival
  case conditional =>
    unpackFault fault; obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault
    rcases bad with bad | ⟨_, _, run, bad⟩
    · exact conditionChild (xfail a bad) rival
    · split at bad
      · have cond := (xs ..).1 _ _ _ run
        exact conditionBranch true (a.expression cond) (xi _ _ bad (a.afterExpression cond)) rival
      · have cond := (xs ..).1 _ _ _ run
        exact conditionBranch false (a.expression cond) (xi _ _ bad (a.afterExpression cond)) rival
      · exact (EvalM.faults_refuse.mp bad).elim
  case constructor =>
    unpackFault fault; obtain ⟨_, _, ⟨_, rfl⟩, _, _, ⟨valid, rfl⟩, bad⟩ := fault
    exact constructorChild (constructorInstantiationValid_sound valid) (lfail a bad) rival
  case member =>
    unpackFault fault; obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault
    rcases bad with bad | ⟨_, _, _, bad⟩
    · exact memberChild (xfail a bad) rival
    · split at bad <;> unpackFault bad
  case fromIntegerLiteral =>
    simp only [formStep] at fault
    split at fault
    · unpackFault fault
    split at fault
    · exact (evalIntegerLiteral_faults.mp fault).elim
    · unpackFault fault
      obtain ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨denotes, rfl⟩, _, _, ⟨found, rfl⟩, bad⟩ := fault
      have sel := selectFromInteger?_sound found
      exact literalBody a (literalInteger?_sound denotes) sel
        (bi _ _ _ _ bad a.catalog (fromInteger_frame a.catalog.bodies sel) rfl a.heap) rival
  case fromInteger argument target =>
    unpackFault fault
    simp only [decide_eq_true_eq] at fault
    obtain ⟨_, _, ⟨_, rfl⟩, _, _, ⟨rfl, rfl⟩, fault⟩ := fault
    split at fault
    · unpackFault fault
      obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault
      exact fromIntegerChild (xfail a bad) rival
    · unpackFault fault
      rcases fault with bad | ⟨_, _, run, _, _, ⟨found, rfl⟩, _, _, ⟨selects, rfl⟩, bad⟩
      · exact fromIntegerChild (xfail a bad) rival
      · cases integerOf?_sound found
        have sel := selectFromInteger?_sound selects
        have v := (xs ..).1 _ _ _ run
        exact fromIntegerBody a lo (a.expression v) sel
          (bi _ _ _ _ bad a.catalog (fromInteger_frame a.catalog.bodies sel) rfl
            (a.afterExpression v).heap) rival
  case methodCall =>
    unpackFault fault
    rcases fault with bad | ⟨_, _, run, _, _, ⟨found, rfl⟩, bad⟩
    · exact methodArgs (lfail a bad) rival
    · obtain ⟨_, sel⟩ := selectMethod?_sound found
      have vs := (ls ..).1 _ _ _ run
      have good := a.afterArguments vs
      exact methodBody a lo (a.arguments vs) sel (bi _ _ _ _ bad a.catalog (selected_frame a.catalog.bodies sel) good.1 good.2) rival
  case call callee es res =>
    cases res <;> unpackFault fault
    case builtinFunction =>
      obtain ⟨_, _, ⟨_, rfl⟩, bad⟩ := fault
      rcases bad with bad | ⟨_, _, run, bad⟩
      · exact builtinArgs (lfail a bad) rival
      · obtain ⟨raised, rfl⟩ := applyBuiltin_faults bad
        exact builtinApply (a.arguments ((ls ..).1 _ _ _ run)) (builtinFault?_sound raised) rival
    case declaration =>
      obtain ⟨n, _, ⟨found, rfl⟩, _, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, bad⟩ := fault
      rcases bad with bad | ⟨_, _, run, _, _, ⟨prod, rfl⟩, _, _, ⟨inst, rfl⟩, bad⟩
      · exact directArgs (lookupExpression?_sound found) (lfail a bad) rival
      · have vs := (ls ..).1 _ _ _ run
        have good := a.afterArguments vs
        have body := functionInstance?_sound inst
        exact directBody a (lookupExpression?_sound found) ok (a.arguments vs)
          (directCallEvidence lo (produceEnvironment?_sound prod))
          (globalFault { a with heap := good.2 } body (bi _ _ _ _ bad a.catalog (function_frame a.catalog.bodies body) good.1 good.2)) rival
    case indirect =>
      obtain ⟨_, _, ⟨_, rfl⟩, _, _, ⟨empty, rfl⟩, _, _, ⟨arity, rfl⟩, bad⟩ := fault
      rcases bad with bad | ⟨v, _, run, _, _, ⟨shape, rfl⟩, bad⟩
      · exact indirectCallee (xfail a bad) rival
      · have fn := (xs ..).1 _ _ _ run
        rcases bad with bad | ⟨vals, _, argsRun, _, _, ⟨len, rfl⟩, bad⟩
        · exact indirectArgs (a.expression fn) (appliedCallable_sound shape) (lfail (a.afterExpression fn) bad) rival
        · have vs := (ls ..).1 _ _ _ argsRun
          have good := (a.afterExpression fn).afterArguments vs
          refine indirectApply (a.expression fn) (appliedCallable_sound shape) ((a.afterExpression fn).arguments vs)
            (List.isEmpty_iff.mp empty) (of_decide_eq_true arity) (of_decide_eq_true len) ?_ rival
          intro dict _ _ other
          split at bad
          · unpackFault bad; obtain ⟨_, _, ⟨inst, rfl⟩, bad⟩ := bad
            have body := functionInstance?_sound inst
            exact globalFault { a with heap := good.2 } body (bi _ _ _ _ bad a.catalog (function_frame a.catalog.bodies body) good.1 good.2) other
          · obtain ⟨raised, rfl⟩ := applyBuiltin_faults bad; exact builtinFault (fr := fr) (builtinFault?_sound raised) other
          · exact ci _ _ _ bad a.catalog (expression_preserves a.catalog.bodies fn a.covered.source a.heap).1
              good.1 good.2 other
          · exact (EvalM.faults_refuse.mp bad).elim

end Solcore.Prove.Determinism.Terminal
