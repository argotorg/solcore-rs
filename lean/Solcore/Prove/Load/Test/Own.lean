import Solcore.Prove.Load

/-! A trait method with an assumption of its own, as std's `CanStore.store` has
`where a: CanWrite<b>`: the trait loads with the method's assumption, and a call of the method
has a row for it after the primary row, from the call's `own` evidence. -/

solcore_load Own from "fixtures/planted-own.sail.json"
  hash "77fccc530b672aec860869689a0402ea8f66a4fd90b8b61295a53dcaa9771c99"

/-- info: nothing is left out -/
#guard_msgs in
#solcore_left_out Own

example : (Own.t.Stores.signature.methods.map (·.wherePredicates.length)) = [1, 0] := rfl
example : Own.t.viaStore.requirements.length = 2 := rfl
example : Own.t.viaLoad.requirements.length = 1 := rfl
