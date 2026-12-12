import SolStd.Std
import Solcore.Prove.Tactic

/-! The frame of a loaded std body, needed to lift a law to every run at an entry: solcore-lean's
generic `solcore_method_frame` and `solcore_function_frame` at std's namespace. -/

/-- `std_method_frame M`: the frame of the prepared body of std's method `M`
(`Sol.Std.std.«impl#Add<uint256>».add`), at no type arguments. -/
macro "std_method_frame " method:ident : term =>
  `(solcore_method_frame Sol.Std $method)

/-- `std_function_frame A`: the frame of the prepared body of function `A`. -/
macro "std_function_frame " label:ident : term =>
  `(solcore_function_frame Sol.Std $label)
