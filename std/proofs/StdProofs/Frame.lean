import SolStd.Std
import Solcore.Prove.Tactic

/-! The frame of a loaded std body, needed to lift a law to every run at an entry: solcore-lean's
generic `solcore_method_frame` and `solcore_function_frame` at std's namespace. -/

/-- `std_method_frame I M T D k`: the frame of the prepared body of method `M`, the `k`-th
method of impl `I` of trait `T` with definition `D`, at no type arguments. -/
macro "std_method_frame " impl:ident method:ident trait:ident defn:ident k:num : term =>
  `(solcore_method_frame Sol.Std $impl $method $trait $defn $k)

/-- `std_function_frame A`: the frame of the prepared body of function `A`. -/
macro "std_function_frame " label:ident : term =>
  `(solcore_function_frame Sol.Std $label)
