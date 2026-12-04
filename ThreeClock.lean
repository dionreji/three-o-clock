import ThreeClock.Computability

/-!
# Three clocks suffice for undecidability with additive clock constraints

A Lean 4 / Mathlib formalization of the reduction from the binary Post correspondence problem
to emptiness of timed automata with three clocks, zero resets and additive clock constraints.

Main results (namespace `ThreeClock`):

* `pcp_iff_accepts`: the automaton `build I` accepts some finite timed word iff the binary PCP
  instance `I` has a solution.
* `build_restricted`: `build I` uses one letter and only the guards `x = 1`, `y = 1`, `z = 1`,
  `z + x = 1`, `z + y = 1` (three clocks and zero resets are built into the type `TA`).
* `primrec_build`: the reduction `build` is primitive recursive.
* `pcp_manyOneReducible`: binary PCP many-one reduces to nonemptiness.
* `langEmpty_undecidable`, `restricted_langEmpty_undecidable`: emptiness is undecidable, even on
  the restricted class, assuming the undecidability of binary PCP (Post's theorem, which is not
  in Mathlib) in the form `¬ ComputablePred PCP`.
-/