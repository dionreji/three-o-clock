import ThreeClock.Completeness

/-!
# Correctness of the reduction

`build I` has a nonempty timed language if and only if the binary PCP instance `I` has a
solution, and `build I` uses three clocks, zero resets and only the five atoms `x = 1`,
`y = 1`, `z = 1`, `z + x = 1`, `z + y = 1`.
-/

namespace ThreeClock

/-- A final location of `build I` is reachable iff `I` has a solution. -/
theorem pcp_iff_reach (I : List Tile) :
    PCP I ↔ ∃ ℓ ∈ (build I).final, ∃ v, (build I).Reach (ℓ, v) :=
  ⟨completeness, soundness I⟩

/-- **Main reduction theorem.** `build I` accepts some finite timed word iff `I` has a
solution. -/
theorem pcp_iff_accepts (I : List Tile) : PCP I ↔ ∃ w, (build I).Accepts w := by
  rw [TA.exists_accepts_iff]
  exact pcp_iff_reach I

/-- The language of `build I` is nonempty iff `I` has a solution. -/
theorem pcp_iff_not_langEmpty (I : List Tile) : PCP I ↔ ¬ (build I).LangEmpty := by
  rw [TA.langEmpty_iff, not_not]
  exact pcp_iff_reach I

end ThreeClock
