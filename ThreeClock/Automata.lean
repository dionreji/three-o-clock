import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Timed automata with additive clock constraints

This file formalizes the model of B. Bérard and C. Dufourd, *Timed automata and additive
clock constraints*, Information Processing Letters 75 (2000), for the three clocks `x, y, z`.

* Clocks take real values, start at `0` and increase at rate one.
* A guard is a conjunction (a list) of atomic constraints `c # n`, `c - d # n` or `c + d # n`,
  where `c, d` are clocks, `n ∈ ℕ` and `#` is one of `<`, `=`, `>`.
* The only updates are resets of clocks to `0`.
* Locations and action letters are natural numbers. An automaton has an initial location,
  a finite list of edges and a finite list of final locations.

A finite timed word is accepted if it labels a run from the initial configuration (all
clocks zero) to a final location. `TA.exists_accepts_iff` shows that the timed language is
nonempty if and only if a final location is reachable.
-/

namespace ThreeClock

/-- The three clocks. -/
inductive Clock
  | x | y | z
  deriving DecidableEq, Repr

/-- The comparison operators `<`, `=`, `>` of Bérard and Dufourd. -/
inductive Rel
  | lt | eq | gt
  deriving DecidableEq, Repr

/-- Atomic clock constraints `c # n`, `c - d # n` and `c + d # n`, with `n ∈ ℕ`. -/
inductive Atom
  | single (c : Clock) (r : Rel) (n : ℕ)
  | diff (c d : Clock) (r : Rel) (n : ℕ)
  | sum (c d : Clock) (r : Rel) (n : ℕ)
  deriving DecidableEq, Repr

/-- Clock valuations. -/
abbrev Val := Clock → ℝ

/-- Truth of a comparison. -/
def Rel.eval : Rel → ℝ → ℝ → Prop
  | .lt, a, b => a < b
  | .eq, a, b => a = b
  | .gt, a, b => b < a

/-- Truth of an atomic constraint under a valuation. -/
def Atom.holds : Atom → Val → Prop
  | .single c r n, v => r.eval (v c) n
  | .diff c d r n, v => r.eval (v c - v d) n
  | .sum c d r n, v => r.eval (v c + v d) n

/-- A guard, given as the list of its conjuncts, holds. -/
def guardHolds (g : List Atom) (v : Val) : Prop := ∀ a ∈ g, a.holds v

@[simp] theorem guardHolds_nil (v : Val) : guardHolds [] v := by
  simp [guardHolds]

@[simp] theorem guardHolds_cons (a : Atom) (g : List Atom) (v : Val) :
    guardHolds (a :: g) v ↔ a.holds v ∧ guardHolds g v := by
  simp [guardHolds]

/-- Letting `d` time units elapse. -/
def delay (v : Val) (d : ℝ) : Val := fun c => v c + d

/-- Resetting the clocks in `R` to zero. -/
def reset (v : Val) (R : List Clock) : Val := fun c => if c ∈ R then 0 else v c

@[simp] theorem delay_apply (v : Val) (d : ℝ) (c : Clock) : delay v d c = v c + d := rfl

@[simp] theorem reset_apply (v : Val) (R : List Clock) (c : Clock) :
    reset v R c = if c ∈ R then 0 else v c := rfl

/-- The valuation in which every clock is zero. -/
def zeroVal : Val := fun _ => 0

@[simp] theorem zeroVal_apply (c : Clock) : zeroVal c = 0 := rfl

/-- An edge: source location, action letter, guard, clocks to reset, target location. -/
structure Edge where
  src : ℕ
  label : ℕ
  guard : List Atom
  resets : List Clock
  dst : ℕ
  deriving DecidableEq, Repr

/-- A timed automaton over the clocks `x, y, z`. -/
structure TA where
  init : ℕ
  edges : List Edge
  final : List ℕ
  deriving DecidableEq, Repr

namespace TA

/-- One move: wait `d ≥ 0` time units, then take an edge whose guard holds at that moment. -/
def Step (A : TA) (p q : ℕ × Val) : Prop :=
  ∃ e ∈ A.edges, e.src = p.1 ∧ e.dst = q.1 ∧ ∃ d : ℝ, 0 ≤ d ∧
    guardHolds e.guard (delay p.2 d) ∧ q.2 = reset (delay p.2 d) e.resets

/-- Configurations reachable from the initial one. -/
def Reach (A : TA) (q : ℕ × Val) : Prop :=
  Relation.ReflTransGen A.Step (A.init, zeroVal) q

/-- `A.Run ℓ v T w ℓ' v'`: from location `ℓ` and valuation `v` at absolute time `T`, the
automaton can read the timed word `w` (pairs of a letter and an absolute timestamp) and end
in location `ℓ'` with valuation `v'`. Timestamps are automatically nondecreasing. -/
inductive Run (A : TA) : ℕ → Val → ℝ → List (ℕ × ℝ) → ℕ → Val → Prop
  | nil (ℓ : ℕ) (v : Val) (T : ℝ) : Run A ℓ v T [] ℓ v
  | cons {ℓ : ℕ} {v : Val} {T : ℝ} {e : Edge} {d : ℝ} {w : List (ℕ × ℝ)} {ℓ' : ℕ}
      {v' : Val} :
      e ∈ A.edges → e.src = ℓ → 0 ≤ d → guardHolds e.guard (delay v d) →
      Run A e.dst (reset (delay v d) e.resets) (T + d) w ℓ' v' →
      Run A ℓ v T ((e.label, T + d) :: w) ℓ' v'

/-- `A` accepts the finite timed word `w`. -/
def Accepts (A : TA) (w : List (ℕ × ℝ)) : Prop :=
  ∃ ℓ v, ℓ ∈ A.final ∧ A.Run A.init zeroVal 0 w ℓ v

/-- The timed language of `A` is empty. -/
def LangEmpty (A : TA) : Prop := ∀ w, ¬ A.Accepts w

theorem Run.reach {A : TA} {ℓ : ℕ} {v : Val} {T : ℝ} {w : List (ℕ × ℝ)} {ℓ' : ℕ} {v' : Val}
    (h : A.Run ℓ v T w ℓ' v') : Relation.ReflTransGen A.Step (ℓ, v) (ℓ', v') := by
  induction h with
  | nil => exact Relation.ReflTransGen.refl
  | cons he hs hd hg _ ih =>
    exact Relation.ReflTransGen.head ⟨_, he, hs, rfl, _, hd, hg, rfl⟩ ih

theorem run_of_reflTransGen {A : TA} {p q : ℕ × Val} (h : Relation.ReflTransGen A.Step p q) :
    ∀ T : ℝ, ∃ w, A.Run p.1 p.2 T w q.1 q.2 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun T => ⟨[], Run.nil _ _ _⟩
  | head hstep _ ih =>
    intro T
    obtain ⟨e, he, hs, hdst, d, hd, hg, hv⟩ := hstep
    obtain ⟨w, hw⟩ := ih (T + d)
    refine ⟨(e.label, T + d) :: w, Run.cons he hs hd hg ?_⟩
    rw [hdst, ← hv]
    exact hw

/-- The timed language is nonempty if and only if some final location is reachable. -/
theorem exists_accepts_iff (A : TA) :
    (∃ w, A.Accepts w) ↔ ∃ ℓ ∈ A.final, ∃ v, A.Reach (ℓ, v) := by
  constructor
  · rintro ⟨w, ℓ, v, hℓ, hr⟩
    exact ⟨ℓ, hℓ, v, hr.reach⟩
  · rintro ⟨ℓ, hℓ, v, hr⟩
    obtain ⟨w, hw⟩ := run_of_reflTransGen hr 0
    exact ⟨w, ℓ, v, hℓ, hw⟩

theorem langEmpty_iff (A : TA) : A.LangEmpty ↔ ¬ ∃ ℓ ∈ A.final, ∃ v, A.Reach (ℓ, v) := by
  rw [← exists_accepts_iff]
  simp [LangEmpty]

/-- The five atoms of the restricted class: `x = 1`, `y = 1`, `z = 1`, `z + x = 1`,
`z + y = 1`. -/
def allowedAtoms : List Atom :=
  [.single .x .eq 1, .single .y .eq 1, .single .z .eq 1, .sum .z .x .eq 1, .sum .z .y .eq 1]

/-- `A` belongs to the restricted class of the main theorem: a one-letter alphabet, and guards
that are conjunctions of atoms from `allowedAtoms`. (Three clocks and zero resets are built
into the type `TA`.) -/
def Restricted (A : TA) : Prop :=
  ∀ e ∈ A.edges, e.label = 0 ∧ ∀ a ∈ e.guard, a ∈ allowedAtoms

end TA

end ThreeClock
