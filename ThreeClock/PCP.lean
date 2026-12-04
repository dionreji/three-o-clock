import ThreeClock.Automata

/-!
# The binary Post correspondence problem

An instance is a list of tiles, each a pair of binary words. A solution is a nonempty
sequence of tiles of the instance (repetitions allowed) whose top and bottom
concatenations coincide.
-/

namespace ThreeClock

/-- A tile: a top word and a bottom word over the binary alphabet. -/
abbrev Tile := List Bool × List Bool

/-- Concatenation of the top words of a sequence of tiles. -/
def tops : List Tile → List Bool
  | [] => []
  | t :: s => t.1 ++ tops s

/-- Concatenation of the bottom words of a sequence of tiles. -/
def bots : List Tile → List Bool
  | [] => []
  | t :: s => t.2 ++ bots s

@[simp] theorem tops_nil : tops [] = [] := rfl

@[simp] theorem bots_nil : bots [] = [] := rfl

@[simp] theorem tops_cons (t : Tile) (s : List Tile) : tops (t :: s) = t.1 ++ tops s := rfl

@[simp] theorem bots_cons (t : Tile) (s : List Tile) : bots (t :: s) = t.2 ++ bots s := rfl

@[simp] theorem tops_append (s s' : List Tile) : tops (s ++ s') = tops s ++ tops s' := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [ih]

@[simp] theorem bots_append (s s' : List Tile) : bots (s ++ s') = bots s ++ bots s' := by
  induction s with
  | nil => rfl
  | cons t s ih => simp [ih]

/-- The binary PCP instance `I` has a solution. -/
def PCP (I : List Tile) : Prop :=
  ∃ s : List Tile, s ≠ [] ∧ (∀ t ∈ s, t ∈ I) ∧ tops s = bots s

end ThreeClock
