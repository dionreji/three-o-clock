import ThreeClock.Encoding

/-!
# The reduction from binary PCP

Given a PCP instance `I`, `build I` is a three-clock timed automaton with the following
parts.

* Initialization: `locInit → locH → locQ0`, after which `x = y = 1/2 = E ε` and `z = 0`.
* For every tile `t ∈ I` two copies of a *block*: one from `locQ0` (`q_∅`) to `locQ`
  (`q_+`), one from `locQ` to itself. A block is a chain of `frames t` frames; frame `j`
  appends bit `j` of the top word to the word stored in `x` (or holds `x` if there is no such
  bit) and does the same for the bottom word and `y`.
* A frame is a progress grid: location `(a, b)` means that `a` events of the command on `x`
  and `b` events of the command on `y` have occurred. The closing edge `z = 1; {z}` ends the
  frame.
* Comparison: `locQ → locF` with guard `x = 1 ∧ y = 1` and no reset.
-/

namespace ThreeClock

/-- The two kinds of local events on a word clock `c`: `U` (guard `c = 1`) and `S`
(guard `z + c = 1`). Both reset `c` and nothing else. -/
inductive Kind
  | U | S
  deriving DecidableEq, Repr

/-- The events realizing a command: hold (`none`), append `0`, append `1`. -/
def events : Option Bool → List Kind
  | none => [.U]
  | some false => [.U, .S]
  | some true => [.S]

/-- The guard atom of an event on the word clock `c`. -/
def Kind.atom : Kind → Clock → Atom
  | .U, c => .single c .eq 1
  | .S, c => .sum .z c .eq 1

/-! ### Locations -/

/-- Initial location. -/
def locInit : ℕ := 0
/-- Intermediate location of the initialization. -/
def locH : ℕ := 1
/-- The location `q_∅` reached before any tile. -/
def locQ0 : ℕ := 2
/-- The location `q_+` reached after a nonempty sequence of complete tiles. -/
def locQ : ℕ := 3
/-- The final location. -/
def locF : ℕ := 4

/-- Number of frames in the block of a tile. -/
def frames (t : Tile) : ℕ := max 1 (max t.1.length t.2.length)

theorem one_le_frames (t : Tile) : 1 ≤ frames t := le_max_left _ _

theorem length_fst_le_frames (t : Tile) : t.1.length ≤ frames t :=
  le_max_of_le_right (le_max_left _ _)

theorem length_snd_le_frames (t : Tile) : t.2.length ≤ frames t :=
  le_max_of_le_right (le_max_right _ _)

/-- Private locations of blocks: tile `t`, copy `c` (`false`: the block starting at `q_∅`,
`true`: the block starting at `q_+`), frame `j`, progress `(a, b)`. -/
def inner (t : Tile) (c : Bool) (j a b : ℕ) : ℕ :=
  5 + Nat.pair (Nat.pair (Encodable.encode t) c.toNat) (Nat.pair j (Nat.pair a b))

/-- Start of a block. -/
def srcLoc (c : Bool) : ℕ := if c then locQ else locQ0

/-- Progress location `(a, b)` of frame `j`; the entry of frame `0` is the start of the
block. -/
def pos (t : Tile) (c : Bool) (j a b : ℕ) : ℕ :=
  if j = 0 ∧ a = 0 ∧ b = 0 then srcLoc c else inner t c j a b

/-- Exit of frame `j`: the entry of frame `j + 1`, or `q_+` after the last frame. -/
def exitLoc (t : Tile) (c : Bool) (j : ℕ) : ℕ :=
  if j + 1 = frames t then locQ else inner t c (j + 1) 0 0

theorem five_le_inner (t : Tile) (c : Bool) (j a b : ℕ) : 5 ≤ inner t c j a b :=
  Nat.le_add_right _ _

theorem ne_inner {n : ℕ} (hn : n < 5) (t : Tile) (c : Bool) (j a b : ℕ) :
    n ≠ inner t c j a b := by
  have := five_le_inner t c j a b
  omega

theorem inner_inj {t t' : Tile} {c c' : Bool} {j j' a a' b b' : ℕ}
    (h : inner t c j a b = inner t' c' j' a' b') :
    t = t' ∧ c = c' ∧ j = j' ∧ a = a' ∧ b = b' := by
  simp only [inner, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨Encodable.encode_injective h1, ?_, h3, h4, h5⟩
  cases c <;> cases c' <;> simp_all

theorem pos_zero (t : Tile) (c : Bool) : pos t c 0 0 0 = srcLoc c := by
  simp [pos]

theorem pos_of_ne {t : Tile} {c : Bool} {j a b : ℕ} (h : ¬(j = 0 ∧ a = 0 ∧ b = 0)) :
    pos t c j a b = inner t c j a b :=
  ite_eq_right h

theorem exitLoc_of_lt {t : Tile} {c : Bool} {j : ℕ} (h : j + 1 < frames t) :
    exitLoc t c j = pos t c (j + 1) 0 0 := by
  rw [pos_of_ne (by omega)]
  exact ite_eq_right (Nat.ne_of_lt h)

theorem exitLoc_of_eq {t : Tile} {c : Bool} {j : ℕ} (h : j + 1 = frames t) :
    exitLoc t c j = locQ :=
  ite_eq_left h

/-! ### Edges -/

/-- Event number `a` on `x`, at progress location `(a, b)` of frame `j`. -/
def xEdge (t : Tile) (c : Bool) (j a b : ℕ) : Edge :=
  ⟨pos t c j a b, 0, [((events t.1[j]?).getD a .U).atom .x], [.x], pos t c j (a + 1) b⟩

/-- Event number `b` on `y`, at progress location `(a, b)` of frame `j`. -/
def yEdge (t : Tile) (c : Bool) (j a b : ℕ) : Edge :=
  ⟨pos t c j a b, 0, [((events t.2[j]?).getD b .U).atom .y], [.y], pos t c j a (b + 1)⟩

/-- The closing edge of frame `j`: guard `z = 1`, reset `z`. -/
def closeEdge (t : Tile) (c : Bool) (j : ℕ) : Edge :=
  ⟨pos t c j (events t.1[j]?).length (events t.2[j]?).length, 0, [.single .z .eq 1], [.z],
    exitLoc t c j⟩

/-- The edges of frame `j` of a block. -/
def frameEdges (t : Tile) (c : Bool) (j : ℕ) : List Edge :=
  ((List.range (events t.1[j]?).length).flatMap fun a =>
      (List.range ((events t.2[j]?).length + 1)).map fun b => xEdge t c j a b) ++
    ((List.range ((events t.1[j]?).length + 1)).flatMap fun a =>
      (List.range (events t.2[j]?).length).map fun b => yEdge t c j a b) ++
    [closeEdge t c j]

/-- The edges of the two blocks of a tile. -/
def tileEdges (t : Tile) : List Edge :=
  [false, true].flatMap fun c => (List.range (frames t)).flatMap fun j => frameEdges t c j

/-- Initialization edges and the comparison edge. -/
def initEdges : List Edge :=
  [⟨locInit, 0, [.sum .z .x .eq 1], [.x, .y], locH⟩,
   ⟨locH, 0, [.single .z .eq 1], [.z], locQ0⟩,
   ⟨locQ, 0, [.single .x .eq 1, .single .y .eq 1], [], locF⟩]

/-- **The automaton of the reduction.** -/
def build (I : List Tile) : TA where
  init := locInit
  edges := initEdges ++ I.flatMap tileEdges
  final := [locF]

/-! ### Membership of edges -/

theorem mem_build_edges {I : List Tile} {e : Edge} :
    e ∈ (build I).edges ↔
      e ∈ initEdges ∨ ∃ t ∈ I, ∃ c : Bool, ∃ j < frames t, e ∈ frameEdges t c j := by
  simp only [build, tileEdges, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (h | ⟨t, ht, c, -, j, hj, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, c, j, hj, he⟩
  · rintro (h | ⟨t, ht, c, j, hj, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, c, by cases c <;> simp, j, hj, he⟩

theorem mem_frameEdges {t : Tile} {c : Bool} {j : ℕ} {e : Edge} :
    e ∈ frameEdges t c j ↔
      (∃ a < (events t.1[j]?).length, ∃ b ≤ (events t.2[j]?).length, e = xEdge t c j a b) ∨
      (∃ a ≤ (events t.1[j]?).length, ∃ b < (events t.2[j]?).length, e = yEdge t c j a b) ∨
      e = closeEdge t c j := by
  simp only [frameEdges, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_singleton, Nat.lt_add_one_iff]
  constructor
  · rintro ((⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | rfl)
    · exact Or.inl ⟨a, ha, b, hb, rfl⟩
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ | rfl)
    · exact Or.inl (Or.inl ⟨a, ha, b, hb, rfl⟩)
    · exact Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩)
    · exact Or.inr rfl

theorem frameEdges_mem_build {I : List Tile} {t : Tile} (ht : t ∈ I) (c : Bool) {j : ℕ}
    (hj : j < frames t) {e : Edge} (he : e ∈ frameEdges t c j) : e ∈ (build I).edges :=
  mem_build_edges.2 (Or.inr ⟨t, ht, c, j, hj, he⟩)

/-! ### The automaton lies in the restricted class -/

theorem Kind.atom_mem (k : Kind) (c : Clock) (hc : c = .x ∨ c = .y) :
    k.atom c ∈ TA.allowedAtoms := by
  rcases hc with rfl | rfl <;> cases k <;> simp [Kind.atom, TA.allowedAtoms]

/-- `build I` is in the restricted class: every edge carries the letter `0`, and every guard
uses only `x = 1`, `y = 1`, `z = 1`, `z + x = 1`, `z + y = 1`. -/
theorem build_restricted (I : List Tile) : (build I).Restricted := by
  intro e he
  rcases mem_build_edges.1 he with he | ⟨t, -, c, j, -, he⟩
  · simp only [initEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · rcases mem_frameEdges.1 he with ⟨a', -, b', -, rfl⟩ | ⟨a', -, b', -, rfl⟩ | rfl
    · refine ⟨rfl, fun a ha => ?_⟩
      simp only [xEdge, List.mem_singleton] at ha
      subst ha
      exact Kind.atom_mem _ _ (Or.inl rfl)
    · refine ⟨rfl, fun a ha => ?_⟩
      simp only [yEdge, List.mem_singleton] at ha
      subst ha
      exact Kind.atom_mem _ _ (Or.inr rfl)
    · refine ⟨rfl, fun a ha => ?_⟩
      simp only [closeEdge, List.mem_singleton] at ha
      subst ha
      simp [TA.allowedAtoms]

end ThreeClock
