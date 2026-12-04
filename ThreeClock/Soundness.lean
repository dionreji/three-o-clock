import ThreeClock.Construction

/-!
# Soundness: every accepting run yields a PCP solution

The key observation is that inside a frame `z` is never reset, so for a word clock
`c ∈ {x, y}` the *drift* `c - z` is unchanged by the passage of time and changes only when
`c` is reset. An event of kind `U` (guard `c = 1`) can occur only when `z = 1 - δ`, where
`δ = c - z`, and an event of kind `S` (guard `z + c = 1`) only when `z = (1 - δ) / 2`.
After the reset the drift is `-z`. Hence the drift after any completed list of events is
a fixed function of the events, whatever the interleaving with events on the other clock.
At the closing edge `z = 1`, so the data value becomes `1 + drift`, which is exactly the
intended command output (`one_add_drift_events`).
-/

namespace ThreeClock

noncomputable section

/-! ### Arithmetic of local events -/

/-- The drift `c - z` after an event, as a function of the drift before it. -/
def Kind.next : Kind → ℝ → ℝ
  | .U, δ => δ - 1
  | .S, δ => (δ - 1) / 2

/-- The only value of `z` at which an event can occur, given the drift `δ = c - z`. -/
def Kind.time : Kind → ℝ → ℝ
  | .U, δ => 1 - δ
  | .S, δ => (1 - δ) / 2

/-- The drift `c - z` after the events `ks`, starting from drift `r`. -/
def drift (ks : List Kind) (r : ℝ) : ℝ := ks.foldl (fun δ k => k.next δ) r

@[simp] theorem drift_nil (r : ℝ) : drift [] r = r := rfl

theorem Kind.next_eq_neg_time (k : Kind) (δ : ℝ) : k.next δ = -k.time δ := by
  cases k <;> simp only [Kind.next, Kind.time] <;> ring

theorem drift_take_succ (ks : List Kind) (r : ℝ) {a : ℕ} (ha : a < ks.length) :
    drift (ks.take (a + 1)) r = (ks.getD a .U).next (drift (ks.take a) r) := by
  simp only [drift, List.take_add_one, List.getElem?_eq_getElem ha, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD,
    Option.getD_some]

/-- At the end of a frame, `1 + drift` is the intended output of the command. -/
theorem one_add_drift_events (o : Option Bool) (r : ℝ) :
    1 + drift (events o) r = upd o r := by
  rcases o with _ | ⟨_ | _⟩ <;>
    simp only [drift, events, Kind.next, upd, bitStep, List.foldl_cons, List.foldl_nil,
      Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- A guard of an event forces the time of the event. -/
theorem Kind.time_of_holds {k : Kind} {c : Clock} {v : Val} (h : (k.atom c).holds v) :
    v .z = k.time (v c - v .z) := by
  cases k <;> simp only [Kind.atom, Atom.holds, Rel.eval, Nat.cast_one, Kind.time] at h ⊢ <;>
    linarith

theorem Kind.holds_of_time {k : Kind} {c : Clock} {v : Val} (h : v .z = k.time (v c - v .z)) :
    (k.atom c).holds v := by
  cases k <;> simp only [Kind.atom, Atom.holds, Rel.eval, Nat.cast_one, Kind.time] at h ⊢ <;>
    linarith

/-! ### Evaluating resets -/

@[simp] theorem reset_x_x (v : Val) : reset v [.x] .x = 0 := by simp [reset]
@[simp] theorem reset_x_y (v : Val) : reset v [.x] .y = v .y := by simp [reset]
@[simp] theorem reset_x_z (v : Val) : reset v [.x] .z = v .z := by simp [reset]
@[simp] theorem reset_y_x (v : Val) : reset v [.y] .x = v .x := by simp [reset]
@[simp] theorem reset_y_y (v : Val) : reset v [.y] .y = 0 := by simp [reset]
@[simp] theorem reset_y_z (v : Val) : reset v [.y] .z = v .z := by simp [reset]
@[simp] theorem reset_z_x (v : Val) : reset v [.z] .x = v .x := by simp [reset]
@[simp] theorem reset_z_y (v : Val) : reset v [.z] .y = v .y := by simp [reset]
@[simp] theorem reset_z_z (v : Val) : reset v [.z] .z = 0 := by simp [reset]
@[simp] theorem reset_xy_x (v : Val) : reset v [.x, .y] .x = 0 := by simp [reset]
@[simp] theorem reset_xy_y (v : Val) : reset v [.x, .y] .y = 0 := by simp [reset]
@[simp] theorem reset_xy_z (v : Val) : reset v [.x, .y] .z = v .z := by simp [reset]

/-! ### The invariant -/

section Soundness

variable (I : List Tile)

/-- What a run knows at progress location `(a, b)` of frame `j` of a block of tile `t`:
there is a sequence `s` of tiles of `I` (the tiles completed before this block) such that
the drifts of `x` and `y` are those obtained from the words stored at the start of the
frame by the first `a` (resp. `b`) events of the frame. -/
def FrameInv (t : Tile) (j a b : ℕ) (v : Val) : Prop :=
  ∃ s : List Tile, (∀ t' ∈ s, t' ∈ I) ∧
    v .x - v .z = drift ((events t.1[j]?).take a) (enc (tops s ++ t.1.take j)) ∧
    v .y - v .z = drift ((events t.2[j]?).take b) (enc (bots s ++ t.2.take j))

/-- The invariant satisfied by every reachable configuration of `build I`. -/
def Inv (p : ℕ × Val) : Prop :=
  (p.1 = locInit ∧ p.2 .x - p.2 .z = 0 ∧ p.2 .y - p.2 .z = 0) ∨
  (p.1 = locH ∧ p.2 .x - p.2 .z = -(1 / 2) ∧ p.2 .y - p.2 .z = -(1 / 2)) ∨
  (p.1 = locQ0 ∧ p.2 .x - p.2 .z = 1 / 2 ∧ p.2 .y - p.2 .z = 1 / 2) ∨
  (p.1 = locQ ∧ ∃ s : List Tile, s ≠ [] ∧ (∀ t ∈ s, t ∈ I) ∧
      p.2 .x - p.2 .z = enc (tops s) ∧ p.2 .y - p.2 .z = enc (bots s)) ∨
  (p.1 = locF ∧ PCP I) ∨
  (∃ t ∈ I, ∃ c j a b, p.1 = inner t c j a b ∧ FrameInv I t j a b p.2)

/-- Discharge a hypothesis equating two different locations. -/
macro "loc_contra" h:ident : tactic =>
  `(tactic| first
    | (simp [locInit, locH, locQ0, locQ, locF] at $h:ident; done)
    | exact absurd $h (ne_inner (by simp [locInit, locH, locQ0, locQ, locF]) _ _ _ _ _)
    | exact absurd (Eq.symm $h) (ne_inner (by simp [locInit, locH, locQ0, locQ, locF]) _ _ _ _ _))

theorem Inv.at_init {v : Val} (h : Inv I (locInit, v)) :
    v .x - v .z = 0 ∧ v .y - v .z = 0 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨t, -, c, j, a, b, h, -⟩
  · exact h
  all_goals loc_contra h

theorem Inv.at_H {v : Val} (h : Inv I (locH, v)) :
    v .x - v .z = -(1 / 2) ∧ v .y - v .z = -(1 / 2) := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨t, -, c, j, a, b, h, -⟩
  · loc_contra h
  · exact h
  all_goals loc_contra h

theorem Inv.at_Q0 {v : Val} (h : Inv I (locQ0, v)) :
    v .x - v .z = 1 / 2 ∧ v .y - v .z = 1 / 2 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨t, -, c, j, a, b, h, -⟩
  · loc_contra h
  · loc_contra h
  · exact h
  all_goals loc_contra h

theorem Inv.at_Q {v : Val} (h : Inv I (locQ, v)) :
    ∃ s : List Tile, s ≠ [] ∧ (∀ t ∈ s, t ∈ I) ∧
      v .x - v .z = enc (tops s) ∧ v .y - v .z = enc (bots s) := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨t, -, c, j, a, b, h, -⟩
  · loc_contra h
  · loc_contra h
  · loc_contra h
  · exact h
  all_goals loc_contra h

theorem Inv.at_F {v : Val} (h : Inv I (locF, v)) : PCP I := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨t, -, c, j, a, b, h, -⟩
  · loc_contra h
  · loc_contra h
  · loc_contra h
  · loc_contra h
  · exact h
  · loc_contra h

theorem Inv.at_pos {t : Tile} {c : Bool} {j a b : ℕ} {v : Val} (h : Inv I (pos t c j a b, v)) :
    FrameInv I t j a b v := by
  by_cases hz : j = 0 ∧ a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hz
    rw [pos_zero] at h
    cases c
    · have h' := Inv.at_Q0 I (by simpa [srcLoc] using h)
      exact ⟨[], by simp, by simpa using h'.1, by simpa using h'.2⟩
    · obtain ⟨s, -, hsI, hx, hy⟩ := Inv.at_Q I (by simpa [srcLoc] using h)
      exact ⟨s, hsI, by simpa using hx, by simpa using hy⟩
  · rw [pos_of_ne hz] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨t', -, c', j', a', b', h, hF⟩
    · loc_contra h
    · loc_contra h
    · loc_contra h
    · loc_contra h
    · loc_contra h
    · obtain ⟨rfl, -, rfl, rfl, rfl⟩ := inner_inj h
      exact hF

theorem Inv.of_frameInv {t : Tile} (ht : t ∈ I) (c : Bool) {j a b : ℕ} {v : Val}
    (hne : ¬(j = 0 ∧ a = 0 ∧ b = 0)) (h : FrameInv I t j a b v) : Inv I (pos t c j a b, v) := by
  rw [pos_of_ne hne]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, ht, c, j, a, b, rfl, h⟩))))

/-- Every move of `build I` preserves the invariant. -/
theorem Inv.step {p q : ℕ × Val} (hs : (build I).Step p q) (hp : Inv I p) : Inv I q := by
  obtain ⟨ℓ, v⟩ := p
  obtain ⟨ℓ', v'⟩ := q
  obtain ⟨e, he, hsrc, hdst, d, -, hg, hv⟩ := hs
  simp only at hsrc hdst hv
  subst hsrc hdst hv
  rcases mem_build_edges.1 he with he | ⟨t, ht, c, j, hj, he⟩
  · simp only [initEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · -- `x, y` are reset when `z + x = 1`, that is, at `z = 1/2`.
      obtain ⟨hx, -⟩ := Inv.at_init I hp
      simp only [guardHolds_cons, guardHolds_nil, and_true, Atom.holds, Rel.eval,
        delay_apply, Nat.cast_one] at hg
      refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩) <;>
        simp only [reset_xy_x, reset_xy_y, reset_xy_z, delay_apply] <;> linarith
    · -- `z` is reset when `z = 1`.
      obtain ⟨hx, hy⟩ := Inv.at_H I hp
      simp only [guardHolds_cons, guardHolds_nil, and_true, Atom.holds, Rel.eval,
        delay_apply, Nat.cast_one] at hg
      refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)) <;>
        simp only [reset_z_x, reset_z_y, reset_z_z, delay_apply] <;> linarith
    · -- The comparison `x = 1 ∧ y = 1` forces equal stored values.
      obtain ⟨s, hs, hsI, hx, hy⟩ := Inv.at_Q I hp
      simp only [guardHolds_cons, guardHolds_nil, and_true, Atom.holds, Rel.eval,
        delay_apply, Nat.cast_one] at hg
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, s, hs, hsI, ?_⟩))))
      apply enc_injective
      linarith [hg.1, hg.2]
  · rcases mem_frameEdges.1 he with ⟨a, ha, b, -, rfl⟩ | ⟨a, -, b, hb, rfl⟩ | rfl
    · -- An event on `x`.
      obtain ⟨s, hsI, hx, hy⟩ := Inv.at_pos I hp
      have hk : (((events t.1[j]?).getD a .U).atom .x).holds (delay v d) := by
        simpa [xEdge] using hg
      have htime := Kind.time_of_holds hk
      have hδ : delay v d .x - delay v d .z = v .x - v .z := by simp
      rw [hδ, hx] at htime
      simp only [delay_apply] at htime
      show Inv I (pos t c j (a + 1) b, reset (delay v d) [.x])
      refine Inv.of_frameInv I ht c (by omega) ⟨s, hsI, ?_, ?_⟩
      · simp only [reset_x_x, reset_x_z, delay_apply]
        rw [drift_take_succ _ _ ha, Kind.next_eq_neg_time]
        linarith
      · simp only [reset_x_y, reset_x_z, delay_apply]
        linarith
    · -- An event on `y`.
      obtain ⟨s, hsI, hx, hy⟩ := Inv.at_pos I hp
      have hk : (((events t.2[j]?).getD b .U).atom .y).holds (delay v d) := by
        simpa [yEdge] using hg
      have htime := Kind.time_of_holds hk
      have hδ : delay v d .y - delay v d .z = v .y - v .z := by simp
      rw [hδ, hy] at htime
      simp only [delay_apply] at htime
      show Inv I (pos t c j a (b + 1), reset (delay v d) [.y])
      refine Inv.of_frameInv I ht c (by omega) ⟨s, hsI, ?_, ?_⟩
      · simp only [reset_y_x, reset_y_z, delay_apply]
        linarith
      · simp only [reset_y_y, reset_y_z, delay_apply]
        rw [drift_take_succ _ _ hb, Kind.next_eq_neg_time]
        linarith
    · -- The closing edge `z = 1; {z}`.
      obtain ⟨s, hsI, hx, hy⟩ := Inv.at_pos I hp
      rw [List.take_length] at hx hy
      have hz : v .z + d = 1 := by
        simpa [closeEdge, Atom.holds, Rel.eval] using hg
      have hx' : v .x + d = enc (tops s ++ t.1.take (j + 1)) := by
        rw [enc_append_take_succ, ← one_add_drift_events, ← hx]
        linarith
      have hy' : v .y + d = enc (bots s ++ t.2.take (j + 1)) := by
        rw [enc_append_take_succ, ← one_add_drift_events, ← hy]
        linarith
      show Inv I (exitLoc t c j, reset (delay v d) [.z])
      by_cases hjm : j + 1 = frames t
      · rw [exitLoc_of_eq hjm]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, s ++ [t], by simp, ?_, ?_, ?_⟩)))
        · intro t' ht'
          rcases List.mem_append.1 ht' with h | h
          · exact hsI t' h
          · rw [List.mem_singleton.1 h]
            exact ht
        · simp only [reset_z_x, reset_z_z, delay_apply, sub_zero, tops_append, tops_cons,
            tops_nil, List.append_nil]
          rw [hx', List.take_of_length_le (hjm ▸ length_fst_le_frames t)]
        · simp only [reset_z_y, reset_z_z, delay_apply, sub_zero, bots_append, bots_cons,
            bots_nil, List.append_nil]
          rw [hy', List.take_of_length_le (hjm ▸ length_snd_le_frames t)]
      · have hlt : j + 1 < frames t := by omega
        rw [exitLoc_of_lt hlt]
        refine Inv.of_frameInv I ht c (by omega) ⟨s, hsI, ?_, ?_⟩
        · simp only [reset_z_x, reset_z_z, delay_apply, sub_zero, List.take_zero, drift_nil]
          exact hx'
        · simp only [reset_z_y, reset_z_z, delay_apply, sub_zero, List.take_zero, drift_nil]
          exact hy'

/-- Every reachable configuration satisfies the invariant. -/
theorem Inv.of_reach {q : ℕ × Val} (h : (build I).Reach q) : Inv I q := by
  unfold TA.Reach at h
  induction h with
  | refl => exact Or.inl ⟨rfl, by simp, by simp⟩
  | tail _ hs ih => exact Inv.step I hs ih

/-- **Soundness**: if a final location of `build I` is reachable, then `I` has a solution. -/
theorem soundness (h : ∃ ℓ ∈ (build I).final, ∃ v, (build I).Reach (ℓ, v)) : PCP I := by
  obtain ⟨ℓ, hℓ, v, hr⟩ := h
  have hℓ' : ℓ = locF := by simpa [build] using hℓ
  subst hℓ'
  exact Inv.at_F I (Inv.of_reach I hr)

end Soundness

end

end ThreeClock
