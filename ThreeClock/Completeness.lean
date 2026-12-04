import ThreeClock.Soundness

/-!
# Completeness: every PCP solution yields an accepting run

The run follows the intended schedule: inside a frame, the two local schedules computed in
`ThreeClock.Soundness` are merged in order of their event times (`frame_run`), a block
executes its frames in order (`block_run`), and the blocks of the chosen tiles are executed
one after the other (`tiles_run`). Finally both word clocks reach `1` simultaneously,
which enables the comparison edge.
-/

namespace ThreeClock

noncomputable section

/-- Boundary valuation: `x = r`, `y = s`, `z = 0`. -/
def bval (r s : ℝ) : Val
  | .x => r
  | .y => s
  | .z => 0

@[simp] theorem bval_x (r s : ℝ) : bval r s .x = r := rfl
@[simp] theorem bval_y (r s : ℝ) : bval r s .y = s := rfl
@[simp] theorem bval_z (r s : ℝ) : bval r s .z = 0 := rfl

/-- Time of event `a` of the list `ks` in a frame where the word clock started at `r`. -/
def evTime (ks : List Kind) (a : ℕ) (r : ℝ) : ℝ := (ks.getD a .U).time (drift (ks.take a) r)

/-- For a stored value `r ∈ (0, 1)`, the local event times of a command are nonnegative,
at most `1`, and nondecreasing. -/
theorem evTime_facts (o : Option Bool) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    0 ≤ evTime (events o) 0 r ∧
    (∀ a < (events o).length, evTime (events o) a r ≤ 1) ∧
    (∀ a, a + 1 < (events o).length → evTime (events o) a r ≤ evTime (events o) (a + 1) r) := by
  rcases o with _ | ⟨_ | _⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [evTime, events, Kind.time]
      linarith
    · intro a ha
      simp only [events, List.length_singleton, Nat.lt_one_iff] at ha
      subst ha
      simp [evTime, events, Kind.time]
      linarith
    · intro a ha
      simp [events] at ha
  · refine ⟨?_, ?_, ?_⟩
    · simp [evTime, events, Kind.time]
      linarith
    · intro a ha
      have h01 : a = 0 ∨ a = 1 := by simp [events] at ha; omega
      rcases h01 with rfl | rfl <;>
        simp [evTime, events, Kind.time, drift, Kind.next] <;> linarith
    · intro a ha
      have h0 : a = 0 := by simp [events] at ha; omega
      subst h0
      simp [evTime, events, Kind.time, drift, Kind.next]
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · simp [evTime, events, Kind.time]
      linarith
    · intro a ha
      simp only [events, List.length_singleton, Nat.lt_one_iff] at ha
      subst ha
      simp [evTime, events, Kind.time]
      linarith
    · intro a ha
      simp [events] at ha

/-- A single move of `build I` along a given edge. -/
theorem step_along {I : List Tile} {e : Edge} (he : e ∈ (build I).edges) {v : Val} {d : ℝ}
    (hd : 0 ≤ d) (hg : guardHolds e.guard (delay v d)) {v' : Val}
    (hv : v' = reset (delay v d) e.resets) : (build I).Step (e.src, v) (e.dst, v') :=
  ⟨e, he, rfl, rfl, d, hd, hg, hv⟩

/-- **Frame lemma, existence part.** From progress location `(a, b)` of frame `j`, with the
drifts of the first `a` and `b` events and `z` not past the next event times, the frame can
be completed, and it ends with the intended outputs. -/
theorem frame_run {I : List Tile} {t : Tile} (ht : t ∈ I) (c : Bool) {j : ℕ}
    (hj : j < frames t) {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ n a b (v : Val),
      (events t.1[j]?).length - a + ((events t.2[j]?).length - b) = n →
      a ≤ (events t.1[j]?).length → b ≤ (events t.2[j]?).length →
      v .x - v .z = drift ((events t.1[j]?).take a) r →
      v .y - v .z = drift ((events t.2[j]?).take b) s →
      (a < (events t.1[j]?).length → v .z ≤ evTime (events t.1[j]?) a r) →
      (b < (events t.2[j]?).length → v .z ≤ evTime (events t.2[j]?) b s) →
      v .z ≤ 1 →
      Relation.ReflTransGen (build I).Step (pos t c j a b, v)
        (exitLoc t c j, bval (upd t.1[j]? r) (upd t.2[j]? s)) := by
  obtain ⟨-, hα1, hα2⟩ := evTime_facts t.1[j]? hr0 hr1
  obtain ⟨-, hβ1, hβ2⟩ := evTime_facts t.2[j]? hs0 hs1
  intro n
  induction n with
  | zero =>
    intro a b v hn ha hb hx hy _ _ hz1
    obtain rfl : a = (events t.1[j]?).length := by omega
    obtain rfl : b = (events t.2[j]?).length := by omega
    rw [List.take_length] at hx hy
    refine Relation.ReflTransGen.single (step_along (e := closeEdge t c j)
      (frameEdges_mem_build ht c hj (mem_frameEdges.2 (Or.inr (Or.inr rfl))))
      (d := 1 - v .z) (by linarith) ?_ ?_)
    · simp [closeEdge, Atom.holds, Rel.eval]
    · funext k
      cases k
      · simp only [bval_x, closeEdge, reset_z_x, delay_apply]
        rw [← one_add_drift_events, ← hx]
        ring
      · simp only [bval_y, closeEdge, reset_z_y, delay_apply]
        rw [← one_add_drift_events, ← hy]
        ring
      · simp [closeEdge]
  | succ n ih =>
    intro a b v hn ha hb hx hy hta htb hz1
    by_cases hX : a < (events t.1[j]?).length ∧
        (b < (events t.2[j]?).length →
          evTime (events t.1[j]?) a r ≤ evTime (events t.2[j]?) b s)
    · -- Fire the next event on `x`.
      obtain ⟨haX, hle⟩ := hX
      have hτ := hta haX
      refine Relation.ReflTransGen.head (step_along (e := xEdge t c j a b)
        (frameEdges_mem_build ht c hj (mem_frameEdges.2 (Or.inl ⟨a, haX, b, hb, rfl⟩)))
        (d := evTime (events t.1[j]?) a r - v .z) (by linarith) ?_ rfl) ?_
      · simp only [xEdge, guardHolds_cons, guardHolds_nil, and_true]
        apply Kind.holds_of_time
        simp only [delay_apply]
        have h' : v .x + (evTime (events t.1[j]?) a r - v .z) -
            (v .z + (evTime (events t.1[j]?) a r - v .z)) = v .x - v .z := by ring
        rw [h', hx]
        simp only [evTime]
        ring
      · show Relation.ReflTransGen _
          (pos t c j (a + 1) b, reset (delay v (evTime (events t.1[j]?) a r - v .z)) [.x]) _
        apply ih (a + 1) b _ (by omega) (by omega) hb
        · simp only [reset_x_x, reset_x_z, delay_apply]
          rw [drift_take_succ _ _ haX, Kind.next_eq_neg_time]
          simp only [evTime]
          ring
        · simp only [reset_x_y, reset_x_z, delay_apply]
          linarith
        · intro h
          simp only [reset_x_z, delay_apply]
          linarith [hα2 a h]
        · intro h
          simp only [reset_x_z, delay_apply]
          linarith [hle h]
        · simp only [reset_x_z, delay_apply]
          linarith [hα1 a haX]
    · -- Fire the next event on `y`.
      have hbY : b < (events t.2[j]?).length := by
        by_contra hbY
        exact hX ⟨by omega, fun h => absurd h hbY⟩
      have hle : a < (events t.1[j]?).length →
          evTime (events t.2[j]?) b s ≤ evTime (events t.1[j]?) a r := by
        intro haX
        by_contra hlt
        exact hX ⟨haX, fun _ => le_of_lt (lt_of_not_ge hlt)⟩
      have hτ := htb hbY
      refine Relation.ReflTransGen.head (step_along (e := yEdge t c j a b)
        (frameEdges_mem_build ht c hj (mem_frameEdges.2 (Or.inr (Or.inl ⟨a, ha, b, hbY, rfl⟩))))
        (d := evTime (events t.2[j]?) b s - v .z) (by linarith) ?_ rfl) ?_
      · simp only [yEdge, guardHolds_cons, guardHolds_nil, and_true]
        apply Kind.holds_of_time
        simp only [delay_apply]
        have h' : v .y + (evTime (events t.2[j]?) b s - v .z) -
            (v .z + (evTime (events t.2[j]?) b s - v .z)) = v .y - v .z := by ring
        rw [h', hy]
        simp only [evTime]
        ring
      · show Relation.ReflTransGen _
          (pos t c j a (b + 1), reset (delay v (evTime (events t.2[j]?) b s - v .z)) [.y]) _
        apply ih a (b + 1) _ (by omega) ha (by omega)
        · simp only [reset_y_x, reset_y_z, delay_apply]
          linarith
        · simp only [reset_y_y, reset_y_z, delay_apply]
          rw [drift_take_succ _ _ hbY, Kind.next_eq_neg_time]
          simp only [evTime]
          ring
        · intro h
          simp only [reset_y_z, delay_apply]
          linarith [hle h]
        · intro h
          simp only [reset_y_z, delay_apply]
          linarith [hβ2 b h]
        · simp only [reset_y_z, delay_apply]
          linarith [hβ1 b hbY]

/-- One frame, from its entry with boundary values `r, s ∈ (0, 1)` to its exit. -/
theorem frame_run' {I : List Tile} {t : Tile} (ht : t ∈ I) (c : Bool) {j : ℕ}
    (hj : j < frames t) {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    Relation.ReflTransGen (build I).Step (pos t c j 0 0, bval r s)
      (exitLoc t c j, bval (upd t.1[j]? r) (upd t.2[j]? s)) :=
  frame_run ht c hj hr0 hr1 hs0 hs1 _ 0 0 (bval r s) rfl (Nat.zero_le _) (Nat.zero_le _)
    (by simp) (by simp)
    (fun _ => by simpa using (evTime_facts t.1[j]? hr0 hr1).1)
    (fun _ => by simpa using (evTime_facts t.2[j]? hs0 hs1).1)
    (by simp)

/-- **Block lemma.** The block of tile `t` appends `t.1` to the word stored in `x` and `t.2`
to the word stored in `y`. -/
theorem block_run {I : List Tile} {t : Tile} (ht : t ∈ I) (c : Bool) (U V : List Bool) :
    Relation.ReflTransGen (build I).Step (srcLoc c, bval (enc U) (enc V))
      (locQ, bval (enc (U ++ t.1)) (enc (V ++ t.2))) := by
  have key : ∀ j, j < frames t →
      Relation.ReflTransGen (build I).Step (srcLoc c, bval (enc U) (enc V))
        (exitLoc t c j, bval (enc (U ++ t.1.take (j + 1))) (enc (V ++ t.2.take (j + 1)))) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h := frame_run' ht c hj (enc_pos U) (enc_lt_one U) (enc_pos V) (enc_lt_one V)
      rw [pos_zero] at h
      rw [enc_append_take_succ, enc_append_take_succ]
      simpa using h
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [exitLoc_of_lt hj] at h1
      have h2 := frame_run' ht c hj (enc_pos (U ++ t.1.take (j + 1)))
        (enc_lt_one (U ++ t.1.take (j + 1))) (enc_pos (V ++ t.2.take (j + 1)))
        (enc_lt_one (V ++ t.2.take (j + 1)))
      rw [enc_append_take_succ U t.1 (j + 1), enc_append_take_succ V t.2 (j + 1)]
      exact h1.trans h2
  have hm := one_le_frames t
  have h := key (frames t - 1) (by omega)
  rw [exitLoc_of_eq (by omega), Nat.sub_add_cancel hm,
    List.take_of_length_le (length_fst_le_frames t),
    List.take_of_length_le (length_snd_le_frames t)] at h
  exact h

/-- Executing the blocks of a sequence of tiles from `q_+`. -/
theorem tiles_run {I : List Tile} (s : List Tile) (hs : ∀ t ∈ s, t ∈ I) (U V : List Bool) :
    Relation.ReflTransGen (build I).Step (locQ, bval (enc U) (enc V))
      (locQ, bval (enc (U ++ tops s)) (enc (V ++ bots s))) := by
  induction s generalizing U V with
  | nil =>
    simp only [tops_nil, bots_nil, List.append_nil]
    exact Relation.ReflTransGen.refl
  | cons t s ih =>
    have h1 := block_run (hs t (by simp)) true U V
    have h2 := ih (fun t' ht' => hs t' (by simp [ht'])) (U ++ t.1) (V ++ t.2)
    simp only [List.append_assoc] at h2
    simp only [srcLoc, ite_true] at h1
    simpa using h1.trans h2

/-- The initialization reaches `q_∅` with `x = y = 1/2` and `z = 0`. -/
theorem reach_Q0 (I : List Tile) : (build I).Reach (locQ0, bval (1 / 2) (1 / 2)) := by
  have e1 : (⟨locInit, 0, [.sum .z .x .eq 1], [.x, .y], locH⟩ : Edge) ∈ (build I).edges := by
    simp [build, initEdges]
  have e2 : (⟨locH, 0, [.single .z .eq 1], [.z], locQ0⟩ : Edge) ∈ (build I).edges := by
    simp [build, initEdges]
  have s1 := step_along e1 (v := zeroVal) (d := 1 / 2) (by norm_num)
    (by simp [Atom.holds, Rel.eval]; norm_num) rfl
  have s2 := step_along e2 (v := reset (delay zeroVal (1 / 2)) [.x, .y]) (d := 1 / 2)
    (by norm_num) (by simp [Atom.holds, Rel.eval]; norm_num) (v' := bval (1 / 2) (1 / 2))
    (by funext k; cases k <;> simp)
  exact (Relation.ReflTransGen.single s1).tail s2

/-- **Completeness**: if `I` has a solution, a final location of `build I` is reachable. -/
theorem completeness {I : List Tile} (h : PCP I) :
    ∃ ℓ ∈ (build I).final, ∃ v, (build I).Reach (ℓ, v) := by
  obtain ⟨s, hne, hsI, heq⟩ := h
  obtain ⟨t, s', rfl⟩ := List.exists_cons_of_ne_nil hne
  have ht : t ∈ I := hsI t (by simp)
  have h1 := block_run ht false [] []
  simp only [srcLoc, Bool.false_eq_true, ite_false, enc_nil, List.nil_append] at h1
  have h2 := tiles_run s' (fun t' ht' => hsI t' (by simp [ht'])) t.1 t.2
  have hq : (build I).Reach (locQ, bval (enc (tops (t :: s'))) (enc (bots (t :: s')))) := by
    have := Relation.ReflTransGen.trans (Relation.ReflTransGen.trans (reach_Q0 I) h1) h2
    unfold TA.Reach
    simpa using this
  set X := enc (tops (t :: s')) with hX
  have hY : enc (bots (t :: s')) = X := by rw [hX, heq]
  rw [hY] at hq
  have e3 : (⟨locQ, 0, [.single .x .eq 1, .single .y .eq 1], [], locF⟩ : Edge) ∈
      (build I).edges := by
    simp [build, initEdges]
  have s3 := step_along e3 (v := bval X X) (d := 1 - X)
    (by linarith [enc_lt_one (tops (t :: s'))])
    (by simp [Atom.holds, Rel.eval]) rfl
  exact ⟨locF, by simp [build], _, Relation.ReflTransGen.tail hq s3⟩

end

end ThreeClock
