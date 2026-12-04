import ThreeClock.PCP

/-!
# Storing a binary word in a real number

`enc` is the encoding `E` of the paper: `E ε = 1/2` and `E (w b) = B_b (E w)`, where
`B₀ r = r / 2` and `B₁ r = (1 + r) / 2`. It takes values in `(0, 1)` and is injective.
-/

namespace ThreeClock

noncomputable section

/-- Appending a bit: `B₀ r = r / 2` and `B₁ r = (1 + r) / 2`. -/
def bitStep (r : ℝ) (b : Bool) : ℝ := if b then (1 + r) / 2 else r / 2

/-- The encoding of the reversal of a word. -/
def encRev : List Bool → ℝ
  | [] => 1 / 2
  | b :: l => bitStep (encRev l) b

/-- The encoding `E` of a binary word. -/
def enc (w : List Bool) : ℝ := encRev w.reverse

@[simp] theorem enc_nil : enc [] = 1 / 2 := rfl

theorem enc_concat (w : List Bool) (b : Bool) : enc (w ++ [b]) = bitStep (enc w) b := by
  simp [enc, encRev]

theorem encRev_mem : ∀ l : List Bool, 0 < encRev l ∧ encRev l < 1
  | [] => by norm_num [encRev]
  | b :: l => by
    obtain ⟨h0, h1⟩ := encRev_mem l
    cases b <;> simp only [encRev, bitStep, Bool.false_eq_true, ite_false, ite_true] <;>
      constructor <;> linarith

theorem enc_pos (w : List Bool) : 0 < enc w := (encRev_mem _).1

theorem enc_lt_one (w : List Bool) : enc w < 1 := (encRev_mem _).2

theorem encRev_injective : Function.Injective encRev := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b l =>
      exfalso
      obtain ⟨h0, h1⟩ := encRev_mem l
      have h' : (1 : ℝ) / 2 = bitStep (encRev l) b := h
      cases b <;>
        simp only [bitStep, Bool.false_eq_true, ite_false, ite_true] at h' <;> linarith
  | cons b₁ l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      exfalso
      obtain ⟨h0, h1⟩ := encRev_mem l₁
      have h' : bitStep (encRev l₁) b₁ = 1 / 2 := h
      cases b₁ <;>
        simp only [bitStep, Bool.false_eq_true, ite_false, ite_true] at h' <;> linarith
    | cons b₂ l₂ =>
      obtain ⟨p₁, q₁⟩ := encRev_mem l₁
      obtain ⟨p₂, q₂⟩ := encRev_mem l₂
      have h' : bitStep (encRev l₁) b₁ = bitStep (encRev l₂) b₂ := h
      cases b₁ <;> cases b₂ <;>
        simp only [bitStep, Bool.false_eq_true, ite_false, ite_true] at h' <;>
        first
        | linarith
        | rw [ih (show encRev l₁ = encRev l₂ by linarith)]

/-- **The encoding is injective** (Lemma 2 of the paper). -/
theorem enc_injective : Function.Injective enc := fun _ _ h =>
  List.reverse_injective (encRev_injective h)

/-- The effect of a frame command on a stored value: `none` holds, `some b` appends `b`. -/
def upd : Option Bool → ℝ → ℝ
  | none, r => r
  | some b, r => bitStep r b

theorem enc_append_take_succ (W u : List Bool) (j : ℕ) :
    enc (W ++ u.take (j + 1)) = upd u[j]? (enc (W ++ u.take j)) := by
  rw [List.take_add_one]
  rcases u[j]? with _ | b
  · simp [upd]
  · simp only [Option.toList_some, ← List.append_assoc, enc_concat, upd]

end

end ThreeClock
