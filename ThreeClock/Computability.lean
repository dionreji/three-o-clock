import ThreeClock.Reduction
import Mathlib.Computability.Reduce
import Mathlib.Data.Fintype.Option
import Mathlib.Basic.Finite.Prod

/-!
# The reduction is computable, hence emptiness is undecidable

We equip clocks, atoms, edges and automata with `Primcodable` structures and prove that
`build` is primitive recursive. Consequently binary PCP many-one reduces to nonemptiness
of three-clock timed automata with additive constraints, already for the restricted class.

The undecidability of the binary Post correspondence problem (Post, 1946) is not part of
Mathlib; the final theorems take it as the explicit hypothesis `¬ ComputablePred PCP`.
-/

namespace ThreeClock

/-! ### Encodings as natural numbers -/

/-- `Clock` is equivalent to `Option Bool`. -/
def clockEquiv : Clock ≃ Option Bool where
  toFun
    | .x => none
    | .y => some false
    | .z => some true
  invFun
    | none => .x
    | some false => .y
    | some true => .z
  left_inv c := by cases c <;> rfl
  right_inv o := by rcases o with _ | ⟨_ | _⟩ <;> rfl

instance : Primcodable Clock := Primcodable.ofEquiv _ clockEquiv

instance : Finite Clock := Finite.of_equiv _ clockEquiv.symm

/-- `Rel` is equivalent to `Option Bool`. -/
def relEquiv : Rel ≃ Option Bool where
  toFun
    | .lt => none
    | .eq => some false
    | .gt => some true
  invFun
    | none => .lt
    | some false => .eq
    | some true => .gt
  left_inv r := by cases r <;> rfl
  right_inv o := by rcases o with _ | ⟨_ | _⟩ <;> rfl

instance : Primcodable Rel := Primcodable.ofEquiv _ relEquiv

/-- `Kind` is equivalent to `Bool`. -/
def kindEquiv : Kind ≃ Bool where
  toFun
    | .U => false
    | .S => true
  invFun
    | false => .U
    | true => .S
  left_inv k := by cases k <;> rfl
  right_inv b := by cases b <;> rfl

instance : Primcodable Kind := Primcodable.ofEquiv _ kindEquiv

instance : Finite Kind := Finite.of_equiv _ kindEquiv.symm

/-- Atoms as a sum of products. -/
def atomEquiv :
    Atom ≃ (Clock × Rel × ℕ) ⊕ ((Clock × Clock × Rel × ℕ) ⊕ (Clock × Clock × Rel × ℕ)) where
  toFun
    | .single c r n => .inl (c, r, n)
    | .diff c d r n => .inr (.inl (c, d, r, n))
    | .sum c d r n => .inr (.inr (c, d, r, n))
  invFun
    | .inl (c, r, n) => .single c r n
    | .inr (.inl (c, d, r, n)) => .diff c d r n
    | .inr (.inr (c, d, r, n)) => .sum c d r n
  left_inv a := by cases a <;> rfl
  right_inv s := by rcases s with ⟨c, r, n⟩ | ⟨c, d, r, n⟩ | ⟨c, d, r, n⟩ <;> rfl

instance : Primcodable Atom := Primcodable.ofEquiv _ atomEquiv

/-- Edges as tuples. -/
def edgeEquiv : Edge ≃ ℕ × ℕ × List Atom × List Clock × ℕ where
  toFun e := (e.src, e.label, e.guard, e.resets, e.dst)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Edge := Primcodable.ofEquiv _ edgeEquiv

/-- Automata as tuples. -/
def taEquiv : TA ≃ ℕ × List Edge × List ℕ where
  toFun A := (A.init, A.edges, A.final)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable TA := Primcodable.ofEquiv _ taEquiv

/-! ### `build` is primitive recursive -/

theorem primrec_events : Primrec events := Primrec.dom_finite _

theorem primrec₂_atom : Primrec₂ Kind.atom := Primrec.dom_finite _

theorem primrec_frames : Primrec frames :=
  Primrec.nat_max.comp (Primrec.const 1)
    (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))

theorem primrec_inner :
    Primrec (fun p : Tile × Bool × ℕ × ℕ × ℕ =>
      inner p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold inner
  exact Primrec.nat_add.comp (Primrec.const 5)
    (Primrec₂.natPair.comp
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
        ((Primrec.dom_bool Bool.toNat).comp (Primrec.fst.comp Primrec.snd)))
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))

theorem primrec_pos :
    Primrec (fun p : Tile × Bool × ℕ × ℕ × ℕ => pos p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold pos
  refine Primrec.ite ?_ ((Primrec.dom_bool srcLoc).comp (Primrec.fst.comp Primrec.snd))
    primrec_inner
  exact PrimrecPred.and
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))
    (PrimrecPred.and
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 0))
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const 0)))

theorem primrec_exitLoc : Primrec (fun p : Tile × Bool × ℕ => exitLoc p.1 p.2.1 p.2.2) := by
  unfold exitLoc
  refine Primrec.ite
    (Primrec.eq.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))
      (primrec_frames.comp Primrec.fst))
    (Primrec.const _) ?_
  exact (primrec_inner.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)).pair
      ((Primrec.const 0).pair (Primrec.const 0)))))).of_eq fun _ => rfl

section Frame

variable {σ : Type} [Primcodable σ] {T : σ → Tile} {C : σ → Bool} {J A B : σ → ℕ}

theorem primrec_pos_comp (hT : Primrec T) (hC : Primrec C) (hJ : Primrec J) (hA : Primrec A)
    (hB : Primrec B) : Primrec fun q => pos (T q) (C q) (J q) (A q) (B q) :=
  (primrec_pos.comp (hT.pair (hC.pair (hJ.pair (hA.pair hB))))).of_eq fun _ => rfl

theorem primrec_events_fst (hT : Primrec T) (hJ : Primrec J) :
    Primrec fun q => events (T q).1[J q]? :=
  (primrec_events.comp (Primrec.list_getElem?.comp (Primrec.fst.comp hT) hJ)).of_eq
    fun _ => rfl

theorem primrec_events_snd (hT : Primrec T) (hJ : Primrec J) :
    Primrec fun q => events (T q).2[J q]? :=
  (primrec_events.comp (Primrec.list_getElem?.comp (Primrec.snd.comp hT) hJ)).of_eq
    fun _ => rfl

theorem primrec_xEdge_comp (hT : Primrec T) (hC : Primrec C) (hJ : Primrec J) (hA : Primrec A)
    (hB : Primrec B) : Primrec fun q => xEdge (T q) (C q) (J q) (A q) (B q) := by
  have hatom : Primrec fun q => ((events (T q).1[J q]?).getD (A q) .U).atom .x :=
    (primrec₂_atom.comp ((Primrec.list_getD _).comp (primrec_events_fst hT hJ) hA)
      (Primrec.const _)).of_eq fun _ => rfl
  refine (Primrec.of_equiv_iff edgeEquiv).1 ?_
  exact ((primrec_pos_comp hT hC hJ hA hB).pair ((Primrec.const 0).pair
    ((Primrec.list_cons.comp hatom (Primrec.const [])).pair ((Primrec.const [Clock.x]).pair
      (primrec_pos_comp hT hC hJ (Primrec.nat_add.comp hA (Primrec.const 1)) hB))))).of_eq
    fun q => rfl

theorem primrec_yEdge_comp (hT : Primrec T) (hC : Primrec C) (hJ : Primrec J) (hA : Primrec A)
    (hB : Primrec B) : Primrec fun q => yEdge (T q) (C q) (J q) (A q) (B q) := by
  have hatom : Primrec fun q => ((events (T q).2[J q]?).getD (B q) .U).atom .y :=
    (primrec₂_atom.comp ((Primrec.list_getD _).comp (primrec_events_snd hT hJ) hB)
      (Primrec.const _)).of_eq fun _ => rfl
  refine (Primrec.of_equiv_iff edgeEquiv).1 ?_
  exact ((primrec_pos_comp hT hC hJ hA hB).pair ((Primrec.const 0).pair
    ((Primrec.list_cons.comp hatom (Primrec.const [])).pair ((Primrec.const [Clock.y]).pair
      (primrec_pos_comp hT hC hJ hA (Primrec.nat_add.comp hB (Primrec.const 1))))))).of_eq
    fun q => rfl

theorem primrec_closeEdge_comp (hT : Primrec T) (hC : Primrec C) (hJ : Primrec J) :
    Primrec fun q => closeEdge (T q) (C q) (J q) := by
  have hexit : Primrec fun q => exitLoc (T q) (C q) (J q) :=
    (primrec_exitLoc.comp (hT.pair (hC.pair hJ))).of_eq fun _ => rfl
  refine (Primrec.of_equiv_iff edgeEquiv).1 ?_
  exact ((primrec_pos_comp hT hC hJ (Primrec.list_length.comp (primrec_events_fst hT hJ))
    (Primrec.list_length.comp (primrec_events_snd hT hJ))).pair ((Primrec.const 0).pair
      ((Primrec.const [Atom.single .z .eq 1]).pair ((Primrec.const [Clock.z]).pair
        hexit)))).of_eq fun q => rfl

end Frame

theorem primrec_frameEdges :
    Primrec (fun p : Tile × Bool × ℕ => frameEdges p.1 p.2.1 p.2.2) := by
  -- projections out of `((p, a), b)`
  have pT : Primrec fun q : ((Tile × Bool × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have pC : Primrec fun q : ((Tile × Bool × ℕ) × ℕ) × ℕ => q.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have pJ : Primrec fun q : ((Tile × Bool × ℕ) × ℕ) × ℕ => q.1.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have pA : Primrec fun q : ((Tile × Bool × ℕ) × ℕ) × ℕ => q.1.2 :=
    Primrec.snd.comp Primrec.fst
  have pB : Primrec fun q : ((Tile × Bool × ℕ) × ℕ) × ℕ => q.2 := Primrec.snd
  -- projections out of `(p, a)`
  have rT : Primrec fun q : (Tile × Bool × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have rJ : Primrec fun q : (Tile × Bool × ℕ) × ℕ => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  -- projections out of `p`
  have sT : Primrec fun p : Tile × Bool × ℕ => p.1 := Primrec.fst
  have sC : Primrec fun p : Tile × Bool × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have sJ : Primrec fun p : Tile × Bool × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have hx : Primrec fun p : Tile × Bool × ℕ =>
      (List.range (events p.1.1[p.2.2]?).length).flatMap fun a =>
        (List.range ((events p.1.2[p.2.2]?).length + 1)).map fun b =>
          xEdge p.1 p.2.1 p.2.2 a b :=
    Primrec.list_flatMap (Primrec.list_range.comp
        (Primrec.list_length.comp (primrec_events_fst sT sJ)))
      (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp
          (Primrec.list_length.comp (primrec_events_snd rT rJ)) (Primrec.const 1)))
        (primrec_xEdge_comp pT pC pJ pA pB))
  have hy : Primrec fun p : Tile × Bool × ℕ =>
      (List.range ((events p.1.1[p.2.2]?).length + 1)).flatMap fun a =>
        (List.range (events p.1.2[p.2.2]?).length).map fun b =>
          yEdge p.1 p.2.1 p.2.2 a b :=
    Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_add.comp
        (Primrec.list_length.comp (primrec_events_fst sT sJ)) (Primrec.const 1)))
      (Primrec.list_map (Primrec.list_range.comp
          (Primrec.list_length.comp (primrec_events_snd rT rJ)))
        (primrec_yEdge_comp pT pC pJ pA pB))
  have hc : Primrec fun p : Tile × Bool × ℕ => [closeEdge p.1 p.2.1 p.2.2] :=
    Primrec.list_cons.comp (primrec_closeEdge_comp sT sC sJ) (Primrec.const [])
  exact (Primrec.list_append.comp (Primrec.list_append.comp hx hy) hc).of_eq fun p => rfl

theorem primrec_tileEdges : Primrec tileEdges := by
  have h : Primrec fun t : Tile =>
      [false, true].flatMap fun c => (List.range (frames t)).flatMap fun j => frameEdges t c j :=
    Primrec.list_flatMap (Primrec.const _)
      (Primrec.list_flatMap (Primrec.list_range.comp (primrec_frames.comp Primrec.fst))
        (primrec_frameEdges.comp ((Primrec.fst.comp Primrec.fst).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))))
  exact h.of_eq fun t => rfl

/-- **The reduction is primitive recursive.** -/
theorem primrec_build : Primrec build := by
  have hT : Primrec₂ fun (_ : List Tile) (t : Tile) => tileEdges t :=
    primrec_tileEdges.comp Primrec.snd
  have hE : Primrec fun I : List Tile => initEdges ++ I.flatMap tileEdges :=
    (Primrec.list_append.comp (Primrec.const initEdges) (Primrec.list_flatMap Primrec.id hT)).of_eq
      fun _ => rfl
  refine (Primrec.of_equiv_iff taEquiv).1 ?_
  exact ((Primrec.const locInit).pair (hE.pair (Primrec.const [locF]))).of_eq fun I => rfl

theorem computable_build : Computable build := primrec_build.to_comp

/-! ### Undecidability -/

/-- Binary PCP many-one reduces to nonemptiness of three-clock timed automata with additive
clock constraints. -/
theorem pcp_manyOneReducible : PCP ≤₀ fun A : TA => ¬ A.LangEmpty :=
  ⟨build, computable_build, pcp_iff_not_langEmpty⟩

/-- **Emptiness is undecidable** for three-clock timed automata with additive clock
constraints, given the undecidability of binary PCP. -/
theorem langEmpty_undecidable (hPost : ¬ ComputablePred PCP) :
    ¬ ComputablePred TA.LangEmpty :=
  fun h => hPost (ComputablePred.computable_of_manyOneReducible pcp_manyOneReducible h.not)

/-- **Main theorem.** Given the undecidability of binary PCP, no computable procedure decides
emptiness even on the restricted class: three clocks, zero resets, a one-letter alphabet, and
guards that are conjunctions of `x = 1`, `y = 1`, `z = 1`, `z + x = 1`, `z + y = 1`. -/
theorem restricted_langEmpty_undecidable (hPost : ¬ ComputablePred PCP) :
    ¬ ∃ f : TA → Bool, Computable f ∧ ∀ A : TA, A.Restricted → (f A = true ↔ A.LangEmpty) := by
  rintro ⟨f, hf, hcorrect⟩
  apply hPost
  refine ComputablePred.computable_iff.2
    ⟨fun I => !f (build I), Primrec.not.to_comp.comp (hf.comp computable_build), ?_⟩
  funext I
  apply propext
  rw [pcp_iff_not_langEmpty, ← hcorrect _ (build_restricted I)]
  cases h : f (build I) <;> simp [h]

end ThreeClock
