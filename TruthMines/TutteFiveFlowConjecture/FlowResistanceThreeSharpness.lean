import TruthMines.TutteFiveFlowConjecture.FlowResistanceThreeWeakOddness
import TruthMines.TutteFiveFlowConjecture.CubicPetersenRingOddness
import TruthMines.TutteFiveFlowConjecture.SnarkWeakOddnessExact

/-!
# Bidirectional Sharpness of the `r_f(G) ≤ 3 → ω'(G) ≤ 4 ∨ ω(G) ≤ 6` Cubic Dichotomy

Constructs `threeDisjointPetersen` (a `3`-component bridgeless loopless cubic witness consisting of
three disjoint copies of `petersenGraph` on `Fin 3 × Fin 10` and `Fin 3 × Fin 15`) and proves
`flowResistance = 3`, `weakOddness = 6`, and `oddness = 6` alongside `IsLooplessCubic`,
`IsBridgeless`, and `HasNowhereZeroIntFlow threeDisjointPetersen 5`. Combined with the connected
strict-snark family `flowSnark (max B 7)` (`r_f = 3, ω' = 4, ω ≥ max B 7 > 6`), this establishes
both exact optimality of the constant `4` on connected strict snarks (`ω' = 4` while `ω → ∞`) and
strict realization of the second disjunct (`ω' = ω = 6 > 4`) across the connectivity-free domain of
`flowResistance_le_three_weakOddness_le_four_or_oddness_le_six`.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-- Three disjoint copies of `petersenGraph` on `Fin 3 × Fin 10` and `Fin 3 × Fin 15`. -/
def threeDisjointPetersen : OrientedGraph (Fin 3 × Fin 10) (Fin 3 × Fin 15) where
  src p := (p.1, petersenSrc p.2)
  dst p := (p.1, petersenDst p.2)

private lemma zmod1_eq_zero (j : ZMod (0 + 1)) : j = 0 := by
  fin_cases j; rfl

private lemma cubicPetersenRing_zero_src (e : Fin 15) :
    (cubicPetersenRing 0).src (0, e) = (0, petersenGraph.src e) := rfl

private lemma cubicPetersenRing_zero_dst (e : Fin 15) :
    (cubicPetersenRing 0).dst (0, e) = (0, petersenGraph.dst e) := by
  dsimp [cubicPetersenRing, petersenGraph]
  by_cases he7 : e = 7
  · subst he7; rfl
  · simp [he7]

lemma isBridgeless_petersenGraph : IsBridgeless petersenGraph := by
  intro S e₀ hcr
  let S₀ : Finset (ZMod (0 + 1) × Fin 10) := S.image (fun v => (0, v))
  have hmem : ∀ v : Fin 10, (0, v) ∈ S₀ ↔ v ∈ S := by
    intro v; simp [S₀]
  have hcr₀ : CrossesCut (cubicPetersenRing 0) S₀ (0, e₀) := by
    dsimp [CrossesCut] at hcr ⊢
    rw [cubicPetersenRing_zero_dst]
    dsimp [cubicPetersenRing, petersenGraph] at hcr ⊢
    rw [hmem, hmem]
    exact hcr
  rcases isBridgeless_cubicPetersenRing 0 S₀ (0, e₀) hcr₀ with ⟨⟨j', e'⟩, hne, hcr'⟩
  have hj' : j' = 0 := zmod1_eq_zero j'
  subst hj'
  refine ⟨e', fun h => hne (congrArg (Prod.mk 0) h), ?_⟩
  dsimp [CrossesCut] at hcr' ⊢
  rw [cubicPetersenRing_zero_dst] at hcr'
  dsimp [cubicPetersenRing, petersenGraph] at hcr' ⊢
  rw [hmem, hmem] at hcr'
  exact hcr'

lemma hasNowhereZeroIntFlow_five_petersenGraph :
    HasNowhereZeroIntFlow petersenGraph 5 := by
  rcases hasNowhereZeroIntFlow_five_cubicPetersenRing 0 with ⟨F, hcirc, hbnd⟩
  refine ⟨fun e => F (0, e), ?_, fun e => hbnd (0, e)⟩
  intro v
  have hv := hcirc (0, v)
  have hd :
      Finset.univ.filter (fun p : ZMod (0 + 1) × Fin 15 => (cubicPetersenRing 0).dst p = (0, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = v)).image (fun e => ((0 : ZMod (0 + 1)), e)) := by
    ext ⟨j, e⟩
    rw [zmod1_eq_zero j]
    simp [cubicPetersenRing_zero_dst]
  have hs :
      Finset.univ.filter (fun p : ZMod (0 + 1) × Fin 15 => (cubicPetersenRing 0).src p = (0, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = v)).image (fun e => ((0 : ZMod (0 + 1)), e)) := by
    ext ⟨j, e⟩
    rw [zmod1_eq_zero j]
    simp [cubicPetersenRing_zero_src]
  have hinj : Function.Injective (fun e : Fin 15 => ((0 : ZMod (0 + 1)), e)) :=
    fun _ _ h => (Prod.mk.inj h).2
  rw [hd, hs, Finset.sum_image (fun _ _ _ _ h => hinj h),
    Finset.sum_image (fun _ _ _ _ h => hinj h)] at hv
  exact hv

/-- Every even factor of `petersenGraph` has at least `2` odd connected components. -/
theorem two_le_oddComponentCount_petersenGraph_of_isEvenFactor
    {F₀ : Finset (Fin 15)} (hEven : IsEvenFactor petersenGraph F₀) :
    2 ≤ oddComponentCount petersenGraph F₀ := by
  have hev := even_oddComponentCount_of_isLooplessCubic isLooplessCubic_petersenGraph F₀
  have hpos : 1 ≤ oddComponentCount petersenGraph F₀ := by
    by_cases hex0 : ∃ v : Fin 10, (incidentEdges petersenGraph v ∩ F₀).card = 0
    · rcases hex0 with ⟨v, hv0⟩
      have hsing : compOf petersenGraph F₀ v = {v} := by
        have hemp := Finset.card_eq_zero.mp hv0
        ext w
        rw [mem_compOf_iff, Finset.mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
        cases h using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | @head _ z hadj _ =>
          rcases hadj with ⟨e, heF, ⟨hs, _⟩ | ⟨_, hd⟩⟩
          · exact False.elim (Finset.notMem_empty e (hemp ▸ Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hs⟩, heF⟩))
          · exact False.elim (Finset.notMem_empty e (hemp ▸ Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hd⟩, heF⟩))
      have hodd_v : Odd (compOf petersenGraph F₀ v).card := by rw [hsing]; exact ⟨0, rfl⟩
      have hmem : compOf petersenGraph F₀ v ∈
          (factorComponents petersenGraph F₀).filter (fun C => Odd C.card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), hodd_v⟩
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    · have h2 : IsTwoFactor petersenGraph F₀ := by
        intro v
        rcases hEven v with h0 | h2v
        · exact False.elim (hex0 ⟨v, h0⟩)
        · exact h2v
      let Fr : Finset (ZMod (0 + 1) × Fin 15) := F₀.image (fun e => (0, e))
      have hinc_eq : ∀ v : Fin 10,
          incidentEdges (cubicPetersenRing 0) (0, v) =
          (incidentEdges petersenGraph v).image (fun e => ((0 : ZMod (0 + 1)), e)) := by
        intro v
        ext ⟨j, e⟩
        rw [zmod1_eq_zero j]
        simp [incidentEdges, cubicPetersenRing_zero_dst, cubicPetersenRing_zero_src]
      have hinj_e : Function.Injective (fun e : Fin 15 => ((0 : ZMod (0 + 1)), e)) :=
        fun _ _ h => (Prod.mk.inj h).2
      have hFr_two : IsTwoFactor (cubicPetersenRing 0) Fr := by
        rintro ⟨j, v⟩
        rw [zmod1_eq_zero j]
        have hinter : incidentEdges (cubicPetersenRing 0) (0, v) ∩ Fr =
            (incidentEdges petersenGraph v ∩ F₀).image (fun e => ((0 : ZMod (0 + 1)), e)) := by
          rw [hinc_eq v]
          ext ⟨j', e⟩
          rw [zmod1_eq_zero j']
          simp [Fr]
        rw [hinter, Finset.card_image_of_injective _ hinj_e, h2 v]
      have hcomp_eq : ∀ v : Fin 10,
          compOf (cubicPetersenRing 0) Fr (0, v) =
          (compOf petersenGraph F₀ v).image (fun w => ((0 : ZMod (0 + 1)), w)) := by
        intro v
        ext ⟨j, w⟩
        rw [zmod1_eq_zero j]
        simp only [mem_compOf_iff, Finset.mem_image, Prod.mk.injEq, true_and, exists_eq_right]
        constructor
        · intro h
          have hind : ∀ {x y : ZMod (0 + 1) × Fin 10},
              Relation.ReflTransGen (AdjIn (cubicPetersenRing 0) Fr) x y →
              Relation.ReflTransGen (AdjIn petersenGraph F₀) x.2 y.2 := by
            intro x y hxy
            induction hxy with
            | refl => exact .refl
            | @tail a b _ hab ih =>
              rcases hab with ⟨⟨j', e⟩, heFr, hdir⟩
              rw [zmod1_eq_zero j'] at hdir
              have heF₀ : e ∈ F₀ := by
                rcases Finset.mem_image.mp heFr with ⟨e', he', heq⟩
                exact (Prod.mk.inj heq).2 ▸ he'
              have hdst_eq : ((cubicPetersenRing 0).dst (0, e)).2 = petersenGraph.dst e := by
                rw [cubicPetersenRing_zero_dst]
              rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ih.tail ⟨e, heF₀, Or.inl ⟨rfl, hdst_eq.symm⟩⟩
              · exact ih.tail ⟨e, heF₀, Or.inr ⟨rfl, hdst_eq.symm⟩⟩
          exact hind h
        · intro h
          induction h with
          | refl => exact .refl
          | @tail a b _ hab ih =>
            rcases hab with ⟨e, heF₀, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ih.tail ⟨(0, e), Finset.mem_image_of_mem _ heF₀,
                Or.inl ⟨rfl, cubicPetersenRing_zero_dst e⟩⟩
            · exact ih.tail ⟨(0, e), Finset.mem_image_of_mem _ heF₀,
                Or.inr ⟨rfl, cubicPetersenRing_zero_dst e⟩⟩
      by_contra hlt1
      have hzero : oddComponentCount petersenGraph F₀ = 0 := by omega
      have hFr_zero : oddComponentCount (cubicPetersenRing 0) Fr = 0 := by
        change ((factorComponents (cubicPetersenRing 0) Fr).filter (fun C => Odd C.card)).card = 0
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro C hC
        rcases Finset.mem_filter.mp hC with ⟨hC_fc, hC_odd⟩
        rcases Finset.mem_image.mp hC_fc with ⟨⟨j, v⟩, _, rfl⟩
        rw [zmod1_eq_zero j] at hC_odd
        have hinj_v : Function.Injective (fun w : Fin 10 => ((0 : ZMod (0 + 1)), w)) :=
          fun _ _ h => (Prod.mk.inj h).2
        rw [hcomp_eq v, Finset.card_image_of_injective _ hinj_v] at hC_odd
        have hmem₀ : compOf petersenGraph F₀ v ∈
            (factorComponents petersenGraph F₀).filter (fun C => Odd C.card) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), hC_odd⟩
        have hpos₀ : 0 < oddComponentCount petersenGraph F₀ := Finset.card_pos.mpr ⟨_, hmem₀⟩
        omega
      have hodd_le0 : oddness (cubicPetersenRing 0) ≤ 0 :=
        oddness_le_of_hasOddnessLe ⟨Fr, hFr_two, hFr_zero.le⟩
      have hodd_ge1 : 1 ≤ oddness (cubicPetersenRing 0) := oddness_cubicPetersenRing_ge 0
      omega
  rcases hev with ⟨k, hk⟩
  omega

private lemma incidentEdges_threeDisjointPetersen (i : Fin 3) (v : Fin 10) :
    incidentEdges threeDisjointPetersen (i, v) =
      (incidentEdges petersenGraph v).image (fun e => (i, e)) := by
  ext ⟨j, e⟩
  simp only [incidentEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    threeDisjointPetersen, petersenGraph, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, hd⟩ | ⟨rfl, hs⟩)
    · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hd⟩, rfl, rfl⟩
    · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hs⟩, rfl, rfl⟩
  · rintro ⟨e', he', hj, rfl⟩
    subst hj
    rcases (Finset.mem_filter.mp he').2 with hd | hs
    · exact Or.inl ⟨rfl, hd⟩
    · exact Or.inr ⟨rfl, hs⟩

lemma isLooplessCubic_threeDisjointPetersen : IsLooplessCubic threeDisjointPetersen := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, e⟩ h
    exact isLoopless_petersenGraph e (Prod.mk.inj h).2
  · rintro ⟨i, v⟩
    rcases isLooplessCubic_petersenGraph.2 v with ⟨e₁, e₂, e₃, h12, h13, h23, heq⟩
    refine ⟨(i, e₁), (i, e₂), (i, e₃),
      fun h => h12 (Prod.mk.inj h).2,
      fun h => h13 (Prod.mk.inj h).2,
      fun h => h23 (Prod.mk.inj h).2, ?_⟩
    change incidentEdges threeDisjointPetersen (i, v) = _
    change incidentEdges petersenGraph v = _ at heq
    rw [incidentEdges_threeDisjointPetersen, heq]
    simp

lemma isBridgeless_threeDisjointPetersen : IsBridgeless threeDisjointPetersen := by
  rintro S ⟨i, e₀⟩ hcr
  let Si : Finset (Fin 10) := Finset.univ.filter (fun v => (i, v) ∈ S)
  have hcr_i : CrossesCut petersenGraph Si e₀ := by
    dsimp [CrossesCut, threeDisjointPetersen, petersenGraph] at hcr ⊢
    simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hcr
  rcases isBridgeless_petersenGraph Si e₀ hcr_i with ⟨e', hne, hcr'⟩
  refine ⟨(i, e'), fun h => hne (Prod.mk.inj h).2, ?_⟩
  dsimp [CrossesCut, threeDisjointPetersen, petersenGraph] at hcr' ⊢
  simp only [Si, Finset.mem_filter, Finset.mem_univ, true_and] at hcr'
  exact hcr'

lemma hasNowhereZeroIntFlow_five_threeDisjointPetersen :
    HasNowhereZeroIntFlow threeDisjointPetersen 5 := by
  rcases hasNowhereZeroIntFlow_five_petersenGraph with ⟨F₀, hcirc₀, hbnd₀⟩
  refine ⟨fun p => F₀ p.2, ?_, fun p => hbnd₀ p.2⟩
  rintro ⟨i, v⟩
  have hd :
      Finset.univ.filter (fun p : Fin 3 × Fin 15 => threeDisjointPetersen.dst p = (i, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = v)).image (fun e => (i, e)) := by
    ext ⟨j, e⟩
    simp [threeDisjointPetersen, petersenGraph, eq_comm, and_comm]
  have hs :
      Finset.univ.filter (fun p : Fin 3 × Fin 15 => threeDisjointPetersen.src p = (i, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = v)).image (fun e => (i, e)) := by
    ext ⟨j, e⟩
    simp [threeDisjointPetersen, petersenGraph, eq_comm, and_comm]
  have hinj : Function.Injective (fun e : Fin 15 => (i, e)) := fun _ _ h => (Prod.mk.inj h).2
  rw [hd, hs, Finset.sum_image (fun _ _ _ _ h => hinj h),
    Finset.sum_image (fun _ _ _ _ h => hinj h)]
  exact hcirc₀ v

theorem flowResistance_threeDisjointPetersen_eq :
    flowResistance threeDisjointPetersen = 3 := by
  have hinj : ∀ i : Fin 3, Function.Injective (fun e : Fin 15 => (i, e)) :=
    fun i _ _ h => (Prod.mk.inj h).2
  have hd_eq : ∀ (i : Fin 3) (v : Fin 10),
      Finset.univ.filter (fun p : Fin 3 × Fin 15 => threeDisjointPetersen.dst p = (i, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = v)).image (fun e => (i, e)) := by
    intro i v; ext ⟨j, e⟩
    simp [threeDisjointPetersen, petersenGraph, eq_comm, and_comm]
  have hs_eq : ∀ (i : Fin 3) (v : Fin 10),
      Finset.univ.filter (fun p : Fin 3 × Fin 15 => threeDisjointPetersen.src p = (i, v)) =
      (Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = v)).image (fun e => (i, e)) := by
    intro i v; ext ⟨j, e⟩
    simp [threeDisjointPetersen, petersenGraph, eq_comm, and_comm]
  apply le_antisymm
  · apply (flowResistance_le_iff threeDisjointPetersen 3).mpr
    refine ⟨fun p => petersenOneZeroFlow p.2, ⟨?_, fun p => isIntFourFlow_petersenOneZeroFlow.2 p.2⟩, ?_⟩
    · rintro ⟨i, v⟩
      rw [hd_eq, hs_eq, Finset.sum_image (fun _ _ _ _ h => hinj i h),
        Finset.sum_image (fun _ _ _ _ h => hinj i h)]
      exact isIntFourFlow_petersenOneZeroFlow.1 v
    · decide
  · by_contra hlt
    have hle : HasFlowResistanceLe threeDisjointPetersen (flowResistance threeDisjointPetersen) :=
      (flowResistance_le_iff _ _).mp le_rfl
    rcases hle with ⟨f, hf, hZf⟩
    have hproj : ∀ i : Fin 3, IsIntFourFlow petersenGraph (fun e => f (i, e)) := by
      intro i
      refine ⟨fun v => ?_, fun e => hf.2 (i, e)⟩
      have hv := hf.1 (i, v)
      rw [hd_eq, hs_eq, Finset.sum_image (fun _ _ _ _ h => hinj i h),
        Finset.sum_image (fun _ _ _ _ h => hinj i h)] at hv
      exact hv
    have hsum : (zeroEdges f).card =
        ∑ i : Fin 3, (zeroEdges (fun e => f (i, e))).card := by
      have hbi : zeroEdges f =
          Finset.univ.biUnion (fun i : Fin 3 => (zeroEdges (fun e => f (i, e))).image (fun e => (i, e))) := by
        ext ⟨i, e⟩
        simp [zeroEdges]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ (hinj i)
      · intro i _ j _ hij
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hij (Prod.mk.inj heq).1.symm
    have hge3 : 3 ≤ ∑ i : Fin 3, (zeroEdges (fun e => f (i, e))).card := by
      calc
        3 = ∑ _i : Fin 3, 1 := by decide
        _ ≤ ∑ i : Fin 3, (zeroEdges (fun e => f (i, e))).card :=
          Finset.sum_le_sum fun i _ => one_le_card_zeroEdges_petersenGraph (hproj i)
    omega

private lemma six_le_oddComponentCount_threeDisjointPetersen
    {F : Finset (Fin 3 × Fin 15)} (hEven : IsEvenFactor threeDisjointPetersen F) :
    6 ≤ oddComponentCount threeDisjointPetersen F := by
  let Fi (i : Fin 3) : Finset (Fin 15) := Finset.univ.filter (fun e => (i, e) ∈ F)
  have hFi_even : ∀ i : Fin 3, IsEvenFactor petersenGraph (Fi i) := by
    intro i v
    have hinj : Function.Injective (fun e : Fin 15 => (i, e)) := fun _ _ h => (Prod.mk.inj h).2
    have hinter : incidentEdges threeDisjointPetersen (i, v) ∩ F =
        (incidentEdges petersenGraph v ∩ Fi i).image (fun e => (i, e)) := by
      rw [incidentEdges_threeDisjointPetersen]
      ext ⟨j, e⟩
      simp only [Finset.mem_inter, Finset.mem_image, Prod.mk.injEq, Fi,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨e', he', rfl, rfl⟩, hF⟩
        exact ⟨e', ⟨he', hF⟩, rfl, rfl⟩
      · rintro ⟨e', ⟨he', hF⟩, rfl, rfl⟩
        exact ⟨⟨e', he', rfl, rfl⟩, hF⟩
    have hc := hEven (i, v)
    rw [hinter, Finset.card_image_of_injective _ hinj] at hc
    exact hc
  have hcomp_proj : ∀ (i : Fin 3) (v : Fin 10),
      compOf threeDisjointPetersen F (i, v) =
      (compOf petersenGraph (Fi i) v).image (fun w => (i, w)) := by
    intro i v
    ext ⟨j, w⟩
    simp only [mem_compOf_iff, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have hind : ∀ {x y : Fin 3 × Fin 10},
          Relation.ReflTransGen (AdjIn threeDisjointPetersen F) x y →
          y.1 = x.1 ∧ Relation.ReflTransGen (AdjIn petersenGraph (Fi x.1)) x.2 y.2 := by
        intro x y hxy
        induction hxy with
        | refl => exact ⟨rfl, .refl⟩
        | @tail a b _ hab ih =>
          rcases ih with ⟨ha1, hpath⟩
          rcases hab with ⟨⟨k, e⟩, hkF, ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩⟩
          · dsimp [threeDisjointPetersen] at hsrc hdst
            rcases Prod.mk.inj hsrc with ⟨hk_a, hs_e⟩
            rcases Prod.mk.inj hdst with ⟨hk_b, hd_e⟩
            have hkx : k = x.1 := hk_a.trans ha1
            have he_Fi : e ∈ Fi x.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hkx ▸ hkF⟩
            exact ⟨hk_b.symm.trans hkx, hpath.tail ⟨e, he_Fi, Or.inl ⟨hs_e, hd_e⟩⟩⟩
          · dsimp [threeDisjointPetersen] at hsrc hdst
            rcases Prod.mk.inj hsrc with ⟨hk_b, hs_e⟩
            rcases Prod.mk.inj hdst with ⟨hk_a, hd_e⟩
            have hkx : k = x.1 := hk_a.trans ha1
            have he_Fi : e ∈ Fi x.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hkx ▸ hkF⟩
            exact ⟨hk_b.symm.trans hkx, hpath.tail ⟨e, he_Fi, Or.inr ⟨hs_e, hd_e⟩⟩⟩
      rcases hind h with ⟨hj, hp⟩
      exact ⟨w, hp, hj.symm, rfl⟩
    · rintro ⟨w', hp, rfl, rfl⟩
      induction hp with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        rcases hab with ⟨e, he_Fi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ih.tail ⟨(i, e), (Finset.mem_filter.mp he_Fi).2, Or.inl ⟨rfl, rfl⟩⟩
        · exact ih.tail ⟨(i, e), (Finset.mem_filter.mp he_Fi).2, Or.inr ⟨rfl, rfl⟩⟩
  have hex2 : ∀ i : Fin 3,
      ∃ u₁ u₂ : Fin 10,
        Odd (compOf petersenGraph (Fi i) u₁).card ∧
        Odd (compOf petersenGraph (Fi i) u₂).card ∧
        compOf petersenGraph (Fi i) u₁ ≠ compOf petersenGraph (Fi i) u₂ := by
    intro i
    have h2 := two_le_oddComponentCount_petersenGraph_of_isEvenFactor (hFi_even i)
    set S_odd := (factorComponents petersenGraph (Fi i)).filter (fun C => Odd C.card)
    have hgt1 : 1 < S_odd.card := lt_of_lt_of_le (by decide : 1 < 2) h2
    rcases Finset.one_lt_card.mp hgt1 with ⟨C₁, hC₁, C₂, hC₂, hne⟩
    rcases Finset.mem_filter.mp hC₁ with ⟨hfc₁, hodd₁⟩
    rcases Finset.mem_filter.mp hC₂ with ⟨hfc₂, hodd₂⟩
    rcases Finset.mem_image.mp hfc₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hfc₂ with ⟨u₂, _, rfl⟩
    exact ⟨u₁, u₂, hodd₁, hodd₂, hne⟩
  let seed : Fin 3 × Bool → Fin 3 × Fin 10 := fun ⟨i, b⟩ =>
    if b then (i, (Classical.choose_spec (hex2 i)).choose)
    else (i, Classical.choose (hex2 i))
  have hinj_i : ∀ i : Fin 3, Function.Injective (fun w : Fin 10 => (i, w)) :=
    fun _ _ _ h => (Prod.mk.inj h).2
  have hodd_seed : ∀ p : Fin 3 × Bool, Odd (compOf threeDisjointPetersen F (seed p)).card := by
    rintro ⟨i, b⟩
    have hsp := (Classical.choose_spec (hex2 i)).choose_spec
    cases b
    · dsimp [seed]; rw [hcomp_proj, Finset.card_image_of_injective _ (hinj_i i)]; exact hsp.1
    · dsimp [seed]; rw [hcomp_proj, Finset.card_image_of_injective _ (hinj_i i)]; exact hsp.2.1
  have hinj_seed : ∀ p₁ p₂ : Fin 3 × Bool,
      compOf threeDisjointPetersen F (seed p₁) = compOf threeDisjointPetersen F (seed p₂) → p₁ = p₂ := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
    have hm : seed (i₁, b₁) ∈ compOf threeDisjointPetersen F (seed (i₂, b₂)) := by
      rw [← heq]; exact mem_compOf_self _ _ _
    have hi_eq : i₁ = i₂ := by
      have hs1 : (seed (i₁, b₁)).1 = i₁ := by cases b₁ <;> rfl
      have hs2 : (seed (i₂, b₂)).1 = i₂ := by cases b₂ <;> rfl
      rw [hcomp_proj] at hm
      rcases Finset.mem_image.mp hm with ⟨_, _, hmk⟩
      have h1 := congrArg Prod.fst hmk
      dsimp at h1
      exact hs1.symm.trans (h1.symm.trans hs2)
    subst hi_eq
    by_cases hb : b₁ = b₂
    · subst hb; rfl
    · exfalso
      have hsp := (Classical.choose_spec (hex2 i₁)).choose_spec.2.2
      have himg_inj : ∀ {A B : Finset (Fin 10)},
          A.image (fun w => (i₁, w)) = B.image (fun w => (i₁, w)) → A = B := by
        intro A B hAB
        ext x
        have hx : (i₁, x) ∈ A.image (fun w => (i₁, w)) ↔ (i₁, x) ∈ B.image (fun w => (i₁, w)) := by
          rw [hAB]
        simpa using hx
      cases b₁ <;> cases b₂
      · exact hb rfl
      · dsimp [seed] at heq; rw [hcomp_proj, hcomp_proj] at heq
        exact hsp (himg_inj heq)
      · dsimp [seed] at heq; rw [hcomp_proj, hcomp_proj] at heq
        exact hsp (himg_inj heq).symm
      · exact hb rfl
  have hle := card_le_oddComponentCount_of_inj threeDisjointPetersen F seed hodd_seed hinj_seed
  simpa using hle

theorem weakOddness_threeDisjointPetersen_eq :
    weakOddness threeDisjointPetersen = 6 := by
  apply le_antisymm
  · have hle := weakOddness_le_two_mul_flowResistance isLooplessCubic_threeDisjointPetersen
    rw [flowResistance_threeDisjointPetersen_eq] at hle
    exact hle
  · classical
    rcases Nat.find_spec (exists_hasWeakOddnessLe threeDisjointPetersen) with ⟨F, hEven, hle⟩
    exact (six_le_oddComponentCount_threeDisjointPetersen hEven).trans hle

theorem oddness_threeDisjointPetersen_eq :
    oddness threeDisjointPetersen = 6 := by
  apply le_antisymm
  · rcases flowResistance_le_three_weakOddness_le_four_or_oddness_le_six
        isLooplessCubic_threeDisjointPetersen flowResistance_threeDisjointPetersen_eq.le with
      hwo4 | hodd6
    · rw [weakOddness_threeDisjointPetersen_eq] at hwo4; omega
    · exact hodd6
  · have hex2 : ∃ F : Finset (Fin 3 × Fin 15), IsTwoFactor threeDisjointPetersen F :=
      exists_isTwoFactor_of_isBridgeless_of_isLooplessCubic
        isBridgeless_threeDisjointPetersen isLooplessCubic_threeDisjointPetersen
    exact le_oddness_of_forall_isTwoFactor hex2 fun F hF =>
      six_le_oddComponentCount_threeDisjointPetersen (isEvenFactor_of_isTwoFactor hF)

/-- **Bidirectional Sharpness of the `r_f(G) ≤ 3 → ω'(G) ≤ 4 ∨ ω(G) ≤ 6` Cubic Dichotomy**:
both disjuncts of `flowResistance_le_three_weakOddness_le_four_or_oddness_le_six` are strictly
realized with exact invariants at `r_f = 3`:
1. for every `B : ℕ`, the connected strict snark `flowSnark (max B 7)` satisfies `r_f = 3`,
   `ω' = 4` (exact optimality of the constant `4` on connected strict snarks), and
   `ω ≥ max B 7 > 6` (violating `ω ≤ 6`);
2. the `3`-component bridgeless loopless cubic graph `threeDisjointPetersen` satisfies `r_f = 3`,
   `ω' = 6 > 4` (violating `ω' ≤ 4` across the connectivity-free domain of the dichotomy), and
   `ω = 6`. -/
theorem flowResistance_three_dichotomy_both_branches_sharp (B : ℕ) :
    (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (_ : DecidableEq E)
      (G : OrientedGraph V E),
      IsStrictSnark G ∧
      HasNowhereZeroIntFlow G 5 ∧
      flowResistance G = 3 ∧
      weakOddness G = 4 ∧
      max B 7 ≤ oddness G) ∧
    (IsLooplessCubic threeDisjointPetersen ∧
      IsBridgeless threeDisjointPetersen ∧
      HasNowhereZeroIntFlow threeDisjointPetersen 5 ∧
      flowResistance threeDisjointPetersen = 3 ∧
      weakOddness threeDisjointPetersen = 6 ∧
      oddness threeDisjointPetersen = 6) :=
  ⟨exists_strictSnark_flowResistance_three_weakOddness_four_oddness_ge (max B 7),
   isLooplessCubic_threeDisjointPetersen,
   isBridgeless_threeDisjointPetersen,
   hasNowhereZeroIntFlow_five_threeDisjointPetersen,
   flowResistance_threeDisjointPetersen_eq,
   weakOddness_threeDisjointPetersen_eq,
   oddness_threeDisjointPetersen_eq⟩

end TruthMines.TutteFiveFlowConjecture
