import TruthMines.TutteFiveFlowConjecture.CubicOddnessParity
import TruthMines.TutteFiveFlowConjecture.FlowResistanceThreeWeakOddness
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

/-! ### Self-Contained Oriented Petersen Graph (`Fin 10`, `Fin 15`) -/

/-- Source map of the `15` oriented edges of the Petersen graph on `Fin 10`:
`0..4` outer `5`-cycle, `5..9` inner pentagram, `10..14` spokes `i → i + 5`. -/
def petersenSrc : Fin 15 → Fin 10
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 5 | 6 => 7 | 7 => 9 | 8 => 6 | 9 => 8
  | 10 => 0 | 11 => 1 | 12 => 2 | 13 => 3 | 14 => 4

/-- Target map of the `15` oriented edges of the Petersen graph on `Fin 10`. -/
def petersenDst : Fin 15 → Fin 10
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 7 | 6 => 9 | 7 => 6 | 8 => 8 | 9 => 5
  | 10 => 5 | 11 => 6 | 12 => 7 | 13 => 8 | 14 => 9

/-- Oriented Petersen graph on `10` vertices and `15` edges. -/
def petersenGraph : OrientedGraph (Fin 10) (Fin 15) where
  src := petersenSrc
  dst := petersenDst

lemma isLoopless_petersenGraph : ∀ e : Fin 15, petersenGraph.src e ≠ petersenGraph.dst e := by
  decide

lemma isLooplessCubic_petersenGraph : IsLooplessCubic petersenGraph :=
  ⟨isLoopless_petersenGraph, fun v => by
    fin_cases v
    · exact ⟨0, 4, 10, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, 11, by decide, by decide, by decide, by decide⟩
    · exact ⟨1, 2, 12, by decide, by decide, by decide, by decide⟩
    · exact ⟨2, 3, 13, by decide, by decide, by decide, by decide⟩
    · exact ⟨3, 4, 14, by decide, by decide, by decide, by decide⟩
    · exact ⟨5, 9, 10, by decide, by decide, by decide, by decide⟩
    · exact ⟨7, 8, 11, by decide, by decide, by decide, by decide⟩
    · exact ⟨5, 6, 12, by decide, by decide, by decide, by decide⟩
    · exact ⟨8, 9, 13, by decide, by decide, by decide, by decide⟩
    · exact ⟨6, 7, 14, by decide, by decide, by decide, by decide⟩⟩

/-- Explicit `1`-zero integer `4`-flow on `petersenGraph`, vanishing solely on spoke `10 : 0 → 5`. -/
def petersenOneZeroFlow : Fin 15 → ℤ
  | 0 => -2 | 1 => -1 | 2 => -3 | 3 => -1 | 4 => -2
  | 5 => -1 | 6 =>  1 | 7 =>  2 | 8 =>  1 | 9 => -1
  | 10 => 0 | 11 => -1 | 12 => 2 | 13 => -2 | 14 => 1

lemma isIntFourFlow_petersenOneZeroFlow :
    IsIntFourFlow petersenGraph petersenOneZeroFlow :=
  ⟨fun v => by fin_cases v <;> decide, fun e => by revert e; decide⟩

/-- Explicit nowhere-zero integer `5`-flow on `petersenGraph`. -/
def petersenFiveFlow : Fin 15 → ℤ
  | 0 => -3 | 1 => -2 | 2 => -4 | 3 => -1 | 4 => -2
  | 5 => -1 | 6 =>  1 | 7 =>  2 | 8 =>  1 | 9 => -2
  | 10 => 1 | 11 => -1 | 12 => 2 | 13 => -3 | 14 => 1

lemma hasNowhereZeroIntFlow_five_petersenGraph :
    HasNowhereZeroIntFlow petersenGraph 5 :=
  ⟨petersenFiveFlow, fun v => by fin_cases v <;> decide, fun e => by revert e; decide⟩

lemma isBridgeless_petersenGraph : IsBridgeless petersenGraph := by
  rcases hasNowhereZeroIntFlow_five_petersenGraph with ⟨F, hcirc, hnz⟩
  exact isBridgeless_of_hasNowhereZeroGroupFlow ⟨F, hcirc, fun e => (hnz e).1⟩

private lemma klein_eq_of_in2_out1 :
    ∀ a b c : ZMod 2 × ZMod 2, a + b = c → b = c + a := by
  decide

private lemma klein_eq_of_in1_out2 :
    ∀ a b c : ZMod 2 × ZMod 2, a = b + c → b = a + c := by
  decide

private def kleinNZ (x : ZMod 2 × ZMod 2) : Bool := decide (x ≠ 0)

private lemma no_petersen_klein_chords_bool :
    ∀ (c4 c5 c6 c7 c8 c9 : ZMod 2 × ZMod 2),
      (kleinNZ c4 && kleinNZ c5 && kleinNZ c6 && kleinNZ c7 && kleinNZ c8 && kleinNZ c9 &&
       kleinNZ (c5 + c9) && kleinNZ (c8 + c7) && kleinNZ (c6 + c5) &&
       kleinNZ (c9 + c8) && kleinNZ (c7 + c6) &&
       kleinNZ (c4 + (c5 + c9)) &&
       kleinNZ ((c4 + (c5 + c9)) + (c8 + c7)) &&
       kleinNZ (((c4 + (c5 + c9)) + (c8 + c7)) + (c6 + c5))) = false ∨
      (((c4 + (c5 + c9)) + (c8 + c7)) + (c6 + c5)) + (c9 + c8) = 0 := by
  decide

/-- `petersenGraph` admits no nowhere-zero integer `4`-flow. -/
theorem not_hasNowhereZeroIntFlow_four_petersenGraph :
    ¬ HasNowhereZeroIntFlow petersenGraph 4 := by
  rw [hasNowhereZeroIntFlow_four_iff_kleinFour]
  rintro ⟨φ, hφ, hnz⟩
  have h10 : φ 10 = φ 5 + φ 9 := by
    have hv := hφ 5
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 5) = {9, 10} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 5) = {5} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h11 : φ 11 = φ 8 + φ 7 := by
    have hv := hφ 6
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 6) = {7, 11} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 6) = {8} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h12 : φ 12 = φ 6 + φ 5 := by
    have hv := hφ 7
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 7) = {5, 12} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 7) = {6} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h13 : φ 13 = φ 9 + φ 8 := by
    have hv := hφ 8
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 8) = {8, 13} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 8) = {9} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h14 : φ 14 = φ 7 + φ 6 := by
    have hv := hφ 9
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 9) = {6, 14} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 9) = {7} := by decide
    rw [hd, hs, Finset.sum_pair (by decide), Finset.sum_singleton] at hv
    exact klein_eq_of_in2_out1 _ _ _ hv
  have h0 : φ 0 = φ 4 + φ 10 := by
    have hv := hφ 0
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 0) = {4} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 0) = {0, 10} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h1 : φ 1 = φ 0 + φ 11 := by
    have hv := hφ 1
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 1) = {0} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 1) = {1, 11} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h2 : φ 2 = φ 1 + φ 12 := by
    have hv := hφ 2
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 2) = {1} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 2) = {2, 12} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h3 : φ 3 = φ 2 + φ 13 := by
    have hv := hφ 3
    have hd : Finset.univ.filter (fun e : Fin 15 => petersenGraph.dst e = 3) = {2} := by decide
    have hs : Finset.univ.filter (fun e : Fin 15 => petersenGraph.src e = 3) = {3, 13} := by decide
    rw [hd, hs, Finset.sum_singleton, Finset.sum_pair (by decide)] at hv
    exact klein_eq_of_in1_out2 _ _ _ hv
  have h3_zero : φ 3 = 0 := by
    have hchk := no_petersen_klein_chords_bool (φ 4) (φ 5) (φ 6) (φ 7) (φ 8) (φ 9)
    rcases hchk with hfalse | hzero
    · exfalso
      have htrue :
          (kleinNZ (φ 4) && kleinNZ (φ 5) && kleinNZ (φ 6) &&
           kleinNZ (φ 7) && kleinNZ (φ 8) && kleinNZ (φ 9) &&
           kleinNZ (φ 5 + φ 9) && kleinNZ (φ 8 + φ 7) && kleinNZ (φ 6 + φ 5) &&
           kleinNZ (φ 9 + φ 8) && kleinNZ (φ 7 + φ 6) &&
           kleinNZ (φ 4 + (φ 5 + φ 9)) &&
           kleinNZ ((φ 4 + (φ 5 + φ 9)) + (φ 8 + φ 7)) &&
           kleinNZ (((φ 4 + (φ 5 + φ 9)) + (φ 8 + φ 7)) + (φ 6 + φ 5))) = true := by
        have ht : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → kleinNZ x = true :=
          fun x hx => decide_eq_true hx
        rw [← h10, ← h11, ← h12, ← h13, ← h14, ← h0, ← h1, ← h2]
        simp [ht (φ 4) (hnz 4), ht (φ 5) (hnz 5), ht (φ 6) (hnz 6),
          ht (φ 7) (hnz 7), ht (φ 8) (hnz 8), ht (φ 9) (hnz 9),
          ht (φ 10) (hnz 10), ht (φ 11) (hnz 11), ht (φ 12) (hnz 12),
          ht (φ 13) (hnz 13), ht (φ 14) (hnz 14),
          ht (φ 0) (hnz 0), ht (φ 1) (hnz 1), ht (φ 2) (hnz 2)]
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · rw [h3, h2, h1, h0, h10, h11, h12, h13]
      exact hzero
  exact hnz 3 h3_zero

lemma one_le_card_zeroEdges_petersenGraph
    {g : Fin 15 → ℤ} (hg : IsIntFourFlow petersenGraph g) :
    1 ≤ (zeroEdges g).card := by
  by_contra hlt
  have h0 : (zeroEdges g).card = 0 := by omega
  apply not_hasNowhereZeroIntFlow_four_petersenGraph
  refine ⟨g, hg.1, fun e => ⟨?_, hg.2 e⟩⟩
  intro hz
  have hm : e ∈ zeroEdges g := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hz⟩
  have hpos : 1 ≤ (zeroEdges g).card := Finset.card_pos.mpr ⟨e, hm⟩
  omega

/-- Every even factor of `petersenGraph` has at least `2` odd connected components. -/
theorem two_le_oddComponentCount_petersenGraph_of_isEvenFactor
    {F₀ : Finset (Fin 15)} (hEven : IsEvenFactor petersenGraph F₀) :
    2 ≤ oddComponentCount petersenGraph F₀ := by
  rcases even_oddComponentCount_of_isLooplessCubic isLooplessCubic_petersenGraph F₀ with ⟨k, hk⟩
  by_contra hlt
  have h0 : oddComponentCount petersenGraph F₀ ≤ 0 := by omega
  exact not_hasNowhereZeroIntFlow_four_petersenGraph
    (hasNowhereZeroIntFlow_four_of_hasWeakOddnessLe_zero
      isLooplessCubic_petersenGraph ⟨F₀, hEven, h0⟩)

/-- Three disjoint copies of `petersenGraph` on `Fin 3 × Fin 10` and `Fin 3 × Fin 15`. -/
def threeDisjointPetersen : OrientedGraph (Fin 3 × Fin 10) (Fin 3 × Fin 15) where
  src p := (p.1, petersenSrc p.2)
  dst p := (p.1, petersenDst p.2)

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
