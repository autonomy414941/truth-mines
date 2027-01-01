module

public import TruthMines.Results.FanSubfieldObstruction.PairSynthesis
public import TruthMines.Results.FanSubfieldObstruction.TripleMoment

/-!
# Pair coordinates for the 11-point Chowdhury kernel

For each pair of determinant indices there are nine remaining labels. The
boundary kernel on their five-subsets is identified with the space of edge
weights with zero sum at every vertex. Both transformations are explicit.
The same parent row must be recovered for all choices of determinant pair.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

variable {α K : Type*} [DecidableEq α] [Field K]

/-- The sums over triples completing a pair have zero degree at every vertex. -/
theorem analyzePairs_zero_degree {Y : Finset α} {f : Finset α → K}
    (hbd : ∀ S ⊆ Y, S.card = 4 → ∑ i ∈ Y \ S, f (insert i S) = 0)
    {x : α} (hx : x ∈ Y) :
    ∑ z ∈ Y.erase x, analyzePairs Y f {x,z} = 0 := by
  classical
  have hSet (z : α) : (Y \ {x,z}).powersetCard 3 =
      ((Y.erase x).powersetCard 3).filter (fun T => z ∉ T) := by
    ext T
    simp only [mem_powersetCard, mem_filter, subset_sdiff, disjoint_insert_right,
      disjoint_singleton_right, subset_erase]
    tauto
  simp_rw [analyzePairs, hSet, sum_filter]
  rw [sum_comm]
  apply sum_eq_zero
  intro T hT
  obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp hT
  obtain ⟨hTY, hxT⟩ := subset_erase.mp hTsub
  rw [← sum_filter]
  have hdom : (Y.erase x).filter (fun z => z ∉ T) = Y \ insert x T := by
    ext z; simp; tauto
  rw [hdom]
  simpa [insert_comm] using
    hbd (insert x T) (insert_subset hx hTY) (by rw [card_insert_of_notMem hxT, hTc])

/-- The canonical pair coordinates recover every five-subset weight. -/
theorem synthesizeFromPairs_analyzePairs [CharP K 3] {Y C : Finset α}
    {f : Finset α → K} (hY : Y.card = 9) (hCY : C ⊆ Y) (hC : C.card = 5)
    (hbd : ∀ S ⊆ Y, S.card = 4 → ∑ i ∈ Y \ S, f (insert i S) = 0) :
    synthesizeFromPairs Y (analyzePairs Y f) C = f C := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h2 : (2 : K) ≠ 0 := fun h => one_ne_zero (by linear_combination h3 - h)
  have hrecon := reconstruct_two_center_sum h2 hCY (t := 3) hC
    (fun S hS hs => hbd S hS (by omega))
  have hcoef : (C.card.choose 3 : K) = 1 := by
    rw [hC, show Nat.choose 5 3 = 10 from rfl]
    push_cast
    linear_combination 3 * h3
  rw [hcoef, one_mul] at hrecon
  unfold synthesizeFromPairs
  refine (sum_congr rfl ?_).trans hrecon
  intro P hP
  obtain ⟨hsub, hcP⟩ := mem_powersetCard.mp hP
  obtain ⟨hPY, hPC⟩ := subset_sdiff.mp hsub
  have hCsub := subset_sdiff.mpr ⟨hCY, hPC.symm⟩
  have hr : ((Y \ P) \ C).card = 2 := by
    rw [card_sdiff_of_subset hCsub, card_sdiff_of_subset hPY, hY, hcP, hC]
  apply Eq.symm
  apply triple_sum_delete_two h2 hCsub hr
  intro S hS hSc
  obtain ⟨hSY, hSP⟩ := subset_sdiff.mp hS
  have he : (Y \ P) \ S = Y \ (P ∪ S) := by ext z; simp; tauto
  rw [he]
  simpa [union_insert] using hbd (P ∪ S) (union_subset hPY hSY)
    (by rw [card_union_of_disjoint hSP.symm, hcP, hSc])

/-- For each determinant pair, a parent row is the disjoint-edge sum of a
zero-degree graph on the other nine labels. This condition is also sufficient. -/
theorem chowdhury_iff_pair_coordinates [CharP K 3]
    (v : Fin 11 → Fin 6 → K) (y : Finset (Fin 11) → K) :
    InChowdhuryLeftKernel v 2 y ↔
      ∀ U : Finset (Fin 11), U.card = 2 →
        ∃ g : Finset (Fin 11) → K,
          (∀ x ∈ univ \ U, ∑ z ∈ (univ \ U).erase x, g {x,z} = 0) ∧
          ∀ C ⊆ univ \ U, C.card = 5 →
            synthesizeFromPairs (univ \ U) g C = y C * ∏ u ∈ U, detRow v u C := by
  classical
  constructor
  · intro hy U hU
    let Y := univ \ U
    let f (C : Finset (Fin 11)) := y C * ∏ u ∈ U, detRow v u C
    have hc : Y.card = 9 := by simp [Y, card_sdiff_of_subset, hU]
    have hbd (S) (hs : S ⊆ Y) (hcS : S.card = 4) : ∑ i ∈ Y \ S, f (insert i S) = 0 :=
      (chowdhury_column_sum_restrict v y S U).trans (hy S U hcS hU (subset_sdiff.mp hs).2)
    exact ⟨analyzePairs Y f, fun _ hx => analyzePairs_zero_degree hbd hx,
      fun _ hCY hC => synthesizeFromPairs_analyzePairs hc hCY hC hbd⟩
  · intro h S U hS hU hd
    obtain ⟨g, _, hg⟩ := h U hU
    have hc : (univ \ U).card = 9 := by simp [card_sdiff_of_subset, hU]
    have hSY : S ⊆ univ \ U := subset_sdiff.mpr ⟨subset_univ _, hd⟩
    rw [← chowdhury_column_sum_restrict]
    refine (sum_congr rfl ?_).trans (synthesizeFromPairs_boundary hc hSY hS g)
    intro i hi
    obtain ⟨hiY, hiS⟩ := mem_sdiff.mp hi
    exact (hg (insert i S) (insert_subset hiY hSY) (by rw [card_insert_of_notMem hiS, hS])).symm

/-- A determinant-pair graph recovers a candidate parent coordinate by dividing
its six-edge sum by the corresponding determinant product. -/
noncomputable def recoveredRow (v : Fin 11 → Fin 6 → K)
    (g : Finset (Fin 11) → Finset (Fin 11) → K) (C U : Finset (Fin 11)) : K :=
  synthesizeFromPairs (univ \ U) (g U) C / ∏ u ∈ U, detRow v u C

/-- Compatibility of the graphs for different determinant pairs, with no
parent row variables. Only admissible edges and five-subsets are constrained. -/
def CompatiblePairData (v : Fin 11 → Fin 6 → K)
    (g : Finset (Fin 11) → Finset (Fin 11) → K) : Prop :=
  (∀ U : Finset (Fin 11), U.card = 2 → ∀ x ∈ univ \ U,
    ∑ z ∈ (univ \ U).erase x, g U {x,z} = 0) ∧
  ∀ C : Finset (Fin 11), C.card = 5 →
    ∀ U V : Finset (Fin 11), U.card = 2 → V.card = 2 → Disjoint C U → Disjoint C V →
      recoveredRow v g C U = recoveredRow v g C V

/-- An arc has a nonzero parent kernel exactly when its determinant-pair graphs
have a compatible family recovering a nonzero row. -/
theorem nonzero_kernel_iff_compatible_pair_data [CharP K 3] {v : Fin 11 → Fin 6 → K}
    (hv : IsArc v) :
    (∃ y, InChowdhuryLeftKernel v 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
      ∃ g, CompatiblePairData v g ∧ ∃ C U, C.card = 5 ∧ U.card = 2 ∧ Disjoint C U ∧
        recoveredRow v g C U ≠ 0 := by
  classical
  have hdet {C U : Finset (Fin 11)} (hc : C.card = 5) (hd : Disjoint C U) :
      (∏ u ∈ U, detRow v u C) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ hu => detRow_ne_zero_of_isArc hv hc (disjoint_right.mp hd hu)
  have partner (C : Finset (Fin 11)) (hc : C.card = 5) :
      ∃ U : Finset (Fin 11), U.card = 2 ∧ Disjoint C U := by
    have hle : 2 ≤ (univ \ C).card := by
      rw [card_sdiff_of_subset (subset_univ C), hc, card_univ, Fintype.card_fin]
      decide
    obtain ⟨U, hu, hcU⟩ := exists_subset_card_eq hle
    exact ⟨U, hcU, (subset_sdiff.mp hu).2.symm⟩
  constructor
  · rintro ⟨y, hy, C₀, hc₀, hn⟩
    have h := (chowdhury_iff_pair_coordinates v y).mp hy
    let g (U : Finset (Fin 11)) := if hu : U.card = 2 then (h U hu).choose else 0
    have hrec {C U : Finset (Fin 11)} (hc : C.card = 5) (hu : U.card = 2) (hd : Disjoint C U) :
        recoveredRow v g C U = y C := by
      rw [recoveredRow, div_eq_iff (hdet hc hd)]
      simpa [g, hu] using (h U hu).choose_spec.2 C (subset_sdiff.mpr ⟨subset_univ _, hd⟩) hc
    obtain ⟨U, hu, hd⟩ := partner C₀ hc₀
    refine ⟨g, ⟨?_, fun _ hc _ _ hu hv' h₁ h₂ => (hrec hc hu h₁).trans (hrec hc hv' h₂).symm⟩,
      C₀, U, hc₀, hu, hd, ?_⟩
    · intro U hu
      simp only [g, dite_eq_left hu]
      exact (h U hu).choose_spec.1
    · rwa [hrec hc₀ hu hd]
  · rintro ⟨g, ⟨hdeg, hcompat⟩, C₀, U₀, hc₀, hu₀, hd₀, hn⟩
    let y (C : Finset (Fin 11)) := if hc : C.card = 5 then
      recoveredRow v g C (partner C hc).choose else 0
    have hrec (C U : Finset (Fin 11)) (hc : C.card = 5) (hu : U.card = 2) (hd : Disjoint C U) :
        recoveredRow v g C U = y C := by
      simpa [y, hc] using hcompat C hc U (partner C hc).choose hu (partner C hc).choose_spec.1
        hd (partner C hc).choose_spec.2
    refine ⟨y, (chowdhury_iff_pair_coordinates v y).mpr ?_, C₀, hc₀, ?_⟩
    · intro U hu
      refine ⟨g U, hdeg U hu, ?_⟩
      intro C hsub hc
      have hd := (subset_sdiff.mp hsub).2
      exact (div_eq_iff (hdet hc hd)).mp (hrec C U hc hu hd)
    · rwa [← hrec C₀ U₀ hc₀ hu₀ hd₀]

end TruthMines.FanSubfieldObstruction
