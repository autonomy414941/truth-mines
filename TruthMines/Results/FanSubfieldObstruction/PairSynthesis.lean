module

public import TruthMines.Results.FanSubfieldObstruction.FiveSetReconstruction

/-!
# Synthesis of five-set weights from edge weights

On nine points in characteristic three, summing edge weights over the complement
of each five-set gives weights with zero unsigned boundary. When the vertex sums
of the original edge weights vanish, summing the synthesized weights on five-sets
through an edge recovers the original edge weight.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

open Finset

variable {α K : Type*} [DecidableEq α] [Field K]

/-- The five-set coordinate formed from the six edges in its four-point complement. -/
def synthesizeFromPairs (Y : Finset α) (g : Finset α → K) (C : Finset α) : K :=
  ∑ E ∈ (Y \ C).powersetCard 2, g E

/-- The total of the five-set coordinates containing the given pair. -/
def analyzePairs (Y : Finset α) (f : Finset α → K) (P : Finset α) : K :=
  ∑ T ∈ (Y \ P).powersetCard 3, f (P ∪ T)

private theorem sum_disjoint_blocks (X : Finset α) (a b : ℕ) (g : Finset α → K) :
    ∑ T ∈ X.powersetCard a, ∑ E ∈ (X \ T).powersetCard b, g E =
      ((X.card - b).choose a : K) * ∑ E ∈ X.powersetCard b, g E := by
  classical
  have restrict (n : ℕ) (S : Finset α) :
      (X \ S).powersetCard n = (X.powersetCard n).filter (fun E => Disjoint E S) := by
    ext E
    simp only [mem_powersetCard, subset_sdiff, mem_filter]
    tauto
  calc
    _ = ∑ T ∈ X.powersetCard a, ∑ E ∈ X.powersetCard b,
          if Disjoint E T then g E else 0 := by
      apply sum_congr rfl
      intro T _
      rw [restrict, sum_filter]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro E hE
      have h (T : Finset α) : Disjoint E T ↔ Disjoint T E := disjoint_comm
      simp_rw [h]
      rw [← sum_filter, ← restrict, sum_const, card_powersetCard,
        card_sdiff_of_subset (mem_powersetCard.mp hE).1, (mem_powersetCard.mp hE).2,
        nsmul_eq_mul]

private theorem sdiff_union_eq (Y P T : Finset α) : Y \ (P ∪ T) = (Y \ P) \ T := by
  ext x
  simp only [mem_sdiff, mem_union, not_or]
  tauto

/-- Each complementary edge occurs three times in every four-set's boundary equation. -/
theorem synthesizeFromPairs_boundary [CharP K 3] {Y S : Finset α} (hY : Y.card = 9)
    (hSY : S ⊆ Y) (hS : S.card = 4) (g : Finset α → K) :
    ∑ i ∈ Y \ S, synthesizeFromPairs Y g (insert i S) = 0 := by
  have h := sum_disjoint_blocks (Y \ S) 1 2 g
  rw [powersetCard_one, sum_map, card_sdiff_of_subset hSY, hY, hS] at h
  have hc : (((9 - 4 - 2 : ℕ).choose 1 : ℕ) : K) = 0 := by
    exact CharP.cast_eq_zero K 3
  rw [hc, zero_mul] at h
  apply Eq.trans _ h
  apply sum_congr rfl
  intro i _
  unfold synthesizeFromPairs
  have he : Y \ insert i S = (Y \ S) \ {i} := by ext x; simp; tauto
  rw [he]
  rfl

/-- The inverse on zero-degree edge weights counts ten disjoint triples per edge. -/
theorem analyzePairs_synthesizeFromPairs [CharP K 3] {Y P : Finset α} (hY : Y.card = 9)
    (hPY : P ⊆ Y) (hP : P.card = 2) {g : Finset α → K}
    (hdeg : ∀ x ∈ Y, ∑ z ∈ Y.erase x, g {x, z} = 0) :
    analyzePairs Y (synthesizeFromPairs Y g) P = g P := by
  simp only [analyzePairs, synthesizeFromPairs, sdiff_union_eq]
  rw [sum_disjoint_blocks, card_sdiff_of_subset hPY, hY, hP]
  have hc : (((9 - 2 - 2 : ℕ).choose 3 : ℕ) : K) = 1 := by
    norm_num [Nat.choose]
    linear_combination 3 * (CharP.cast_eq_zero K 3)
  rw [hc, one_mul]
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    exact one_ne_zero (by linear_combination (CharP.cast_eq_zero K 3) - hz)
  exact sum_edges_delete_pair h2 hdeg (hPY (by simp)) (hPY (by simp)) hab

end TruthMines.FanSubfieldObstruction
