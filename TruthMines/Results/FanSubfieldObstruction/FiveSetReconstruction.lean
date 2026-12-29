module

public import TruthMines.Results.FanSubfieldObstruction.Char3MatchingCollapse

/-!
# Reconstruction from double-projection weights

For a function on uniform subsets with zero unsigned boundary, fixing all but two
entries gives an edge weighting of a complete graph with zero sum at every vertex.
In characteristic different from two, the total edge weight is zero. Deleting
two vertices therefore leaves total weight equal to the edge between them.

In the characteristic-three Chowdhury system at dimension six, this reconstructs
each weighted parent row from the six five-set weights indexed by the possible
pairs of projection centers outside it and the determinant columns.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

variable {α K : Type*} [DecidableEq α] [Field K]

private theorem sum_edges_at (X : Finset α) {x : α} (hx : x ∈ X)
    (g : Finset α → K) :
    ∑ z ∈ X.erase x, g {x, z} =
      ∑ E ∈ X.powersetCard 2, if x ∈ E then g E else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun z _ => {x, z})
  · intro z hz
    obtain ⟨hzx, hzX⟩ := mem_erase.mp hz
    simp [mem_filter, mem_powersetCard, insert_subset_iff, hx, hzX, hzx.symm]
  · intro z hz w hw he
    have hmem : z ∈ ({x, w} : Finset α) := he ▸ (by simp : z ∈ ({x, z} : Finset α))
    simpa [(mem_erase.mp hz).1] using hmem
  · intro E hE
    obtain ⟨⟨hEX, hEc⟩, hxE⟩ := mem_filter.mp hE |>.imp_left mem_powersetCard.mp
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hEc
    simp only [mem_insert, mem_singleton] at hxE
    rcases hxE with rfl | rfl
    · exact ⟨b, mem_erase.mpr ⟨hab.symm, hEX (by simp)⟩, rfl⟩
    · exact ⟨a, mem_erase.mpr ⟨hab, hEX (by simp)⟩, pair_comm _ _⟩
  · intro z _; rfl

/-- Summing all vertex equations counts each edge twice. -/
theorem sum_edges_eq_zero (h2 : (2 : K) ≠ 0) {X : Finset α} {g : Finset α → K}
    (hdeg : ∀ x ∈ X, ∑ z ∈ X.erase x, g {x, z} = 0) :
    ∑ E ∈ X.powersetCard 2, g E = 0 := by
  classical
  let edges := X.powersetCard 2
  have deg (x) (hx : x ∈ X) : (∑ E ∈ edges, if x ∈ E then g E else 0) = 0 :=
    (sum_edges_at X hx g).symm.trans (hdeg x hx)
  apply (mul_eq_zero.mp (show (2 : K) * (∑ E ∈ edges, g E) = 0 from ?_)).resolve_left h2
  calc
    _ = ∑ E ∈ edges, ∑ x ∈ X, if x ∈ E then g E else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro E hE
      obtain ⟨hEX, hEc⟩ := mem_powersetCard.mp hE
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hEX, sum_const,
        hEc, nsmul_eq_mul]
      norm_num
    _ = 0 := by rw [sum_comm]; exact sum_eq_zero deg

/-- A zero-degree edge weighting has the same mass on the edge `{a,b}` and
on the complete graph left after deleting `a,b`. -/
theorem sum_edges_delete_pair (h2 : (2 : K) ≠ 0) {X : Finset α}
    {g : Finset α → K}
    (hdeg : ∀ x ∈ X, ∑ z ∈ X.erase x, g {x, z} = 0)
    {a b : α} (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) :
    ∑ E ∈ (X \ {a, b}).powersetCard 2, g E = g {a, b} := by
  classical
  let edges := X.powersetCard 2
  have deg (x) (hx : x ∈ X) : (∑ E ∈ edges, if x ∈ E then g E else 0) = 0 :=
    (sum_edges_at X hx g).symm.trans (hdeg x hx)
  have hmass : (∑ E ∈ edges, g E) = 0 := sum_edges_eq_zero h2 hdeg
  have hfilter : (X \ {a, b}).powersetCard 2 =
      edges.filter (fun E => a ∉ E ∧ b ∉ E) := by
    ext E
    simp only [edges, mem_powersetCard, mem_filter, subset_sdiff, disjoint_insert_right,
      disjoint_singleton_right]
    tauto
  have hedge : ({a, b} : Finset α) ∈ edges := by
    simp [edges, mem_powersetCard, insert_subset_iff, ha, hb, hab]
  rw [hfilter, sum_filter]
  calc
    _ = ∑ E ∈ edges, (g E - (if a ∈ E then g E else 0) -
        (if b ∈ E then g E else 0) + (if E = {a, b} then g E else 0)) := by
      apply sum_congr rfl
      intro E hE
      have heq : E = {a, b} ↔ a ∈ E ∧ b ∈ E := by
        constructor
        · rintro rfl; simp
        · rintro ⟨haE, hbE⟩
          apply Eq.symm
          apply eq_of_subset_of_card_le (by simp [insert_subset_iff, haE, hbE])
          simp [(mem_powersetCard.mp hE).2, hab]
      by_cases haE : a ∈ E <;> by_cases hbE : b ∈ E <;> simp [heq, haE, hbE]
    _ = _ := by simp [sum_add_distrib, sum_sub_distrib, hmass, deg a ha, deg b hb, hedge]

/-- The sum of a two-center link over the centers outside `C` recovers the
original value, for each choice of the two entries removed from `C`. -/
theorem sum_link_outside (h2 : (2 : K) ≠ 0) {Y C T : Finset α} {f : Finset α → K}
    (hCY : C ⊆ Y) (hTC : T ⊆ C) (hsize : C.card = T.card + 2)
    (hbd : ∀ S ⊆ Y, S.card + 1 = C.card → ∑ i ∈ Y \ S, f (insert i S) = 0) :
    ∑ P ∈ (Y \ C).powersetCard 2, f (P ∪ T) = f C := by
  obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp
    (show (C \ T).card = 2 by rw [card_sdiff_of_subset hTC, hsize]; omega)
  have habC : {a, b} ∪ T = C := by rw [← hpair, sdiff_union_of_subset hTC]
  have hsub : C \ T ⊆ Y \ T := sdiff_subset_sdiff_left T hCY
  rw [hpair] at hsub
  have hdom : (Y \ T) \ {a, b} = Y \ C := by
    rw [← habC]; ext i; simp; tauto
  have hdeg (x) (hx : x ∈ Y \ T) :
      ∑ z ∈ (Y \ T).erase x, f ({x, z} ∪ T) = 0 := by
    obtain ⟨hxY, hxT⟩ := mem_sdiff.mp hx
    have he : (Y \ T).erase x = Y \ insert x T := by ext z; simp; tauto
    simpa [he, insert_comm, union_assoc] using
      (hbd (insert x T) (insert_subset hxY (hTC.trans hCY))
        (by rw [card_insert_of_notMem hxT, hsize]))
  have h := sum_edges_delete_pair (g := fun E => f (E ∪ T)) h2 hdeg (hsub (by simp : a ∈ ({a,b} : Finset α)))
    (hsub (by simp : b ∈ ({a,b} : Finset α))) hab
  simpa only [hdom, habC] using h

/-- The distance-two sum on a row of the Johnson graph multiplies its value by
`choose(k,2)`. The equivalent count below chooses the `k-2` retained entries. -/
theorem reconstruct_two_center_sum (h2 : (2 : K) ≠ 0) {Y C : Finset α}
    {f : Finset α → K} {t : ℕ} (hCY : C ⊆ Y) (hC : C.card = t + 2)
    (hbd : ∀ S ⊆ Y, S.card + 1 = C.card → ∑ i ∈ Y \ S, f (insert i S) = 0) :
    ∑ P ∈ (Y \ C).powersetCard 2, ∑ T ∈ C.powersetCard t, f (P ∪ T) =
      (C.card.choose t : K) * f C := by
  rw [sum_comm]
  calc
    _ = ∑ _T ∈ C.powersetCard t, f C := by
      apply sum_congr rfl
      intro T hT
      obtain ⟨hTC, hc⟩ := mem_powersetCard.mp hT
      exact sum_link_outside h2 hCY hTC (by omega) hbd
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- Terms at a determinant index vanish, so each column equation is an
unsigned boundary equation on the complement of its determinant indices. -/
theorem chowdhury_column_sum_restrict {m r : ℕ} (v : Fin m → Fin (r + 2) → K)
    (y : Finset (Fin m) → K) (S U : Finset (Fin m)) :
    (∑ i ∈ (univ \ U) \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S)) =
      ∑ i ∈ univ \ S, y (insert i S) * ∏ u ∈ U, detRow v u (insert i S) := by
  apply sum_subset (sdiff_subset_sdiff_left S (sdiff_subset (s := univ) (t := U)))
  intro i hi hnot
  have hiS := (mem_sdiff.mp hi).2
  have hiU : i ∈ U := by simpa [hiS] using hnot
  rw [prod_eq_zero hiU (detRow_of_mem v (mem_insert_self i S)), mul_zero]

/-- In characteristic three, the six projected five-set weights recover the
weighted parent coordinate exactly for every disjoint row `C` and column pair `U`. -/
theorem reconstruct_chowdhury_fiveSetWeight [CharP K 3]
    {v : Fin 11 → Fin 6 → K} {y : Finset (Fin 11) → K} (hy : InChowdhuryLeftKernel v 2 y)
    {C U : Finset (Fin 11)} (hC : C.card = 5) (hU : U.card = 2) (hd : Disjoint C U) :
    ∑ P ∈ ((univ \ U) \ C).powersetCard 2,
        fiveSetWeight C (fun T => y (P ∪ T) * ∏ u ∈ U, detRow v u (P ∪ T)) =
      y C * ∏ u ∈ U, detRow v u C := by
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    exact one_ne_zero (by linear_combination h3 - hz)
  have hCY : C ⊆ univ \ U := by simpa [subset_sdiff] using hd
  let f (Q : Finset (Fin 11)) := y Q * ∏ u ∈ U, detRow v u Q
  have hbd (S) (hS : S ⊆ univ \ U) (hc : S.card + 1 = C.card) :
      ∑ i ∈ (univ \ U) \ S, f (insert i S) = 0 := by
    exact (chowdhury_column_sum_restrict v y S U).trans
      (hy S U (by omega) hU (subset_sdiff.mp hS).2)
  have h := reconstruct_two_center_sum h2 hCY (t := 3) hC hbd
  change (∑ P ∈ ((univ \ U) \ C).powersetCard 2, ∑ T ∈ C.powersetCard 3, f (P ∪ T)) = f C
  rw [h, hC]
  have ht : ((5 : ℕ).choose 3 : K) = 1 := by
    norm_num [Nat.choose]
    linear_combination 3 * (CharP.cast_eq_zero K 3)
  rw [ht, one_mul]

end TruthMines.FanSubfieldObstruction
