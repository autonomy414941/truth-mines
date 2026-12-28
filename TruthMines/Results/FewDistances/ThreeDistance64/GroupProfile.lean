module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

/-! # The exact sixty-five-mark outer profile -/

@[expose] public section

open scoped BigOperators

namespace TruthMines.FewDistances.ThreeDistance64

private theorem sum_counts_le_mul_card {ι : Type*} (F : Finset ι) (n : ι → ℕ) (b : ℕ)
    (h : ∀ i ∈ F, n i ≤ b) :
    ∑ i ∈ F, n i ≤ F.card * b := by
  calc
    _ ≤ ∑ _i ∈ F, b := Finset.sum_le_sum h
    _ = _ := by simp

/-- If every outer group has at most sixteen marks, the
sixty-five-mark configuration and the five-group cap force five groups. -/
theorem exactly_five_groups_of_65 {ι : Type*} (G : Finset ι) (n : ι → ℕ)
    (hG : G.card ≤ 5) (ht : ∑ i ∈ G, n i = 65) (h : ∀ i ∈ G, n i ≤ 16) : G.card = 5 := by
  have hb := sum_counts_le_mul_card G n 16 h
  rw [ht] at hb
  omega

/-- A determinant-preserving exchange of omitted groups would allow two
ceilings of eight, incompatible with sixty-five marks. -/
theorem group_profile_not_two_small {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (n : ι → ℕ) (hG : G.card ≤ 5)
    (ht : ∑ i ∈ G, n i = 65) (h : ∀ i ∈ G, n i ≤ 16)
    {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j) (hni : n i ≤ 8) (hnj : n j ≤ 8) :
    False := by
  let R := (G.erase i).erase j
  have hje : j ∈ G.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
  have hc₁ := Finset.card_erase_add_one hi
  have hc₂ := Finset.card_erase_add_one hje
  have hR : R.card ≤ 3 := by dsimp [R]; omega
  have hsum₁ := Finset.sum_erase_add G n hi
  have hsum₂ := Finset.sum_erase_add (G.erase i) n hje
  change (∑ k ∈ R, n k) + n j = ∑ k ∈ G.erase i, n k at hsum₂
  have hsum := sum_counts_le_mul_card R n 16
    (fun k hk => h k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
  omega

/-- Once the omitted group is a singleton, all four other groups must
attain the individual cap. -/
theorem group_profile_full_off_singleton {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (n : ι → ℕ) (hG : G.card ≤ 5)
    (ht : ∑ i ∈ G, n i = 65) (h : ∀ i ∈ G, n i ≤ 16) {i : ι}
    (hi : i ∈ G) (hni : n i = 1) :
    ∀ j ∈ G.erase i, n j = 16 := by
  have hcG := exactly_five_groups_of_65 G n hG ht h
  have hcE : (G.erase i).card = 4 := by
    have he := Finset.card_erase_add_one hi
    omega
  have hs : ∑ j ∈ G.erase i, n j = 64 := by
    have he := Finset.sum_erase_add G n hi
    omega
  intro j hj
  have hjb : n j ≤ 16 := h j (Finset.mem_of_mem_erase hj)
  by_contra hjn
  have hjl : n j < 16 := lt_of_le_of_ne hjb hjn
  have hlt : ∑ k ∈ G.erase i, n k < ∑ _k ∈ G.erase i, 16 :=
    Finset.sum_lt_sum (fun k hk => h k (Finset.mem_of_mem_erase hk)) ⟨j,hj,hjl⟩
  rw [hs] at hlt
  simp [hcE] at hlt

end TruthMines.FewDistances.ThreeDistance64
