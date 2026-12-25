module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Width of the coordinate cones in the 78-region spherical partition -/

public section

open scoped BigOperators

namespace TruthMines.Results.BorsukEightDimensionalCover

private theorem sum_sq_le_cap {ι : Type*} (s : Finset ι) (a : ι → ℝ) {c : ℝ}
    (h0 : ∀ j ∈ s, 0 ≤ a j) (hc : ∀ j ∈ s, a j ≤ c) :
    (∑ j ∈ s, (a j)^2) ≤ (∑ j ∈ s, a j) * c := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (hc j hj) (h0 j hj)

private theorem sum_sq_le_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (hne : s.Nonempty) {b u : ℝ} (h0 : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, a j ≤ b)
    (hu : (∑ j ∈ s, a j) ≤ u) :
    (∑ j ∈ s, (a j)^2) ≤ b^2 + (u-b)^2 := by
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image a hne
  have hv := h0 k hk
  have hbound := hb k hk
  by_cases h : a k ≤ u / 2
  · have hsq := sum_sq_le_cap s a h0 (fun j hj => (hmax j hj).trans h)
    have hmul := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ u / 2)
    nlinarith [sq_nonneg (b - u / 2)]
  · let r := s.erase k
    have hr0 : ∀ j ∈ r, 0 ≤ a j := fun j hj => h0 j (Finset.mem_of_mem_erase hj)
    have htotal : (∑ j ∈ r, a j) + a k = ∑ j ∈ s, a j :=
      Finset.sum_erase_add _ _ hk
    have hrest : (∑ j ∈ r, a j) ≤ u - a k := by linarith
    have hr : 0 ≤ ∑ j ∈ r, a j := Finset.sum_nonneg hr0
    have hsq := sum_sq_le_cap r a hr0 (c := u - a k) (fun j hj =>
      (Finset.single_le_sum hr0 hj).trans hrest)
    have hfull : (∑ j ∈ r, (a j)^2) + (a k)^2 = ∑ j ∈ s, (a j)^2 :=
      Finset.sum_erase_add _ _ hk
    have hmul := mul_le_mul_of_nonneg_right hrest (by linarith : 0 ≤ u - a k)
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (by linarith : 0 ≤ b + a k - u)]

/-- After subtracting the smallest transverse coordinate, the remaining mass and the
largest possible coordinate bound the squared transverse radius of an axis region. -/
theorem axis_sq_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) {t m : ℝ}
    (hs : s.card = 6) (hm : 0 ≤ m) (hlo : ∀ j ∈ s, m ≤ a j) (hhi : ∀ j ∈ s, a j ≤ t)
    (hsum : (∑ j ∈ s, a j) - 2*m ≤ (34/25)*t) :
    (∑ j ∈ s, (a j)^2) ≤ (706/625)*t^2 := by
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hn
  have hmt := (hlo j hj).trans (hhi j hj)
  let d := fun i => a i - m
  have hd0 : ∀ i ∈ s, 0 ≤ d i := fun i hi => sub_nonneg.mpr (hlo i hi)
  have hdt : ∀ i ∈ s, d i ≤ t - m := fun i hi => sub_le_sub_right (hhi i hi) _
  have hsumd : (∑ i ∈ s, d i) = (∑ i ∈ s, a i) - 6*m := by
    simp [d, Finset.sum_sub_distrib, hs, nsmul_eq_mul]
  have hcap : (∑ i ∈ s, d i) ≤ (34/25)*t - 4*m := by linarith
  have hsq : (∑ i ∈ s, (a i)^2) =
      (∑ i ∈ s, (d i)^2) + (∑ i ∈ s, d i)*(2*m) + 6*m^2 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have hc : 6*m^2 = ∑ _i ∈ s, m^2 := by simp [hs, nsmul_eq_mul]
    rw [hc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [d]; ring
  have hlin := mul_le_mul_of_nonneg_right hcap (by linarith : 0 ≤ 2*m)
  by_cases h : m ≤ (9/50)*t
  · have h2 := sum_sq_le_two s d ⟨j, hj⟩ hd0 hdt hcap
    nlinarith [mul_nonneg hm (by linarith : 0 ≤ 9*t - 50*m)]
  · have h2 := sum_sq_le_cap s d hd0 hdt
    have h3 := mul_le_mul_of_nonneg_right hcap (sub_nonneg.mpr hmt)
    have hsm := Finset.sum_nonneg hd0
    have h4 : 0 ≤ (34/100)*t - m := by linarith
    nlinarith [mul_nonneg hm h4,
      mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ m - (9/50)*t)]

end TruthMines.Results.BorsukEightDimensionalCover
