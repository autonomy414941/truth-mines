module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Endpoint


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma middle_iff {n : ℕ} (hn : 2 ≤ n) (k : X) :
    k ∈ middle n ↔ 1 < width n * ‖k‖ ∧ ‖k‖ ≤ 1 := by
  change ‖k‖ ∈ Ioc (width n)⁻¹ 1 ↔ _
  rw [mem_Ioc, ← one_div, div_lt_iff₀' (width_pos hn)]

lemma bound_out {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∉ middle n) :
    1 - mix (width n * ‖k‖) ≤ ‖k‖ + bump (width n * ‖k‖) := by
  let t := width n*‖k‖
  have ht : 0 ≤ t := mul_nonneg (width_pos hn).le (norm_nonneg _)
  by_cases h : t ≤ 1
  · apply le_add_of_nonneg_of_le (norm_nonneg k)
    rw [mix_eq,bump,mix,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by change t^2 ≤ t; nlinarith) (by positivity)
  have hv : 1 < ‖k‖ := not_le.mp fun he =>
    hk ((middle_iff hn _).mpr ⟨not_le.mp h,he⟩)
  exact le_add_of_le_of_nonneg
    ((sub_le_self _ (mix_pos _).le).trans hv.le) (bump_nonneg ht)

lemma bound_in {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ middle n) :
    mix (width n * ‖k‖) ≤ bump (width n * ‖k‖) := by
  have ht := ((middle_iff hn _).mp hk).1
  rw [mix,bump,← one_div]
  exact div_le_div_of_nonneg_right ht.le (by positivity)

lemma point_out {n : ℕ} {k : X} (hk : k ∈ zone) (ho : k ∉ middle n) :
    ‖k‖^4 * remainder n k = (‖k‖^4 * bulk k - lead (direction k)) +
      (‖k‖^4 * constraint n k + lead (direction k)) := by
  rw [remainder,indicator_of_mem hk,indicator_of_notMem ho]
  ring

lemma point_in {n : ℕ} {k : X} (h0 : k ≠ 0) (hi : k ∈ middle n) :
    ‖k‖^4 * remainder n k = (‖k‖^4 * bulk k - lead (direction k)) +
      (‖k‖^4 * constraint n k - extra (direction k)) := by
  rw [remainder,indicator_of_mem (middle_subset n hi),indicator_of_mem hi,inter_eq,
    mul_sub,mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h0))]
  ring

lemma on_zone :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → ∀ k ∈ zone, k ≠ 0 →
      |‖k‖^4 * remainder n k| ≤ C * (‖k‖ + bump (width n * ‖k‖)) := by
  obtain ⟨C,hC,H⟩ := bulk_uniform
  obtain ⟨D,hD,J⟩ := end_estimates
  refine ⟨C+2*D,by positivity,fun n hn k hk h0 => ?_⟩
  have ha := H k hk h0
  have hb := J n hn k hk h0
  have ht := bump_nonneg (mul_nonneg (width_pos hn).le (norm_nonneg k))
  by_cases hi : k ∈ middle n
  · rw [point_in h0 hi]
    refine (abs_add_le _ _).trans ((add_le_add ha hb.2).trans ?_)
    have h := mul_le_mul_of_nonneg_left (bound_in hn hi) hD.le
    nlinarith [norm_nonneg k]
  rw [point_out hk hi]
  refine (abs_add_le _ _).trans ((add_le_add ha hb.1).trans ?_)
  have h := mul_le_mul_of_nonneg_left (bound_out hn hi) hD.le
  nlinarith

lemma remainder_bound :
    ∃ C : ℝ, ∀ n, 2 ≤ n → ∀ k : X, k ≠ 0 →
      |‖k‖^4 * remainder n k| ≤ C * (bump ‖k‖ + bump (width n * ‖k‖)) := by
  obtain ⟨C,hC,H⟩ := on_zone
  refine ⟨C*(1+(2*π)^2),fun n hn k h0 => ?_⟩
  have ht := bump_nonneg (mul_nonneg (width_pos hn).le (norm_nonneg k))
  by_cases hk : k ∈ zone
  · refine (H n hn k hk h0).trans ?_
    rw [mul_assoc, mul_add (1+_)]
    exact mul_le_mul_of_nonneg_left (add_le_add (radial_bump hk)
      (le_mul_of_one_le_left ht (by nlinarith))) hC.le
  rw [remainder,indicator_of_notMem hk, mul_zero, abs_zero]
  exact mul_nonneg (by positivity) (add_nonneg (bump_nonneg (norm_nonneg k)) ht)

end

end TruthMines.Results.WilsonThinSlope
