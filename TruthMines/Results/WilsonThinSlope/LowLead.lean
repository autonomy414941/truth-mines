module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Central
public import TruthMines.Results.WilsonThinSlope.Summation


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma phase_floor {c : ℝ} (hc : 0 < c)
    (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x) {x : ℝ} (hx : |x| ≤ π) :
    c * |x| ≤ ‖1-phase x‖ := by
  have h := hs (x/2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
                         linarith [Real.pi_pos])
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [phase_norm_sq, two_sin_half, mul_comm x, mul_pow, mul_pow, sq_abs]
  gcongr

lemma wire_floor {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x)
    {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (i : Axis) :
    c ≤ ‖wave n k 0 i 0‖ := by
  have hn' := cast_pos hn
  rw [wave_central]
  by_cases h0 : k i = 0
  · simp [h0, series, strokes, dft, seed, line, jet, sample, phase_zero, hn'.ne', hc']
  have h := congrFun (dft_by_parts hn (k i) 0 (strokes i n ‖k‖)) 0
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul] at h
  have he (a : ℕ) : strokes i n ‖k‖ a 0 = 1 := rfl
  simp only [he, sub_self, mul_zero, Finset.sum_const_zero, add_zero, mul_one] at h
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h0)
  refine (phase_floor hc hs (hk i)).trans ?_
  rw [← h, norm_mul, norm_mul, Complex.norm_natCast, series, ← mul_assoc, mul_comm _ |k i|]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (phase_move _) hn'.le).trans ?_
  rw [sample, Int.cast_zero, mul_zero, add_zero, abs_div, abs_of_pos hn',
    mul_div_cancel₀ _ hn'.ne']

lemma radial_upper {u : X} (hu : ‖u‖ = 1) (t : ℝ) : radial t u ≤ 1 := by
  have h : ∑ i, u i ^ 2 = 1 := by rw [Fin.sum_univ_four, ← norm_sq_four, hu, one_pow]
  refine le_trans ?_ h.le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)

lemma low_lead {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x)
    {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) :
    Lead (c^2) (low n k) := by
  intro i
  have hu := direction_unit h0
  have hp := radial_pos hu (center_ray hn hk h0).2.2.2
  have hh := radial_upper hu (‖k‖/n)
  rw [low, centerA, leading_entry]
  refine (pow_le_pow_left₀ hc.le (wire_floor hc hc' hs hn hk i) _).trans ?_
  exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ hp).mpr hh)

lemma strength_low {c : ℝ} (hc : 0 < c) (hs : ∀ x, |x| ≤ 3*π/4 → c ≤ Real.sinc x)
    {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) : c^2 ≤ strength (gradient k) := by
  rw [gradient, strength_grad, le_div_iff₀ (pow_pos (norm_pos_iff.mpr h0) _)]
  exact dispersion_lower hc hs (extended_zone hk) h0

lemma strength_flat {u : X} (hu : ‖u‖ = 1) : strength (flatG u) = 1 := by
  simp [strength, flatG, line, jet, Fin.sum_univ_four, ← norm_sq_four, hu]

end

end TruthMines.Results.WilsonThinSlope
