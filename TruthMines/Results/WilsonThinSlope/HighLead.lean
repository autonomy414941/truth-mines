module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.FlatError


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma leading_entry (s t : ℝ) (u : X) (c : Axis → Jet) (i : Axis) :
    (sandwich c (inv (rayA s t u)) i i 0).re =
      (radial t u)⁻¹ * ‖c i 0‖^2 := by
  rw [sandwich_zero_entry, inv_zero_entry, ite_eq_left rfl, rayLead, mul_comm (c i 0),
    mul_assoc, mul_comm (c i 0), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp [-Complex.ofReal_pow]

lemma amp_entry (n : ℕ) (k : X) (h : Lattice) (i : Axis) :
    (amp n k h i i 0).re =
      (if h = 0 then 0 else (dispersion (fine n k h))⁻¹) * ‖wave n k h i 0‖^2 := by
  by_cases hh : h = 0
  · simp [hh, amp]
  have hd := dispersion_radial ‖fine n k h‖ (direction (fine n k h))
  rw [radial_direction] at hd
  rw [amp, ite_eq_right hh, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    Complex.smul_re, smul_eq_mul, ampInv, leading_entry, ite_eq_right hh, hd, mul_inv, mul_assoc]

lemma wire_mass {n : ℕ} (hn : 2 ≤ n) (k : X) (i : Axis) (j : L3) :
    ∑ a ∈ band n, ‖wave n k (combine i j a) i 0‖^2 = 1 := by
  have h := dft_sq_sum hn (k i) (strokes i n ‖k‖) 0
  have hn' := cast_pos hn
  simp only [wave, wire_in_slice, series]
  rw [h]
  simp [strokes, seed, line, jet, hn'.ne']

lemma high_lead {n : ℕ} (hn : 2 ≤ n) {k : X} (hk : k ∈ zone) :
    Lead (1/32) (high n k) := by
  intro i
  rw [high, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Complex.smul_re, smul_eq_mul,
    Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Complex.re_sum, slice_sum i]
  rw [show (1/32:ℝ) = (1/16)/2 by norm_num]
  apply grid_floor hn (by norm_num)
  · refine Finset.sum_nonneg fun a ha => ?_
    rw [amp_entry]
    have h : 0 ≤ dispersion (fine n k (combine i 0 a)) := by unfold dispersion; positivity
    split <;> positivity
  intro j hj h0
  calc
    (1/16:ℝ) = (1/16) * ∑ a ∈ band n, ‖wave n k (combine i j a) i 0‖^2 := by
      rw [wire_mass hn, mul_one]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hh : combine i j a ≠ 0 := by simp [combine_zero,h0]
      have he := fine_mem hn hk ((combine_mem i).mpr ⟨ha,hj⟩)
      rw [amp_entry, ite_eq_right hh, ← one_div]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (dispersion_pos he (high_ne hn hk hh)) (dispersion_le _))
        (sq_nonneg _)

end

end TruthMines.Results.WilsonThinSlope
