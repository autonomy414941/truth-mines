module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.LineError
public import TruthMines.Results.WilsonThinSlope.SpinBounds


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def lineForm (n : ℕ) (k : X) (i : Axis) (a : ℤ) : Jet :=
  let u := series i n ‖k‖ (k i) a
  mul u (dagger u)

lemma lineForm_bound (n : ℕ) (k : X) (i : Axis) (a : ℤ) :
    ‖lineForm n k i a‖ ≤ ‖jetMul‖ * powerWire n k i a := by
  apply (mul_bound _ _).trans
  rw [norm_dagger, mul_assoc, powerWire, sq]

lemma lineForm_sum {n : ℕ} (hn : 2 ≤ n) (k : X) (i : Axis) :
    ∑ a ∈ band n, lineForm n k i a = atom 1 :=
  dft_unit hn (k i) (‖k‖/n) i

lemma flatAmp_off {i l : Axis} (hi : i ≠ l) (n : ℕ) (k : X) (h : Lattice) :
    flatAmp n k h i l = 0 := by
  by_cases hh : h = 0 <;>
    simp [flatAmp, hh, sandwich, eye, hi, mul_zero_left, mul_zero_right]

lemma flatAmp_diag (n : ℕ) (k : X) (i : Axis) (j : L3) (a : ℤ) :
    flatAmp n k (combine i j a) i i - green₃ n j • lineForm n k i a =
      scaleGap n k i j a • lineForm n k i a := by
  rw [scaleGap, sub_smul]
  congr 1
  by_cases hh : combine i j a = 0
  · simp [flatAmp,hh]
  simp only [flatAmp, ite_eq_right hh, Pi.smul_apply, sandwich, eye, ite_true,
    mul_one_right, wave, wire_in_slice, lineForm]

lemma flat_high_diag {n : ℕ} (hn : 2 ≤ n) (k : X) (i : Axis) :
    (highFlat n k - gPart n • eye) i i =
      ((n:ℝ)^3)⁻¹ • ∑ j ∈ slab n, ∑ a ∈ band n, scaleGap n k i j a • lineForm n k i a := by
  simp only [highFlat, gPart, gridMean, Pi.sub_apply, Pi.smul_apply, eye, ite_true,
    Finset.sum_apply, smul_eq_mul, mul_smul, Finset.sum_smul]
  rw [slice_sum i, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← lineForm_sum hn k i, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => flatAmp_diag n k i j a

lemma flat_error :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone,
      ‖highFlat n k - gPart n • eye‖ ≤ C * ‖k‖ * cutMean n := by
  obtain ⟨C,hC,H⟩ := line_error
  refine ⟨(1+‖jetMul‖)*C,by positivity,fun n hn k hk => ?_⟩
  have h := cutMean_nn n
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  by_cases h₀ : i = l
  case neg =>
    simp only [highFlat, Pi.sub_apply, Pi.smul_apply, eye, ite_eq_right h₀, Finset.sum_apply,
      flatAmp_off h₀, Finset.sum_const_zero, smul_zero, sub_zero, norm_zero]
    positivity
  subst l
  rw [flat_high_diag hn, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)^3)⁻¹)]
  rw [cutMean, gridMean, smul_eq_mul, mul_left_comm _ ((n:ℝ)^3)⁻¹, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans ?_
  rw [mul_assoc (1+‖jetMul‖), mul_assoc (1+‖jetMul‖)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (H n hn k hk i j hj) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [lineError, mul_left_comm (1+‖jetMul‖), norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((lineForm_bound _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))) (abs_nonneg _)

lemma high_error :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ k ∈ zone,
      ‖high n k - gPart n • eye‖ ≤ C * ‖k‖ * cutMean n := by
  obtain ⟨C,hC,H⟩ := flat_error
  obtain ⟨D,hD,F⟩ := spin_error
  refine ⟨D+C,by positivity,fun n hn k hk => ?_⟩
  rw [add_mul, add_mul]
  rw [← sub_add_sub_cancel (high n k) (highFlat n k) (gPart n • eye)]
  exact (norm_add_le _ _).trans (add_le_add (F n hn k hk) (H n hn k hk))

end

end TruthMines.Results.WilsonThinSlope
