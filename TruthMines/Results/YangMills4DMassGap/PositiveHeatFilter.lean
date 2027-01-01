module

public import TruthMines.Core.Probability.CarneVaropoulos.Operator
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! The mean-preserving local Chebyshev filter of a positive reversible
heat-bath operator. The binomial approximation on [-1,1] is reused
from Core with exponent 2t and degree cutoff 2d+1; all retained
Chebyshev degrees are even. Shifting the argument therefore halves
the degree. The discarded mass is restored at the constant
coefficient, as required for preservation of the expectation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Polynomial Polynomial.Chebyshev
open TruthMines.Core.Analysis.ChebyshevPower
open scoped InnerProductSpace

namespace TruthMines.Results.YangMills4DMassGap

/-- The shifted polynomial with the retained even-binomial weights. -/
def shiftedHeatTruncation (t d : ℕ) : ℝ[X] :=
  C (((2 : ℝ) ^ (2*t))⁻¹) *
    ∑ k ∈ retained (2*t) (2*d+1),
      ((2*t).choose k : ℝ[X]) * (T ℝ ((k : ℤ) - t)).comp (2*X-1)

/-- The exact source filter, including its constant missing-mass correction. -/
def positiveHeatFilter (t d : ℕ) : ℝ[X] :=
  shiftedHeatTruncation t d + C (discardedMass (2*t) (2*d+1))

private theorem walkIndex_even (t k : ℕ) :
    walkIndex (2*t) k = ((k : ℤ) - t) * 2 := by
  unfold walkIndex
  push_cast
  ring

private theorem retained_half_degree {t d k : ℕ} (hk : k ∈ retained (2*t) (2*d+1)) :
    ((k : ℤ) - t).natAbs ≤ d := by
  have h := (Finset.mem_filter.mp hk).2
  rw [walkIndex_even, Int.natAbs_mul] at h
  norm_num at h
  omega

theorem shiftedHeatTruncation_degree_le (t d : ℕ) :
    (shiftedHeatTruncation t d).natDegree ≤ d := by
  unfold shiftedHeatTruncation
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine natDegree_mul_le.trans ?_
  have hchoose : (((2*t).choose k : ℝ[X])).natDegree = 0 := by simp
  rw [hchoose, zero_add]
  refine natDegree_comp_le.trans ?_
  rw [natDegree_T]
  have hlinear : ((2*X-1 : ℝ[X])).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
  exact (Nat.mul_le_mul (retained_half_degree hk) hlinear).trans_eq (mul_one d)

theorem positiveHeatFilter_degree_le (t d : ℕ) :
    (positiveHeatFilter t d).natDegree ≤ d :=
  natDegree_add_le_of_degree_le (shiftedHeatTruncation_degree_le t d) (by simp)

/-- The exact reduction to the adopted Chebyshev truncation. -/
theorem shiftedHeatTruncation_eval_sq (t d : ℕ) (x : ℝ) :
    (shiftedHeatTruncation t d).eval (x^2) =
      (approximation (2*t) (2*d+1)).eval x := by
  simp only [shiftedHeatTruncation, approximation, eval_mul, eval_C, eval_finsetSum,
    eval_natCast, eval_comp, eval_sub, eval_X, eval_ofNat, eval_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [walkIndex_even, T_mul, T_two, eval_comp]
  simp [eval_mul, eval_sub, eval_pow, eval_X]

private theorem approximation_eval_one_add_mass (n d : ℕ) :
    (approximation n d).eval 1 + discardedMass n d = 1 := by
  simp only [approximation, discardedMass, eval_mul, eval_C, eval_finsetSum,
    eval_natCast, T_eval_one, mul_one, ← mul_add]
  have hsum : (∑ k ∈ retained n d, (n.choose k : ℝ)) +
      (∑ k ∈ discarded n d, (n.choose k : ℝ)) = (2:ℝ)^n := by
    unfold retained discarded
    calc
      _ = ∑ k ∈ range (n+1), (n.choose k : ℝ) := by
        simpa only [not_le] using Finset.sum_filter_add_sum_filter_not
          (range (n+1)) (fun k => (walkIndex n k).natAbs ≤ d) (fun k => (n.choose k : ℝ))
      _ = _ := by exact_mod_cast Nat.sum_range_choose n
  rw [hsum, inv_mul_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)]

/-- Restoring the discarded mass is essential to this exact value. -/
theorem positiveHeatFilter_eval_one (t d : ℕ) :
    (positiveHeatFilter t d).eval 1 = 1 := by
  unfold positiveHeatFilter
  have h := shiftedHeatTruncation_eval_sq t d (1:ℝ)
  simp only [one_pow] at h
  rw [eval_add, eval_C, h]
  exact approximation_eval_one_add_mass (2*t) (2*d+1)

@[simp] theorem positiveHeatFilter_zero (d : ℕ) : positiveHeatFilter 0 d = 1 := by
  have hR : retained 0 (2*d+1) = {0} := by
    ext k
    simp [retained, walkIndex]
    rintro rfl
    simp
  have hD : discarded 0 (2*d+1) = ∅ := by
    ext k
    simp [discarded, walkIndex]
    rintro rfl
    simp
  simp [positiveHeatFilter, shiftedHeatTruncation, hR, hD, discardedMass]

/-- For every point of the true positive spectrum the error is controlled
by twice the exact omitted mass of the even binomial walk. -/
theorem positiveHeatFilter_error_le_mass (t d : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(positiveHeatFilter t d).eval x - x^t| ≤ 2 * discardedMass (2*t) (2*d+1) := by
  have hsqrt : |Real.sqrt x| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt hx₀]
  have h := approximation_error_le_mass (2*t) (2*d+1) hsqrt
  rw [← shiftedHeatTruncation_eval_sq, Real.sq_sqrt hx₀,
    pow_mul, Real.sq_sqrt hx₀] at h
  simp only [positiveHeatFilter, eval_add, eval_C]
  rw [show (shiftedHeatTruncation t d).eval x + discardedMass (2*t) (2*d+1) - x^t =
    ((shiftedHeatTruncation t d).eval x - x^t) + discardedMass (2*t) (2*d+1) by ring]
  exact (abs_add_le _ _).trans (by
    rw [abs_of_nonneg (discardedMass_nonneg _ _)]
    linarith)

/-- The even-walk parity gains the precise exponent (d+1)^2/t. -/
theorem positiveHeatDiscardedMass_le (t d : ℕ) (ht : 0 < t) :
    discardedMass (2*t) (2*d+1) ≤ 2 * Real.exp (-((d:ℝ)+1)^2/t) := by
  have h := discardedMass_le (2*t) (2*d+1) (by omega)
  have he : -(((2*d+1:ℕ):ℝ)+1)^2 / (2*((2*t:ℕ):ℝ)) =
      -((d:ℝ)+1)^2/t := by
    push_cast
    have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp [ht']
    ring
  rwa [he] at h

theorem positiveHeatFilter_error_le (t d : ℕ) (ht : 0 < t) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(positiveHeatFilter t d).eval x - x^t| ≤ 4 * Real.exp (-((d:ℝ)+1)^2/t) :=
  (positiveHeatFilter_error_le_mass t d hx₀ hx₁).trans (by
    have h := positiveHeatDiscardedMass_le t d ht
    linarith)

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual bounded-operator norm error follows from the continuous
functional calculus for a positive contraction in the Loewner order. -/
theorem norm_positiveHeatFilter_error_le_mass (Q : H →L[ℂ] H)
    (hQ₀ : 0 ≤ Q) (hQ₁ : Q ≤ 1) (t d : ℕ) :
    ‖aeval Q (positiveHeatFilter t d) - Q^t‖ ≤ 2 * discardedMass (2*t) (2*d+1) := by
  have hc : 0 ≤ 2 * discardedMass (2*t) (2*d+1) :=
    mul_nonneg (by norm_num) (discardedMass_nonneg _ _)
  rcases subsingleton_or_nontrivial H with h | h
  · have hz : aeval Q (positiveHeatFilter t d) - Q^t = 0 := Subsingleton.elim _ _
    simpa [hz] using hc
  have hnorm : ‖Q‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg Q hQ₀).mpr hQ₁
  have he : cfc (positiveHeatFilter t d - X^t).eval Q =
      aeval Q (positiveHeatFilter t d) - Q^t := by
    rw [cfc_polynomial _ _ (IsSelfAdjoint.of_nonneg hQ₀), map_sub, map_pow, aeval_X]
  rw [← he]
  apply norm_cfc_le hc
  intro x hx
  have hx₀ : 0 ≤ x := spectrum_nonneg_of_nonneg hQ₀ hx
  have hx₁ : x ≤ 1 := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem hx).trans hnorm)
  simpa only [eval_sub, eval_pow, eval_X, Real.norm_eq_abs] using
    positiveHeatFilter_error_le_mass t d hx₀ hx₁

theorem norm_positiveHeatFilter_error_le (Q : H →L[ℂ] H)
    (hQ₀ : 0 ≤ Q) (hQ₁ : Q ≤ 1) (t d : ℕ) (ht : 0 < t) :
    ‖aeval Q (positiveHeatFilter t d) - Q^t‖ ≤ 4 * Real.exp (-((d:ℝ)+1)^2/t) :=
  (norm_positiveHeatFilter_error_le_mass Q hQ₀ hQ₁ t d).trans (by
    have h := positiveHeatDiscardedMass_le t d ht
    linarith)

omit [CompleteSpace H] in
/-- Exact preservation of a fixed vector, e.g. the constant function in
the Hilbert-space representation of a probability-preserving heat bath. -/
theorem positiveHeatFilter_fixed_vector (Q : H →L[ℂ] H) (e : H)
    (he : Q e = e) (t d : ℕ) :
    (aeval Q (positiveHeatFilter t d)) e = e := by
  have hp (j : ℕ) : (Q^j) e = e := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, he]
  rw [aeval_eq_sum_range]
  simp only [_root_.sum_apply, smul_apply, hp, ← Finset.sum_smul]
  have hcoeff := (eval_eq_sum_range (p := positiveHeatFilter t d) (1:ℝ)).symm.trans
    (positiveHeatFilter_eval_one t d)
  simp only [one_pow, mul_one] at hcoeff
  rw [hcoeff, one_smul]

/-- A fixed-vector inner product is preserved by the polynomial of the
actual self-adjoint operator. In a probability L² space the fixed vector
is the constant function; this is the exact expectation-preservation step. -/
theorem positiveHeatFilter_preserves_inner (Q : H →L[ℂ] H) (hQ : IsSelfAdjoint Q)
    (e v : H) (he : Q e = e) (t d : ℕ) :
    ⟪e, (aeval Q (positiveHeatFilter t d)) v⟫_ℂ = ⟪e,v⟫_ℂ := by
  have hs : IsSelfAdjoint (aeval Q (positiveHeatFilter t d)) := by
    rw [← cfc_polynomial _ _ hQ]
    exact IsSelfAdjoint.cfc
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hs.star_eq, positiveHeatFilter_fixed_vector Q e he t d]

omit [CompleteSpace H] in
/-- A true one-step support filtration gives support enlargement by
at most d for the local polynomial (rather than by the heat time t).
The one-step locality of the underlying operator is a separate input. -/
theorem positiveHeatFilter_mem_local (Q : H →L[ℂ] H) (S : ℕ → Submodule ℝ H)
    (hmono : Monotone S) (hstep : ∀ n (v : H), v ∈ S n → Q v ∈ S (n+1))
    {i : ℕ} {v : H} (hv : v ∈ S i) (t d : ℕ) :
    (aeval Q (positiveHeatFilter t d)) v ∈ S (i+d) := by
  have hp (j : ℕ) : (Q^j) v ∈ S (i+j) := by
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hstep (i+j) _ ih
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (positiveHeatFilter_degree_le t d)) Q]
  simp only [_root_.sum_apply, smul_apply]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  exact (S (i+d)).smul_mem _ ((hmono (by omega : i+j ≤ i+d)) (hp j))

end Operator

end TruthMines.Results.YangMills4DMassGap
