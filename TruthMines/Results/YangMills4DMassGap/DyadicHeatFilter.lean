module

public import TruthMines.Results.YangMills4DMassGap.PositiveHeatFilter
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The exact dyadic-scale choices of the filtered slow-mode argument,
including the floor, degree, constant correction, and polynomial
support bound. No estimate on a physical slow-mode or covariance
is assumed or asserted here. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open scoped InnerProductSpace

namespace TruthMines.Results.YangMills4DMassGap

/-- Stochastic heat-bath time, not Euclidean temporal coordinate. -/
def dyadicHeatTime (L : ℕ) : ℕ :=
  ⌊(L:ℝ)^2 / (1024 * Real.log (L:ℝ))⌋₊

def dyadicHeatDegree (L : ℕ) : ℕ := L/8-1

def dyadicHeatPolynomial (L : ℕ) : ℝ[X] :=
  positiveHeatFilter (dyadicHeatTime L) (dyadicHeatDegree L)

theorem dyadicHeatPolynomial_degree_le (L : ℕ) :
    (dyadicHeatPolynomial L).natDegree ≤ dyadicHeatDegree L :=
  positiveHeatFilter_degree_le _ _

@[simp] theorem dyadicHeatPolynomial_eval_one (L : ℕ) :
    (dyadicHeatPolynomial L).eval 1 = 1 :=
  positiveHeatFilter_eval_one _ _

/-- The integer degree and the exact floor in the source give a stronger
tail exponent than the required twelve logarithms. -/
theorem dyadicHeatExponent_ge {L : ℕ} (hL : 8 ≤ L) (hdiv : 8 ∣ L)
    (ht : 0 < dyadicHeatTime L) :
    12 * Real.log (L:ℝ) ≤ ((dyadicHeatDegree L : ℝ)+1)^2/(dyadicHeatTime L : ℝ) := by
  have hLr : (1:ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log (L:ℝ) := Real.log_pos hLr
  have ht' : (0:ℝ) < dyadicHeatTime L := by exact_mod_cast ht
  have hf := Nat.floor_le (div_nonneg (sq_nonneg (L:ℝ))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1024) hlog.le))
  change (dyadicHeatTime L : ℝ) ≤ (L:ℝ)^2/(1024*Real.log (L:ℝ)) at hf
  have hfb := (le_div_iff₀ (by positivity : 0 < 1024*Real.log (L:ℝ))).mp hf
  have hn : 1 ≤ L/8 := by omega
  have hcast : ((dyadicHeatDegree L:ℝ)+1) = (L:ℝ)/8 := by
    have hdn : dyadicHeatDegree L + 1 = L/8 := by
      unfold dyadicHeatDegree
      omega
    have hmul : (L/8)*8 = L := Nat.div_mul_cancel hdiv
    have he : (((L/8 : ℕ):ℝ)*8) = (L:ℝ) := by exact_mod_cast hmul
    rw [← Nat.cast_one, ← Nat.cast_add, hdn]
    linarith
  apply (le_div_iff₀ ht').mpr
  rw [hcast]
  nlinarith [mul_nonneg hlog.le ht'.le]

private theorem exp_neg_twelve_log {L : ℕ} (hL : 8 ≤ L) :
    Real.exp (-(12 * Real.log (L:ℝ))) = 1/(L:ℝ)^12 := by
  rw [Real.exp_neg, show (12:ℝ)*Real.log (L:ℝ) = (12:ℕ)*Real.log (L:ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log (by exact_mod_cast (show 0 < L by omega))]
  exact inv_eq_one_div _

/-- The source scalar estimate, including all divisible scales with zero
heat time (where the filter is exactly constant). -/
theorem dyadicHeatPolynomial_error_le {L : ℕ} (hL : 8 ≤ L) (hdiv : 8 ∣ L)
    {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(dyadicHeatPolynomial L).eval x - x^(dyadicHeatTime L)| ≤ 4/(L:ℝ)^12 := by
  by_cases ht : dyadicHeatTime L = 0
  · simp [dyadicHeatPolynomial, ht]
    positivity
  · have ht' : 0 < dyadicHeatTime L := Nat.pos_of_ne_zero ht
    refine (positiveHeatFilter_error_le _ _ ht' hx₀ hx₁).trans ?_
    have he := Real.exp_le_exp.mpr (neg_le_neg (dyadicHeatExponent_ge hL hdiv ht'))
    rw [exp_neg_twelve_log hL] at he
    simpa only [mul_one_div, neg_div] using mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual positive self-adjoint contraction estimate of Step 4:
the local polynomial preserves constants and approximates long heat
evolution with error at most 4 L^{-12}. -/
theorem norm_dyadicHeatPolynomial_error_le (Q : H →L[ℂ] H) (hQ₀ : 0 ≤ Q) (hQ₁ : Q ≤ 1)
    {L : ℕ} (hL : 8 ≤ L) (hdiv : 8 ∣ L) :
    ‖aeval Q (dyadicHeatPolynomial L) - Q^(dyadicHeatTime L)‖ ≤ 4/(L:ℝ)^12 := by
  by_cases ht : dyadicHeatTime L = 0
  · simp [dyadicHeatPolynomial, ht]
    positivity
  · have ht' : 0 < dyadicHeatTime L := Nat.pos_of_ne_zero ht
    refine (norm_positiveHeatFilter_error_le Q hQ₀ hQ₁ _ _ ht').trans ?_
    have he := Real.exp_le_exp.mpr (neg_le_neg (dyadicHeatExponent_ge hL hdiv ht'))
    rw [exp_neg_twelve_log hL] at he
    simpa only [mul_one_div, neg_div] using mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)

omit [CompleteSpace H] in
theorem dyadicHeatPolynomial_fixed_vector (Q : H →L[ℂ] H) (e : H)
    (he : Q e = e) (L : ℕ) :
    (aeval Q (dyadicHeatPolynomial L)) e = e :=
  positiveHeatFilter_fixed_vector Q e he _ _

end Operator

/-- Source width arithmetic for the averaging window convolved with its
m short uniform weights, then enlarged by d on each side. -/
theorem dyadicHeatFilter_width_le {L : ℕ} (hL : 8 ≤ L) (hdiv : 8 ∣ L)
    (m : ℕ) :
    L/8-1 + m*(L/(8*m)-1) + 2 + 2*dyadicHeatDegree L ≤ L/2 := by
  have hm : m*(L/(8*m)-1) ≤ L/8 := by
    calc
      _ ≤ m*(L/(8*m)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = m*((L/8)/m) := by rw [Nat.div_div_eq_div_mul]
      _ ≤ L/8 := Nat.mul_div_le _ _
  have hd : (L/8)*8 = L := Nat.div_mul_cancel hdiv
  have hhalf : L/2 = 4*(L/8) := by omega
  rw [hhalf]
  unfold dyadicHeatDegree
  omega

end TruthMines.Results.YangMills4DMassGap
