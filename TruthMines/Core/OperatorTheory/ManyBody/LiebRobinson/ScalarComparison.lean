module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.Volterra

/-!
# Scalar integrated rate and factorial remainder

The exponential comparison profile solves a scalar integral equation.
A volume-dependent uniform rate can be used for the remainder, which
vanishes before the final bound is stated.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

/-- The exponential growth factor with the accumulated, rather than frozen,
interaction strength. -/
noncomputable def growth (C : ℝ) (p : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (2 * C * (∫ r in s..t, p r))

@[simp]
theorem growth_same (C : ℝ) (p : ℝ → ℝ) (s : ℝ) : growth C p s s = 1 := by
  simp [growth]

private theorem continuous_growth (C : ℝ) {p : ℝ → ℝ} (hp : Continuous p) (s : ℝ) :
    Continuous (growth C p s) := by
  exact Real.continuous_exp.comp (continuous_const.mul
    (intervalIntegral.differentiable_integral_of_continuous hp).continuous)

private theorem intervalIntegral_projIcc {a b : ℝ} (hab : a ≤ b)
    (p : ℝ → ℝ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ r in s..t, p (projIcc a b hab r)) = ∫ r in s..t, p r := by
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc a b :=
    Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2) hr
  change p (projIcc a b hab r : ℝ) = p r
  rw [projIcc_of_mem hab hr']

theorem continuousOn_growth {a b : ℝ} (hab : a ≤ b) (C : ℝ)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    ContinuousOn (growth C p s) (Icc a b) := by
  let q := fun r => p (projIcc a b hab r)
  have hq : Continuous q :=
    (continuousOn_iff_continuous_domRestrict.mp hp).comp continuous_projIcc
  apply (continuous_growth C hq s).continuousOn.congr
  intro t ht
  unfold growth
  rw [show (∫ r in s..t, q r) = ∫ r in s..t, p r from intervalIntegral_projIcc hab p hs ht]

theorem one_le_growth (C : ℝ) (hC : 0 ≤ C) {p : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hp : ∀ r ∈ Icc s t, 0 ≤ p r) : 1 ≤ growth C p s t := by
  exact Real.one_le_exp_iff.mpr <| mul_nonneg (mul_nonneg (by norm_num) hC)
    (intervalIntegral.integral_nonneg hst hp)

private theorem integral_rate_mul_growth_continuous (C : ℝ) (hC : 0 < C)
    {p : ℝ → ℝ} (hp : Continuous p) (s t : ℝ) :
    (∫ r in s..t, p r * growth C p s r) = (growth C p s t - 1) / (2 * C) := by
  let F := fun r => growth C p s r / (2 * C)
  have hderiv (r : ℝ) : HasDerivAt F (p r * growth C p s r) r := by
    have hI := intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable s r)
      hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
    have hE := (hI.const_mul (2 * C)).exp
    have hD := hE.div_const (2 * C)
    have heq : Real.exp (2 * C * (∫ u in s..r, p u)) * (2 * C * p r) / (2 * C) =
        p r * growth C p s r := by
      unfold growth
      field_simp [ne_of_gt hC]
    rw [heq] at hD
    exact hD
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hderiv r) ((hp.mul (continuous_growth C hp s)).intervalIntegrable s t)
  simpa [F, sub_div] using hFTC

/-- Integral of the derivative of the comparison exponential on the interval. -/
theorem integral_rate_mul_growth {a b : ℝ} (hab : a ≤ b) (C : ℝ) (hC : 0 < C)
    {p : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (∫ r in s..t, p r * growth C p s r) = (growth C p s t - 1) / (2 * C) := by
  let q := fun r => p (projIcc a b hab r)
  have hq : Continuous q :=
    (continuousOn_iff_continuous_domRestrict.mp hp).comp continuous_projIcc
  have hGrowth (r : ℝ) (hr : r ∈ Icc a b) : growth C q s r = growth C p s r := by
    unfold growth
    rw [show (∫ u in s..r, q u) = ∫ u in s..r, p u from intervalIntegral_projIcc hab p hs hr]
  rw [← hGrowth t ht, ← integral_rate_mul_growth_continuous C hC hq]
  apply intervalIntegral.integral_congr
  intro r hr
  have hr' : r ∈ Icc a b :=
    Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2) hr
  have hqr : q r = p r := by
    dsimp only [q]
    rw [projIcc_of_mem hab hr']
  change p r * growth C p s r = q r * growth C q s r
  rw [hqr, hGrowth r hr']

/-- The remainder after n iterations of the scalar Volterra comparison. -/
noncomputable def factorialRemainder (M s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (2 * M * (t - s)) ^ n / (n.factorial : ℝ)

@[simp]
theorem factorialRemainder_zero (M s t : ℝ) : factorialRemainder M s 0 t = 1 := by
  simp [factorialRemainder]

theorem continuous_factorialRemainder (M s : ℝ) (n : ℕ) :
    Continuous (factorialRemainder M s n) := by
  unfold factorialRemainder
  fun_prop

theorem factorialRemainder_nonneg {M s t : ℝ} (hM : 0 ≤ M) (hst : s ≤ t) (n : ℕ) :
    0 ≤ factorialRemainder M s n t := by
  unfold factorialRemainder
  exact div_nonneg (pow_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst)) _) (by positivity)

theorem integral_factorialRemainder_succ (M s t : ℝ) (n : ℕ) :
    2 * (∫ r in s..t, M * factorialRemainder M s n r) = factorialRemainder M s (n + 1) t := by
  have heq : (fun r => M * factorialRemainder M s n r) =
      fun r => (r - s) ^ n * ((2 * M) ^ n * M / (n.factorial : ℝ)) := by
    funext r
    rw [factorialRemainder, mul_pow]
    ring
  rw [heq, intervalIntegral.integral_mul_const, Volterra.integral_elapsed_pow, factorialRemainder,
    mul_pow (2 * M) (t - s), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  field_simp [ne_of_gt hn, ne_of_gt hnfac]
  ring

theorem tendsto_factorialRemainder (M s t : ℝ) :
    Tendsto (fun n => factorialRemainder M s n t) atTop (𝓝 0) :=
  (Real.summable_pow_div_factorial (2 * M * (t - s))).tendsto_atTop_zero

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
