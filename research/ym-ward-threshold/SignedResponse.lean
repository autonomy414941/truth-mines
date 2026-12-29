import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Posterior covariance and the integrated information price

Finite conditional algebra, the loss compared to a reference profile,
and composition of noisy observations with an additive error. The
companion note proves the stochastic and Wilson estimates separately.
-/

set_option autoImplicit false
noncomputable section
namespace SignedResponse

/-- One scalar matrix entry conditional on the observed data.
The hypothesis is the conditional law of total covariance after
centering the difference between the two posterior means. -/
theorem square_cancellation {ι : Type*} [Fintype ι] (p s u v : ι → ℝ)
    (S : ℝ) (ht : ∑ i, p i * (s i - S + u i * v i) = 0) :
    ∑ i, p i * (2*S*u i*v i - (s i-S)^2) =
      ∑ i, p i * (S^2-(s i)^2) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = 2*S * ∑ i, p i * (s i - S + u i * v i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 0 := by rw [ht, mul_zero]

/-- Test the comparison on arbitrary quadratures with nonnegative weights.
Here the weights may already be incorporated into V and P. -/
theorem ratio_comparison {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V P : ι → ℝ) (W Q : κ → ℝ) (c : ℝ)
    (h : ∀ i j, c * V i * Q j ≤ W j * P i) :
    c * (∑ i, V i) * (∑ j, Q j) ≤ (∑ j, W j) * (∑ i, P i) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

/-- Ratio of the two integrals for the inverse-square comparison profile,
written with its elementary primitive t / (1+μt). -/
theorem profile {H μ : ℝ} (hH : 0 < H) (hμ : 0 ≤ μ) :
    ((2*H)/(1+2*H*μ) - H/(1+H*μ))/(H/(1+H*μ)) = 1/(1+2*H*μ) := by
  have h₁ : 0 < 1+H*μ := by positivity
  have h₂ : 0 < 1+2*H*μ := by positivity
  field_simp
  ring

/-- The zero-information case is handled without division.
This version uses a common upper bound on the contraction factor. -/
theorem noisy_chain (h u v : ℕ → ℝ) {δ r : ℝ} (hδ : 0 ≤ δ)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (low : ∀ i, h i ≤ u i + δ)
    (gain : ∀ i, u i ≤ r * v i)
    (high : ∀ i, v i ≤ h (i+1)) (n : ℕ) :
    h 0 ≤ r^n * h n + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : h n ≤ r * h (n+1) + δ := by
      have z := mul_le_mul_of_nonneg_left (high n) hr
      linarith [low n, gain n]
    have le := mul_le_mul_of_nonneg_left step (pow_nonneg hr n)
    have b := mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr' (n := n)) hδ
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- Information fractions on a moving boundary imply physical
decay over the distance travelled. -/
theorem advancing {F s : ℕ → ℝ} (rate : ℝ)
    (h : ∀ i, (Real.exp (rate*(s (i+1)-s i))-1)*F i ≤ F (i+1)-F i)
    (n : ℕ) :
    Real.exp (rate*(s n-s 0))*F 0 ≤ F n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show rate*(s (n+1)-s 0) = rate*(s (n+1)-s n)+rate*(s n-s 0) by ring,
      Real.exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (by linarith [h n])

end SignedResponse
