module

public import TruthMines.Results.ExponentialSubspace.Series
import Mathlib.Tactic.GCongr

/-! # A weighted exponential tail bound

Multiply each term by the common scale Q. A nonzero term of order n
must have n+k at least the weight of the row. Its entire contribution
to the weight is therefore absorbed by t^(n+k).
-/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module Finset
open scoped Nat

variable {V I J : Type} [AddCommGroup V] [Module ℚ V] [Fintype J]
variable {A : End ℚ V} {f : J → Dual ℚ V} {e : Basis I ℚ V} {b : J → ℕ}
  {d N t s k : ℕ} {H L M Q : ℝ} {p : ℕ → V} {z : J → ℂ} {y : Dual ℚ V}

private lemma weighted_jet (hc : Control e A f d H)
    (ht : 0 < t) (hL : 0 ≤ L) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hp : ∀ n, Box e L (p n)) (hv : Vanishes A p f b s)
    (hz : ∀ j, Q * ‖z j‖ ≤ M * (t : ℝ)^(s*b j)) (a : ℕ) :
    Q * ‖combine f z ((D A ^ a) p 0)‖ ≤
      (Fintype.card J : ℝ) * (M * t^a * (H^(a+1)*L)) := by
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hH := zero_le_one.trans hc.one
  rw [combine_apply, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hQ).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : a < s*b j
  · rw [hv j a hj, Rat.cast_zero, mul_zero, norm_zero, mul_zero]
    positivity
  rw [norm_mul, ← mul_assoc, complex_norm_rat]
  apply mul_le_mul _ (hc.jet hL hp j a) (norm_nonneg _) (by positivity)
  exact (hz j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (by omega)) hM)

lemma weighted_value (hc : Control e A f d H)
    (ht : 0 < t) (hL : 0 ≤ L) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hdeg : Bounded N p) (hp : ∀ n, Box e L (p n)) (hv : Vanishes A p f b s)
    (hz : ∀ j, Q * ‖z j‖ ≤ M * (t : ℝ)^(s*b j)) (hy : Represents A (combine f z) y)
    (k : ℕ) :
    Q * ‖y (value N 1 ((D A ^ k) p))‖ ≤
      (Fintype.card J * M * L * H^(k+1) * (t : ℝ)^k) * Real.exp (t * H) := by
  have he : HasSum (fun n : ℕ => ((t : ℝ)*H)^n / n !) (Real.exp (t*H)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hu := (hy.derivative hdeg k).mul_left (Q : ℂ)
  have he' := he.mul_left (Fintype.card J * M * L * H^(k+1) * (t : ℝ)^k)
  rw [← complex_norm_rat, ← Real.norm_of_nonneg hQ, ← Complex.norm_real, ← norm_mul]
  apply hu.norm_le_of_bounded he'
  intro n
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ, norm_div, Complex.norm_natCast,
    ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right
    (weighted_jet hc ht hL hM hQ hp hv hz (n+k)) (by positivity)).trans ?_
  exact le_of_eq (by rw [pow_add, pow_add H, pow_add H, mul_pow]; ring)

end TruthMines.ExponentialSubspace
