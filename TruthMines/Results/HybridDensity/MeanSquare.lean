module

public import TruthMines.Core.NumberTheory.Sieve.DivisorSubpower
public import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stability of coefficient mean squares under Dirichlet convolution

At exponent 1 + δ, Cauchy's inequality costs one divisor function.
We apply the classical divisor bound with exponent δ/2 to absorb it.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open ArithmeticFunction Finset Complex
open TruthMines.Core.NumberTheory.Sieve

def finiteMean (u : ArithmeticFunction ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Summable (fun n : ℕ => (u n) ^ 2 / (n : ℝ) ^ (1 + δ))

private def sqCoeff (u : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => ((u n ^ 2 : ℝ) : ℂ), by simp⟩

private theorem sq_series {u : ArithmeticFunction ℝ} (hu : finiteMean u)
    {δ : ℝ} (hδ : 0 < δ) :
    LSeriesSummable (sqCoeff u) (((1 + δ : ℝ)) : ℂ) := by
  apply Summable.of_norm
  refine (hu δ hδ).congr (fun n => ?_)
  rw [LSeries.norm_term_eq, ofReal_re]
  split
  · subst n; simp
  · rw [sqCoeff, coe_mk, norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

private theorem norm_sq_prod (u v : ArithmeticFunction ℝ) (n : ℕ) :
    ‖(sqCoeff u * sqCoeff v) n‖ =
      ∑ i ∈ n.divisorsAntidiagonal, (u i.1 * v i.2) ^ 2 := by
  have h : (sqCoeff u * sqCoeff v) n =
      ((∑ i ∈ n.divisorsAntidiagonal, (u i.1 * v i.2) ^ 2 : ℝ) : ℂ) := by
    rw [mul_apply, ofReal_sum]
    exact sum_congr rfl (fun i _ => by rw [mul_pow, ofReal_mul]; rfl)
  rw [h, norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]

private theorem square_prod_le (u v : ArithmeticFunction ℝ) (n : ℕ) :
    (u * v) n ^ 2 ≤ (n.divisors.card : ℝ) * ‖(sqCoeff u * sqCoeff v) n‖ := by
  rw [norm_sq_prod, mul_apply, show n.divisors.card = n.divisorsAntidiagonal.card by
    rw [← Nat.map_div_right_divisors, card_map]]
  exact sq_sum_le_card_mul_sum_sq

theorem finiteMean.mul {u v : ArithmeticFunction ℝ} (hu : finiteMean u) (hv : finiteMean v) :
    finiteMean (u * v) := by
  intro δ hδ
  obtain ⟨C, hC, hc⟩ := card_divisors_le_rpow (half_pos hδ)
  have hs := ArithmeticFunction.LSeriesSummable_mul
    (sq_series hu (half_pos hδ)) (sq_series hv (half_pos hδ))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hs.norm.mul_left C)
  change (u * v) n ^ 2 / (n : ℝ) ^ (1 + δ) ≤
    C * ‖LSeries.term (fun i => (sqCoeff u * sqCoeff v) i) (↑(1 + δ / 2 : ℝ)) n‖
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.norm_term_eq, ite_eq_right hn, ofReal_re]
  have hmain := (square_prod_le u v n).trans
    (mul_le_mul_of_nonneg_right (hc n (Nat.one_le_iff_ne_zero.mpr hn)) (norm_nonneg _))
  refine (div_le_div_of_nonneg_right hmain (by positivity)).trans (le_of_eq ?_)
  rw [show 1 + δ = δ / 2 + (1 + δ / 2) by ring, Real.rpow_add hn']
  have hp := Real.rpow_pos_of_pos hn' (δ / 2)
  field_simp

theorem finiteMean.pow {u : ArithmeticFunction ℝ} (hu : finiteMean u) (d : ℕ) :
    finiteMean (u ^ d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    intro δ hδ
    apply summable_of_ne_finset_zero (s := {1})
    intro n hn
    rw [one_apply_ne (by simpa using hn)]
    simp
  | succ d ih =>
    rw [pow_succ]
    exact ih.mul hu

end TruthMines.Results.HybridDensity

