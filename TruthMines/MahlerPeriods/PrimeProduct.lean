module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Spec
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The local factors at primes of the base

For an integral digit base, the product of the norms over the primes
dividing the base cancels its size at the real place. Consequently two
coordinates that are powers of the base cost nothing in the product.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Finset

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem product_prime {S : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∈ S) :
    (∏ v : S, ‖(p.val : ℚ_[v.val.val])‖) = (p.val : ℝ)⁻¹ := by
  rw [Fintype.prod_eq_single ⟨p, hp⟩]
  · exact Padic.norm_p
  · intro v hv
    apply Padic.norm_natCast_eq_one_iff.mpr
    exact (Nat.coprime_primes v.val.property p.property).mpr
      (fun he => hv (Subtype.ext (Subtype.ext he)))

theorem base_primes {b : ℕ} (hb : 1 < b) :
    ∃ S : Finset Nat.Primes, (∏ v : S, ‖(b : ℚ_[v.val.val])‖) = (b : ℝ)⁻¹ := by
  let f (p : b.primeFactors) : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
  let S := univ.image f
  refine ⟨S, ?_⟩
  have he (p : b.primeFactors) : (∏ v : S, ‖(p.val : ℚ_[v.val.val])‖) = (p.val : ℝ)⁻¹ :=
    product_prime (p := f p) (mem_image_of_mem f (mem_univ p))
  let r (p : b.primeFactors) := b.factorization p.val
  have h (x : ℕ) (hx : x = ∏ p : b.primeFactors, p.val ^ r p) :
      (∏ v : S, ‖(x : ℚ_[v.val.val])‖) = (x : ℝ)⁻¹ := by
    rw [hx]
    simp only [Nat.cast_prod, Nat.cast_pow, norm_prod, norm_pow]
    rw [prod_comm]
    simp only [prod_pow, he, inv_pow, prod_inv_distrib]
  exact h b (Nat.prod_primeFactors_coe_pow_factorization (by omega))

theorem local_products {S : Finset Nat.Primes} {b : ℕ}
    (hS : (∏ v : S, ‖(b : ℚ_[v.val.val])‖) = (b : ℝ)⁻¹)
    (i j : ℕ) (z : ℤ) :
    (∏ v : S, ∏ k : Fin 3,
      ‖(![(b : ℤ) ^ j, (b : ℤ) ^ i, z] k : ℚ_[v.val.val])‖) ≤
        ((b : ℝ) ^ j * b ^ i)⁻¹ := by
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Int.cast_pow, Int.cast_natCast, norm_pow, prod_mul_distrib,
    prod_pow, hS, inv_pow, ← mul_inv]
  exact mul_le_of_le_one_right (by positivity)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => Padic.norm_int_le_one z))

end TruthMines.MahlerPeriods.Digits
