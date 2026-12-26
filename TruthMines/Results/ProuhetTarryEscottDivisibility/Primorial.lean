module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.PrimePowers
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.Primorial

/-!
# One further copy of every prime through the degree

Reduction of the monic root polynomials gives agreement with multiplicities
modulo each prime divisor of the constant. Apply the mixed difference theorem
separately at those periods, then combine the divisors of the quotient by k!.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset Polynomial

variable {k p : ℕ} {a b : Fin (k+1) → ℤ}

/-- The two monic root polynomials agree up to the signed product gap. -/
theorem Moments.product_identity (hm : Moments a b) :
    (∏ i, (X - C (a i))) - (∏ i, (X - C (b i))) = C ((-1 : ℤ)^(k+1) * constant a b) := by
  apply Polynomial.funext
  intro z
  have h (u : Fin (k+1) → ℤ) :
      (∏ i, (z - u i)) = (-1 : ℤ)^(k+1) * ∏ i, (u i - z) := by
    simp_rw [← neg_sub (u _) z, prod_neg, card_univ, Fintype.card_fin]
  simp only [eval_sub, eval_prod, eval_X, eval_C, h, ← mul_sub]
  exact congrArg ((-1 : ℤ)^(k+1) * ·) (hm.translate (Nat.succ_pos _) z)

/-- Equality of the multisets of roots after reduction at a prime divisor. -/
theorem Moments.balanced_prime (hm : Moments a b) (hp : p.Prime)
    (hd : (p : ℤ) ∣ constant a b) : Balanced a b p := by
  let : Fact p.Prime := ⟨hp⟩
  have he := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hm.product_identity
  simp only [Polynomial.map_sub, Polynomial.map_prod, map_X, map_C, Int.coe_castRingHom,
    Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd, mul_zero, map_zero,
    sub_eq_zero] at he
  have hr (u : Fin (k+1) → ℤ) :
      (∏ i, (X - C (u i : ZMod p))).roots = univ.val.map (fun i => (u i : ZMod p)) := by
    rw [roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _)]
    simp_rw [roots_X_sub_C, Multiset.bind_singleton]
  have h := congrArg Polynomial.roots he
  rw [hr, hr] at h
  apply balanced_of_gap_hit hp.pos
  intro r
  let f : ZMod p → ℤ := fun x => if x = r then 1 else 0
  have hs := congrArg (fun t => (Multiset.map f t).sum) h
  apply sub_eq_zero.mpr
  simpa only [sum_eq_multiset_sum, Multiset.map_map, Function.comp_def, hit, f,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] using hs

theorem Moments.factorial_dvd (hm : Moments a b) : (k.factorial : ℤ) ∣ constant a b := by
  simpa using hm.factorial_mul_dvd (balanced_one a b) (by decide)

theorem Moments.prime_factorial (hm : Moments a b) (hp : p.Prime) (hpk : p ≤ k) :
    (p : ℤ) * k.factorial ∣ constant a b := by
  have hd : (p : ℤ) ∣ k.factorial :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hpk)
  exact hm.factorial_mul_dvd (hm.balanced_prime hp (hd.trans hm.factorial_dvd)) hp.pos

/-- The primorial of the degree divides the quotient by the factorial. -/
theorem Moments.primorial_factorial (hm : Moments a b) :
    (primorial k : ℤ) * k.factorial ∣ constant a b := by
  obtain ⟨w, hw⟩ := hm.factorial_dvd
  rw [hw, mul_comm]
  apply mul_dvd_mul_left
  rw [Int.natCast_dvd, primorial]
  apply prod_primes_dvd _ (fun p h => (mem_filter.mp h).2.prime)
  intro p h
  obtain ⟨hl, hp⟩ := mem_filter.mp h
  have hd := hm.prime_factorial hp (Nat.le_of_lt_succ (mem_range.mp hl))
  rw [hw, mul_comm (p : ℤ)] at hd
  exact Int.natCast_dvd.mp ((mul_dvd_mul_iff_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℤ) ≠ 0)).mp hd)

end TruthMines.Results.ProuhetTarryEscottDivisibility
