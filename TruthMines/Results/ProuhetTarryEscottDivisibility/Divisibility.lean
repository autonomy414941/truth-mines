module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.Dyadic
public import TruthMines.Results.ProuhetTarryEscottDivisibility.Sharpness
public import TruthMines.Results.ProuhetTarryEscottDivisibility.Primorial
public import TruthMines.Results.ProuhetTarryEscottDivisibility.LocalSharpness
public import TruthMines.Results.ProuhetTarryEscottDivisibility.AllSizes

/-!
# Simultaneous divisibility for ideal integer solutions

For lists of size k+1 ≥ 11, the quotient by k! contains the whole primorial
through k, with the factors 2 and 3 raised to 8 and 9 respectively.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset

/-- Combine the coprime contributions after canceling the factorial once. -/
theorem Moments.mul_12_primorial_factorial_dvd {k : ℕ} {a b : Fin (k+1) → ℤ} (hm : Moments a b)
    (hk : 10 ≤ k) : (↑(12 * primorial k) : ℤ) * k.factorial ∣ constant a b := by
  obtain ⟨u, hu⟩ := hm.factorial_dvd
  rw [mul_comm] at hu
  have hf : (k.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd (d : ℕ) (h : (d : ℤ) * k.factorial ∣ constant a b) : d ∣ u.natAbs := by
    rw [hu] at h
    exact Int.natCast_dvd.mp ((mul_dvd_mul_iff_right hf).mp h)
  have hsmall : 72 ∣ u.natAbs :=
    (show Nat.Coprime 8 9 by decide).mul_dvd_of_dvd_of_dvd
      (hd 8 (hm.mul_8_factorial_dvd hk)) (hd 9 (hm.mul_9_factorial_dvd (by omega)))
  obtain ⟨v, hv⟩ := hsmall
  rw [hu, mul_dvd_mul_iff_right hf, Int.natCast_dvd, hv]
  have he := primorial_add 3 (k-3)
  rw [Nat.add_sub_of_le (by omega : 3 ≤ k)] at he
  rw [he, ← mul_assoc, show 12 * primorial 3 = 72 by decide]
  apply mul_dvd_mul_left
  apply prod_primes_dvd _ (fun p h => (mem_filter.mp h).2.prime)
  intro p h
  obtain ⟨hl, hp⟩ := mem_filter.mp h
  rw [mem_Ico] at hl
  have hc : Nat.Coprime p 72 := by
    have h₂ := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    have h₃ := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
    exact (h₂.pow_right 3).mul_right (h₃.pow_right 2)
  apply hc.dvd_of_dvd_mul_left
  rw [← hv]
  exact hd p (hm.prime_factorial hp (by omega))

/-- The unrestricted size-eleven bound in terms of the original power sums. -/
theorem size_11_divisibility_proof (a b : Fin 11 → ℤ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → (∑ i, a i ^ j) = ∑ i, b i ^ j) :
    (2 : ℤ)^11 * 3^6 * 5^3 * 7^2 ∣ (∏ i, a i) - ∏ i, b i := by
  have hm : Moments a b := fun j hj hk => h j hj (by omega)
  have he : (2 : ℤ)^11 * 3^6 * 5^3 * 7^2 = ↑(12 * primorial 10) * ↑(Nat.factorial 10) := by
    decide +kernel
  rw [he]
  exact hm.mul_12_primorial_factorial_dvd (by decide)

end TruthMines.Results.ProuhetTarryEscottDivisibility
