import TruthMines.Core.NumberTheory.ABC.Basic

/-!
# Repeated prime factors

The excess y / rad(y) is taken to be zero at zero. Its divisors
account for all perfect powers dividing a nonzero polynomial value.
-/

open UniqueFactorizationMonoid

namespace PolynomialPowerFree

noncomputable def excess (y : ℕ) : ℕ := y / radical y

lemma radical_excess (y : ℕ) : radical y * excess y = y :=
  Nat.mul_div_cancel' radical_dvd_self

lemma excess_pos {y : ℕ} (hy : y ≠ 0) : 0 < excess y :=
  Nat.pos_of_ne_zero (right_ne_zero_of_mul (by rwa [radical_excess] : radical y * excess y ≠ 0))

lemma excess_dvd {x y : ℕ} (h : x ∣ y) : excess x ∣ excess y := by
  obtain ⟨z,rfl⟩ := h
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.radical_pos (x * z))
  rw [radical_excess]
  calc
    _ ∣ radical x * radical z * excess x := mul_dvd_mul_right radical_mul_dvd _
    _ = x * radical z := by rw [mul_right_comm, radical_excess]
    _ ∣ x * z := mul_dvd_mul_left _ radical_dvd_self

lemma power_dvd_excess {m l y : ℕ} (h : m ^ (l+1) ∣ y) : m ^ l ∣ excess y := by
  apply dvd_trans _ (excess_dvd h)
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.radical_pos (m ^ (l+1)))
  rw [radical_excess, radical_pow _ (Nat.succ_ne_zero _), pow_succ']
  exact mul_dvd_mul_right radical_dvd_self _

lemma marked_le {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) :
    radical y * excess x ≤ y := by
  calc
    _ ≤ radical y * excess y := Nat.mul_le_mul_left _
      (Nat.le_of_dvd (excess_pos hy) (excess_dvd h))
    _ = _ := radical_excess _

end PolynomialPowerFree
