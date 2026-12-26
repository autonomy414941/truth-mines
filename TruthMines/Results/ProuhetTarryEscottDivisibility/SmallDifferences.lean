module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.PrimePowers

/-!
# Correlations at arbitrary powers of two and three

At 3, a difference of two indicators over the same base class needs
only three base periods of unit differences to gain a factor 9.
At 2, the sum of two indicators half a base period apart needs
two and a half periods to gain a factor 8.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset Function fwdDiff

variable {s n : ℕ}

private lemma triple_step {f : ℤ → ℤ} (hf : Periodic f (↑(3^(s+1) : ℕ) : ℤ)) (x : ℤ) :
    (3 : ℤ) ∣ mixed (3^s) (3^s) (Δ_[(↑(3^s : ℕ) : ℤ)] f) x := by
  let q := (↑(3^s : ℕ) : ℤ)
  have h := step_congruence Nat.prime_three s (Δ_[q] (Δ_[q] f)) x
  have ht : (3 : ℤ) ∣ Δ_[q] (Δ_[q] (Δ_[q] f)) x := by
    refine ⟨f (x+q) - f (x+2*q), ?_⟩
    have he : f (x+3*q) = f x := by
      simpa only [q, pow_succ' (3 : ℕ) s, Nat.cast_mul, Nat.cast_ofNat] using hf x
    simp only [fwdDiff]
    ring_nf at he ⊢
    rw [he]
    ring
  exact (dvd_sub_right ht).mp h

/-- Two powers of three from three periods of differences on a step. -/
theorem triple_difference {f : ℤ → ℤ} (hf : Periodic f (↑(3^(s+1) : ℕ) : ℤ)) (x : ℤ) :
    (3 : ℤ)^2 ∣ mixed (3^s) (3 * 3^s) (Δ_[(↑(3^s : ℕ) : ℤ)] f) x := by
  have hg : Periodic (Δ_[(↑(3^s : ℕ) : ℤ)] f) (↑(3^(s+1) : ℕ) : ℤ) := by
    intro y
    simp only [fwdDiff, add_right_comm y (↑(3^(s+1) : ℕ) : ℤ), hf y, hf (y + _)]
  obtain ⟨g, hg', he⟩ := peel_period (p := 3) hg (triple_step hf) (1 * (3^s * (3-1)))
  rw [show 3 * 3^s = 1 * (3^s * (3-1)) + 3^s by omega, he, Pi.smul_apply, zsmul_eq_mul,
    Int.cast_id, pow_succ' (3 : ℤ) 1]
  exact mul_dvd_mul_left _ (prime_power_difference Nat.prime_three s 1 g hg' x)

lemma gap_step_hit (a b : Fin n → ℤ) (q : ℕ) (u r : ℤ) :
    gap a b (Δ_[u] (hit q r)) = gap a b (hit q (r-u)) - gap a b (hit q r) := by
  have hs (x : ℤ) : hit q (r-u) x = hit q r (x+u) := by
    simp only [hit, show x - (r-u) = x+u-r by ring]
  simp only [gap, hs, fwdDiff, sum_sub_distrib]
  ring

/-- Test the sum of two classes half a base period apart. -/
def pairTest (s : ℕ) (f : ℤ → ℤ) (x : ℤ) := f x + f (x - ↑(2^s : ℕ))

private lemma pair_step {f : ℤ → ℤ} (hf : Periodic f (↑(2^(s+1+1) : ℕ) : ℤ)) (x : ℤ) :
    (2 : ℤ) ∣ mixed (2^(s+1)) (2^s) (pairTest s f) x := by
  let w := (↑(2^s : ℕ) : ℤ)
  let q := (↑(2^(s+1) : ℕ) : ℤ)
  have h := step_congruence Nat.prime_two s (Δ_[q] (pairTest s f)) x
  have ht : (2 : ℤ) ∣ Δ_[w] (Δ_[q] (pairTest s f)) x := by
    refine ⟨f (x-w) - f (x+w), ?_⟩
    have hq : q = 2*w := by simp only [q, w, pow_succ' (2 : ℕ) s, Nat.cast_mul, Nat.cast_ofNat]
    have he : f (x+3*w) = f (x-w) := by
      convert hf (x-w) using 2
      rw [pow_succ' (2 : ℕ) (s+1), Nat.cast_mul, Nat.cast_ofNat]
      change _ = _ + 2*q
      rw [hq]
      ring
    simp only [fwdDiff, pairTest, hq, ← show w = (↑(2^s : ℕ) : ℤ) from rfl]
    ring_nf at he ⊢
    rw [he]
    ring
  exact (dvd_sub_right ht).mp h

/-- Three powers of two from five half-periods on the paired test. -/
theorem pair_difference {f : ℤ → ℤ} (hf : Periodic f (↑(2^(s+1+1) : ℕ) : ℤ)) (x : ℤ) :
    (2 : ℤ)^3 ∣ mixed (2^(s+1)) (5 * 2^s) (pairTest s f) x := by
  have hg : Periodic (pairTest s f) (↑(2^(s+1+1) : ℕ) : ℤ) := by
    intro y
    simp only [pairTest, hf y, add_sub_right_comm y (↑(2^(s+1+1) : ℕ) : ℤ), hf (y - _)]
  obtain ⟨g, hg', he⟩ := peel_period (p := 2) hg (pair_step hf) (2 * (2^(s+1) * (2-1)))
  rw [show 5 * 2^s = 2 * (2^(s+1) * (2-1)) + 2^s by rw [pow_succ]; omega,
    he, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, pow_succ' (2 : ℤ) 2]
  exact mul_dvd_mul_left _ (prime_power_difference Nat.prime_two (s+1) 2 g hg' x)

lemma gap_pairTest_hit (a b : Fin n → ℤ) (s q : ℕ) (r : ℤ) :
    gap a b (pairTest s (hit q r)) = gap a b (hit q r) + gap a b (hit q (r + ↑(2^s : ℕ))) := by
  have hs (x : ℤ) : hit q (r + ↑(2^s : ℕ)) x = hit q r (x - ↑(2^s : ℕ)) := by
    simp only [hit, sub_add_eq_sub_sub, sub_right_comm x r]
  simp only [gap, pairTest, hs, sum_add_distrib]
  ring

end TruthMines.Results.ProuhetTarryEscottDivisibility
