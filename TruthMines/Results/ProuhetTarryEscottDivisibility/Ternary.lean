module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.Thresholds

/-!
# Two extra factors of three from size ten onwards

The three discrepancies above one class modulo three are congruent modulo nine
and sum to zero. If they do not all vanish, some discrepancy has absolute value
at least six. This supplies the missing factor at degrees nine through eleven.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset Function fwdDiff

variable {n k : ℕ} {a b : Fin n → ℤ}

/-- The discrepancy on one class modulo nine agrees modulo nine with
the discrepancy on the next class in the same fiber modulo three. -/
theorem Moments.triplet_gap (hm : Moments a b) (hb : Balanced a b 3)
    (hn : 9 < n) (r : ℤ) :
    (9 : ℤ) ∣ gap a b (hit 9 (r-3)) - gap a b (hit 9 r) := by
  rw [← gap_step_hit a b 9 3 r]
  apply hm.dvd_gap hb (by decide) hn
  exact triple_difference (s := 1) (hit_periodic _ r)

private lemma triple_sum (hb : Balanced a b 3) (r : ℤ) :
    gap a b (hit 9 r) + gap a b (hit 9 (r-3)) + gap a b (hit 9 (r-3-3)) = 0 := by
  have h : Periodic (fun x => hit 9 r x + hit 9 (r-3) x + hit 9 (r-3-3) x) (↑(3 : ℕ) : ℤ) := by
    intro x
    have hs (r : ℤ) : hit 9 r (x+3) = hit 9 (r-3) x := by
      simp only [hit, show x - (r-3) = x + 3 - r by ring]
    have ht : hit 9 (r-3-3) (x+3) = hit 9 r x := by
      rw [← show hit 9 r (x+9) = hit 9 r x from hit_periodic 9 r x]
      simp only [hit, show x+3 - (r-3-3) = x+9-r by ring]
    simp only [show (↑(3 : ℕ) : ℤ) = 3 by decide, ht, hs r, hs (r-3)]
    ring
  have he := hb _ h
  simp only [gap, sum_add_distrib] at he ⊢
  omega

theorem Moments.mismatch_9 (hm : Moments a b) (hb : Balanced a b 3)
    (hn : 9 < n) (r : ℤ) (hr : gap a b (hit 9 r) ≠ 0) :
    (3 : ℤ)^6 ∣ constant a b := by
  by_contra h
  have hsmall (x : ℤ) : -6 < gap a b (hit 9 x) ∧ gap a b (hit 9 x) < 6 := by
    have hl : count a 3 x < 6 := lt_of_not_ge fun hx => h (hm.concentration (by omega) hb hx)
    have ha := count_mono a x (by decide : 3 ∣ 9)
    have hc := count_mono b x (by decide : 3 ∣ 9)
    rw [← hb.count_eq] at hc
    rw [gap_hit]
    omega
  have h₁ := hm.triplet_gap hb hn r
  have h₂ := hm.triplet_gap hb hn (r-3)
  have h₃ := triple_sum hb r
  have h₄ := hsmall r
  have h₅ := hsmall (r-3)
  have h₆ := hsmall (r-3-3)
  omega

theorem Moments.mul_9_factorial_dvd {a b : Fin (k+1) → ℤ} (hm : Moments a b) (hk : 9 ≤ k) :
    (9 : ℤ) * k.factorial ∣ constant a b := by
  exact hm.threshold_factorial (t := 2) Nat.prime_three hk

end TruthMines.Results.ProuhetTarryEscottDivisibility
