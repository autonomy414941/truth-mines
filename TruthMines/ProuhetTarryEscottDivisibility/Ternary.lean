module

public import TruthMines.ProuhetTarryEscottDivisibility.Thresholds

/-!
# Two extra factors of three from size ten onwards

The three discrepancies above one class modulo three are congruent modulo decodeK9
and sum to zero. If they do not all vanish, some discrepancy has absolute value
at least six. This supplies the missing factor at degrees decodeK9 through eleven.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscottDivisibility

open Finset Function fwdDiff

variable {n k : ℕ} {a b : Fin n → ℤ}

private lemma triple_step {f : ℤ → ℤ} (hf : Periodic f 9) (x : ℤ) :
    (3 : ℤ) ∣ mixed 3 3 (Δ_[3] f) x := by
  have h : (3 : ℤ) ∣ Δ_[3] (Δ_[3] (Δ_[3] f)) x - mixed 3 3 (Δ_[3] f) x :=
    step_congruence Nat.prime_three 1 (Δ_[3] (Δ_[3] f)) x
  have ht : (3 : ℤ) ∣ Δ_[3] (Δ_[3] (Δ_[3] f)) x := by
    refine ⟨f (x+3) - f (x+6), ?_⟩
    have he := hf x
    simp only [fwdDiff]
    ring_nf at he ⊢
    rw [he]
    ring
  exact (dvd_sub_right ht).mp h

/-- The discrepancy on one class modulo decodeK9 agrees modulo decodeK9 with
the discrepancy on the next class in the same fiber modulo three. -/
theorem Moments.triplet_gap (hm : Moments a b) (hb : Balanced a b 3)
    (hn : 9 < n) (r : ℤ) :
    (9 : ℤ) ∣ gap a b (hit 9 (r-3)) - gap a b (hit 9 r) := by
  have hf : Periodic (hit 9 r) 9 := hit_periodic 9 r
  have hg : Periodic (Δ_[3] (hit 9 r)) 9 := by
    intro x
    simp only [fwdDiff, add_right_comm x (9 : ℤ) 3, hf x, hf (x+3)]
  have he : gap a b (hit 9 (r-3)) - gap a b (hit 9 r) =
      gap a b (Δ_[3] (hit 9 r)) := by
    have hs (x : ℤ) : hit 9 (r-3) x = hit 9 r (x+3) := by
      simp only [hit, show x - (r-3) = x + 3 - r by ring]
    simp only [gap, hs, fwdDiff, sum_sub_distrib]
    ring
  rw [he]
  apply hm.dvd_gap hb (by decide) hn
  intro x
  obtain ⟨g, hg', he'⟩ := peel_period (p := 3) hg (triple_step hf) 6
  rw [show 9 = 6 + 3 by decide, he', Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  exact mul_dvd_mul_left (3 : ℤ) (prime_power_difference Nat.prime_three 1 1 g hg' x)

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
  by_cases hl : 12 ≤ k
  · exact hm.prime_power_threshold (s := 1) Nat.prime_three (by omega) (by decide)
      (by norm_num; omega)
  have hb : Balanced a b 3 :=
    hm.balanced_pow (s := 0) (m := 3) Nat.prime_three (by norm_num; omega)
      (by norm_num; omega)
  by_cases he : ∀ r, gap a b (hit 9 r) = 0
  · exact hm.factorial_mul_dvd (balanced_of_gap_hit (by decide) he) (by decide)
  obtain ⟨r, hr⟩ := not_forall.mp he
  have hd := hm.mismatch_9 hb (by omega) r hr
  rw [show (9 : ℤ) = (↑(3 : ℕ) : ℤ) * ↑(3 : ℕ) by decide, mul_assoc]
  apply raise_divisor Nat.prime_three (hm.factorial_mul_dvd hb (by decide)) _ hd
  interval_cases k <;> decide +kernel

end TruthMines.ProuhetTarryEscottDivisibility
