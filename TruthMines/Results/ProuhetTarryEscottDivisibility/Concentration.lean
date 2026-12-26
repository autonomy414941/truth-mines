module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.PrimePowers
public import Mathlib.Data.Nat.Prime.Int

/-!
# When a finer residue count differs

A nonzero multiple of M in the discrepancy at a finer period places at least
M terms in one residue class at the old period on both lists. Translation to
that class then gives a high power divisor of the product difference.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset

variable {n p q u m s k : ℕ} {a b : Fin n → ℤ} {r : ℤ}

lemma count_mono (a : Fin n → ℤ) (r : ℤ) (hqu : q ∣ u) : count a u r ≤ count a q r := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, dvd_trans (by exact_mod_cast hqu : (q : ℤ) ∣ u)
    (mem_filter.mp hi).2⟩

lemma Balanced.count_of_gap (hb : Balanced a b q) (hqu : q ∣ u)
    (hd : (m : ℤ) ∣ gap a b (hit u r)) (hne : gap a b (hit u r) ≠ 0) :
    m ≤ count a q r := by
  rw [gap_hit] at hd hne
  have ha := count_mono a r hqu
  have hc := count_mono b r hqu
  rw [← hb.count_eq] at hc
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := Int.le_of_dvd (neg_pos.mpr hl) (dvd_neg.mpr hd)
    omega
  · have := Int.le_of_dvd hl hd
    omega

lemma count_dvd_product (a : Fin n → ℤ) (q : ℕ) (r : ℤ) :
    (q : ℤ) ^ count a q r ∣ ∏ i, (a i - r) := by
  let t := univ.filter fun i => (q : ℤ) ∣ a i - r
  have he : (q : ℤ) ^ count a q r = ∏ _i ∈ t, (q : ℤ) := by rw [prod_const]; rfl
  rw [he]
  exact (prod_dvd_prod_of_dvd _ (fun i => a i - r) (fun _ hi => (mem_filter.mp hi).2)).trans
    (prod_dvd_prod_of_subset t univ _ (subset_univ _))

theorem Moments.concentration (hm : Moments a b) (hn : 0 < n)
    (hb : Balanced a b q) (hc : m ≤ count a q r) :
    (q : ℤ) ^ m ∣ constant a b := by
  rw [← hm.translate hn r, constant]
  apply dvd_sub
  · exact (pow_dvd_pow _ hc).trans (count_dvd_product a q r)
  · rw [hb.count_eq] at hc
    exact (pow_dvd_pow _ hc).trans (count_dvd_product b q r)

/-- One more prime factor is forced whenever the power from concentration
exceeds the p-part of the existing divisor. -/
lemma raise_divisor {C D : ℤ} (hp : p.Prime) (hD : D ∣ C)
    (hne : ¬ (p : ℤ) ^ m ∣ D) (hd : (p : ℤ) ^ m ∣ C) : (p : ℤ) * D ∣ C := by
  obtain ⟨w, rfl⟩ := hD
  by_cases hw : (p : ℤ) ∣ w
  · rw [mul_comm (p : ℤ)]
    exact mul_dvd_mul_left _ hw
  · exact (hne ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right m hw hd)).elim

/-- A refinement criterion that also applies when the lists are too long to
force exact agreement by the size criterion alone. -/
theorem Moments.refine_factorial {a b : Fin (k+1) → ℤ} (hm : Moments a b)
    (hp : p.Prime) (hb : Balanced a b (p^s)) (ht : m * (p^s * (p-1)) ≤ k)
    (hne : ¬ (p : ℤ) ^ (s * p^m) ∣ (p : ℤ) ^ s * k.factorial) :
    (p : ℤ) ^ (s+1) * k.factorial ∣ constant a b := by
  by_cases he : ∀ r, gap a b (hit (p^(s+1)) r) = 0
  · have hg := balanced_of_gap_hit (pow_pos hp.pos _) he
    simpa using hm.factorial_mul_dvd hg (pow_pos hp.pos _)
  obtain ⟨r, hr⟩ := not_forall.mp he
  have hd := hm.prime_power_gap hp hb (Nat.lt_succ_of_le ht) (hit_periodic _ r)
  have hc : p^m ≤ count a (p^s) r :=
    hb.count_of_gap (pow_dvd_pow _ (Nat.le_succ _)) (by simpa using hd) hr
  rw [pow_succ', mul_assoc]
  apply raise_divisor hp _ hne
  · rw [pow_mul]
    simpa using hm.concentration (Nat.succ_pos k) hb hc
  · simpa using hm.factorial_mul_dvd hb (pow_pos hp.pos _)

end TruthMines.Results.ProuhetTarryEscottDivisibility
