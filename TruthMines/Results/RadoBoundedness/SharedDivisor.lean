module

public import TruthMines.Results.RadoBoundedness.PadicColoring

/-!
# Nine colours from a common divisor of two coefficients

Suppose `g` divides `a` and `b` and is coprime to `c`. If nine colours fail,
then `p * g ^ 2` divides `|a + b|` for every prime divisor `p` of `g`.
Thus a single large common divisor can supply a nine-colouring.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

private theorem twice_factor_lt_sum {a b c : ℤ} {g p : ℕ} (hp : p.Prime) (hg : g ≠ 0)
    (hpg : p ∣ g) (hga : g ∣ a.natAbs) (hgb : g ∣ b.natAbs) (hgc : g.Coprime c.natAbs)
    (hNR : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 9) :
    2 * g.factorization p < vp p (a + b) := by
  have hgp : 0 < g.factorization p := (hp.pow_dvd_iff_le_factorization hg).mp (by simpa using hpg : p ^ 1 ∣ g)
  have hfa : g.factorization p ≤ vp p a :=
    (Nat.factorization_le_iff_dvd hg (Int.natAbs_ne_zero.mpr hNR.h₁)).mpr hga p
  have hfb : g.factorization p ≤ vp p b :=
    (Nat.factorization_le_iff_dvd hg (Int.natAbs_ne_zero.mpr hNR.h₂)).mpr hgb p
  have hvc : vp p c = 0 := by
    by_contra! hn
    have hd : p ^ 1 ∣ c.natAbs := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hNR.h₃)).mpr
      (show 1 ≤ vp p c by omega)
    exact hp.not_dvd_one (hgc.gcd_eq_one ▸ Nat.dvd_gcd hpg (by simpa using hd))
  rcases lt_trichotomy (vp p a) (vp p b) with hab | hab | hab
  · exact (hno (avoidsThree_swap₁₃ (avoidsThree_swap₂₃ (avoidsThree_mono (by decide : 4 ≤ 9)
      (avoidsThree_of_distinct_vp hp hNR.h₃ hNR.h₁ hNR.h₂ hvc (by omega) hab))))).elim
  · by_contra! hle
    exact hno (avoidsThree_of_two_equal_vp hp (by decide) hNR.h₁ hNR.h₂ hNR.h₃ hNR.h₁₂ hvc
      (by omega) hab (by omega))
  · exact (hno (avoidsThree_swap₁₃ (avoidsThree_mono (by decide : 4 ≤ 9)
      (avoidsThree_of_distinct_vp hp hNR.h₃ hNR.h₂ hNR.h₁ hvc (by omega) hab)))).elim

/-- Each prime factor of a shared divisor contributes an extra copy beyond its square. -/
theorem prime_mul_sq_dvd_of_not_avoids_nine {a b c : ℤ} {g p : ℕ} (hp : p.Prime) (hpg : p ∣ g)
    (hga : g ∣ a.natAbs) (hgb : g ∣ b.natAbs) (hgc : g.Coprime c.natAbs)
    (hNR : NonRadoThree a b c) (hno : ¬ AvoidsThree a b c 9) : p * g ^ 2 ∣ (a + b).natAbs := by
  have hg : g ≠ 0 := by rintro rfl; simp [Int.natAbs_ne_zero.mpr hNR.h₁] at hga
  have ha := Int.natAbs_ne_zero.mpr hNR.h₁₂
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero (pow_ne_zero _ hg)) ha).mp
  intro q
  rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero _ hg), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hqg : q ∣ g
  · by_cases hq : q.Prime
    · have h := twice_factor_lt_sum hq hg hqg hga hgb hgc hNR hno
      change _ < (a + b).natAbs.factorization q at h
      rw [hp.factorization]
      by_cases hpq : p = q <;> simp [hpq] <;> omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  · have hpq : p ≠ q := fun h => hqg (h ▸ hpg)
    simp [Nat.factorization_eq_zero_of_not_dvd hqg, hp.factorization, hpq]

/-- A common divisor large compared to the sum of its two coefficients gives nine colours. -/
theorem minColours_le_nine_of_shared_divisor {a b c : ℤ} {g : ℕ} (hg : 1 < g)
    (hga : g ∣ a.natAbs) (hgb : g ∣ b.natAbs) (hgc : g.Coprime c.natAbs)
    (hNR : NonRadoThree a b c) (hsmall : (a + b).natAbs < g.minFac * g ^ 2) :
    minColours ![a, b, c] ≤ 9 := by
  apply minColours_le_of_avoids
  apply (avoidsColoring_iff_avoidsThree a b c 9).mpr
  by_contra hno
  exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Int.natAbs_pos.mpr hNR.h₁₂)
    (prime_mul_sq_dvd_of_not_avoids_nine (Nat.minFac_prime (by omega)) (Nat.minFac_dvd g)
      hga hgb hgc hNR hno))

end TruthMines.RadoBoundedness
