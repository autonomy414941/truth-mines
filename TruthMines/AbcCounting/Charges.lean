import TruthMines.AbcCounting.Fractions
import TruthMines.Core.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import TruthMines.Core.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Paying for primes in the individual radicals

Write the logarithm of the ordinary integer radical as a sum of local
terms by the product formula. At a finite place not paid for by a
triple, both of its complementary fractions are units.
-/

open Real NumberField TruthMines.Core.NumberTheory
open ABC.Effective Transcendence.Arith Transcendence.Arith.Gauge

noncomputable section

namespace AbcCounting

def bill (t : RawTriple) (v : Place ℚ) : ℝ :=
  arch v (log (rad t)) - log (v.abv (rad t : ℚ))

lemma bill_mean (t : RawTriple) : HasMean (bill t) (log (rad t)) := by
  unfold bill
  simpa only [abv_place, sub_zero] using
    (hasMean_arch (P := Place ℚ) (log (rad t))).sub (hasMean_log (rad t : ℚ))

lemma at_infinity (v : InfinitePlace ℚ) (x : ℚ) :
    (Place.inf v).abv x = |(x : ℝ)| := by
  change v x = _
  simp

lemma bill_inf (t : RawTriple) (v : InfinitePlace ℚ) : bill t (.inf v) = 0 := by
  rw [bill, arch_eq (by simp [Place.IsInf]), at_infinity, Rat.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), sub_self]

lemma bill_fin (t : RawTriple) (v : FinPlace ℚ) :
    bill t v.place = -log (v.abv (rad t : ℚ)) := by
  rw [bill, arch_eq_zero (by simp [FinPlace.place, Place.IsInf]), zero_sub]
  rfl

lemma nat_le (v : FinPlace ℚ) (m : ℕ) : v.abv m ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (by simp) (map_one _) v.isNonarchimedean

lemma bill_nonneg (t : RawTriple) (v : FinPlace ℚ) : 0 ≤ bill t v.place := by
  rw [bill_fin]
  exact neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) (nat_le v _))

/-- A nonunit costs at least one full step of the discrete value group. -/
lemma log_step_le (v : FinPlace ℚ) {x : ℚ} (hx : x ≠ 0) (h : v.abv x < 1) :
    log v.step ≤ -log (v.abv x) := by
  rw [← log_inv, ← map_inv₀]
  apply log_le_log v.step_pos
  exact le_of_not_gt fun h' => ((v.abv_lt_step_iff _).mp h').not_gt (by
    rw [map_inv₀]
    exact (one_lt_inv₀ (v.abv.pos hx)).mpr h)

private lemma unit_of_dvd {m n : ℕ} (v : FinPlace ℚ)
    (h : m ∣ n) (hu : v.abv n = 1) : v.abv m = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at hu
  exact le_antisymm (nat_le v m)
    (hu.symm.le.trans (mul_le_of_le_one_right (v.abv.nonneg _) (nat_le v k)))

lemma unit_fractions {t : RawTriple} (ht : Admissible t) (v : FinPlace ℚ)
    (h : v.abv (rad t : ℚ) = 1) : v.abv (frac t) = 1 ∧ v.abv (1 - frac t) = 1 := by
  have hn : t.1 * t.2.1 * t.2.2 ≠ 0 :=
    (Nat.mul_pos (Nat.mul_pos ht.1 ht.2.1) (sum_pos ht)).ne'
  have hu : v.abv ((↑(t.1 * t.2.1 * t.2.2) : ℚ)) = 1 := by
    refine unit_of_dvd v (Nat.dvd_radical_pow_self hn) ?_
    rw [rad, ABC.radical_eq] at h
    rw [Nat.cast_pow, map_pow, h, one_pow]
  have ha := unit_of_dvd v (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hu
  have hb := unit_of_dvd v (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hu
  have hc := unit_of_dvd v (dvd_mul_left _ _) hu
  rw [one_sub_frac ht, frac, map_div₀, map_div₀, ha, hb, hc, div_one]
  exact ⟨rfl,rfl⟩

end AbcCounting
