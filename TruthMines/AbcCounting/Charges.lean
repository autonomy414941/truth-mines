import TruthMines.AbcCounting.Fractions
import TruthMines.Core.NumberTheory.AdelicPlaceCharges

/-!
# Paying for primes in the individual radicals

Write the logarithm of the ordinary integer radical as a sum of local
terms by the product formula. At a finite place not paid for by a
triple, both of its complementary fractions are units.
-/

open Real NumberField TruthMines.Core.NumberTheory
open ABC.Effective Arith Arith.Gauge AdelicPlaceCharges

noncomputable section

namespace AbcCounting

def bill (t : RawTriple) (v : Place ℚ) : ℝ :=
  contribution (rad t) v

lemma bill_mean (t : RawTriple) : HasMean (bill t) (log (rad t)) :=
  contribution_mean (rad t)

lemma bill_inf (t : RawTriple) (v : InfinitePlace ℚ) : bill t (.inf v) = 0 :=
  contribution_inf v (rad t)

lemma bill_fin (t : RawTriple) (v : FinPlace ℚ) :
    bill t v.place = -log (v.abv (rad t : ℚ)) :=
  contribution_fin v (rad t)

lemma bill_nonneg (t : RawTriple) (v : FinPlace ℚ) : 0 ≤ bill t v.place :=
  contribution_nonneg v (rad t)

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
  exact ⟨rfl, rfl⟩

end AbcCounting
