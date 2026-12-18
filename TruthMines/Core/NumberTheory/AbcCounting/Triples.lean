module

public import TruthMines.Core.NumberTheory.ABC.Effective.Statement
public import TruthMines.Core.NumberTheory.AdelicPlaceCharges
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Primitive positive `abc` triples, rational fractions, and cluster scales

Shared elementary model of ordered positive coprime triples `a + b = c` (`Admissible t` on
`RawTriple = ℕ × ℕ × ℕ`), mapping `t` to its reduced fraction `frac t = a / c ∈ (0, 1) ∩ ℚ`,
product radical `rad t = rad(a b c)`, logarithmic defect `defect t = log(rad t) - log c`,
logarithmic endpoint coordinate `position t = -log(a / c)`, and reciprocal-defect cluster
occupancy predicate `BoundedClusters ε`.
-/

@[expose] public noncomputable section

open Real Finset NumberField
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.AdelicPlaceCharges

namespace TruthMines.Core.NumberTheory.AbcCounting

def frac (t : RawTriple) : ℚ := t.1 / (t.2.2 : ℚ)

def rad (t : RawTriple) : ℕ := ABC.radical (t.1 * t.2.1 * t.2.2)

/-- The defect is negative exactly on `abc`-hits. -/
def defect (t : RawTriple) : ℝ := log (rad t) - log t.2.2

lemma sum_pos {t : RawTriple} (ht : Admissible t) : 0 < t.2.2 := by
  rw [← ht.2.2.1]
  exact Nat.add_pos_left ht.1 _

lemma rad_pos (t : RawTriple) : 0 < rad t := by
  rw [rad, ABC.radical_eq]
  exact Nat.radical_pos _

lemma frac_pos {t : RawTriple} (ht : Admissible t) : 0 < frac t :=
  div_pos (Nat.cast_pos.mpr ht.1) (Nat.cast_pos.mpr (sum_pos ht))

lemma one_sub_frac {t : RawTriple} (ht : Admissible t) :
    1 - frac t = (t.2.1 : ℚ) / t.2.2 := by
  have hc : (t.2.2 : ℚ) ≠ 0 := (Nat.cast_pos.mpr (sum_pos ht)).ne'
  rw [frac, ← div_self hc, ← sub_div, ← ht.2.2.1, Nat.cast_add, add_sub_cancel_left]

lemma frac_lt {t : RawTriple} (ht : Admissible t) : frac t < 1 := by
  rw [← sub_pos, one_sub_frac ht]
  exact div_pos (Nat.cast_pos.mpr ht.2.1) (Nat.cast_pos.mpr (sum_pos ht))

lemma frac_le_complement {t : RawTriple} (ht : Admissible t)
    (ho : t.1 ≤ t.2.1) : frac t ≤ 1 - frac t := by
  rw [one_sub_frac ht, frac]
  exact div_le_div_of_nonneg_right (by exact_mod_cast ho) (Nat.cast_nonneg _)

lemma reduced {t : RawTriple} (ht : Admissible t) :
    (frac t).num = t.1 ∧ (frac t).den = t.2.2 := by
  have h : Nat.Coprime (t.1 : ℤ).natAbs (t.2.2 : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast, ← ht.2.2.1, Nat.coprime_self_add_right]
    exact ht.2.2.2
  have hc : 0 < (t.2.2 : ℤ) := by exact_mod_cast sum_pos ht
  have h₁ := Rat.num_div_eq_of_coprime hc h
  have h₂ := Rat.den_div_eq_of_coprime hc h
  simp only [Int.cast_natCast, Int.natCast_inj] at h₁ h₂
  exact ⟨h₁, h₂⟩

lemma frac_inj {t u : RawTriple} (ht : Admissible t) (hu : Admissible u)
    (h : frac t = frac u) : t = u := by
  have ha := (reduced ht).1
  have hc := (reduced ht).2
  rw [h, (reduced hu).1, Int.natCast_inj] at ha
  rw [h, (reduced hu).2] at hc
  have h₁ := ht.2.2.1
  have h₂ := hu.2.2.1
  exact Prod.ext ha.symm (Prod.ext (by omega) hc.symm)

lemma logHeight_frac {t : RawTriple} (ht : Admissible t) :
    Height.logHeight₁ (frac t) = log t.2.2 := by
  have hc : t.1 ≤ t.2.2 := by rw [← ht.2.2.1]; omega
  rw [Rat.logHeight₁_eq_log_max, (reduced ht).1, (reduced ht).2,
    Int.natAbs_natCast, max_eq_right hc]

lemma frac_real_pos {t : RawTriple} (ht : Admissible t) : 0 < (frac t : ℝ) := by
  exact_mod_cast frac_pos ht

lemma log_bounds {t : RawTriple} (ht : Admissible t) :
    0 ≤ -log (frac t : ℝ) ∧ -log (frac t : ℝ) ≤ log t.2.2 := by
  have ha := ht.1
  have hc := sum_pos ht
  refine ⟨neg_nonneg.mpr (log_nonpos (frac_real_pos ht).le (by exact_mod_cast (frac_lt ht).le)),
    ?_⟩
  rw [frac, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, log_div (by positivity) (by positivity)]
  linarith only [log_nonneg (show (1 : ℝ) ≤ t.1 by exact_mod_cast ha)]

/-- At a finite place not dividing the radical of an admissible triple, both complementary
fractions `a / c` and `1 - a / c = b / c` are `v`-adic units. -/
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

/-- All primitive triples of logarithmic height at most `H` have defect at most `2 H`. -/
lemma defect_le {t : RawTriple} (ht : Admissible t) : defect t ≤ 2 * log t.2.2 := by
  have ha := ht.1
  have hb := ht.2.1
  have hc := sum_pos ht
  have hr : rad t ≤ t.2.2 ^ 3 := by
    rw [rad, ABC.radical_eq]
    refine (Nat.radical_le_self_iff.mpr (by positivity)).trans ?_
    have h := ht.2.2.1
    rw [pow_succ, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have hl := log_le_log (Nat.cast_pos.mpr (rad_pos t))
    (show (rad t : ℝ) ≤ (t.2.2 : ℝ) ^ 3 by exact_mod_cast hr)
  rw [log_pow] at hl
  unfold defect
  norm_num at hl
  linarith

/-- Logarithmic coordinate measuring distance to the `0` endpoint when `a ≤ b`. -/
def position (t : RawTriple) : ℝ := -log (frac t : ℝ)

/-- Uniform cluster occupancy bound at scale `exp(-(Z + ε H + k)) / 2`. -/
def BoundedClusters (ε : ℝ) : Prop :=
  ∃ (B : ℕ) (k : ℝ), 0 ≤ k ∧ ∀ (H Z : ℝ), 0 ≤ H → 0 ≤ Z → Z ≤ 2 * H →
    ∀ s : Finset RawTriple,
      (∀ t ∈ s, Admissible t ∧ t.1 ≤ t.2.1 ∧ log t.2.2 ≤ H ∧ defect t ≤ Z) →
      (∀ t ∈ s, ∀ u ∈ s, |position t - position u| ≤ exp (-(Z + ε * H + k)) / 2) →
      #s ≤ B

end TruthMines.Core.NumberTheory.AbcCounting
