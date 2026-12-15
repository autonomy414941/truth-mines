import TruthMines.Core.NumberTheory.ABC.Effective.Statement
import Mathlib.NumberTheory.Height.NumberField

/-!
# Primitive fractions, heights and radical defects
-/

open Real TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace AbcCounting

def frac (t : RawTriple) : ℚ := t.1 / (t.2.2 : ℚ)

def rad (t : RawTriple) : ℕ := ABC.radical (t.1 * t.2.1 * t.2.2)

/-- The defect is negative exactly on abc-hits. -/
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
  exact ⟨h₁,h₂⟩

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

lemma frac_real_pos {t : RawTriple} (ht : Admissible t) : 0 < (frac t : ℝ) :=
  by exact_mod_cast frac_pos ht

lemma log_bounds {t : RawTriple} (ht : Admissible t) :
    0 ≤ -log (frac t : ℝ) ∧ -log (frac t : ℝ) ≤ log t.2.2 := by
  have ha := ht.1
  have hc := sum_pos ht
  refine ⟨neg_nonneg.mpr (log_nonpos (frac_real_pos ht).le (by exact_mod_cast (frac_lt ht).le)),?_⟩
  rw [frac, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, log_div (by positivity) (by positivity)]
  linarith only [log_nonneg (show (1:ℝ) ≤ t.1 by exact_mod_cast ha)]

end AbcCounting
