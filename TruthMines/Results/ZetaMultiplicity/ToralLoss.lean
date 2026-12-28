module

public import TruthMines.Results.ZetaMultiplicity.HeightCount
public import TruthMines.Results.ZetaMultiplicity.ToralBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The cost of losing multiplicity in a fixed field

Suppose t divides the difference between a corrected top-field order
m and the translation order a. If m > a but the fixed-field order is
at most n, the inequality m ≤ h n + k a forces (k−1)a ≥ t − h n.
Keeping this gap gives a positive proportion even near the threshold.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

private theorem loss {t h k n m a l : ℤ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hn : 0 ≤ n)
    (hk : 1 ≤ k) (ht : h*n < t) (hd : t ∣ m - a) (hb : m ≤ h*l + k*a) (hl : l ≤ n) :
    (t-h*n)*m ≤ (k*t-h*n)*a := by
  have hp := mul_nonneg hh hn
  have ht' : 0 < t := hp.trans_lt ht
  rcases le_or_gt m a with hma | hma
  · exact (mul_le_mul_of_nonneg_left hma (sub_nonneg.mpr ht.le)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub (le_mul_of_one_le_left ht'.le hk) le_rfl) ha)
  have he := Int.le_of_dvd (sub_pos.mpr hma) hd
  have hl' : m ≤ h*n + k*a := hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hl hh) _)
  linear_combination t * hl' + h*n * he

theorem pointwise_loss {t h k n : ℕ} {m a : ℤ} {l : ℂ → ℤ} {s : ℂ}
    (hk : 1 ≤ k) (ht : h * n < t) (ha : 0 ≤ a)
    (hd : (t : ℤ) ∣ m - a) (hb : m ≤ (h : ℤ)*l s + (k : ℤ)*a) :
    ((t - h*n : ℕ) : ℤ) * m - ((k*t - h*n : ℕ) : ℤ) * a ≤
      ((t - h*n : ℕ) : ℤ) * h * large (n+1) l s := by
  have ht' := ht.le.trans (le_mul_of_one_le_left (Nat.zero_le _) hk)
  rw [Int.natCast_sub ht.le, Int.natCast_sub ht', Int.natCast_mul, Int.natCast_mul]
  have hn := Int.natCast_nonneg n
  have hh := Int.natCast_nonneg (h)
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have ht'' : (h : ℤ) * n < t := by exact_mod_cast ht
  unfold large
  split
  · have h₁ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht''.le)
    have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk') (mul_nonneg hh hn)) ha
    linear_combination h₁ + h₂
  · rw [mul_zero, sub_nonpos]
    exact loss ha hh hn hk' ht'' hd hb (by omega)

end TruthMines.ZetaMultiplicity.Odd
