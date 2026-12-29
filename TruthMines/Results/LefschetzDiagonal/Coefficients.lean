module

public import TruthMines.Results.LefschetzDiagonal.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Weights on the primitive strings for polarization ratio four to one. -/

@[expose] public section

namespace TruthMines.Results.LefschetzDiagonal

open Module Finset

/-- The secant slope from the value one at zero to the i-th signed power. -/
noncomputable def slope (i : ℕ) : ℚ := ((-4 : ℚ)^i-1)/i

/-- Coefficient at a position i on a string with w+1 terms. -/
noncomputable def weight (w i : ℕ) : ℚ :=
  ((-4 : ℚ)^i - 1 - slope (w+1)*i) / (5 * (-4)^i)

theorem weight_zero (w : ℕ) : weight w 0 = 0 := by
  simp [weight]

theorem weight_last (w : ℕ) : weight w (w+1) = 0 := by
  have h : ((w+1 : ℕ) : ℚ) ≠ 0 := by positivity
  unfold weight slope
  rw [div_mul_cancel₀ _ h, sub_self, zero_div]

theorem weight_rec (w i : ℕ) :
    16*weight w (i+2) + 8*weight w (i+1) + weight w i = 5 := by
  unfold weight
  simp only [pow_add]
  push_cast
  field_simp
  ring

private theorem slope_grows : StrictMono (fun i : ℕ => |slope (i+1)|) := by
  apply strictMono_nat_of_lt_succ
  intro k
  let i := k+1
  have hi : 1 ≤ i := Nat.succ_pos _
  have hi' : (1:ℚ) ≤ i := by exact_mod_cast hi
  have hp : (4:ℚ) ≤ 4^i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 4) hi
  change |slope i| < |slope (i+1)|
  have lo := abs_sub_abs_le_abs_sub ((-4 : ℚ)^(i+1)) 1
  have up := abs_sub ((-4 : ℚ)^i) 1
  norm_num [abs_pow] at lo up
  have habs (j : ℕ) : |(j:ℚ)| = (j:ℚ) := abs_of_nonneg (Nat.cast_nonneg j)
  unfold slope
  rw [abs_div, abs_div, habs i, habs (i+1), div_lt_div_iff₀ (by linarith) (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right up (Nat.cast_nonneg (i+1))) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr lo) (Nat.cast_nonneg i))
  rw [pow_succ (4:ℚ) i]
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hi')]

theorem weight_ne {w i : ℕ} (hi : i < w) : weight w (i+1) ≠ 0 := by
  unfold weight
  apply div_ne_zero _ (by norm_num)
  intro he
  have h : slope (i+1) = slope (w+1) := by
    unfold slope at *
    exact (div_eq_iff (by positivity : ((i+1 : ℕ) : ℚ) ≠ 0)).mpr (sub_eq_zero.mp he)
  exact (slope_grows hi).ne (congrArg abs h)

end TruthMines.Results.LefschetzDiagonal
