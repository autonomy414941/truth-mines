module

public import TruthMines.Results.MahlerPeriods.CompressedSteps
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions.ShiftSpace

/-!
# Height and precision for digit coordinates

The table entries have at most linearly many digits. The positions
at which the entries are used need no height bound.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.MahlerPeriods.Digits
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

open Filter

variable {F : IntermediateField ℚ ℂ}

variable {b n C i : ℕ}

theorem controlled_of_sized (hb : 1 < b) {z : ℕ → ℚ} (hz : ∀ n, Sized b (C * n) (z n)) :
    LinearHeight z := by
  unfold Sized at hz
  choose p d hp hp' hd hd' he using hz
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ b by exact_mod_cast hb.le)
  apply linearHeight_iff_representatives.mpr
  refine ⟨C * Real.log b, by positivity, p, d, Eventually.of_forall fun n => ?_⟩
  have h : (0 : ℝ) < b := by positivity
  have hs : Real.exp (C * Real.log b * n) = (b : ℝ) ^ (C * n) := by
    rw [mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log h]
  rw [hs, he, mul_div_cancel₀ _ (by exact_mod_cast (hd n).ne'), Int.norm_eq_abs,
    Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast hp n : (0 : ℝ) ≤ p n),
    abs_of_nonneg (by exact_mod_cast (hd n).le : (0 : ℝ) ≤ d n)]
  exact ⟨(hd n).ne', rfl, by exact_mod_cast hp' n, by exact_mod_cast hd' n⟩

/-- An arbitrary sequence of powers of the reciprocal of b. -/
def place (b : ℕ) (u : ℕ → ℕ) : ℕ → ℂ := fun n => (b : ℂ)⁻¹ ^ u n

theorem place_mem (hb : 1 < b) (u : ℕ → ℕ) :
    place b u ∈ shifts F {⟨b, hb⟩} := by
  convert mem_shifts (F := F) {⟨b, hb⟩} (fun _ => u) using 1
  ext n : 1
  simp [place, shift]

theorem rest_bound (b : ℕ) (x : ℝ) (i : ℕ) :
    |rest b x i| ≤ (b : ℝ)⁻¹ ^ i := by
  have ht := tail_bounds b x i
  rw [rest, abs_of_nonneg (mul_nonneg (by positivity) ht.1)]
  exact mul_le_of_le_one_right (by positivity) ht.2.le

theorem place_small (hb : 1 < b) {w : ℝ} {J : ℕ} (hw : w ≤ J) (hi : 2 * J * n ≤ i) :
    (b : ℝ)⁻¹ ^ i ≤ scale (-w) n := by
  have hh : scale 1 n ≤ (b : ℝ) ^ (2 * n) := by
    simpa only [Radix.step, Nat.cast_pow] using (Radix.step_ge ⟨b, hb⟩ n)
  have he := pow_le_pow_left₀ (scale_pos _ _).le hh J
  rw [scale_pow, mul_one, ← pow_mul, mul_right_comm] at he
  rw [inv_pow, scale, neg_mul, Real.exp_neg]
  exact inv_anti₀ (scale_pos w n) ((scale_mono hw n).trans
    (he.trans (pow_le_pow_right₀ (by exact_mod_cast hb.le) hi)))

variable [Sampling] {ι : Type} {x : ι → ℕ → ℚ}

theorem shifted_coord (hb : 1 < b) (x : ι → ℕ → ℚ) (u : ℕ → ℕ) (c : ι) :
    place b u * complexify (x c) ∈ level F x 1 * shifts F {⟨b, hb⟩} := by
  rw [mul_comm (place b u)]
  exact Submodule.mul_mem_mul (pow_le_level (by rw [pow_one]; exact mem_generators x c))
    (place_mem hb u)

end TruthMines.MahlerPeriods.Digits
