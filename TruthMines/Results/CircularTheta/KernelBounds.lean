module

public import TruthMines.Results.CircularTheta.Fejer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-! ## Two quantitative estimates for the interpolation weights -/

theorem sin_grid_upper {q : ℕ} (hq : 0 < q) (i : ℤ) :
    (q : ℝ) * |S q i| ≤ π * |(i : ℝ)| := by
  calc
    _ ≤ (q : ℝ) * |(i : ℝ) * (π/q)| :=
      mul_le_mul_of_nonneg_left abs_sin_le_abs (by positivity)
    _ = _ := by rw [abs_mul, abs_of_pos (by positivity : 0 < π / q)]; field_simp

theorem sin_grid_lower {q : ℕ} (hq : 0 < q) {i : ℤ} (hi : 2 * |i| ≤ (q : ℤ)) :
    2 * |(i : ℝ)| ≤ (q : ℝ) * |S q i| := by
  have hh : 2 * |(i : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hi
  have ht : |(i : ℝ) * (π/q)| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π/q)]
    field_simp
    linarith
  have hl := mul_abs_le_abs_sin ht
  rw [abs_mul, abs_of_pos (by positivity : 0 < π/q)] at hl
  have he : 2 / π * (|(i : ℝ)| * (π/q)) = 2 * |(i : ℝ)| / q := by field_simp
  rw [he, div_le_iff₀ (by positivity), mul_comm _ (q : ℝ)] at hl
  exact hl

theorem U_lower {q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q) {k : ℤ} (hk : |k| ≤ (q : ℤ)) :
    S q k ^ 2 / π^2 ≤ U q Q k := by
  have h₁ := sin_grid_upper (Nat.mul_pos hq hQ) k
  have h₂ : |(k : ℝ)| ≤ q := by exact_mod_cast hk
  have h₃ : |(Q : ℝ) * S (q*Q) k| ≤ π := by
    rw [abs_mul, Nat.abs_cast]
    push_cast at h₁
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (q : ℝ))
    rw [← mul_assoc, mul_comm (q : ℝ) π]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ pi_pos.le)
  rw [div_le_iff₀ (by positivity)]
  exact (U_sine_bound hQ q k).trans
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_pos pi_pos])) (U_nonneg _ _ _))

theorem U_error {q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q) {k : ℤ} (hk : 2*|k| ≤ (q : ℤ)) :
    1 - U q Q k ≤ π^2 * (1 - W q k) := by
  have hw (i j : ℕ) (hi : i ∈ range Q) (hj : j ∈ range Q) :
      1 - W (q*Q) (((i : ℤ)-j)*k) ≤ π^2 * (1 - W q k) := by
    have hh := sin_grid_upper (Nat.mul_pos hq hQ) (((i : ℤ)-j)*k)
    have hl := sin_grid_lower hq hk
    rw [mem_range] at hi hj
    have hd : |(i : ℝ) - j| ≤ Q := by
      exact_mod_cast (show |(i : ℤ) - j| ≤ (Q : ℤ) by rw [abs_le]; omega)
    have he : |S (q*Q) (((i : ℤ)-j)*k)| ≤ π * |S q k| := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (↑(q * Q : ℕ) : ℝ))
      apply hh.trans
      push_cast
      rw [abs_mul]
      have h := mul_le_mul hd (show |(k : ℝ)| ≤ (q : ℝ) * |S q k| by linarith [abs_nonneg (k : ℝ)])
        (abs_nonneg _) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
    have hs := sq_le_sq.mpr (show |S (q*Q) (((i : ℤ)-j)*k)| ≤ |π * S q k| by
      rwa [abs_mul, abs_of_pos pi_pos])
    rw [one_sub_W, one_sub_W]
    nlinarith only [hs]
  rw [sub_le_comm, U, le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _i ∈ range Q, ∑ _j ∈ range Q, (1 - π^2 * (1-W q k)) := by
        simp only [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum (fun i hi => sum_le_sum (fun j hj => sub_le_comm.mp (hw i j hi hj)))

end TruthMines.Results.CircularTheta
