module

public import TruthMines.Results.ContinuedFractions.ReturnBounds
public import TruthMines.Results.ContinuedFractions.Subspace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# An exact rational relation on return matrices
-/

public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.ContinuedFractions
open TruthMines.Core.NumberTheory.ContinuedFractions

open Filter Core.Combinatorics.Words Matrix
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open Core.NumberTheory.Transcendence.CurvePeriods

variable {b H n : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ}

private def forms (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; α, 1, 0, 0; -α, 0, 1, 0; -α^2, -α, α, 1]

private theorem forms_det (α : ℝ) : (forms α).det ≠ 0 := by
  rw [det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, forms]
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

private theorem forms_mem {α : ℝ} (h : α ∈ PeriodReal) (i j : Fin 4) :
    forms α i j ∈ PeriodReal := by
  fin_cases i <;> fin_cases j <;> simp [forms, h, pow_mem]

private def vec (d : ℕ → ℤ) (i j : ℕ) : Fin 4 → ℤ :=
  ![ret d i j 0 1, ret d i j 0 0, ret d i j 1 1, ret d i j 1 0]

private theorem small_product (α : ℝ) (v u z w : ℤ) {P Q L : ℝ}
    (hp : 0 < P) (hq : 0 < Q)
    (h₁ : |(v : ℝ)| ≤ 2 * Q * P) (h₂ : |(u : ℝ) + α*v| ≤ 2 * Q * P⁻¹)
    (h₃ : |(z : ℝ) - α*v| ≤ 2 * P * Q⁻¹)
    (h₄ : |(w : ℝ) - α*u + α*((z : ℝ) - α*v)| ≤ P⁻¹ * Q⁻¹ * (2 * L)) :
    (∏ i, ‖(forms α).mulVec (fun j => (![v, u, z, w] j : ℝ)) i‖) ≤ 16 * L := by
  have ha := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  have hb := mul_le_mul ha h₃ (abs_nonneg _) (by positivity)
  have hc := mul_le_mul hb h₄ (abs_nonneg _) (by positivity)
  simp [forms, Fin.prod_univ_four, mulVec, dotProduct, Fin.sum_univ_four, Real.norm_eq_abs]
  convert hc using 1
  · ring_nf
  · field_simp
    ring

private theorem height (hd : Alphabet d b) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ H*window n)
    (hn : 1 ≤ n) (ha : 2 * scale (TruthMines.ContinuedFractions.Alphabet.cost b H + TruthMines.ContinuedFractions.Alphabet.cost b H) n ≤
      scale (TruthMines.ContinuedFractions.Alphabet.cost b H + TruthMines.ContinuedFractions.Alphabet.cost b H + 1) n) :
    ‖vec d i j‖ ≤ scale (TruthMines.ContinuedFractions.Alphabet.cost b H + TruthMines.ContinuedFractions.Alphabet.cost b H + 1) n := by
  have he (r s : Fin 2) : ‖ret d i j r s‖ ≤ scale (TruthMines.ContinuedFractions.Alphabet.cost b H + TruthMines.ContinuedFractions.Alphabet.cost b H + 1) n := by
    rw [Int.norm_eq_abs]
    refine (TruthMines.ContinuedFractions.Alphabet.ret_size hd ..).trans (le_trans ?_ ha)
    rw [scale_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((TruthMines.ContinuedFractions.Alphabet.size hd) _ _ _ hn hj) (by norm_num))
      ((TruthMines.ContinuedFractions.Alphabet.size hd) _ _ _ hn (hij.trans hj)) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) i).le
        (mul_nonneg (by norm_num) (scale_pos ..).le)
  apply (pi_norm_le_iff_of_nonneg (scale_pos ..).le).mpr
  intro k
  fin_cases k
  · exact he 0 1
  · exact he 0 0
  · exact he 1 1
  · exact he 1 0

theorem Expansion.return_relation [Sampling] (hx : Expansion d x) (hd : Alphabet d b)
    (hp : x 0 ∈ PeriodReal) {i j : ℕ → ℕ}
    (hr : ∀ᶠ n in along, i n ≤ j n ∧ j n ≤ H * window n ∧
      block d (window n) (i n) = block d (window n) (j n)) :
    ∃ a s t u : ℚ, (a ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0 ∨ u ≠ 0) ∧
      ∀ᶠ n in along, (a : ℝ)*ret d (i n) (j n) 0 1 + (s : ℝ)*ret d (i n) (j n) 0 0 +
        (t : ℝ)*ret d (i n) (j n) 1 1 + (u : ℝ)*ret d (i n) (j n) 1 0 = 0 := by
  let B := TruthMines.ContinuedFractions.Alphabet.cost b H + TruthMines.ContinuedFractions.Alphabet.cost b H
  have hB : 0 < B + 1 := add_pos_of_nonneg_of_pos
    (add_nonneg (TruthMines.ContinuedFractions.Alphabet.cost_nonneg ..) (TruthMines.ContinuedFractions.Alphabet.cost_nonneg ..)) zero_lt_one
  have hh : ∀ᶠ n in along, ‖vec d (i n) (j n)‖ ≤ scale (B+1) n := by
    filter_upwards [hr, (eventually_ge_atTop 1).filter_mono along_le,
      (absorb (lt_add_one B) 2).filter_mono along_le] with n he hn ha
    exact height hd he.1 he.2.1 hn ha
  have hs : ∀ᶠ n in along,
      (∏ k, ‖(forms (x 0)).mulVec (fun l => (vec d (i n) (j n) l : ℝ)) k‖) ≤
        16 * scale (-1) n := by
    filter_upwards [hr] with n he
    exact small_product _ _ _ _ _ ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) (i n)) ((TruthMines.ContinuedFractions.Alphabet.Q_pos hd) (j n))
      ((TruthMines.ContinuedFractions.Alphabet.ret_size hd) _ _ 0 1) ((TruthMines.ContinuedFractions.Expansion.ret_upper hx) hd _ _) ((TruthMines.ContinuedFractions.Expansion.ret_lower hx) hd _ _ 1) ((TruthMines.ContinuedFractions.Expansion.ret_small hx) hd he.2.2)
  obtain ⟨c,⟨k,hk⟩,hc⟩ := subspace_relation (by simp : 2 ≤ Fintype.card (Fin 4))
    (forms (x 0)) (forms_det _) (forms_mem hp) _ hB hh hs
  refine ⟨c 0, c 1, c 2, c 3, ?_, ?_⟩
  · fin_cases k
    · exact .inl hk
    · exact .inr (.inl hk)
    · exact .inr (.inr (.inl hk))
    · exact .inr (.inr (.inr hk))
  · filter_upwards [hc] with n he
    simp [Fin.sum_univ_four, vec] at he
    exact_mod_cast he

end TruthMines.ContinuedFractions
