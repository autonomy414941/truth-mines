/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.HarishChandra
public import TruthMines.Results.TripleProductBasic.DiagonalAction
import Mathlib.Tactic.FinCases

/-!
# Norms in the GL₂ block

Multiplication by an integral compact factor on either side
preserves the bound on all four entries.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open IsUltrametricDist

namespace HC

variable (v)

private lemma lower_apply (m : ℤ) (y : LocalField v) :
    (lowerMatrix v m y).val = !![1,y * power v m; 0,power v m] := by
  change Matrix.transvection (0 : Fin 2) 1 y *
    Matrix.diagonal (fun i : Fin 2 => (![1,v.uniformizer ^ m] i).val) = _
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection,power]

public lemma lower_det (m : ℤ) (y : LocalField v) :
    ‖(lowerMatrix v m y).val.det‖ = v.step ^ (-m) := by
  rw [lower_apply,Matrix.det_fin_two]
  simpa using norm_power v m

variable {v} {m : ℤ} {J : ℕ} {y : LocalField v}

private lemma entries (hm : m ≤ J) (hy : ‖y‖ ≤ v.step ^ J) (i j : Fin 2) :
    ‖(lowerMatrix v m y).val i j‖ ≤ v.step ^ ((J : ℤ)-m) := by
  have he := zpow_pos v.step_pos ((J : ℤ)-m)
  rw [lower_apply]
  fin_cases i <;> fin_cases j
  · change ‖(1 : LocalField v)‖ ≤ _
    rw [norm_one]
    exact one_le_zpow₀ v.one_lt_step.le (sub_nonneg.mpr hm)
  · change ‖y * power v m‖ ≤ _
    rw [norm_mul,norm_power,sub_eq_add_neg,zpow_add₀ v.step_pos.ne',zpow_natCast]
    exact mul_le_mul_of_nonneg_right hy (zpow_pos v.step_pos _).le
  · exact (norm_zero (E := LocalField v)).le.trans he.le
  · change ‖power v m‖ ≤ _
    rw [norm_power,step_cmp]; omega

public lemma rotated_bound (hm : m ≤ J) (hy : ‖y‖ ≤ v.step ^ J)
    (k u : ↥(finitePlaceIntegralSubgroup 2 v)) (i j : Fin 2) :
    ‖(k.val * lowerMatrix v m y * u.val).val i j‖ ≤ v.step ^ ((J : ℤ)-m) := by
  have he := zpow_pos v.step_pos ((J : ℤ)-m)
  rw [Units.val_mul,Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_of_nonneg he.le
  intro l _
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _)
    (finitePlaceIntegralEntryNorm v u.property l j)).trans
  rw [Units.val_mul,Matrix.mul_apply]
  apply norm_sum_le_of_forall_le_of_nonneg he.le
  intro a _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (finitePlaceIntegralEntryNorm v k.property i a)).trans (entries hm hy a l)

end HC

end TruthMines.Results.TripleProductBasic
