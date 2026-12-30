module
public import TruthMines.Results.DistributedReadoutBarrier.MeterColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! One physical reflection simultaneously interchanges every orthogonal report slice. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Meter α β} {f g : β → ℂ}


namespace Meter

@[expose] public def diff (M : Meter α β) (f : β → ℂ) (y : Fin M.symbols) : Matrix α β ℂ :=
  M.B false y - M.B true y * Matrix.diagonal f

@[expose] public def reflection (M : Meter α β) (f : β → ℂ) : Op α :=
  1 - ∑ y, M.diff f y * (M.diff f y)ᴴ

omit [DecidableEq α] in
private theorem hit_zero (h : M.valid) (f : β → ℂ) (y z : Fin M.symbols) :
    (M.diff f y)ᴴ * M.B false z = if y = z then 1 else 0 := by
  rw [diff, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_assoc, h.gram, h.gram]
  simp

omit [DecidableEq α] in
private theorem hit_one (h : M.valid) (hf : M.ports.fits f) (y z : Fin M.symbols) :
    (M.diff f y)ᴴ * (M.B true z * Matrix.diagonal f) = if y = z then -1 else 0 := by
  rw [diff, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    ← Matrix.mul_assoc, h.gram, Matrix.mul_assoc (Matrix.diagonal f)ᴴ,
    ← Matrix.mul_assoc (M.B true y)ᴴ, h.gram]
  simp only [Bool.false_eq_true, false_and, true_and, ite_false, Matrix.zero_mul, zero_sub]
  by_cases hy : y = z
  · rw [ite_eq_left hy, Matrix.one_mul, phase_inverse hf, ite_eq_left hy]
  · simp [hy]

public theorem exchange (h : M.valid) (f : β → ℂ) (z : Fin M.symbols) :
    M.reflection f * M.B false z = M.B true z * Matrix.diagonal f := by
  rw [reflection, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
  rw [sum_eq_single z]
  · rw [Matrix.mul_assoc, hit_zero h, ite_eq_left rfl, Matrix.mul_one, diff, sub_sub_cancel]
  · intro y _ hy
    rw [Matrix.mul_assoc, hit_zero h, ite_eq_right hy, Matrix.mul_zero]
  · simp

public theorem exchange_back (h : M.valid) (hf : M.ports.fits f) (z : Fin M.symbols) :
    M.reflection f * (M.B true z * Matrix.diagonal f) = M.B false z := by
  rw [reflection, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul]
  rw [sum_eq_single z]
  · rw [Matrix.mul_assoc, hit_one h hf, ite_eq_left rfl, Matrix.mul_neg, Matrix.mul_one,
      diff, sub_neg_eq_add, add_sub_cancel]
  · intro y _ hy
    rw [Matrix.mul_assoc, hit_one h hf, ite_eq_right hy, Matrix.mul_zero]
  · simp

omit [Fintype α] in
public theorem refl_herm (M : Meter α β) (f : β → ℂ) : (M.reflection f).IsHermitian := by
  unfold Matrix.IsHermitian reflection
  simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_sum]

public theorem refl_sq (h : M.valid) (hf : M.ports.fits f) :
    M.reflection f * M.reflection f = 1 := by
  have he (y : Fin M.symbols) : M.reflection f * M.diff f y = -(M.diff f y) := by
    rw [diff, Matrix.mul_sub, exchange h, exchange_back h hf, neg_sub]
  let A := ∑ y, M.diff f y * (M.diff f y)ᴴ
  have ha : M.reflection f * A = -A := by
    unfold A
    rw [Matrix.mul_sum, ← sum_neg_distrib]
    apply sum_congr rfl
    intro y _
    rw [← Matrix.mul_assoc, he, Matrix.neg_mul]
  change M.reflection f * (1 - A) = 1
  rw [mul_sub, mul_one, ha, sub_neg_eq_add]
  exact sub_add_cancel _ _

public theorem refl_fix_left (h : M.valid) (hf : M.ports.fits f) :
    M.P * M.reflection f = M.P := by
  have he (y : Fin M.symbols) : M.P * M.diff f y = 0 := by
    rw [diff, Matrix.mul_sub, columns h hf, sub_self]
  rw [reflection, mul_sub, mul_one, Matrix.mul_sum]
  simp only [← Matrix.mul_assoc M.P, he, Matrix.zero_mul, sum_const_zero, sub_zero]

public theorem refl_fix (h : M.valid) (hf : M.ports.fits f) :
    M.reflection f * M.P = M.P := by
  have he := congrArg Matrix.conjTranspose (refl_fix_left h hf)
  rwa [Matrix.conjTranspose_mul, (M.refl_herm f).eq, h.project.eq] at he

public theorem refl_raw (h : M.valid) (f : β → ℂ) (z : Fin M.symbols → ℂ) :
    M.reflection f * M.raw z false = M.raw z true * Matrix.diagonal f := by
  simp only [raw, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, exchange h]

public theorem refl_dress (h : M.valid) (hf : M.ports.fits f) (ρ : ℂ) (z : Fin M.symbols → ℂ) :
    M.reflection f * M.dress ρ z false = M.dress ρ z true * Matrix.diagonal f := by
  rw [dress, dress, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, refl_raw h,
    ← Matrix.mul_assoc _ M.P, refl_fix h hf, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_assoc M.P, contracted h hf]

end Meter

end
end TruthMines.Results.DistributedReadoutBarrier
