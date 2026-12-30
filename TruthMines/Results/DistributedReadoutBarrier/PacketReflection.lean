module
public import TruthMines.Results.DistributedReadoutBarrier.PacketRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An explicit unitary fixing every clean state and preserving the report. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


namespace ChangeRow

public theorem herm (h : R.valid) : R.unitary.IsHermitian := by
  unfold Matrix.IsHermitian unitary
  simp [Matrix.conjTranspose_mul, h.phase.eq, Matrix.mul_assoc]

public theorem phase_commute (h : R.valid) : R.unitary * R.Z = R.Z * R.unitary := by
  let M := R.difference * R.differenceᴴ
  change (1 - (M + R.Z * M * R.Z)) * R.Z = R.Z * (1 - (M + R.Z * M * R.Z))
  rw [sub_mul, one_mul, add_mul, Matrix.mul_assoc _ R.Z R.Z, h.square, mul_one,
    mul_sub, mul_one, mul_add, ← Matrix.mul_assoc R.Z (R.Z * M) R.Z,
    ← Matrix.mul_assoc R.Z R.Z M, h.square, one_mul, add_comm]

private theorem diff0 (h : R.valid) : R.differenceᴴ * R.W false = 1 := by
  rw [difference, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_assoc, h.gram, h.gram]
  simp

private theorem diff1 (h : R.valid) :
    R.differenceᴴ * (R.W true * R.route none) = -(1 : Op β) := by
  rw [difference, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    ← Matrix.mul_assoc, h.gram, Matrix.mul_assoc (R.route none)ᴴ, ← Matrix.mul_assoc (R.W true)ᴴ,
    h.gram, (route_herm h none).eq]
  simp [route_self h]

private theorem diffZ (h : R.valid) (b : Bool) :
    R.differenceᴴ * (R.Z * R.W b) = 0 := by
  rw [difference, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_assoc, h.fair, h.fair, Matrix.mul_zero, sub_zero]

public theorem swap (h : R.valid) : R.unitary * R.W false = R.W true * R.route none := by
  simp only [unitary]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc, diff0 h, Matrix.mul_one,
    Matrix.mul_assoc _ R.Z, Matrix.mul_assoc, Matrix.mul_assoc R.difference, diffZ h,
    Matrix.mul_zero, Matrix.mul_zero, add_zero, difference, sub_sub_cancel]

private theorem swap_back (h : R.valid) : R.unitary * (R.W true * R.route none) = R.W false := by
  simp only [unitary]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc, diff1 h, Matrix.mul_neg, Matrix.mul_one,
    Matrix.mul_assoc _ R.Z, Matrix.mul_assoc, Matrix.mul_assoc R.difference,
    ← Matrix.mul_assoc R.Z (R.W true), ← Matrix.mul_assoc R.differenceᴴ, diffZ h,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, add_zero, sub_neg_eq_add, difference,
    add_sub_cancel]

public theorem involution (h : R.valid) : R.unitary * R.unitary = 1 := by
  have hD : R.unitary * R.difference = -R.difference := by
    rw [difference, Matrix.mul_sub, swap h, swap_back h, neg_sub]
  let M := R.difference * R.differenceᴴ
  have hM : R.unitary * M = -M := by
    unfold M
    rw [← Matrix.mul_assoc, hD, Matrix.neg_mul]
  change R.unitary * (1 - (M + R.Z * M * R.Z)) = 1
  rw [mul_sub, mul_one, mul_add, hM, ← Matrix.mul_assoc R.unitary, ← Matrix.mul_assoc R.unitary,
    phase_commute h, Matrix.mul_assoc R.Z R.unitary, hM,
    mul_neg, neg_mul, ← neg_add, sub_neg_eq_add]
  exact sub_add_cancel _ _

public theorem fix_clean_left (h : R.valid) : R.P * R.unitary = R.P := by
  have hD : R.P * R.difference = 0 := by
    rw [difference, Matrix.mul_sub, contracted h, sub_self]
  have hM : R.P * (R.difference * R.differenceᴴ) = 0 := by
    rw [← Matrix.mul_assoc, hD, Matrix.zero_mul]
  simp only [unitary]
  rw [mul_sub, mul_one, mul_add, hM, ← Matrix.mul_assoc R.P, ← Matrix.mul_assoc R.P,
    h.disjoint, Matrix.mul_assoc R.Z R.P, hM, mul_zero, zero_mul, zero_add, sub_zero]

public theorem fix_clean (h : R.valid) : R.unitary * R.P = R.P := by
  have hc := congrArg Matrix.conjTranspose (fix_clean_left h)
  rwa [Matrix.conjTranspose_mul,(herm h).eq,h.project.eq] at hc

end ChangeRow

end
end TruthMines.Results.DistributedReadoutBarrier
