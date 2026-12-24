module

public import TruthMines.MixedRamification.Period

/-!
# An orthogonal basis over the real multiplication field

We keep both rational coefficients of the pairing. This also detects
rational vectors perpendicular to a whole period line.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

open Matrix
open scoped Matrix

private def rootEntries : Rect 6 6 := Entries.read 6 6
  [[-1, 2, 0, 0, 0, 0],
   [2, 1, 0, 0, 0, 0],
   [0, 0, 1, 4, 0, 0],
   [0, 0, 1, -1, 0, 0],
   [0, 0, 0, 0, -1, 2],
   [0, 0, 0, 0, 2, 1]]

private theorem root_eq : radical = rootEntries := by
  apply Entries.ext
  decide +kernel

theorem polar_source (x y : Six) :
    Q.polarBilin x y = 2 * (y ⬝ᵥ scalar ℚ source *ᵥ x) := by
  have hs : sourceᵀ = source := by apply Entries.ext; decide +kernel
  have he : (scalar ℚ source)ᵀ = scalar ℚ source :=
    congrArg (scalar ℚ) hs
  have e : x ⬝ᵥ scalar ℚ source *ᵥ y = y ⬝ᵥ scalar ℚ source *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, he, dotProduct_comm]
  simp only [Q, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, form_apply,
    mulVec_add, dotProduct_add, add_dotProduct, e]
  ring

theorem sqrt_axis : sqrtFive axis = ![-1,2,0,0,0,0] := by
  funext i
  fin_cases i <;> norm_num [sqrtFive, action, mulVec, dotProduct, scalar_apply,
    Fin.sum_univ_succ, root_eq, rootEntries, Entries.read, axis]

theorem sqrt_row : sqrtFive row = ![-3,-4,2,2,0,0] := by
  funext i
  fin_cases i <;> norm_num [sqrtFive, action, mulVec, dotProduct, scalar_apply,
    Fin.sum_univ_succ, root_eq, rootEntries, Entries.read, row]

theorem sqrt_column : sqrtFive column = ![0,0,4,-1,2,-4] := by
  funext i
  fin_cases i <;> norm_num [sqrtFive, action, mulVec, dotProduct, scalar_apply,
    Fin.sum_univ_succ, root_eq, rootEntries, Entries.read, column]

theorem coordinates (x : Six) :
    x = ((4*x 0 + 2*x 1 + 4*x 2 + 6*x 3 + 3*x 4 + 4*x 5) / 4) • axis +
      ((2*x 1 + 2*x 2 + 2*x 3 + x 4 + 2*x 5) / 4) • sqrtFive axis +
      ((2*x 2 - 2*x 3 - x 4 + 2*x 5) / 4) • row +
      ((2*x 3 + x 4) / 4) • sqrtFive row +
      ((-2*x 4 - x 5) / 4) • column +
      ((-x 5) / 4) • sqrtFive column := by
  rw [sqrt_axis, sqrt_row, sqrt_column]
  funext i
  fin_cases i <;> simp [axis, row, column] <;> ring

theorem axis_pair (w : Six) :
    Q.polarBilin axis w = -12*w 0 - 6*w 2 - 12*w 3 - 6*w 4 - 6*w 5 ∧
    Q.polarBilin (sqrtFive axis) w = 12*w 0 - 24*w 1 - 18*w 2 - 12*w 3 - 6*w 4 - 18*w 5 := by
  rw [polar_source, polar_source]
  rw [sqrt_axis]
  constructor <;>
    norm_num [axis, scalar_apply, mulVec, dotProduct, source, Entries.read, Fin.sum_univ_succ] <;>
    ring

theorem row_pair (w : Six) :
    Q.polarBilin row w = 22*w 2 + 28*w 3 + 14*w 4 + 22*w 5 ∧
    Q.polarBilin (sqrtFive row) w = 50*w 2 + 60*w 3 + 30*w 4 + 50*w 5 := by
  rw [polar_source, polar_source]
  rw [sqrt_row]
  constructor <;>
    norm_num [row, scalar_apply, mulVec, dotProduct, source, Entries.read, Fin.sum_univ_succ] <;>
    ring

theorem column_pair (w : Six) :
    Q.polarBilin column w = 4*w 4 - 4*w 5 ∧
    Q.polarBilin (sqrtFive column) w = -12*w 4 + 4*w 5 := by
  rw [polar_source, polar_source]
  rw [sqrt_column]
  constructor <;>
    norm_num [column, scalar_apply, mulVec, dotProduct, source, Entries.read, Fin.sum_univ_succ] <;>
    ring

end Family

end

end TruthMines.MixedRamification
