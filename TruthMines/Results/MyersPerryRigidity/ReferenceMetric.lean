module
public import TruthMines.Results.MyersPerryRigidity.VacuumBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ingoing metric, its determinant and inverse, with an arbitrary mass. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

def sigma (a b R z : ℝ) := R^2 + a^2*(1-z) + b^2*z

def delta (a b m R : ℝ) := (R^2+a^2)*(R^2+b^2) - m*R^2

theorem sigma_pos (a b : ℝ) {R z : ℝ} (hR : 0 < R) (hz : 0 < z) (hc : z < 1) :
    0 < sigma a b R z := by
  have h := sub_pos.mpr hc
  unfold sigma
  positivity

def block (A B α β t w : ℝ) : Matrix I I ℝ :=
  !![w-1, 1, 0, -w*α, -w*β;
     1, 0, 0, -α, -β;
     0, 0, t, 0, 0;
     -w*α, -α, 0, A+w*α^2, w*α*β;
     -w*β, -β, 0, w*α*β, B+w*β^2]

def metric (a b m R z : ℝ) : Matrix I I ℝ :=
  block ((R^2+a^2)*z) ((R^2+b^2)*(1-z)) (a*z) (b*(1-z))
    (sigma a b R z / (4*z*(1-z))) (m / sigma a b R z)

def model (a b m : ℝ) : Sym2Field5 := fun y => metric a b m (y 1) (y 2)

def inverse (a b m R z : ℝ) : Matrix I I ℝ :=
  let A := R^2+a^2
  let B := R^2+b^2
  let S := sigma a b R z
  (R^2*S)⁻¹ •
    !![A*B-R^2*S, A*B, 0, a*B, b*A;
       A*B, delta a b m R, 0, a*B, b*A;
       0, 0, 4*R^2*z*(1-z), 0, 0;
       a*B, a*B, 0, (R^2+b^2*z)/z, a*b;
       b*A, b*A, 0, a*b, (R^2+a^2*(1-z))/(1-z)]

theorem block_det (A B α β t w : ℝ) :
    (block A B α β t w).det = -t*(A*B - α^2*B - β^2*A) := by
  rw [det_succ_column _ 2]
  simp [Fin.sum_univ_five, block]
  rw [det_succ_column_zero]
  simp only [Fin.sum_univ_four, det_fin_three, submatrix_apply, of_apply, Fin.succAbove, Fin.lt_def, Fin.isValue]
  norm_num
  ring

theorem metric_det (a b m : ℝ) {R z : ℝ} (hz : 0 < z) (hc : z < 1) :
    (metric a b m R z).det = -(R^2 * sigma a b R z ^ 2)/4 := by
  have hcz := sub_pos.mpr hc
  rw [metric, block_det]
  unfold sigma
  field_simp
  ring

set_option maxHeartbeats 2200000 in
theorem inverse_eq (a b m : ℝ) {R z : ℝ} (hR : 0 < R) (hz : 0 < z) (hc : z < 1) :
    (metric a b m R z)⁻¹ = inverse a b m R z := by
  have hcz := sub_pos.mpr hc
  have hs := sigma_pos a b hR hz hc
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, inverse, metric, block, Fin.sum_univ_five, one_apply, delta] <;>
    field_simp <;> try unfold sigma
  all_goals ring

end Ref

end TruthMines.Results.MyersPerryRigidity
