module
public import TruthMines.Results.MyersPerryRigidity.ReferenceConnection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lower the first index to verify the connection without multiplying out the inverse. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
namespace Ref

open Entry

private theorem lower_symm (a b m : ℝ) (y : Vec5) (k i j : I)
    (h : lowered a b m y k i j) : lowered a b m y k j i := by
  unfold lowered at *
  simp only [symm_conn a b m _ j i, symm_metric a b m j i]
  rw [add_comm (rate _ j _)]
  exact h

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 4096 in
private theorem check_triangle (a b m : ℝ) {y : Vec5} (hy : y ∈ belt)
    (k i j : I) (hij : i ≤ j) : lowered a b m y k i j := by
  have hz := hy.2.1
  have hc := sub_pos.mpr hy.2.2
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> fin_cases k <;>
    simp [lowered, rate, gTable, connection, Fin.sum_univ_five, e, R, Z, area, H,
      meridian, quotient]
  all_goals try field_simp
  all_goals try unfold S sigma
  all_goals ring

theorem check_lowered (a b m : ℝ) {y : Vec5} (hy : y ∈ belt) (k i j : I) :
    lowered a b m y k i j := by
  rcases le_total i j with h|h
  · exact check_triangle a b m hy k i j h
  · exact lower_symm a b m y k j i (check_triangle a b m hy k j i h)

end Ref

end TruthMines.Results.MyersPerryRigidity
