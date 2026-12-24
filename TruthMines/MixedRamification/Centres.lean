module

public import TruthMines.MixedRamification.Displacement

/-!
# The three time-like directions

All three generators are reflections at the distinguished place.
The calculation works in common rational coordinates.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

open Matrix
open scoped Matrix

def centreTwo : Six := ![0,0,1,0,0,0]
def centreThree : Six := ![0,0,0,0,1,0]

theorem centre_two_value : Q.baseChange ℝ (project centreTwo) = -20-8*t := by
  have e := polar_project centreTwo centreTwo
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul,
    coefficient, polar_source, polar_source] at e
  norm_num [centreTwo, sqrtFive, action, radical, scalar_apply, unitTwice, source,
    Entries.read, Matrix.one_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e ⊢
  linear_combination e / 2 - 4 * t_square

theorem centre_three_value : Q.baseChange ℝ (project centreThree) = -20+4*t := by
  have e := polar_project centreThree centreThree
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul,
    coefficient, polar_source, polar_source] at e
  norm_num [centreThree, sqrtFive, action, radical, scalar_apply, unitTwice, source,
    Entries.read, Matrix.one_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e ⊢
  linear_combination e / 2 - 4 * t_square

theorem generator1 : Reflects local1 axis := by
  constructor
  · apply Entries.ext
    rw [Entries.product_eval, Entries.product_eval]
    decide +kernel
  · apply Entries.ext
    rw [Entries.product_eval, Entries.product_eval]
    decide +kernel
  · funext i
    fin_cases i <;> norm_num [axis, action, local1, Entries.read, scalar_apply,
      mulVec, dotProduct, Fin.sum_univ_succ]
  · intro x
    let y := x - action local1 x
    apply Submodule.mem_span_pair.mpr
    refine ⟨y 0 + y 1 / 2, y 1 / 2, ?_⟩
    funext i
    fin_cases i <;> norm_num [y, axis, sqrtFive, action, local1, scalar_apply,
      radical, unitTwice, Entries.read, Matrix.one_apply, mulVec, dotProduct,
      Fin.sum_univ_succ]
  · exact time_negative

theorem generator2 : Reflects local2 centreTwo := by
  constructor
  · apply Entries.ext
    rw [Entries.product_eval, Entries.product_eval]
    decide +kernel
  · apply Entries.ext
    rw [Entries.product_eval, Entries.product_eval]
    decide +kernel
  · funext i
    fin_cases i <;> norm_num [centreTwo, action, local2, Entries.read, scalar_apply,
      mulVec, dotProduct, Fin.sum_univ_succ]
  · intro x
    let y := x - action local2 x
    apply Submodule.mem_span_pair.mpr
    refine ⟨y 2 - y 3, y 3, ?_⟩
    funext i
    fin_cases i <;> norm_num [y, centreTwo, sqrtFive, action, local2, scalar_apply,
      radical, unitTwice, Entries.read, Matrix.one_apply, mulVec, dotProduct,
      Fin.sum_univ_succ]
  · rw [centre_two_value]
    linarith [t_bounds.1]

theorem generator3 : Reflects local3 centreThree := by
  constructor
  · apply Entries.ext
    rw [Entries.product_eval, Entries.product_eval]
    decide +kernel
  · apply Entries.ext
    rw [Entries.product_eval, Entries.product_eval]
    decide +kernel
  · funext i
    fin_cases i <;> norm_num [centreThree, action, local3, Entries.read, scalar_apply,
      mulVec, dotProduct, Fin.sum_univ_succ]
  · intro x
    let y := x - action local3 x
    apply Submodule.mem_span_pair.mpr
    refine ⟨y 4 + y 5 / 2, y 5 / 2, ?_⟩
    funext i
    fin_cases i <;> norm_num [y, centreThree, sqrtFive, action, local3, scalar_apply,
      radical, unitTwice, Entries.read, Matrix.one_apply, mulVec, dotProduct,
      Fin.sum_univ_succ]
  · rw [centre_three_value]
    linarith [t_bounds.2]

end Family

end

end TruthMines.MixedRamification
