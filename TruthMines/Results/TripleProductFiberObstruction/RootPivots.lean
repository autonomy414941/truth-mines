/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.RootDetector

/-!
# Two pivots replace reduction to the Iwasawa chamber

Call the first two columns of P⁻¹ u,v and the third row of P b.
First detect (v-au) ⊗ b, with arbitrary a. Then detect u ⊗ l
for any l which kills u and takes v to one.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix

variable {δ : ℝ}

public lemma rank_two {y : G 2} (h : Detects δ y) : away₂ δ y := by
  apply h (y⁻¹.val.col 0) (y.val.row 1)
  · rw [col_change,row_change]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [vecMulVec_apply]
  · rw [col_change,row_change]
    erw [Fin.sum_univ_one]
    simp [vecMulVec_apply]

variable {P : G 4}

public lemma second_pivot (h : Detects δ P) (a : K) :
    ∃ j k, δ ≤ ‖(P⁻¹.val j 1 - a * P⁻¹.val j 0) * P.val 2 k‖ := by
  apply h (P⁻¹.val.col 1 - a • P⁻¹.val.col 0) (P.val.row 2)
  · rw [mulVec_sub,Matrix.mulVec_smul,col_change,col_change,row_change]
    intro i j hij
    rw [vecMulVec_apply,Pi.sub_apply, Pi.smul_apply,Pi.single_apply,Pi.single_apply,Pi.single_apply]
    split_ifs <;> simp
    all_goals omega
  · rw [mulVec_sub,Matrix.mulVec_smul,col_change,col_change,row_change]
    erw [Fin.sum_univ_three]
    simp [vecMulVec_apply]

public lemma first_pivot (h : Detects δ P) (l : Vec 4)
    (hl : (l ᵥ* P⁻¹.val) 0 = 0) (hv : (l ᵥ* P⁻¹.val) 1 = 1) :
    ∃ j k, δ ≤ ‖P⁻¹.val j 0 * l k‖ := by
  apply h (P⁻¹.val.col 0) l
  · rw [col_change]
    intro i j hij
    rw [vecMulVec_apply,Pi.single_apply]
    split
    · have hj : j = 0 := by omega
      rw [hj,hl,mul_zero]
    · rw [zero_mul]
  · rw [col_change]
    erw [Fin.sum_univ_three]
    simp only [vecMulVec_apply,Pi.single_apply]
    simpa using hv

end TruthMines.Results.TripleProductFiberObstruction.Chart
