/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Chart

/-!
# The two root conjugations on the compact input chart
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open Matrix Topology
open scoped Matrix.Norms.Operator

private abbrev reblock :=
  Matrix.reindexRingEquiv K (finSumFinEquiv (m := 2) (n := 2))

public lemma block_mul (y b h c : G 2) : block y b * block h c = block (y*h) (b*c) := by
  apply Units.ext
  change reblock (fromBlocks y.val 0 0 b.val) * reblock (fromBlocks h.val 0 0 c.val) =
    reblock (fromBlocks (y.val*h.val) 0 0 (b.val*c.val))
  rw [← map_mul, fromBlocks_multiply]
  simp

public lemma block_one : block 1 1 = 1 := by
  apply Units.ext
  change reblock (fromBlocks 1 0 0 1) = 1
  rw [fromBlocks_one,map_one]

public lemma diag_one : diag 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

public lemma upper_add (a b : K) : upper (a+b) = upper a * upper b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, mul_apply, Fin.sum_univ_two, add_comm]

public lemma upper_zero : upper 0 = 1 := by
  simpa using (mul_left_cancel ((upper_add 0 0).symm.trans
    (show upper (0+0) = upper 0 * 1 by rw [zero_add, mul_one])))

public lemma diag_upper (x : Kˣ) (w : K) :
    diag x 1 * upper w = upper (x * w) * diag x 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,diag,mul_apply,Fin.sum_univ_two]

private lemma last_upper (t : Kˣ) (w : K) :
    diag 1 t⁻¹ * upper w = upper (t * w) * diag 1 t⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,diag,mul_apply,Fin.sum_univ_two]
  exact (mul_inv_cancel_right₀ (show ((t.val : K) : TruthMines.Core.NumberTheory.Arith.Local.Qpbar 19) ≠ 0 by simp) _).symm.trans (by rw [mul_comm _ (w : TruthMines.Core.NumberTheory.Arith.Local.Qpbar 19)])

public lemma argument_root (y : G 2) (t : Kˣ) (w : K) :
    argument y t * root w = root (t * w) * argument y t := by
  unfold argument root
  rw [block_mul,block_mul,mul_one,one_mul,last_upper]

public lemma upper_continuous : Continuous upper := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper] <;> fun_prop

public lemma diag_continuous : Continuous (fun a : Kˣ × Kˣ => diag a.1 a.2) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diag] <;> fun_prop

public lemma block_continuous : Continuous (fun a : G 2 × G 2 => block a.1 a.2) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  let e := finSumFinEquiv (m := 2) (n := 2)
  change Continuous (fun x : G 2 × G 2 =>
    Matrix.reindex e e (fromBlocks x.1.val 0 0 x.2.val))
  exact Continuous.matrix_reindex (Continuous.matrix_fromBlocks
    (Units.continuous_val.comp continuous_fst) continuous_const continuous_const
    (Units.continuous_val.comp continuous_snd)) _ _

public lemma argument_continuous : Continuous (fun a : G 2 × Kˣ => argument a.1 a.2) :=
  block_continuous.comp (continuous_fst.prodMk
    (diag_continuous.comp (continuous_const.prodMk continuous_snd.inv)))

public lemma argument_one : argument 1 1 = 1 := by
  rw [argument,inv_one,diag_one,block_one]

end TruthMines.Results.TripleProductFiberObstruction.Chart
