module
public import TruthMines.Results.DistributedReadoutBarrier.CyclePaths
public import TruthMines.Results.DistributedReadoutBarrier.Rayleigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
/-! Input and ideal energies, with the comparison on the full witness space. -/

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section
namespace ParityCycle

variable {n d : ℕ} [NeZero n]


omit [NeZero n] in
private theorem expectation (a : Bits n → ℝ) (v : Bits n → ℂ) :
    energy (Matrix.diagonal fun x => (a x : ℂ)) v = ∑ x, a x * ‖v x‖^2 := by
  unfold energy overlap dotProduct
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [Pi.star_apply, Matrix.mulVec_diagonal, mul_left_comm, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem input_one (x : Bits n) : 1/(n:ℝ) ≤ inputCost (oneSign n) x := by
  have h : 1 ≤ ∑ i, (residual (oneSign n) x i).val := by
    by_contra! hn
    have h0 := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (univ : Finset (Fin n))) =>
        Nat.zero_le (residual (oneSign n) x i).val)).mp (by omega)
    have hz : residual (oneSign n) x = 0 := by
      funext i
      exact Fin.ext (h0 i (mem_univ i))
    have he := odd_residual (oneSign n) x
    rw [hz, odd_one] at he
    simp at he
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

public theorem zero_input (d n : ℕ) [NeZero n] :
    ∃ u, vectorNormSq u = 1 ∧ energy (input (0 : Bits n)) u = 0 ∧
      energy (input (oneSign n)) u = 1/(n:ℝ) ∧ energy (ideal d (0 : Bits n)) u = 0 := by
  let u : Bits n → ℂ := Pi.single 0 1
  have hb (a : Bits n → ℝ) : energy (Matrix.diagonal fun x => (a x : ℂ)) u = a 0 := by
    rw [expectation]
    simp [u, Pi.single_apply, apply_ite]
  refine ⟨u,?_,?_,?_,?_⟩
  · simp [vectorNormSq,u,Pi.single_apply, apply_ite]
  · rw [input, hb]
    simp [inputCost, residual]
  · rw [input, hb]
    simp [inputCost, residual, oneSign, apply_ite]
  · rw [ideal, hb]
    simp [rejects, reports, paths_zero]

public theorem all_inputs (hd : d ≤ n) (v : Bits n → ℂ) :
    0 ≤ energy (input (0 : Bits n)) v ∧ 0 ≤ energy (ideal d (0 : Bits n)) v ∧
    (1/(n:ℝ))*vectorNormSq v ≤ energy (input (oneSign n)) v ∧
    energy (ideal d (oneSign n)) v = vectorNormSq v / 2 := by
  simp only [input, ideal, expectation]
  refine ⟨?_,?_,?_,?_⟩
  · unfold inputCost
    apply sum_nonneg
    intro x _
    positivity
  · apply sum_nonneg
    intro x _
    positivity
  · unfold vectorNormSq
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_right (input_one _) (sq_nonneg _)
  · unfold vectorNormSq
    rw [sum_div]
    apply sum_congr rfl
    intro x _
    rw [rejects_exact hd (odd_one n)]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    field_simp

end ParityCycle
end
end TruthMines.Results.DistributedReadoutBarrier
