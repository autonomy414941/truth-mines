module
public import TruthMines.Results.DistributedReadoutBarrier.LayerCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The coherent product is contractive, with an explicit sum for all block errors. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open NormedSpace Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "EndE" => E →L[ℂ] E

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : ι → κ → E →L[ℂ] E} {x : ι → E} {y : κ → E} {m : ℝ}
  {A : ι → E →L[ℂ] E} {B : κ → E →L[ℂ] E}

omit [CompleteSpace E] in
public theorem block_norm {W : ι → κ → E →L[ℂ] E} {d : ι → κ → ℝ}
    (hw : ∀ i j, ‖W i j‖ ≤ d i j) :
    ‖∑ i, ∑ j, ⟪x i, W i j (T i j (y j))⟫_ℂ‖ ≤ weight T x y d := by
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left ((W i j).le_of_opNorm_le (hw i j) _) (norm_nonneg _)).trans
    (le_of_eq (by ring))

omit [CompleteSpace E] in
private theorem reduce {σ : Type} [Fintype σ] {V : σ → E →L[ℂ] E}
    (hv : ∀ j, ‖V j‖ ≤ 1) (z : σ → E) :
    ∑ j, ‖V j (z j)‖ ^ 2 ≤ ∑ j, ‖z j‖ ^ 2 := by
  apply sum_le_sum
  intro j _
  have h : ‖V j (z j)‖ ≤ ‖z j‖ := by simpa using (V j).le_of_opNorm_le (hv j) (z j)
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

omit [CompleteSpace E] in
private theorem test {w : ι → E} (hx : ∑ i, ‖x i‖^2 = m) (hw : ∑ i, ‖w i‖^2 ≤ m) :
    ‖∑ i, ⟪x i, w i⟫_ℂ‖ ≤ m := by
  have h : ∑ i, ‖⟪x i, w i⟫_ℂ‖ ≤ ∑ i, (‖x i‖^2 + ‖w i‖^2)/2 := by
    refine sum_le_sum fun i _ => (norm_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖x i‖ - ‖w i‖)]
  refine ((norm_sum_le _ _).trans h).trans ?_
  rw [← sum_div, sum_add_distrib, hx]
  linarith

omit [CompleteSpace E] in
public theorem separated (h : Transition T x y m) (hA : ∀ i, ‖A i‖ ≤ 1)
    (hB : ∀ j, ‖B j‖ ≤ 1) (hc : ∀ i j, Commute (T i j) (B j)) :
    ‖∑ i, ∑ j, ⟪x i, (A i * B j) (T i j (y j))⟫_ℂ‖ ≤ m := by
  let z := fun j => B j (y j)
  have he (i : ι) (j : κ) : (A i * B j) (T i j (y j)) = A i (T i j (z j)) := by
    exact congrArg (A i) (DFunLike.congr_fun (hc i j).eq.symm (y j))
  have ht : ∑ i, ‖A i (mix T z i)‖ ^ 2 ≤ m :=
    (reduce hA (mix T z)).trans ((h.contract z).trans ((reduce hB y).trans h.right.le))
  simp only [he, ← inner_sum, ← map_sum]
  exact test h.left ht

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
