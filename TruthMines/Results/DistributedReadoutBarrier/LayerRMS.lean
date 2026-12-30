module
public import TruthMines.Results.DistributedReadoutBarrier.CoherentProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A rowwise sum of squares of the commutator bounds suffices, even for operator-valued transitions. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open NormedSpace Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "EndE" => E →L[ℂ] E

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {T : ι → κ → E →L[ℂ] E} {x : ι → E} {y : κ → E} {m : ℝ}
  {A : ι → E →L[ℂ] E} {B : κ → E →L[ℂ] E}

private theorem column (h : Transition T x y m) (j : κ) :
    ∑ i, ‖T i j (y j)‖^2 ≤ ‖y j‖^2 := by
  classical
  have h0 (i : ι) : mix T (fun k => if k = j then y j else 0) i = T i j (y j) := by
    unfold mix
    rw [sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have ht := h.contract (fun k => if k = j then y j else 0)
  simp only [h0] at ht
  refine ht.trans ?_
  rw [sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

public theorem rms (h : Transition T x y m) {d : ι → κ → ℝ} {a : ℝ}
    (hd : ∀ i, ∑ j, (d i j)^2 ≤ (2*a^2)^2) :
    weight T x y d ≤ 2*a^2*m := by
  have hm : 0 ≤ m := by rw [← h.left]; positivity
  let f := fun p : ι × κ => ‖x p.1‖ * d p.1 p.2
  let g := fun p : ι × κ => ‖T p.1 p.2 (y p.2)‖
  have h1 : ∑ p, f p ^ 2 ≤ (2*a^2)^2 * m := by
    rw [Fintype.sum_prod_type, ← h.left, mul_sum]
    apply sum_le_sum
    intro i _
    simp only [f, mul_pow ‖x i‖, ← mul_sum]
    rw [mul_comm ((2*a^2)^2)]
    exact mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _)
  have h2 : ∑ p, g p ^ 2 ≤ m := by
    rw [Fintype.sum_prod_type, sum_comm, ← h.right]
    exact sum_le_sum fun j _ => column h j
  have he : weight T x y d = ∑ p, f p * g p := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ f g).trans ?_
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  exact h3.trans (le_of_eq (by ring))

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
