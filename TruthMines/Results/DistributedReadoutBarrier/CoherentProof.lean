module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.LayerEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the estimate after centering the first family at the common lower bound. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

open Layer Finset

public theorem coherent_verified : Claim.coherent := by
  intro E _ _ _ ι κ _ _ T x y m h A B β a d hA hB hc hp hd ha hw
  let C := fun i => A i - (β:ℂ) • (1 : E →L[ℂ] E)
  have hs (v : E) : ⟪v, (β:ℂ) • v⟫_ℂ = (↑(β * ‖v‖^2) : ℂ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul,
      Complex.ofReal_pow]
    rfl
  have hC (i : ι) (v : E) : (⟪v, C i v⟫_ℂ).im = 0 := by
    simp only [C, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      hs, Complex.sub_im, hA, Complex.ofReal_im, sub_zero]
  have hpos (i : ι) (j : κ) (v : E) : 0 ≤ (⟪v, (C i + B j) v⟫_ℂ).re := by
    have hval := hp i j v
    simp only [C, add_apply, sub_apply, smul_apply, one_apply_eq_self, inner_add_right,
      inner_sub_right, hs, Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hval ⊢
    linarith
  have hcomm (i : ι) (j : κ) : ‖C i * B j - B j * C i‖ ≤ d i j := by
    unfold C
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      sub_sub_sub_cancel_right]
    exact hd i j
  have he : total C x = total A x - β*m := by
    simp only [Layer.total, C, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      hs, Complex.sub_re, Complex.ofReal_re, sum_sub_distrib, ← mul_sum, h.left]
  have hbound := Layer.nonnegative h hC hB hc hpos hcomm ha hw
  linarith only [he, hbound]

end
end TruthMines.Results.DistributedReadoutBarrier
