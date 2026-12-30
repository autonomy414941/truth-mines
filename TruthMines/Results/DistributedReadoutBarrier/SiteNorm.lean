module
public import TruthMines.Results.DistributedReadoutBarrier.LayerMatrix
public import TruthMines.Results.DistributedReadoutBarrier.FormNorm
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Center each local effect at one half before estimating its commutator. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {α σ : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
public theorem half_hermitian (G : Tests α σ) : G.half.IsHermitian := by
  refine Matrix.IsHermitian.smul ?_ (by simp [IsSelfAdjoint])
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact ((G.valid i).1.smul (k := (G.p i:ℂ)) (by simp [IsSelfAdjoint])).eq

private theorem centered {H : Op α} (h : effect H) :
    ‖H - (1/2:ℂ) • (1 : Op α)‖ ≤ 1/2 := by
  have hh : (H - (1/2:ℂ) • (1 : Op α)).IsHermitian :=
    h.1.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  rw [Matrix.cstar_norm_def]
  apply norm_from_form (by norm_num)
  refine FormNorm.norm_bound hh (by norm_num) ?_
  intro x
  have hs : energy (H - (1/2:ℂ) • (1 : Op α)) x =
      energy H x - (1/2)*vectorNormSq x := by
    unfold energy
    rw [← norm_self]
    unfold overlap
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re]
    norm_num [div_eq_mul_inv, Complex.mul_re]
  rw [hs, abs_le]
  constructor <;> linarith [(h.2 x).1, (h.2 x).2]

public theorem comm_effect {G F : Op α} (hg : effect G) (hf : effect F) :
    ‖G*F - F*G‖ ≤ 1/2 := by
  let X := G - (1/2:ℂ) • (1 : Op α)
  let Y := F - (1/2:ℂ) • (1 : Op α)
  have he : G*F-F*G = X*Y-Y*X := by
    simp only [X,Y, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_sub]
    abel
  rw [he]
  have hx : ‖X‖ ≤ 1/2 := centered hg
  have hy : ‖Y‖ ≤ 1/2 := centered hf
  calc
    _ ≤ ‖X*Y‖ + ‖Y*X‖ := norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1/2 * (1/2) + 1/2 * (1/2) := by gcongr
    _ = _ := by norm_num

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
