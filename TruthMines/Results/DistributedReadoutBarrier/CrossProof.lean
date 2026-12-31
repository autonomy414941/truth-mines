module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.LayerBasis
public import TruthMines.Results.DistributedReadoutBarrier.LayerMatrix
public import TruthMines.Results.DistributedReadoutBarrier.LayerRMS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Specialize the block contraction to the two complementary qubit measurements. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

open Layer

private theorem two_budget {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ _j : Fin 2, δ^2 ≤ (2 * Real.sqrt (δ / Real.sqrt 2)^2)^2 := by
  rw [Real.sq_sqrt (by positivity), Fin.sum_univ_two, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  exact le_of_eq (by ring)

public theorem cross_layer_verified : Claim.cross_layer := by
  intro α _ A B β δ hδ hA hB hp hd u v
  classical
  let M := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α)
  let U := WithLp.toLp 2 u
  let V := WithLp.toLp 2 v
  let r : ℝ := Real.sqrt (1/2)
  have hr : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have h := had_transition r hr U V
  have hl (i j : Fin 2) (w : EuclideanSpace ℂ α) :
      β * ‖w‖^2 ≤ (⟪w, (M (A i) + M (B j)) w⟫_ℂ).re := by
    rw [← map_add, form, mass]
    exact hp i j w.ofLp
  have hh := coherent_verified _ _ _ _ _ _ _ h (fun i => M (A i)) (fun j => M (B j))
    β (Real.sqrt (δ / Real.sqrt 2)) (fun _ _ => δ) (fun i => real_form (hA i))
    (fun j => real_form (hB j)) (had_comm r _) hl
    (fun i j => comm_norm hδ (hd i j)) (Real.sqrt_nonneg _) (rms h fun _ => two_budget hδ)
  rw [totals r hr] at hh
  simp only [M, form, mass] at hh
  exact hh

end
end TruthMines.Results.DistributedReadoutBarrier
