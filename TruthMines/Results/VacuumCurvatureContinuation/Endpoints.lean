module

public import TruthMines.Results.VacuumCurvatureContinuation.InitialRate
public import TruthMines.Results.VacuumCurvatureContinuation.Domination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products with an undifferentiated curvature factor -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

open Time

def order (j : ℕ) := (j:ℝ)/2
def target (g : Tensor) (E : Tetrad) (n : ℕ) (t : ℝ) :=
  power (1/2) t * normTwo g E (n+1) t + power (order (n+1)+1) t

variable {g : Tensor} {E : Tetrad} {R Λ t : ℝ}

theorem order_succ (n : ℕ) : order (n+1) = order n + 1/2 := by
  unfold order
  push_cast
  ring

theorem target_nn (g : Tensor) (E : Tetrad) (n : ℕ) (ht : t < 0) : 0 ≤ target g E n t :=
  add_nonneg (mul_nonneg (power_pos ht _).le (normTwo_nn _ _ _ _)) (power_pos ht _).le

theorem end_algebra (ht : t < 0) (n : ℕ) {A B K w : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hk : 0 < K) (hw : 0 ≤ w) :
    A * power (3/2) t * (K * (B * power (order n) t + (-t)*w)) ≤
      A*K*(B+1) * (power (1/2) t * w + power (order (n+1)+1) t) := by
  have hs : power (3/2) t * power (order n) t = power (order (n+1)+1) t := by
    rw [power_mul ht,order_succ,show 3/2+order n=order n+1/2+1 by ring]
  have he : (-t)*power (3/2) t = power (1/2) t := by rw [power_time ht];norm_num
  have h1 := power_pos ht (order (n+1)+1)
  have h2 := power_pos ht (1/2)
  linarith only [congrArg (fun x => A*K*B*x) hs,congrArg (fun x => A*K*x*w) he,
    show 0 ≤ A*K*power (order (n+1)+1) t by positivity,
    show 0 ≤ A*K*B*power (1/2) t*w by positivity]

theorem EstimatesOn.endpoint (h : EstimatesOn g E R Λ) {n : ℕ}
    (hn : Growth (normTwo g E n) (order n)) : Under (mixed g E 0 n) (target g E n) := by
  obtain ⟨A,hA,ha⟩ := h.low
  obtain ⟨B,hB,hb⟩ := hn
  have hk := stepCost_pos h.toData.positive n
  refine ⟨A*stepCost Λ n*(B+1),by positivity,?_⟩
  filter_upwards [ha,hb,on_tail h.pos,small_late h.toData h.finite n] with t ht hu hv hs
  have he := (scale_sobolev h.toData hv hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) hk.le)
  exact (mixed_le h.toData hv 0 n).trans ((mul_le_mul ht he (fourth_nn _ _ _ hv.2)
    (mul_nonneg hA.le (power_pos hv.2 _).le)).trans (end_algebra hv.2 n hA hB hk (normTwo_nn _ _ _ _)))

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
