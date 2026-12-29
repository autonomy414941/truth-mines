module

public import TruthMines.Results.VacuumCurvatureContinuation.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Half-order growth for all commuted curvature energies -/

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

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {i k n : ℕ}

theorem EstimatesOn.inner_product (h : EstimatesOn g E R Λ)
    (hi : Growth (fourth g E i) (order i)) (hk : Growth (fourth g E k) (order k))
    (he : i+k = n) : Under (mixed g E i k) (target g E n) := by
  have hg := (norm_four_growth hi).mul hk
    (close_to_end.mono fun _ ht => fourth_nn g E k ht.1)
  have hd : 3/2+order i+order k = order (n+1)+1 := by
    rw [← he]
    unfold order
    push_cast
    ring
  rw [hd] at hg
  obtain ⟨C,hC,hb⟩ := hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,on_tail h.pos] with t ht hu
  refine (mixed_le h.toData hu i k).trans (ht.trans ?_)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (power_pos hu.2 _).le (normTwo_nn _ _ _ _))) hC.le

theorem EstimatesOn.forcing (h : EstimatesOn g E R Λ)
    (ih : ∀ i ≤ n, Growth (normTwo g E i) (order i)) :
    Under (mixing g E (n+1)) (target g E n) := by
  have hl (i : ℕ) (hi : i < n) : Growth (fourth g E i) (order i) :=
    h.fourth_growth (ih i hi.le) ((ih (i+1) hi).weaken (by rw [order_succ];linarith))
  have hq (i : ℕ) (hi : i < n+1) : Under (mixed g E i (n-i)) (target g E n) := by
    by_cases he : i = 0
    · rw [he,Nat.sub_zero]
      exact h.endpoint (ih n le_rfl)
    by_cases hb : i = n
    · rw [hb,Nat.sub_self,mixed_comm]
      exact h.endpoint (ih n le_rfl)
    exact h.inner_product (hl i (by omega)) (hl _ (by omega)) (by omega)
  have hn := close_to_end.mono (fun _ ht => target_nn g E n ht.1)
  apply (Under.sum (fun i => mixed g E i (n-i)) hn hq).compare
  exact (on_tail h.pos).mono fun _ ht => mixing_le h.toData ht n

theorem EstimatesOn.energy (h : EstimatesOn g E R Λ) (j : ℕ) :
    Growth (normTwo g E j) (order j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa [order] using h.base
    | succ n =>
      obtain ⟨C,hC,hb⟩ := h.forcing (n := n) (fun i hi => ih i (Nat.lt_succ_of_le hi))
      exact half_order_rate (h.flows (n+1)) (normTwo_nn _ _ _) h.pos_r hC
        (by unfold order; positivity) hb

theorem EstimatesOn.scaled (h : EstimatesOn g E R Λ) (j : ℕ) :
    Growth (fourth g E j) (order j) :=
  h.fourth_growth (h.energy j) ((h.energy (j+1)).weaken (by rw [order_succ];linarith))

theorem EstimatesOn.moment (h : EstimatesOn g E R Λ) (j : ℕ) :
    Growth (normFour g E j) (3/2+order j) :=
  norm_four_growth (h.scaled j)

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
