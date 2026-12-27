module

public import TruthMines.Results.VacuumCurvatureContinuation.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Geometric decay of increments of the gauge iteration -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

namespace Average

variable {A : Gauge} {t : ℝ} {a f : Space → ℝ} {x : Space}

theorem correct_sub {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {B C : V → V →L[ℝ] Z} (hB : ContDiff ℝ 1 B)
    (hC : ContDiff ℝ 1 C) (p : V) :
    correct (B-C) p = correct B p - correct C p := by
  have hi (D : V → V →L[ℝ] Z) (h : ContDiff ℝ 1 D) :
      IntegrableOn (fun b => primitive (base b) D p) ball volume := by
    have hc : Continuous (fun b => primitive (base b) D p) :=
      (joint (Z := Z) h).continuous.comp (f := fun b : Space => (p,b)) (by fun_prop)
    exact hc.continuousOn.integrableOn_compact ball_compact
  have ha (D : V → V →L[ℝ] Z) (h : ContDiff ℝ 1 D) (L : V →L[ℝ] V) :
      IntegrableOn (part L D p) (Icc (0:ℝ) 1) volume := by
    have hc : Continuous (part L D p) :=
      (cont_part h L).continuous.comp (f := fun s : ℝ => (p,s)) (by fun_prop)
    exact hc.integrableOn_Icc
  unfold correct
  rw [← smul_sub,← integral_sub (hi _ hB) (hi _ hC)]
  congr 1
  refine setIntegral_congr_fun ball_compact.measurableSet fun u _ => ?_
  unfold primitive
  rw [← integral_sub (ha _ hB _) (ha _ hC _)]
  rfl

theorem diff_steps (hA : ContDiff ℝ 1 A) {u v : V → Col}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (p : V) :
    step A u p - step A v p = -correct (action A (u-v)) p := by
  have ha : action A (u-v) = action A u - action A v := by
    ext y z i
    simp only [action,Pi.sub_apply,sub_apply,ContinuousLinearMap.flip_apply,map_sub]
  rw [ha,correct_sub (action_smooth hA hu) (action_smooth hA hv)]
  unfold step
  abel

def decay (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem decay_pos (n : ℕ) : 0 < decay n := by unfold decay; positivity

theorem decay_step (n : ℕ) : decay (n+1) = decay n * (1/2) := pow_succ _ _

theorem Control.increment (h : Control A t a f) (n : ℕ) (hx : x ∈ ball) :
    ‖iter A (n+1) (location t x) - iter A n (location t x)‖ ≤ decay n / 4 := by
  induction n generalizing x with
  | zero =>
    exact (h.near 1 hx).trans (by norm_num [decay])
  | succ n ih =>
    change ‖step A (iter A (n+1)) (location t x) - step A (iter A n) (location t x)‖ ≤ _
    rw [diff_steps h.reg (iter_reg h.reg _) (iter_reg h.reg _),norm_neg,decay_step]
    have hn := decay_pos n
    refine (h.contract hx (show 0 ≤ decay n / 4 by positivity) ?_).trans (by linarith)
    exact fun _ hy => ih hy

end Average

end TruthMines.Results.VacuumCurvatureContinuation
