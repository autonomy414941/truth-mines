module

public import TruthMines.Results.VacuumCurvatureContinuation.IterDifference
public import TruthMines.Results.VacuumCurvatureContinuation.IterRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform first derivative control on finite strips -/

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

variable {A : Gauge} {t : ℝ} {a f : Space → ℝ} {x : Space} {m c : ℝ}

theorem step_id (hA : ContDiff ℝ 1 A) {w : V → Col} (hw : ContDiff ℝ 1 w)
    (p : V) :
    rate A (step A w) p =
      action A (step A w - w) p -
      (fderiv ℝ (correct (action A w)) p - action A w p) := by
  have ha : action A (step A w - w) p = action A (step A w) p - action A w p := by
    ext u i
    simp only [action,Pi.sub_apply,sub_apply,ContinuousLinearMap.flip_apply,map_sub]
  have hd : fderiv ℝ (step A w) p = -fderiv ℝ (correct (action A w)) p := by
    have hc := (regular (action_smooth hA hw)).differentiable one_ne_zero p
    exact ((hasFDerivAt_const pole p).sub hc.hasFDerivAt).fderiv.trans (zero_sub _)
  rw [ha,rate,hd]
  abel

theorem Control.next (h : Control A t a f) (hx : x ∈ ball) (n : ℕ)
    (hc : ‖A (location t x)‖ ≤ c) (hm : 0 ≤ m)
    (hb : ∀ y ∈ ball, ‖rate A (iter A n) (location t y)‖ ≤ m) :
    ‖rate A (iter A (n+1)) (location t x)‖ ≤
      c*(decay n / 4) + (work t a f + m/4) := by
  rw [iter,step_id h.reg (iter_reg h.reg n)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (h.defect hx n hm hb))
  exact (action_norm _ _ _).trans (mul_le_mul hc (h.increment n hx)
    (norm_nonneg _) ((norm_nonneg (A (location t x))).trans hc))

theorem Control.rate_le (h : Control A t a f)
    (hc : ∀ y ∈ ball, ‖A (location t y)‖ ≤ c) (n : ℕ) (hx : x ∈ ball) :
    ‖rate A (iter A n) (location t x)‖ ≤ 2 * work t a f + c*decay n := by
  have hc₀ := (norm_nonneg (A (location t x))).trans (hc x hx)
  have hw := h.work_nn
  induction n generalizing x with
  | zero =>
    rw [iter,rate,(hasFDerivAt_const (𝕜 := ℝ) pole (location t x)).fderiv,zero_add]
    refine (action_norm _ _ _).trans ?_
    simp only [pole_norm,mul_one,decay,pow_zero]
    linarith [hc x hx]
  | succ n ih =>
    have hn := decay_pos n
    refine (h.next hx n (hc _ hx)
      (by positivity : 0 ≤ 2*work t a f+c*decay n) (fun y hy => ih hy)).trans ?_
    rw [decay_step]
    linarith

theorem good_step (c : ℝ) : ∃ n : ℕ, c * decay n ≤ 1 := by
  have ht : Tendsto (fun n => c*decay n) atTop (𝓝 0) := by
    simpa [decay] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul c
  exact (ht.eventually (ge_mem_nhds zero_lt_one)).exists

end Average

end TruthMines.Results.VacuumCurvatureContinuation
