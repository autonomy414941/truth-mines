module
public import WCCResearch.JetLimits

/-!
# Convergence of actual first and second derivatives at every point
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship


namespace Weighted

section Evaluation

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F]

theorem eval_tendsto {f : ℕ → E →L[ℝ] F} {g : E →L[ℝ] F} {a : ℕ → E} {b : E}
    (hf : Tendsto f atTop (𝓝 g)) (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun i => f i (a i)) atTop (𝓝 (g b)) :=
  (continuous_fst.clm_apply continuous_snd).tendsto (g,b) |>.comp (hf.prodMk_nhds ha)

theorem eval_tendsto_const {f : ℕ → E →L[ℝ] F} {g : E →L[ℝ] F}
    (hf : Tendsto f atTop (𝓝 g)) (u : E) :
    Tendsto (fun i => f i u) atTop (𝓝 (g u)) :=
  eval_tendsto hf tendsto_const_nhds

def ConvAt (u : ℕ → Space → F) (v : Space → F) (x : Space) : Prop :=
  ∀ n, Tendsto (fun i => iteratedFDeriv ℝ n (u i) x)
    atTop (𝓝 (iteratedFDeriv ℝ n v x))

variable {u : ℕ → Space → F} {v : Space → F} {x : Space}

theorem ConvAt.val (h : ConvAt u v x) :
    Tendsto (fun i => u i x) atTop (𝓝 (v x)) := by
  have hlo := ((continuousMultilinearCurryFin0 ℝ Space F).continuous.tendsto _).comp (h 0)
  simpa only [Function.comp_def,iteratedFDeriv_zero_eq_comp,
    LinearIsometryEquiv.apply_symm_apply] using hlo

theorem ConvAt.deriv (h : ConvAt u v x) :
    ConvAt (fun i => fderiv ℝ (u i)) (fderiv ℝ v) x := by
  intro n
  have hlo := ((continuousMultilinearCurryRightEquiv' ℝ n Space F).continuous.tendsto _).comp
    (h (n+1))
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using hlo

theorem ConvAt.addConst (h : ConvAt u v x) (c : F) :
    ConvAt (fun i y => u i y + c) (fun y => v y + c) x := by
  intro n
  cases n with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ Space F).symm.continuous.tendsto _).comp
      (h.val.add tendsto_const_nhds)
  | succ n =>
    have eq (f : Space → F) : (fun y => fderiv ℝ (fun z => f z + c) y) = fderiv ℝ f :=
      funext fun _ => fderiv_add_const c
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,eq]
    exact ((continuousMultilinearCurryRightEquiv' ℝ n Space F).symm.continuous.tendsto _).comp
      (h.deriv n)

end Evaluation

theorem convergence {j : Jets} {a : ℕ → Data}
    (h : Tendsto (fun i => jet (a i)) atTop (𝓝 j)) (x : Space) :
    ConvAt (fun i => firstField (a i).datum) (readFirst j) x ∧
    ConvAt (fun i => secondField (a i).datum) (readSecond j) x := by
  obtain ⟨_,hf,hk⟩ := realizes_and_tendsto h
  have d : ConvAt (fun i => deviation (a i)) (readDev j) x :=
    fun n => (hf n).tendsto_at x
  have eq : (fun i y => deviation (a i) y + (flatField 0)) =
      (fun i => firstField (a i).datum) := by
    funext i y
    exact sub_add_cancel (firstField (a i).datum y) (flatField y)
  have dd := d.addConst (flatField 0)
  rw [eq] at dd
  exact ⟨dd,fun n => (hk n).tendsto_at x⟩

end Weighted
end TruthMines.Results.WeakCosmicCensorship
