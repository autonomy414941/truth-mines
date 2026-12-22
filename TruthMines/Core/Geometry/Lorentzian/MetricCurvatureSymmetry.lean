module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureTensor
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Linarith

/-!
# Metric symmetries of the genuine Riemann tensor

The chart fields are used only to prove metric skew-adjointness. The resulting
identity concerns tangent vectors, not a choice of coordinates or frame.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

private def dir (e : OpenPartialHomeomorph M E) (u : E) (f : M → ℝ) (p : M) : ℝ :=
  mfderiv I₀ 𝓘(ℝ,ℝ) f p (AtlasChart.field e u p)

private theorem mixed_chart_derivatives (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ e.source)
    (f : M → ℝ) (hf : ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ f p) (u v : E) :
    dir e u (dir e v f) p = dir e v (dir e u f) p := by
  let F : E → ℝ := fun y => f (e.symm y)
  have smooth : ContDiffAt ℝ ∞ F (e p) := by
    have hsym := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)
    have hfp : ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ f (e.symm (e p)) := by simpa only [e.left_inv hp] using hf
    exact (hfp.comp (e p) hsym).contDiffAt
  have eq (w : E) : (fun y => dir e w f (e.symm y)) =ᶠ[𝓝 (e p)] (fun y => fderiv ℝ F y w) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with y hy
    change mfderiv I₀ 𝓘(ℝ,ℝ) f (e.symm y) (AtlasChart.field e w (e.symm y)) = _
    rw [AtlasChart.rate e he (e.map_target hy) f w,e.right_inv hy]
  change mfderiv I₀ 𝓘(ℝ,ℝ) (dir e v f) p (AtlasChart.field e u p) =
    mfderiv I₀ 𝓘(ℝ,ℝ) (dir e u f) p (AtlasChart.field e v p)
  rw [AtlasChart.rate e he hp,AtlasChart.rate e he hp,(eq v).fderiv_eq,(eq u).fderiv_eq]
  have h := VectorField.fderiv_apply_lieBracket (V := Function.const E u) (W := Function.const E v)
    smooth (by simp [minSmoothness_of_isRCLikeNormedField]) (differentiableAt_const v) (differentiableAt_const u)
  have hbr : VectorField.lieBracket ℝ (Function.const E u) (Function.const E v) (e p) = 0 := by
    change fderiv ℝ (fun _ : E => v) (e p) u - fderiv ℝ (fun _ : E => u) (e p) v = 0
    rw [fderiv_const_apply,fderiv_const_apply]
    change (0 : E) - 0 = 0
    exact sub_self _
  rw [hbr,map_zero] at h
  exact sub_eq_zero.mp h.symm

private theorem chart_curvature_skew (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)) (hcomp : g.Compatible D)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {p : M} (hp : p ∈ e.source) (a b c d : E) :
    g.form p (curvature D (AtlasChart.field e a) (AtlasChart.field e b) (AtlasChart.field e c) p)
        (AtlasChart.field e d p) =
      - g.form p (curvature D (AtlasChart.field e a) (AtlasChart.field e b) (AtlasChart.field e d) p)
        (AtlasChart.field e c p) := by
  let F := AtlasChart.field e
  let A (u v : E) := along D (F u) (F v)
  have md (u : E) {q : M} (hq : q ∈ e.source) : MDiffAt (T% (F u)) q :=
    AtlasChart.field_mdifferentiable e he u hq
  have reg (u : E) : CMDiff[e.source] ∞ (T% (F u)) :=
    fun q hq => (AtlasChart.field_smooth e he u hq).contMDiffWithinAt
  have da (u v : E) : MDiffAt (T% (A u v)) p :=
    (covAction_mdifferentiable D e.open_source (hreg e.source e.open_source) hp _ (reg v)).clm_bundle_apply (md u hp)
  have first (u v w : E) : dir e u (g.pairField (F v) (F w)) =ᶠ[𝓝 p]
      (g.pairField (A u v) (F w) + g.pairField (A u w) (F v)) := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact hcomp q (F v) (F w) (md v hq) (md w hq) (F u q)
  have second (u v w z : E) : dir e u (dir e v (g.pairField (F w) (F z))) p =
      (g.form p (along D (F u) (A v w) p) (F z p) + g.form p (A u z p) (A v w p)) +
      (g.form p (along D (F u) (A v z) p) (F w p) + g.form p (A u w p) (A v z p)) := by
    change mvfderiv I₀ (dir e v (g.pairField (F w) (F z))) p (F u p) = _
    have eq : mvfderiv I₀ (dir e v (g.pairField (F w) (F z))) p =
        mvfderiv I₀ (g.pairField (A v w) (F z) + g.pairField (A v z) (F w)) p :=
      (first v w z).mfderiv_eq
    rw [eq,mvfderiv_add (g.pairField_mdifferentiableAt _ _ p (da v w) (md z hp))
      (g.pairField_mdifferentiableAt _ _ p (da v z) (md w hp)),add_apply]
    exact congrArg₂ (· + ·) (hcomp p _ _ (da v w) (md z hp) (F u p))
      (hcomp p _ _ (da v z) (md w hp) (F u p))
  have sm : ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ (g.pairField (F c) (F d)) p := by
    have h : ContMDiffAt I₀ ((𝓘(ℝ,E)).prod 𝓘(ℝ,ℝ)) ∞
        (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (F c q) (F d q))) p :=
      (g.smooth_form p).clm_bundle_apply₂ (AtlasChart.field_smooth e he c hp) (AtlasChart.field_smooth e he d hp)
    exact (Bundle.contMDiffAt_section p).mp h
  have comm := mixed_chart_derivatives e he hp _ sm a b
  rw [second a b c d,second b a c d] at comm
  change g.form p (along D (F a) (A b c) p - along D (F b) (A a c) p -
    D (F c) p (VectorField.mlieBracket I₀ (F a) (F b) p)) (F d p) =
    - g.form p (along D (F a) (A b d) p - along D (F b) (A a d) p -
    D (F d) p (VectorField.mlieBracket I₀ (F a) (F b) p)) (F c p)
  have hb : VectorField.mlieBracket I₀ (F a) (F b) p = 0 := AtlasChart.field_bracket e he _ _ hp
  rw [hb]
  simp only [map_zero,sub_zero,map_sub,sub_apply]
  rw [g.symmetric p (A a d p) (A b c p),g.symmetric p (A a c p) (A b d p)] at comm
  linarith

/-- The curvature endomorphism of a compatible smooth torsion-free connection
is skew-adjoint for its metric. All four arguments are genuine tangent vectors. -/
theorem curvatureTensor_metric_skew (g : PseudoRiemannianMetric I₀ M)
    (D : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)) (hcomp : g.Compatible D)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (a b c d : TangentSpace I₀ p) :
    g.form p (curvatureTensor D hreg ht p a b c) d =
      -g.form p (curvatureTensor D hreg ht p a b d) c := by
  let e := chartAt E p
  have he : e ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source E p
  let L := mfderiv I₀ I₀ e p
  have rev (u : TangentSpace I₀ p) : AtlasChart.field e (L u) p = u :=
    (AtlasChart.deriv_invertible e he hp).inverse_apply_self u
  have sm (u : E) : CMDiff[e.source] ∞ (T% (AtlasChart.field e u)) :=
    fun _ hq => (AtlasChart.field_smooth e he u hq).contMDiffWithinAt
  have component (u v w : TangentSpace I₀ p) :
      curvature D (AtlasChart.field e (L u)) (AtlasChart.field e (L v)) (AtlasChart.field e (L w)) p =
        curvatureTensor D hreg ht p u v w := by
    rw [←curvatureTensor_apply D hreg ht e.open_source hp _ _ _ (sm _) (sm _) (sm _),
      rev u,rev v,rev w]
  simpa only [component,rev] using chart_curvature_skew g D hcomp hreg e he hp (L a) (L b) (L c) (L d)

end TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
