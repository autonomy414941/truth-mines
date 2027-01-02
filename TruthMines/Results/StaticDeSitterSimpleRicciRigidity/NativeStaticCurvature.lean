/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Actual static curvature and the scalar trace equation

The curvature skew identity is obtained by commuting the genuine coordinate
derivatives in an interior half-space chart, and using compatibility twice.
The static scalar identity is the ordinary intrinsic metric contraction. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle Finset
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M
local notation "Conn" => CovariantDerivative I3 Euc3 (TangentSpace I3 : M → Type _)

private theorem static_chart_curvature_skew (g : PseudoRiemannianMetric I3 M)
    (D : Conn) (hcomp : g.Compatible D)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Euc3 ∞ D.toFun U)
    (e : OpenPartialHomeomorph M HalfSpace3) (he : e ∈ IsManifold.maximalAtlas I3 ∞ M)
    {p : M} (hp : p ∈ e.source) (hrange : range I3 ∈ 𝓝 (e.extend I3 p))
    (a b c d : Euc3) :
    g.form p (curvature D (staticChartField e a) (staticChartField e b)
      (staticChartField e c) p) (staticChartField e d p) =
      - g.form p (curvature D (staticChartField e a) (staticChartField e b)
      (staticChartField e d) p) (staticChartField e c p) := by
  let F := staticChartField e
  let A (u v : Euc3) := along D (F u) (F v)
  have md (u : Euc3) {q : M} (hq : q ∈ e.source) : MDifferentiableAt I3 I3.tangent (T% (F u)) q :=
    (staticChartField_smooth e he u hq).mdifferentiableAt (by simp)
  have reg (u : Euc3) : ContMDiffOn I3 I3.tangent ∞ (T% (F u)) e.source :=
    fun q hq => (staticChartField_smooth e he u hq).contMDiffWithinAt
  have da (u v : Euc3) : MDifferentiableAt I3 I3.tangent (T% (A u v)) p :=
    (covAction_mdifferentiable D e.open_source (hreg e.source e.open_source) hp _ (reg v)).clm_bundle_apply (md u hp)
  have first (u v w : Euc3) : staticChartRate e u (g.pairField (F v) (F w)) =ᶠ[𝓝 p]
      (g.pairField (A u v) (F w) + g.pairField (A u w) (F v)) := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact hcomp q (F v) (F w) (md v hq) (md w hq) (F u q)
  have second (u v w z : Euc3) : staticChartRate e u (staticChartRate e v (g.pairField (F w) (F z))) p =
      (g.form p (along D (F u) (A v w) p) (F z p) + g.form p (A u z p) (A v w p)) +
      (g.form p (along D (F u) (A v z) p) (F w p) + g.form p (A u w p) (A v z p)) := by
    change mvfderiv I3 (staticChartRate e v (g.pairField (F w) (F z))) p (F u p) = _
    have eq : mvfderiv I3 (staticChartRate e v (g.pairField (F w) (F z))) p =
        mvfderiv I3 (g.pairField (A v w) (F z) + g.pairField (A v z) (F w)) p :=
      (first v w z).mfderiv_eq
    rw [eq, mvfderiv_add (g.pairField_mdifferentiableAt _ _ p (da v w) (md z hp))
      (g.pairField_mdifferentiableAt _ _ p (da v z) (md w hp)), add_apply]
    exact congrArg₂ (· + ·) (hcomp p _ _ (da v w) (md z hp) (F u p))
      (hcomp p _ _ (da v z) (md w hp) (F u p))
  have sm : ContMDiffAt I3 𝓘(ℝ, ℝ) ∞ (g.pairField (F c) (F d)) p := by
    have h : ContMDiffAt I3 (I3.prod 𝓘(ℝ, ℝ)) ∞
        (fun q => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (g.form q (F c q) (F d q))) p :=
      (g.smooth_form p).clm_bundle_apply₂ (staticChartField_smooth e he c hp)
        (staticChartField_smooth e he d hp)
    exact (Bundle.contMDiffAt_section p).mp h
  have comm := staticChartRate_comm e he hp hrange _ sm a b
  rw [second a b c d, second b a c d] at comm
  change g.form p (along D (F a) (A b c) p - along D (F b) (A a c) p -
    D (F c) p (VectorField.mlieBracket I3 (F a) (F b) p)) (F d p) =
    - g.form p (along D (F a) (A b d) p - along D (F b) (A a d) p -
    D (F d) p (VectorField.mlieBracket I3 (F a) (F b) p)) (F c p)
  have hb : VectorField.mlieBracket I3 (F a) (F b) p = 0 :=
    staticChartField_bracket e he a b hp
  rw [hb]
  simp only [map_zero, sub_zero, map_sub, sub_apply]
  rw [g.symmetric p (A a d p) (A b c p), g.symmetric p (A a c p) (A b d p)] at comm
  linarith

/-- The actual curvature endomorphism is metric skew-adjoint on the true
interior of the half-space manifold. -/
theorem staticCurvature_metric_skew_interior (g : PseudoRiemannianMetric I3 M)
    (D : Conn) (hcomp : g.Compatible D)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Euc3 ∞ D.toFun U)
    (ht : D.torsion = 0) (p : M) (hp_int : I3.IsInteriorPoint p)
    (a b c d : TangentSpace I3 p) :
    g.form p (curvatureTensor D hreg ht p a b c) d =
      -g.form p (curvatureTensor D hreg ht p a b d) c := by
  let e := chartAt HalfSpace3 p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source HalfSpace3 p
  have hrange : range I3 ∈ 𝓝 (e.extend I3 p) := range_mem_nhds_isInteriorPoint hp_int
  let L := mfderiv I3 𝓘(ℝ, Euc3) (e.extend I3) p
  have rev (u : TangentSpace I3 p) : staticChartField e (L u) p = u :=
    staticChartField_rev e he hp u
  have sm (u : Euc3) : ContMDiffOn I3 I3.tangent ∞ (T% (staticChartField e u)) e.source :=
    fun _ hq => (staticChartField_smooth e he u hq).contMDiffWithinAt
  have component (u v w : TangentSpace I3 p) :
      curvature D (staticChartField e (L u)) (staticChartField e (L v))
        (staticChartField e (L w)) p = curvatureTensor D hreg ht p u v w := by
    rw [←curvatureTensor_apply D hreg ht e.open_source hp _ _ _ (sm _) (sm _) (sm _),
      rev u, rev v, rev w]
  simpa only [component, rev] using
    static_chart_curvature_skew g D hcomp hreg e he hp hrange (L a) (L b) (L c) (L d)

/-- The metric contraction of the actual lowered derivative of the lapse. -/
theorem staticHessian_trace (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    S.g.metricTrace p ((S.g.form p).comp (S.cov (riemannianGrad S.g S.V) p)) =
      LinearMap.trace ℝ (TangentSpace I3 p) (S.cov (riemannianGrad S.g S.V) p).toLinearMap := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I3 p)
  rw [S.g.metricTrace_in_basis p b, LinearMap.trace_eq_matrix_trace ℝ b]
  change (∑ i, S.g.form p (S.cov (riemannianGrad S.g S.V) p (b i))
      ((S.g.musical p).symm (b.coord i))) =
    ∑ i, LinearMap.toMatrix b b (S.cov (riemannianGrad S.g S.V) p).toLinearMap i i
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply, S.g.symmetric]
  have h := congrArg (fun L : Module.Dual ℝ (TangentSpace I3 p) =>
      L (S.cov (riemannianGrad S.g S.V) p (b i)))
    ((S.g.musical p).apply_symm_apply (b.coord i))
  exact h

/-- Exact trace of the static equations, before dividing by the lapse. -/
theorem staticScalar_times_lapse (S : CompactOrientedStaticDeSitterTriple M) (p : M) :
    S.V p * S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree =
      2 * S.Λ * S.V p := by
  have eq : S.V p • S.ricci p =
      (S.g.form p).comp (S.cov (riemannianGrad S.g S.V) p) +
        (S.Λ * S.V p) • S.g.form p := by
    ext u v
    exact S.static_ricci p u v
  have h := congrArg (S.g.metricTrace p) eq
  rw [map_add, map_smul, map_smul, PseudoRiemannianMetric.metricTrace_form,
    staticHessian_trace, S.static_laplacian p] at h
  change S.V p * S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree =
    - S.Λ * S.V p + (S.Λ * S.V p) * (Module.finrank ℝ Euc3 : ℝ) at h
  rw [show Module.finrank ℝ Euc3 = 3 by simp [Euc3]] at h
  norm_num at h
  linarith only [h]

theorem staticScalar_interior (S : CompactOrientedStaticDeSitterTriple M) (p : M)
    (hp : p ∈ I3.interior M) :
    S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree = 2 * S.Λ := by
  have h := staticScalar_times_lapse S p
  have hv := S.V_pos_interior p hp
  apply (mul_left_cancel₀ hv.ne')
  calc
    S.V p * S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree = 2 * S.Λ * S.V p := h
    _ = S.V p * (2 * S.Λ) := by ring

theorem staticTracelessRicci_trace_interior (S : CompactOrientedStaticDeSitterTriple M)
    (p : M) (hp : p ∈ I3.interior M) : S.g.metricTrace p (S.tracelessRicci p) = 0 := by
  let c := 2 * S.Λ / 3
  have hsub := (S.g.metricTrace p).map_sub (S.ricci p) (c • S.g.form p)
  have hsm := (S.g.metricTrace p).map_smul c (S.g.form p)
  calc
    S.g.metricTrace p (S.tracelessRicci p) =
        S.g.metricTrace p (S.ricci p) - S.g.metricTrace p (c • S.g.form p) := hsub
    _ = S.g.scalarCurvature p S.cov S.cov_smooth S.cov_torsionFree -
        c * (Module.finrank ℝ Euc3 : ℝ) := by
      rw [hsm, PseudoRiemannianMetric.metricTrace_form]
      rfl
    _ = 0 := by
      rw [staticScalar_interior S p hp, show Module.finrank ℝ Euc3 = 3 by simp [Euc3]]
      dsimp [c]
      ring

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
