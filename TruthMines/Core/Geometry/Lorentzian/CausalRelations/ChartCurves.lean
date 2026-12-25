module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChartControl
public import TruthMines.Core.Geometry.Lorentzian.CauchyChart

/-! # True curve velocities in chart coordinates

The chart velocity is the derivative of the genuine composed curve, and the
inverse chart transports it back to its actual tangent velocity. A coordinate
curve with strictly negative squared velocity and future axis pairing lifts
to a true timelike piece in the chosen time orientation. -/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- Transport the derivative of an actual composed curve back to the original
native tangent velocity. -/
theorem chart_velocity (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {γ : ℝ → M} {t : ℝ}
    (ht : γ t ∈ e.source) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t) :
    mfderiv I₀ I₀ e.symm (e (γ t)) (deriv ((e : M → E) ∘ γ) t) =
      curveVelocity (I := I₀) γ t := by
  have h := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas he ht) hγ
  rw [h.deriv,←AtlasChart.field_eq_inverse_derivative e he (e.map_source ht)]
  rw [e.left_inv ht]
  apply (AtlasChart.deriv_invertible e he ht).injective
  rw [AtlasChart.push_field e he _ ht]

/-- The transported chart velocity of a genuine future-causal curve is in
the native cone expressed by the inverse coordinate derivative. -/
theorem chart_velocity_causal {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {γ : ℝ → M} {t : ℝ}
    (ht : γ t ∈ e.source) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (h : G.FutureCausalAt (T.field (γ t)) (curveVelocity (I := I₀) γ t)) :
    G.FutureCausalAt (T.field (e.symm (e (γ t))))
      (mfderiv I₀ I₀ e.symm (e (γ t)) (deriv ((e : M → E) ∘ γ) t)) := by
  rw [chart_velocity e he ht hγ]
  exact (congrArg (fun p : M => G.FutureCausalAt (T.field p) (curveVelocity (I := I₀) γ t))
    (e.left_inv ht)).mpr h

/-- A smooth coordinate path with genuine future timelike velocity lifts to a
timelike piece. -/
theorem coordinate_timelikePiece {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas I₀ ∞ M) {a b : ℝ} (ab : a < b) (x : ℝ → E)
    (smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ e.target)
    (future : ∀ t ∈ Icc a b,
      AtlasChart.metricInChart G.toPseudoRiemannianMetric e (x t) (deriv x t) (deriv x t) < 0 ∧
      G.form (e.symm (x t)) (T.field (e.symm (x t))) (mfderiv I₀ I₀ e.symm (x t) (deriv x t)) < 0) :
    T.TimelikePiece (e.symm (x a)) (e.symm (x b)) := by
  let γ := (e.symm : E → M) ∘ x
  have sm (t : ℝ) (ht : t ∈ Icc a b) : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (inside t ht)).comp t
      (contMDiffAt_iff_contDiffAt.mpr (smooth t ht))
  let c : SmoothCurvePiece I₀ (e.symm (x a)) (e.symm (x b)) :=
    ⟨a,b,ab,γ,rfl,rfl,sm⟩
  refine ⟨c,⟨fun t ht => (sm t ht).contMDiffWithinAt,?_⟩⟩
  intro t ht
  have xdiff : MDiffAt x t := (smooth t ht).differentiableAt (by simp) |>.mdifferentiableAt
  have ediff := (contMDiffAt_symm_of_mem_maximalAtlas he (inside t ht)).mdifferentiableAt (by simp)
  have hv : curveVelocity (I := I₀) γ t = mfderiv I₀ I₀ e.symm (x t) (deriv x t) := by
    unfold curveVelocity γ
    rw [mfderiv_comp_apply t ediff xdiff,mfderiv_eq_fderiv]
    rfl
  change G.form (γ t) (curveVelocity (I := I₀) γ t) (curveVelocity (I := I₀) γ t) < 0 ∧
    G.form (γ t) (T.field (γ t)) (curveVelocity (I := I₀) γ t) < 0
  rw [hv]
  have h := future t ht
  rw [metric_pair G e he (inside t ht)] at h
  exact h

/-- Within a controlled chart, the usual two scalar strict inequalities
against its constant future timelike axis characterize future timelike
vectors for the original time orientation. -/
theorem FutureChartControl.future_of_neg_pair {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y)
    {z : E} (hz : z ∈ Metric.ball y C.radius) {v : E}
    (square : AtlasChart.metricInChart G.toPseudoRiemannianMetric e z v v < 0)
    (pair : AtlasChart.metricInChart G.toPseudoRiemannianMetric e z C.axis v < 0) :
    G.form (e.symm z) (T.field (e.symm z)) (mfderiv I₀ I₀ e.symm z v) < 0 := by
  rw [metric_pair G e C.atlas (C.ball_target hz)] at square pair
  obtain ⟨axis_sq,axis_future⟩ := C.axis_future z hz
  have nz : mfderiv I₀ I₀ e.symm z v ≠ 0 := by
    intro eq
    simp [eq] at square
  exact G.pair_neg_of_future axis_sq (T.timelike _) (by
    rw [G.symmetric]; exact axis_future) ⟨square.le,pair.le⟩ nz

/-- Conversely, the negative squared norm and future orientation in the
native cone give the strict scalar axis pairing. -/
theorem FutureChartControl.neg_pair_of_future {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y)
    {z : E} (hz : z ∈ Metric.ball y C.radius) {v : E}
    (square : G.form (e.symm z) (mfderiv I₀ I₀ e.symm z v) (mfderiv I₀ I₀ e.symm z v) < 0)
    (future : G.form (e.symm z) (T.field (e.symm z)) (mfderiv I₀ I₀ e.symm z v) < 0) :
    AtlasChart.metricInChart G.toPseudoRiemannianMetric e z v v < 0 ∧
    AtlasChart.metricInChart G.toPseudoRiemannianMetric e z C.axis v < 0 := by
  rw [metric_pair G e C.atlas (C.ball_target hz),metric_pair G e C.atlas (C.ball_target hz)]
  obtain ⟨axis_sq,axis_future⟩ := C.axis_future z hz
  have nz : mfderiv I₀ I₀ e.symm z v ≠ 0 := by
    intro eq
    simp [eq] at square
  exact ⟨square,G.pair_neg_of_future (T.timelike _) axis_sq axis_future ⟨square.le,future.le⟩ nz⟩

theorem FutureChartControl.lift_piece {G : LorentzianMetric I₀ M} {T : TimeOrientation G}
    {e : OpenPartialHomeomorph M E} {y : E} (C : FutureChartControl T e y)
    {a b : ℝ} (ab : a < b) (x : ℝ → E)
    (smooth : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ x t)
    (inside : ∀ t ∈ Icc a b, x t ∈ Metric.ball y C.radius)
    (future : ∀ t ∈ Icc a b,
      AtlasChart.metricInChart G.toPseudoRiemannianMetric e (x t) (deriv x t) (deriv x t) < 0 ∧
      AtlasChart.metricInChart G.toPseudoRiemannianMetric e (x t) C.axis (deriv x t) < 0) :
    T.TimelikePiece (e.symm (x a)) (e.symm (x b)) :=
  coordinate_timelikePiece T e C.atlas ab x smooth (fun t ht => C.ball_target (inside t ht))
    (fun t ht => ⟨(future t ht).1,C.future_of_neg_pair (inside t ht) (future t ht).1 (future t ht).2⟩)

end TruthMines.Core.Geometry.Lorentzian.CausalRelations
