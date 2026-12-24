module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffinePieces

/-! # Constant energy of actual affine geodesics

Metric compatibility cancels both velocity derivatives against the rate of
the chart metric. This is the intrinsic constant-norm law, including null
geodesics, not a condition on the parameter chosen by the maximizer.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}

namespace GeodesicExponential

/-- The native squared metric velocity has zero derivative at every
interior parameter of an affine geodesic of the compatible connection. -/
theorem IsGeodesicOn.energy_deriv_zero
    (met : G.toPseudoRiemannianMetric.Compatible D) {γ : ℝ → M} {J : Set ℝ}
    (oJ : IsOpen J) (geo : IsGeodesicOn D γ J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s => G.form (γ s) (curveVelocity (I := I₀) γ s)
      (curveVelocity (I := I₀) γ s)) 0 t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas (γ t)
  have hp : γ t ∈ c.source := mem_chart_source E (γ t)
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric c
  let W := chartVelocity c γ
  let v := W t
  let A := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t) v v
  have hg := geo.1.contMDiffAt (oJ.mem_nhds ht)
  have pos : HasDerivAt (fun s => c (γ s)) v t :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hg
  have vel := geo.2 c hc t ht hp
  rw [← AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp] at vel
  have vel' : HasDerivAt W (-A) t := vel
  have sm : ContDiffOn ℝ ∞ B c.target := AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric c hc
  have dB : HasFDerivAt B (fderiv ℝ B (c (γ t))) (c (γ t)) := ((sm.contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)).hasFDerivAt
  have db : HasDerivAt (fun s => B (c (γ s))) (fderiv ℝ B (c (γ t)) v) t :=
    HasFDerivAt.comp_hasDerivAt (x := t) (f := fun s : ℝ => c (γ s)) (l := B) dB pos
  have rate := AtlasChart.metricInChart_compatible_rate G.toPseudoRiemannianMetric D met c hc
    (c.map_source hp) v v v
  rw [c.left_inv hp] at rate
  have rate' : fderiv ℝ B (c (γ t)) v v v = B (c (γ t)) A v + B (c (γ t)) A v := rate
  have sym : B (c (γ t)) v A = B (c (γ t)) A v :=
    G.symmetric _ _ _
  have h := (db.clm_apply vel').clm_apply vel'
  have hzero : HasDerivAt (fun s => B (c (γ s)) (W s) (W s)) 0 t := by
    convert h using 1
    change 0 = (fderiv ℝ B (c (γ t)) v v + B (c (γ t)) (-A)) v + B (c (γ t)) v (-A)
    simp only [add_apply,map_neg,neg_apply,rate',sym]
    ring
  have cMD : c.MDifferentiable I₀ I₀ :=
    ⟨fun q hq => (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt,
     fun q hq => (contMDiffAt_symm_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp) |>.mdifferentiableWithinAt⟩
  apply hzero.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s hs
  have left : (mfderiv I₀ I₀ c.symm (c (γ s)) (W s) : E) =
      (curveVelocity (I := I₀) γ s : E) := by
    exact (cMD.mfderiv hs).left_inv (curveVelocity (I := I₀) γ s)
  change G.form (γ s) _ _ = B (c (γ s)) (W s) (W s)
  rw [show B (c (γ s)) (W s) (W s) = _ from
    CausalRelations.metric_pair G c hc (c.map_source hs) (W s) (W s)]
  rw [left,c.left_inv hs]

end GeodesicExponential

namespace SmoothCurvePiece

variable {p q : M} (c : SmoothCurvePiece 𝓘(ℝ,E) p q)

/-- All parameters in an actual affine piece have the same native metric norm. -/
theorem affine_energy (met : G.toPseudoRiemannianMetric.Compatible D) (geo : c.IsAffineGeodesic D)
    {t : ℝ} (ht : t ∈ Icc c.start c.finish) :
    G.form (c.curve t) (curveVelocity (I := I₀) c.curve t)
      (curveVelocity (I := I₀) c.curve t) =
    G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
      (curveVelocity (I := I₀) c.curve c.start) := by
  obtain ⟨a,b,ha,hb,g⟩ := geo
  have inside : Icc c.start c.finish ⊆ Ioo a b :=
    fun _ hs => ⟨ha.trans_le hs.1,hs.2.trans_lt hb⟩
  have rate := fun s hs => g.energy_deriv_zero (G := G) met isOpen_Ioo (t := s) hs
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (rate s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (rate s hs).deriv) (inside ht) (inside ⟨le_rfl,c.ordered.le⟩)

/-- The proper time of every subinterval of the affine piece is exactly
its parameter increment multiplied by the constant proper-time speed. -/
theorem affine_restrict_length (met : G.toPseudoRiemannianMetric.Compatible D)
    (geo : c.IsAffineGeodesic D) {a b : ℝ} (ha : c.start ≤ a) (hb : b ≤ c.finish) (ab : a < b) :
    (c.restrict ha hb ab).properTime G = (b-a)*c.properTimeSpeed G c.start := by
  rw [properTime_restrict_eq]
  calc
    _ = ∫ _ in a..b, c.properTimeSpeed G c.start := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ab.le] at hs
      simp only [properTimeSpeed,c.affine_energy met geo ⟨ha.trans hs.1,hs.2.trans hb⟩]
    _ = _ := by simp

/-- The exact full affine proper time. -/
theorem affine_length (met : G.toPseudoRiemannianMetric.Compatible D) (geo : c.IsAffineGeodesic D) :
    c.properTime G = (c.finish-c.start)*c.properTimeSpeed G c.start := by
  exact c.affine_restrict_length met geo le_rfl le_rfl c.ordered

/-- A positive-length affine future causal piece is genuinely timelike,
including both endpoint tangents. -/
theorem timelike_of_affine_positive_length (met : G.toPseudoRiemannianMetric.Compatible D)
    (geo : c.IsAffineGeodesic D) (causal : c.IsFutureCausal T) (positive : 0 < c.properTime G) :
    c.IsFutureTimelike T := by
  have speed : 0 < c.properTimeSpeed G c.start := by
    rw [c.affine_length met geo] at positive
    exact pos_of_mul_pos_right positive (sub_nonneg.mpr c.ordered.le)
  have neg : G.form (c.curve c.start) (curveVelocity (I := I₀) c.curve c.start)
      (curveVelocity (I := I₀) c.curve c.start) < 0 := by
    unfold properTimeSpeed at speed
    exact neg_pos.mp (Real.sqrt_pos.mp speed)
  refine ⟨fun s hs => (c.smooth s hs).contMDiffWithinAt,fun t ht => ⟨?_,?_⟩⟩
  · rw [c.affine_energy met geo ht]
    exact neg
  · obtain ⟨h,nz⟩ := causal t ht
    exact G.pair_neg_of_future (T.timelike _) (T.timelike _) (T.timelike _) h nz

end SmoothCurvePiece
end TruthMines.Core.Geometry.Lorentzian
