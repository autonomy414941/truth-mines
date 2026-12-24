module

public import TruthMines.Core.Geometry.Lorentzian.Jacobi.Conjugate
public import TruthMines.Core.Geometry.Lorentzian.MetricCurvatureSymmetry

/-! # Metric differentiation of native fields along a curve

The actual compatible connection satisfies the metric product rule
along curves, even if the fields do not extend to single-valued fields
on the ambient manifold. This and curvature skew-adjointness give
the first integral of the tangential component of Jacobi fields.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.Jacobi
open GeodesicExponential GeodesicFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable (g : PseudoRiemannianMetric 𝓘(ℝ,E) M)
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (htor : D.torsion = 0)
variable {γ : ℝ → M} {V W : (t : ℝ) → TangentSpace 𝓘(ℝ,E) (γ t)}
  {t : ℝ} {J : Set ℝ}

/-- The actual chart metric evaluated on the chart components of two
native tangent vectors is their original metric pairing. -/
theorem chart_metric_pair (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source)
    (u v : TangentSpace I₀ p) :
    AtlasChart.metricInChart g c (c p) (mvfderiv I₀ c p u) (mvfderiv I₀ c p v) =
      g.form p u v := by
  have rev (w : TangentSpace I₀ p) : AtlasChart.field c (mvfderiv I₀ c p w) p = w := by
    apply (AtlasChart.deriv_invertible c hc hp).injective
    exact AtlasChart.push_field c hc _ hp
  change g.form (c.symm (c p))
    (AtlasChart.field c (mvfderiv I₀ c p u) (c.symm (c p)))
    (AtlasChart.field c (mvfderiv I₀ c p v) (c.symm (c p))) = _
  rw [c.left_inv hp,rev u,rev v]

/-- Metric compatibility gives the true covariant product rule for
arbitrary smooth fields along a smooth curve. -/
theorem metric_along_deriv (met : g.Compatible D)
    (hg : ContMDiffAt 𝓘(ℝ,ℝ) I₀ ∞ γ t)
    (hV : SmoothAt γ V t) (hW : SmoothAt γ W t) :
    HasDerivAt (fun s => g.form (γ s) (V s) (W s))
      (g.form (γ t) (alongRate D γ V t) (W t) +
        g.form (γ t) (V t) (alongRate D γ W t)) t := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source E _
  let B := AtlasChart.metricInChart g c
  let x := c (γ t)
  let U := chartField c γ V
  let Z := chartField c γ W
  let v := chartVelocity c γ t
  let Γ := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D (γ t)
  have hpos : HasDerivAt (fun s => c (γ s)) v t :=
    chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc hp) hg
  have dB : DifferentiableAt ℝ B x :=
    ((AtlasChart.metricInChart_smooth g c hc).contDiffAt
      (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have hB : HasDerivAt (fun s => B (c (γ s))) (fderiv ℝ B x v) t :=
    HasFDerivAt.comp_hasDerivAt (x := t) (f := fun s : ℝ => c (γ s)) (l := B)
      dB.hasFDerivAt hpos
  have hU : HasDerivAt U (deriv U t) t :=
    ((chartField_smoothAt c hc hp hV).differentiableAt (by simp)).hasDerivAt
  have hZ : HasDerivAt Z (deriv Z t) t :=
    ((chartField_smoothAt c hc hp hW).differentiableAt (by simp)).hasDerivAt
  have h := (hB.clm_apply hU).clm_apply hZ
  have f : (fun s => B (c (γ s)) (U s) (Z s)) =ᶠ[𝓝 t]
      fun s => g.form (γ s) (V s) (W s) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with s hs
    exact chart_metric_pair g c hc hs (V s) (W s)
  have r := AtlasChart.metricInChart_compatible_rate g D met c hc (c.map_source hp) v (U t) (Z t)
  rw [c.left_inv hp] at r
  have r' : fderiv ℝ B x v (U t) (Z t) =
    B x (Γ (U t) v) (Z t) + B x (Γ (Z t) v) (U t) := r
  have sym : B x (Γ (Z t) v) (U t) = B x (U t) (Γ (Z t) v) := g.symmetric _ _ _
  have metric : g.form (γ t) (alongRate D γ V t) (W t) +
      g.form (γ t) (V t) (alongRate D γ W t) =
      (fderiv ℝ B x v (U t) + B x (deriv U t)) (Z t) + B x (U t) (deriv Z t) := by
    rw [←chart_metric_pair g c hc hp (alongRate D γ V t) (W t),
      ←chart_metric_pair g c hc hp (V t) (alongRate D γ W t)]
    change B x (chartField c γ (alongRate D γ V) t) (Z t) +
      B x (U t) (chartField c γ (alongRate D γ W) t) = _
    rw [alongRate_chart D c hc hp hg hV,alongRate_chart D c hc hp hg hW]
    change B x (deriv U t + Γ (U t) v) (Z t) +
      B x (U t) (deriv Z t + Γ (Z t) v) = _
    simp only [map_add,add_apply,r',sym]
    ring
  rw [metric]
  exact h.congr_of_eventuallyEq f.symm

/-- The native velocity of an affine geodesic is parallel. -/
theorem alongRate_geodesic_velocity_zero (geo : IsGeodesicOn D γ J)
    (oJ : IsOpen J) (ht : t ∈ J) :
    alongRate D γ (curveVelocity (I := I₀) γ) t = 0 := by
  let c := chartAt E (γ t)
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hp : γ t ∈ c.source := mem_chart_source E _
  have h := geo.1.contMDiffAt (oJ.mem_nhds ht)
  have sm : SmoothAt γ (curveVelocity (I := I₀) γ) t := by
    unfold SmoothAt fieldLift
    have h' := tangentLift_smoothAt h
    rw [modelWithCornersSelf_prod] at h'
    exact h'
  have rate := geo.2 c hc t ht hp
  rw [←AtlasChart.connectionSymbol_apply (Module.finBasis ℝ E) c hc D hp] at rate
  apply (AtlasChart.deriv_invertible c hc hp).injective
  change chartField c γ (alongRate D γ (curveVelocity (I := I₀) γ)) t = mvfderiv I₀ c (γ t) 0
  rw [map_zero,alongRate_chart D c hc hp h sm]
  change deriv (chartVelocity c γ) t + _ = 0
  rw [rate.deriv]
  exact neg_add_cancel _

/-- A Jacobi field has affine tangential component along an affine
geodesic for any compatible pseudo-Riemannian metric. In particular,
the contraction of its covariant derivative with the geodesic
velocity is constant. This includes null geodesics. -/
theorem jacobi_tangential_affine (met : g.Compatible D) (geo : IsGeodesicOn D γ J)
    (oJ : IsOpen J) (ord : J.OrdConnected) (hV : IsJacobiOn D hreg htor γ V J)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    g.form (γ t) (V t) (curveVelocity (I := I₀) γ t) =
      g.form (γ s) (V s) (curveVelocity (I := I₀) γ s) +
        (t-s) * g.form (γ s) (alongRate D γ V s) (curveVelocity (I := I₀) γ s) := by
  let A := curveVelocity (I := I₀) γ
  let F := fun r => g.form (γ r) (V r) (A r)
  let G := fun r => g.form (γ r) (alongRate D γ V r) (A r)
  have smA (r : ℝ) (hr : r ∈ J) : SmoothAt γ A r := by
    unfold SmoothAt fieldLift
    have h := tangentLift_smoothAt (geo.1.contMDiffAt (oJ.mem_nhds hr))
    rw [modelWithCornersSelf_prod] at h
    exact h
  have rateF (r : ℝ) (hr : r ∈ J) : HasDerivAt F (G r) r := by
    have h := metric_along_deriv g D met (geo.1.contMDiffAt (oJ.mem_nhds hr))
      (hV.1.contMDiffAt (oJ.mem_nhds hr)) (smA r hr)
    rw [alongRate_geodesic_velocity_zero D geo oJ hr,map_zero,add_zero] at h
    exact h
  have smD := alongRate_smoothOn D hreg oJ geo.1 hV.1
  have rateG (r : ℝ) (hr : r ∈ J) : HasDerivAt G 0 r := by
    have h := metric_along_deriv g D met (geo.1.contMDiffAt (oJ.mem_nhds hr))
      (smD.contMDiffAt (oJ.mem_nhds hr)) (smA r hr)
    rw [alongRate_geodesic_velocity_zero D geo oJ hr,map_zero,add_zero] at h
    have e := hV.2 r hr
    unfold jacobiForce at e
    rw [add_eq_zero_iff_eq_neg] at e
    rw [e,map_neg,neg_apply] at h
    have sk := CurvatureOperator.curvatureTensor_metric_skew g D met hreg htor (γ r)
      (V r) (A r) (A r) (A r)
    have zero : g.form (γ r) (CurvatureOperator.curvatureTensor D hreg htor (γ r)
      (V r) (A r) (A r)) (A r) = 0 := by linarith
    rw [zero,neg_zero] at h
    exact h
  have constG (r : ℝ) (hr : r ∈ J) : G r = G s :=
    oJ.is_const_of_deriv_eq_zero ord.isPreconnected (fun q hq => (rateG q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (rateG q hq).deriv) hr hs
  let H := fun r => F r - r * G s
  have dr (r : ℝ) (hr : r ∈ J) : HasDerivAt H 0 r := by
    have d := (hasDerivAt_id r).mul_const (G s)
    have h := (rateF r hr).sub d
    change HasDerivAt (fun q : ℝ => F q - q * G s) (G r - 1 * G s) r at h
    rw [constG r hr,one_mul,sub_self] at h
    exact h
  have eq := oJ.is_const_of_deriv_eq_zero ord.isPreconnected
    (fun r hr => (dr r hr).differentiableAt.differentiableWithinAt) (fun r hr => (dr r hr).deriv) ht hs
  change H t = H s at eq
  change F t = F s + (t-s)*G s
  dsimp [H] at eq
  linarith

end TruthMines.Core.Geometry.Lorentzian.Jacobi
