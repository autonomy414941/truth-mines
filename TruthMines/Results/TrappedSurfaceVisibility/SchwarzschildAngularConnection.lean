module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildSphere

/-!
# Angular Levi-Civita contraction in the ingoing Cartesian metric

This computes the actual connection when the first velocity is tangent
to a round sphere, with no coordinate formula assumed. It is the
calculation needed for the strictly trapped round source and for
parallel angular rates of radial null congruences.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "axis" => TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM

/-- The spatial Euclidean dot product, extended by zero on the time axis. -/
def spatialDot (u v : V₄) : ℝ := ∑ i : Fin 3,u i.succ*v i.succ

def spatialDual (w : V₄) : V₄ →L[ℝ] ℝ := ∑ i : Fin 3,w i.succ • axis i.succ

theorem spatialDual_eval (w z : V₄) : spatialDual w z = spatialDot z w := by
  simp [spatialDual,spatialDot,TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,PiLp.proj_apply,mul_comm]

theorem radialCovector_ratio (x w : V₄) :
    radialCovector x w = spatialDot x w / radius x := by
  rw [radialCovector_apply,spatialDot,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  unfold radialDir
  ring

theorem spatialDot_comm (u v : V₄) : spatialDot u v=spatialDot v u := by simp [spatialDot,mul_comm]

/-- Exact derivative of a radial covector component along a Cartesian line. -/
theorem radialCovector_line_deriv {x : V₄} (hx : x ∈ domain) (v w : V₄) :
    HasDerivAt (fun s : ℝ => radialCovector (x+s • v) w)
      ((spatialDot v w-radialCovector x v*radialCovector x w)/radius x) 0 := by
  have hl : HasDerivAt (fun s : ℝ=> x+s • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hr₀ : HasFDerivAt radius (radialCovector x) (x+(0:ℝ) • v) := by simpa only [zero_smul,add_zero] using radius_hasFDerivAt hx
  have hr := hr₀.comp_hasDerivAt 0 hl
  have hn := (spatialDual w).hasFDerivAt.comp_hasDerivAt 0 hl
  change HasDerivAt (fun s : ℝ => radius (x+s • v)) (radialCovector x v) 0 at hr
  change HasDerivAt (fun s : ℝ => spatialDual w (x+s • v)) (spatialDual w v) 0 at hn
  have h := hn.div hr (by simpa using (radius_pos hx).ne')
  have h' : HasDerivAt (fun s : ℝ=> radialCovector (x+s • v) w)
      ((spatialDual w v*radius (x+(0:ℝ) • v)-spatialDual w (x+(0:ℝ) • v)*radialCovector x v)/
        (radius (x+(0:ℝ) • v))^2) 0 := by
    apply h.congr_of_eventuallyEq
    filter_upwards with s
    rw [radialCovector_ratio]
    change spatialDot (x+s • v) w/radius (x+s • v) = spatialDual w (x+s • v)/radius (x+s • v)
    rw [spatialDual_eval]
  apply h'.congr_deriv
  simp only [zero_smul,add_zero,spatialDual_eval]
  rw [radialCovector_ratio x w]
  field_simp [(radius_pos hx).ne']

theorem metricForm_pair_smooth {x : V₄} (hx : x ∈ domain) (u v : V₄) :
    ContDiffAt ℝ ∞ (fun y=>metricForm y u v) x := by
  simp_rw [metricForm_eval,radialCovector_ratio]
  have hrad := radius_smooth hx
  have h1 : ContDiffAt ℝ ∞ (fun y=>spatialDot y u) x := by
    rw [← show ⇑(spatialDual u)=(fun y=>spatialDot y u) from funext (spatialDual_eval u)]
    exact (spatialDual u).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y=>spatialDot y v) x := by
    rw [← show ⇑(spatialDual v)=(fun y=>spatialDot y v) from funext (spatialDual_eval v)]
    exact (spatialDual v).contDiff.contDiffAt
  exact contDiffAt_const.add (((hrad.inv (radius_pos hx).ne').mul
    (contDiffAt_const.add (h1.div hrad (radius_pos hx).ne'))).mul
    (contDiffAt_const.add (h2.div hrad (radius_pos hx).ne')))

/-- Full Cartesian directional derivative of the actual metric. -/
theorem metricForm_full_rate {x : V₄} (hx : x ∈ domain) (z w ν : V₄) :
    fderiv ℝ (fun y=>metricForm y w ν) x z =
      -(radialCovector x z)/(radius x)^2*(w 0+radialCovector x w)*(ν 0+radialCovector x ν) +
      (radius x)⁻¹*((spatialDot z w-radialCovector x z*radialCovector x w)/radius x)*(ν 0+radialCovector x ν) +
      (radius x)⁻¹*(w 0+radialCovector x w)*((spatialDot z ν-radialCovector x z*radialCovector x ν)/radius x) := by
  have hline : HasDerivAt (fun s : ℝ=>x+s • z) z 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const z).const_add x
  have hD₀ : HasFDerivAt (fun y=>metricForm y w ν) (fderiv ℝ (fun y=>metricForm y w ν) x)
      (x+(0:ℝ) • z) := by
    simpa only [zero_smul,add_zero] using (metricForm_pair_smooth hx w ν).differentiableAt (by simp) |>.hasFDerivAt
  have hD := hD₀.comp_hasDerivAt (0:ℝ) hline
  have hr₀ : HasFDerivAt radius (radialCovector x) (x+(0:ℝ) • z) := by simpa only [zero_smul,add_zero] using radius_hasFDerivAt hx
  have hr := hr₀.comp_hasDerivAt (0:ℝ) hline
  change HasDerivAt (fun s : ℝ=>metricForm (x+s • z) w ν) _ 0 at hD
  change HasDerivAt (fun s : ℝ=>radius (x+s • z)) (radialCovector x z) 0 at hr
  have hrad := hr.inv (by simpa using (radius_pos hx).ne')
  have ha := (radialCovector_line_deriv hx z w).const_add (w 0)
  have hb := (radialCovector_line_deriv hx z ν).const_add (ν 0)
  have h := (hasDerivAt_const (0:ℝ) (-(w 0*ν 0)+spatialDot w ν)).add ((hrad.mul ha).mul hb)
  have heq : (fun s : ℝ=>metricForm (x+s • z) w ν) =
      (fun s => -(w 0*ν 0)+spatialDot w ν+
        (radius (x+s • z))⁻¹*(w 0+radialCovector (x+s • z) w)*
          (ν 0+radialCovector (x+s • z) ν)) := by
    funext s
    rw [metricForm_eval]
    rfl
  rw [heq] at hD
  have hv := hD.unique h
  simp only [Pi.inv_apply,Pi.mul_apply,Pi.add_apply,zero_smul,add_zero,zero_add] at hv
  rw [hv]
  field_simp [(radius_pos hx).ne']

/-- Angular derivative of the metric tensor; the linear vanishing
of dt+dr on the angular vector removes all other terms. -/
theorem metricForm_angular_rate {x : V₄} (hx : x ∈ domain) (z w ν : V₄)
    (hw0 : w 0=0) (hwR : radialCovector x w=0) :
    fderiv ℝ (fun y=>metricForm y w ν) x z =
      (radius x)⁻¹ * (spatialDot z w/radius x) * (ν 0+radialCovector x ν) := by
  rw [metricForm_full_rate hx z w ν,hw0,hwR]
  ring

theorem coordinate_field (p q : domain) (u : V₄) :
    AtlasChart.field (chartAt V₄ p) u q=u := by
  have hq : q ∈ (chartAt V₄ p).source := by simp [TopologicalSpace.Opens.chartAt_eq]
  have h := AtlasChart.push_field (chartAt V₄ p) (IsManifold.chart_mem_maximalAtlas p) u hq
  change mvfderiv I₄ (chartAt V₄ p) q (AtlasChart.field (chartAt V₄ p) u q) = _ at h
  rw [coordinate_chart_deriv p q] at h
  exact h

theorem coordinate_metric_rate (p : domain) (z w ν : V₄) :
    metric.toPseudoRiemannianMetric.metricRate
      (AtlasChart.field (chartAt V₄ p) z) (AtlasChart.field (chartAt V₄ p) w)
      (AtlasChart.field (chartAt V₄ p) ν) p =
      fderiv ℝ (fun y=>metricForm y w ν) p.val z := by
  let e := chartAt V₄ p
  have hp : p ∈ e.source := mem_chart_source _ _
  unfold PseudoRiemannianMetric.metricRate PseudoRiemannianMetric.pairField
  rw [AtlasChart.rate e (IsManifold.chart_mem_maximalAtlas p) hp]
  have he : e p=p.val := by simp [e,TopologicalSpace.Opens.chartAt_eq]
  rw [he]
  have hloc : (fun y=>metric.form (e.symm y) (AtlasChart.field e w (e.symm y))
      (AtlasChart.field e ν (e.symm y))) =ᶠ[𝓝 p.val] (fun y=>metricForm y w ν) := by
    filter_upwards [domain.isOpen.mem_nhds p.property] with y hy
    let q : domain := ⟨y,hy⟩
    have hq : q ∈ e.source := by simp [e,TopologicalSpace.Opens.chartAt_eq]
    have hyq : e q=y := by simp [e,q,TopologicalSpace.Opens.chartAt_eq]
    rw [← hyq,e.left_inv hq,coordinate_field p q w,coordinate_field p q ν,metric_eval]
    rfl
  rw [hloc.fderiv_eq]

/-- Lowered connection in an angular direction on a round sphere. -/
theorem angular_connection_contraction (p : domain) (w ν : V₄)
    (hw0 : w 0=0) (hwR : radialCovector p.val w=0) :
    metric.form p (connection (AtlasChart.field (chartAt V₄ p) w) p w) ν =
      (radius p.val)⁻¹*(spatialDot w w/radius p.val)*(ν 0+radialCovector p.val ν) := by
  let e := chartAt V₄ p
  have hp : p ∈ e.source := mem_chart_source _ _
  have h := AtlasChart.koszul e (IsManifold.chart_mem_maximalAtlas p)
    metric.toPseudoRiemannianMetric connection connection_compatible connection_torsion hp w w ν
  rw [coordinate_metric_rate,coordinate_metric_rate,coordinate_metric_rate] at h
  have hsym : (fun y=>metricForm y ν w)=(fun y=>metricForm y w ν) := by
    funext y
    rw [metricForm_eval,metricForm_eval]
    have hh : (∑ i : Fin 3, ν i.succ*w i.succ) = ∑ i : Fin 3,w i.succ*ν i.succ := by simp [mul_comm]
    rw [hh]
    ring
  rw [hsym] at h
  rw [metricForm_angular_rate p.property w w ν hw0 hwR,
    metricForm_angular_rate p.property ν w w hw0 hwR] at h
  rw [coordinate_field p p w,coordinate_field p p ν] at h
  rw [hw0,hwR,add_zero,mul_zero,sub_zero] at h
  change _ = _ at h
  dsimp [e] at h
  linarith

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
