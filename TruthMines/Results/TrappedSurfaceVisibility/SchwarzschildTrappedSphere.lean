module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildAngularConnection
public import TruthMines.Results.TrappedSurfaceVisibility.AreaMeasure

/-!
# A strictly future trapped round sphere inside the horizon

For every future null normal the radial speed is strictly negative at
r=1/2. The actual connection contraction gives precisely twice that
speed divided by the areal radius for the two-dimensional expansion.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential GeodesicFlow

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)
local notation "axis" => TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM

theorem sphereAt_radial_unit (t r : ℝ) (hr : 0<r) (y : Sphere) :
    radialCovector (sphereAt t r hr y).val (spatialInsert y.val)=1 := by
  rw [radialCovector_apply]
  simp only [radial_point_dir,spatialInsert_succ,← pow_two,sphere_sq]

/-- Every angular vector at a point of a round sphere is in the
range of the actual tangent differential of that sphere. -/
theorem sphereAt_tangent_surj_angular (t r : ℝ) (hr : 0<r) (y : Sphere) (w : V₄)
    (hw0 : w 0=0) (hwR : radialCovector (sphereAt t r hr y).val w=0) :
    ∃ u : TangentSpace I₂ y, mfderiv I₂ I₄ (sphereAt t r hr) y u=w := by
  let z : V₃ := WithLp.toLp 2 (fun i : Fin 3=> w i.succ/r)
  have horth : z∈(ℝ ∙ y.val)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [radialCovector_apply] at hwR
    simp only [radial_point_dir] at hwR
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,z]
    have h : (∑ i : Fin 3, y.val i * (w i.succ/r))=0 := by
      simp only [← mul_div_assoc,← Finset.sum_div,hwR,zero_div]
    simpa [mul_comm] using h
  rw [← sphereTangent_range y] at horth
  obtain ⟨u,hu⟩ := horth
  refine ⟨u,?_⟩
  rw [sphereAt_mfderiv]
  change sphereTangent y u=z at hu
  have h : (r • spatialInsert) z=w := by
    ext i
    refine Fin.cases ?_ (fun j=>?_) i
    · change r*spatialInsert z 0=w 0
      rw [spatialInsert_zero,hw0,mul_zero]
    · change r*spatialInsert z j.succ=w j.succ
      rw [spatialInsert_succ]
      change r*(w j.succ/r)=_
      field_simp [hr.ne']
  exact (congrArg (r • spatialInsert : V₃ →L[ℝ] V₄) hu).trans h

theorem angular_normal_pair (t r : ℝ) (hr : 0<r) (y : Sphere)
    (ν : TangentSpace I₄ (sphereAt t r hr y))
    (hn : IsFutureNullNormal metric orientation (sphereAt t r hr) y ν)
    (w : V₄) (hw0 : w 0=0) (hwR : radialCovector (sphereAt t r hr y).val w=0) :
    metric.form (sphereAt t r hr y) ν w=0 := by
  obtain ⟨u,hu⟩ := sphereAt_tangent_surj_angular t r hr y w hw0 hwR
  rw [← hu]
  exact (metric.toPseudoRiemannianMetric.symmetric _ ν _).trans (hn.2.2.2 u)

/-- Pair with the spatial radial unit; no assumption on the normal is
needed for this explicit formula. -/
theorem radial_unit_pair (t r : ℝ) (hr : 0<r) (y : Sphere) (ν : V₄) :
    metric.form (sphereAt t r hr y) ν (spatialInsert y.val) =
      radialCovector (sphereAt t r hr y).val ν +
        r⁻¹*(ν 0+radialCovector (sphereAt t r hr y).val ν) := by
  rw [metric_eval,metricForm_eval,spatialInsert_zero,sphereAt_radial_unit,zero_add,
    show radius (sphereAt t r hr y).val = r from radial_point_radius t r y hr]
  have hs : (∑ i : Fin 3,ν i.succ * spatialInsert y.val i.succ) =
      radialCovector (sphereAt t r hr y).val ν := by
    rw [radialCovector_apply]
    simp [spatialInsert_succ,radial_point_dir,mul_comm]
  rw [hs]
  ring

theorem normal_pair_spatial (t r : ℝ) (hr : 0<r) (y : Sphere)
    (ν : TangentSpace I₄ (sphereAt t r hr y))
    (hn : IsFutureNullNormal metric orientation (sphereAt t r hr) y ν)
    (w : V₄) (hw0 : w 0=0) :
    metric.form (sphereAt t r hr y) ν w =
      radialCovector (sphereAt t r hr y).val w *
        (radialCovector (sphereAt t r hr y).val ν +
          r⁻¹*(axis 0 ν+radialCovector (sphereAt t r hr y).val ν)) := by
  let p := sphereAt t r hr y
  let s := radialCovector p.val w
  let wT := w-s • spatialInsert y.val
  have ht : wT 0=0 := by simp [wT,hw0,spatialInsert_zero]
  have hrT : radialCovector p.val wT=0 := by
    have he : radialCovector p.val (spatialInsert y.val)=1 := sphereAt_radial_unit t r hr y
    simp only [wT,map_sub,map_smul,smul_eq_mul,he,mul_one,s,sub_self]
  have hpair := angular_normal_pair t r hr y ν hn wT ht hrT
  change metric.form p ν (w-s • spatialInsert y.val)=0 at hpair
  rw [map_sub,map_smul,smul_eq_mul,radial_unit_pair t r hr y ν] at hpair
  exact sub_eq_zero.mp hpair

private theorem sphereAt_curve_tangency (t r : ℝ) (hr : 0<r) (γ : ℝ → Sphere)
    (hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₂ ∞ γ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ),
      axis 0 (curveVelocity (I:=I₄) (sphereAt t r hr ∘ γ) s)=0 ∧
      radialCovector (sphereAt t r hr (γ s)).val
        (curveVelocity (I:=I₄) (sphereAt t r hr ∘ γ) s)=0 := by
  have h1 : ContMDiffAt 𝓘(ℝ,ℝ) I₂ 1 γ 0 := hγ.of_le (by simp)
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n:=1) (by simp)).1 h1
  filter_upwards [h] with s hs
  have hd := mfderiv_comp s ((sphereAt_smooth t r hr).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  have he : curveVelocity (I:=I₄) (sphereAt t r hr ∘ γ) s =
      mfderiv I₂ I₄ (sphereAt t r hr) (γ s) (curveVelocity (I:=I₂) γ s) := by
    unfold curveVelocity
    rw [hd]
    rfl
  rw [he]
  exact ⟨sphereAt_tangent_time t r hr (γ s) _,sphereAt_tangent_radial t r hr (γ s) _⟩

/-- The normal projection of the actual covariant acceleration of a
curve on the sphere. -/
theorem sphere_normal_acceleration (t r : ℝ) (hr : 0<r) (y : Sphere)
    (ν : TangentSpace I₄ (sphereAt t r hr y))
    (hn : IsFutureNullNormal metric orientation (sphereAt t r hr) y ν)
    (γ : ℝ → Sphere) (hγ : ContMDiffAt 𝓘(ℝ,ℝ) I₂ ∞ γ 0) (hy : γ 0=y) :
    metric.form (sphereAt t r hr y) ν
      (Jacobi.alongRate connection (sphereAt t r hr ∘ γ)
        (curveVelocity (I:=I₄) (sphereAt t r hr ∘ γ)) 0) =
      -(radialCovector (sphereAt t r hr y).val ν/r) *
        metric.form (sphereAt t r hr y)
          (curveVelocity (I:=I₄) (sphereAt t r hr ∘ γ) 0)
          (curveVelocity (I:=I₄) (sphereAt t r hr ∘ γ) 0) := by
  let η := sphereAt t r hr ∘ γ
  let p := sphereAt t r hr y
  let V := curveVelocity (I:=I₄) η
  let f : ℝ → V₄ := fun s=> V s
  let d := chartAt V₄ (η 0)
  have hp : η 0=p := congrArg (sphereAt t r hr) hy
  have hη : ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ η 0 := (sphereAt_smooth t r hr).contMDiffAt.comp 0 hγ
  have hV : Jacobi.SmoothAt η V 0 := by
    unfold Jacobi.SmoothAt Jacobi.fieldLift
    have h := tangentLift_smoothAt hη
    rw [modelWithCornersSelf_prod] at h
    exact h
  have he : chartField d η V=f := by
    funext s
    unfold chartField
    rw [coordinate_chart_deriv]
    rfl
  have hf : ContDiffAt ℝ ∞ f 0 := by
    rw [← he]
    exact Jacobi.chartField_smoothAt d (IsManifold.chart_mem_maximalAtlas (η 0))
      (mem_chart_source _ _) hV
  let A := deriv f 0
  let w := f 0
  have htan := sphereAt_curve_tangency t r hr γ hγ
  have h0 : w 0=0 := htan.self_of_nhds.1
  have hR : radialCovector p.val w=0 := by
    have h := htan.self_of_nhds.2
    rw [hy] at h
    exact h
  have hA0 : A 0=0 := by
    have h := (axis 0).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (hf.differentiableAt (by simp)).hasDerivAt
    exact h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (htan.mono fun _ hs=>hs.1))
  have hηD : HasDerivAt (fun s=> (η s).val) w 0 := by
    have hs := (TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth
      domain).contMDiffAt.comp 0 hη
    have hd := (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
    change HasDerivAt (fun s=> (η s).val) (deriv (fun s=> (η s).val) 0) 0 at hd
    rw [← TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_curveVelocity_eq_deriv domain hη] at hd
    exact hd
  have hdot : HasDerivAt (fun s=>spatialDot (η s).val (f s))
      (spatialDot w w+spatialDot p.val A) 0 := by
    have h := HasDerivAt.sum (u:=(Finset.univ : Finset (Fin 3)))
      (fun i _ => ((axis i.succ).hasFDerivAt.comp_hasDerivAt 0 hηD).mul
        ((axis i.succ).hasFDerivAt.comp_hasDerivAt 0 (hf.differentiableAt (by simp)).hasDerivAt))
    convert h using 1
    · funext s
      simp [spatialDot,Finset.sum_apply,Function.comp_apply,
        TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM,PiLp.proj_apply]
    · simp [spatialDot,TruthMines.Results.StationaryKillingPrehorizonExclusion.vec4CoordCLM,
        PiLp.proj_apply,Finset.sum_add_distrib,hp,w,A]
  have hdot0 : (fun s=>spatialDot (η s).val (f s)) =ᶠ[𝓝 0] fun _=>0 := by
    filter_upwards [htan] with s hs
    have h := hs.2
    rw [radialCovector_ratio] at h
    exact (div_eq_zero_iff.mp h).resolve_right (radius_pos (η s).property).ne'
  have haar := hdot.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hdot0)
  have hAR : radialCovector p.val A = -(spatialDot w w)/r := by
    rw [radialCovector_ratio,show radius p.val=r from radial_point_radius t r y hr]
    congr 1
    linarith
  let C : V₄ := connection (AtlasChart.field d w) (η 0) w
  have hrate : (show V₄ from Jacobi.alongRate connection η V 0) = A + C := by
    unfold Jacobi.alongRate
    dsimp only
    rw [he,show chartVelocity (chartAt V₄ (η 0)) η 0=w from congrFun he 0,
      AtlasChart.connectionSymbol_apply _ _ (IsManifold.chart_mem_maximalAtlas (η 0))
        connection (mem_chart_source _ _),coordinate_chart_deriv,coordinate_field,coordinate_field]
    rfl
  have hgww : metric.form p w w=spatialDot w w := by
    rw [metric_eval,metricForm_eval,h0,hR]
    unfold spatialDot
    ring
  have hc := angular_connection_contraction p w ν h0 hR
  have hnormal := normal_pair_spatial t r hr y ν hn A hA0
  have hpair := congrArg (fun a : V₄=>metric.form p ν a) hrate
  apply hpair.trans
  change metric.form p ν (A+C) = -(radialCovector p.val ν/r)*metric.form p w w
  rw [map_add,hnormal,hAR]
  have hΓ : metric.form p ν C =
      (radius p.val)⁻¹*(spatialDot w w/radius p.val)*(axis 0 ν+radialCovector p.val ν) := by
    unfold C
    rw [show d=chartAt V₄ p from congrArg (chartAt V₄) hp,hp,
      metric.toPseudoRiemannianMetric.symmetric]
    exact hc
  rw [hΓ,hgww,show radius p.val=r from radial_point_radius t r y hr]
  field_simp [hr.ne']
  ring

private theorem source_normal_radial_negative (y : Sphere)
    (ν : TangentSpace I₄ (sphereAt 1 (1/2) (by norm_num) y))
    (hn : IsFutureNullNormal metric orientation (sphereAt 1 (1/2) (by norm_num)) y ν) :
    radialCovector (sphereAt 1 (1/2) (by norm_num) y).val ν<0 := by
  let p := sphereAt 1 (1/2) (by norm_num) y
  have h := (futureCausal_nonzero_iff p ν).1 ⟨hn.2.1,hn.1⟩
  have he := future_radial_bound p.property h.2.le h.1
  rw [show radius p.val=(1/2:ℝ) from radial_point_radius 1 (1/2) y (by norm_num)] at he
  linarith [h.2]

/-- The round r=1/2 section of t=1 is strictly future trapped, using
the actual normal expansion of every admissible orthonormal curve pair. -/
theorem source_expansion_strict (y : Sphere)
    (ν : TangentSpace I₄ (sphereAt 1 (1/2) (by norm_num) y))
    (hn : IsFutureNullNormal metric orientation (sphereAt 1 (1/2) (by norm_num)) y ν)
    (γ₁ γ₂ : ℝ → Sphere)
    (hγ : IsInducedOrthonormalCurvePair metric (sphereAt 1 (1/2) (by norm_num)) y γ₁ γ₂) :
    nullExpansionAlongCurves metric connection (sphereAt 1 (1/2) (by norm_num)) y ν γ₁ γ₂ <0 := by
  unfold nullExpansionAlongCurves
  rw [sphere_normal_acceleration 1 (1/2) (by norm_num) y ν hn γ₁ hγ.1 hγ.2.2.1,
    sphere_normal_acceleration 1 (1/2) (by norm_num) y ν hn γ₂ hγ.2.1 hγ.2.2.2.1,
    hγ.2.2.2.2.1,hγ.2.2.2.2.2.1]
  have h := source_normal_radial_negative y ν hn
  linarith

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
