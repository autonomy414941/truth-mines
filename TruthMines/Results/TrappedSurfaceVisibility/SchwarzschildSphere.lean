module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildVacuum
public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildCauchy
public import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Genuine round spheres of the ingoing Schwarzschild manifold

The sphere is Mathlib's smooth two-manifold, not an angular coordinate
disk. Its tangent differential is the actual orthogonal complement of
the unit radial direction. This is used for both the compact strictly
trapped source and the connected compact generator base at infinity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "I₂" => 𝓘(ℝ,V₂)

abbrev V₃ := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0:V₃) 1

instance : Fact (Module.finrank ℝ V₃ = 2+1) := ⟨by simp⟩
instance : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
instance : MeasurableSpace Sphere := borel _
instance : BorelSpace Sphere := ⟨rfl⟩
instance : MeasurableSpace domain := borel _
instance : BorelSpace domain := ⟨rfl⟩

theorem sphere_norm (y : Sphere) : ‖(y : V₃)‖=1 := by
  simpa [Metric.mem_sphere,dist_zero_right] using y.property

theorem sphere_sq (y : Sphere) : ∑ i : Fin 3, (y.val i)^2=1 := by
  have h := sphere_norm y
  rw [EuclideanSpace.norm_eq] at h
  have he := Real.sq_sqrt (x := ∑ i : Fin 3, ‖y.val i‖^2)
    (Finset.sum_nonneg fun i _ => sq_nonneg (‖y.val i‖))
  rw [h] at he
  simpa [Real.norm_eq_abs,sq_abs] using he.symm

/-- Cartesian spatial insertion with zero time coordinate. -/
def spatialInsert : V₃ →L[ℝ] V₄ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases 0 fun i : Fin 3 => EuclideanSpace.proj i))

/-- Four-vector consisting of time and a spatial three-vector. -/
def eventsRaw (t r : ℝ) (y : Sphere) : V₄ :=
  t • EuclideanSpace.single 0 1 + r • spatialInsert y.val

@[simp] theorem eventsRaw_t (t r : ℝ) (y : Sphere) : eventsRaw t r y 0=t := by
  simp [eventsRaw,spatialInsert,PiLp.single_apply]

@[simp] theorem eventsRaw_sp (t r : ℝ) (y : Sphere) (i : Fin 3) :
    eventsRaw t r y i.succ=r*y.val i := by
  simp [eventsRaw,spatialInsert,PiLp.single_apply]

theorem radial_point_sq (t r : ℝ) (y : Sphere) : radiusSq (eventsRaw t r y)=r^2 := by
  unfold radiusSq
  simp only [eventsRaw_sp,mul_pow,← Finset.mul_sum,sphere_sq,mul_one]

theorem radial_point_radius (t r : ℝ) (y : Sphere) (hr : 0<r) : radius (eventsRaw t r y)=r := by
  rw [radius,radial_point_sq,Real.sqrt_sq hr.le]

/-- Actual round sphere of radius r on a Cartesian time level. -/
def sphereAt (t r : ℝ) (hr : 0<r) (y : Sphere) : domain :=
  ⟨eventsRaw t r y,by change 0<radiusSq _; rw [radial_point_sq]; positivity⟩

theorem radial_point_dir (t r : ℝ) (hr : 0<r) (y : Sphere) (i : Fin 3) :
    radialDir (sphereAt t r hr y).val i = y.val i := by
  unfold radialDir
  rw [show (sphereAt t r hr y).val=eventsRaw t r y from rfl,
    eventsRaw_sp,radial_point_radius _ _ _ hr]
  exact mul_div_cancel_left₀ _ hr.ne'

theorem sphereAt_injective (t r : ℝ) (hr : 0<r) : Function.Injective (sphereAt t r hr) := by
  intro y z he
  apply Subtype.ext
  ext i
  have h := congrArg (fun p : domain => p.val i.succ) he
  change eventsRaw t r y i.succ=eventsRaw t r z i.succ at h
  simp only [eventsRaw_sp] at h
  exact (mul_right_inj' hr.ne').mp h

theorem sphereAt_smooth (t r : ℝ) (hr : 0<r) :
    ContMDiff I₂ I₄ ∞ (sphereAt t r hr) := by
  have h : ContMDiff I₂ I₄ ∞ (eventsRaw t r) := by
    unfold eventsRaw
    have hsp : ContMDiff I₂ 𝓘(ℝ,V₃) ∞ (Subtype.val : Sphere → V₃) := contMDiff_coe_sphere
    have hs : ContMDiff I₂ I₄ ∞ (fun y : Sphere => r • spatialInsert y.val) :=
      ((r • spatialInsert : V₃ →L[ℝ] V₄).contDiff.contMDiff.comp hsp)
    exact contMDiff_const.add hs
  intro y
  have hy := h y
  rw [contMDiffAt_iff] at hy ⊢
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hy.1,?_⟩
  simpa [Function.comp_def,extChartAt,TopologicalSpace.Opens.chartAt_eq,sphereAt] using hy.2

/-- The real tangent derivative of the sphere inclusion. -/
def sphereTangent (y : Sphere) :
    TangentSpace I₂ y →L[ℝ] V₃ := mvfderiv I₂ (Subtype.val : Sphere → V₃) y

theorem sphereTangent_injective (y : Sphere) : Function.Injective (sphereTangent y) :=
  injective_mvfderiv_subtypeVal_sphere y

theorem sphereTangent_range (y : Sphere) :
    (sphereTangent y).range = (ℝ ∙ y.val)ᗮ := range_mvfderiv_subtypeVal y

theorem sphereTangent_orthogonal (y : Sphere) (u : TangentSpace I₂ y) :
    ∑ i : Fin 3, y.val i * sphereTangent y u i=0 := by
  have hu : sphereTangent y u ∈ (ℝ ∙ y.val)ᗮ := by
    rw [← sphereTangent_range y]
    exact ⟨u,rfl⟩
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
  simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm] using h

/-- The preferred Cartesian chart has the identity tangent comparison. -/
theorem coordinate_chart_deriv (p q : domain) :
    mvfderiv I₄ (chartAt V₄ p) q = ContinuousLinearMap.id ℝ V₄ := by
  have hq : q ∈ (chartAt V₄ p).source := by simp [TopologicalSpace.Opens.chartAt_eq]
  rw [AtlasConnection.mvfderiv_chart_trivialization p q hq]
  ext u i
  have h := TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_triv_tangent_snd
    domain p q u
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt V₄ (TangentSpace I₄) p) hq] at h
  exact congrArg (fun z : V₄ => z i) h

theorem coordinate_val_deriv (p : domain) :
    mfderiv I₄ I₄ (Subtype.val : domain → V₄) p = ContinuousLinearMap.id ℝ V₄ := by
  have he : (Subtype.val : domain → V₄) = chartAt V₄ p := by
    funext q
    simp [TopologicalSpace.Opens.chartAt_eq]
  rw [he]
  exact coordinate_chart_deriv p p

theorem sphereAt_mfderiv (t r : ℝ) (hr : 0<r) (y : Sphere) :
    mfderiv I₂ I₄ (sphereAt t r hr) y =
      (r • spatialInsert).comp (sphereTangent y) := by
  let f : V₃ → V₄ := fun z => t • EuclideanSpace.single 0 1 + (r • spatialInsert) z
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (r • spatialInsert : V₃ →L[ℝ] V₄).contDiff
  have he : (Subtype.val : domain → V₄) ∘ sphereAt t r hr = f ∘ (Subtype.val : Sphere → V₃) :=
    funext fun _ => rfl
  have hs := mfderiv_comp y
    ((TruthMines.Results.StationaryKillingPrehorizonExclusion.openSpacetime4_sub_val_smooth domain).mdifferentiableAt (by simp)) ((sphereAt_smooth t r hr).mdifferentiableAt (by simp))
  have hs' := mfderiv_comp y (hf.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (m:=∞) : ContMDiff I₂ 𝓘(ℝ,V₃) ∞ (Subtype.val : Sphere → V₃)).mdifferentiableAt (by simp))
  have hd : mfderiv 𝓘(ℝ,V₃) I₄ f y.val = r • spatialInsert := by
    rw [mfderiv_eq_fderiv]
    have h : HasFDerivAt f (r • spatialInsert) y.val := (r • spatialInsert : V₃ →L[ℝ] V₄).hasFDerivAt.const_add _
    rw [h.fderiv]
    rfl
  rw [he,hs',coordinate_val_deriv,hd] at hs
  ext u
  have h := congrArg (fun m : V₂ →L[ℝ] V₄ => m u) hs
  change (r • spatialInsert) (sphereTangent y u) = mfderiv I₂ I₄ (sphereAt t r hr) y u at h
  exact h.symm

theorem spatialInsert_zero (u : V₃) : spatialInsert u 0=0 := rfl
theorem spatialInsert_succ (u : V₃) (i : Fin 3) : spatialInsert u i.succ=u i := rfl

theorem sphereAt_tangent_time (t r : ℝ) (hr : 0<r) (y : Sphere) (u : TangentSpace I₂ y) :
    EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4) (mfderiv I₂ I₄ (sphereAt t r hr) y u)=0 := by
  rw [sphereAt_mfderiv]
  change r * spatialInsert (sphereTangent y u) 0=0
  rw [spatialInsert_zero,mul_zero]

theorem sphereAt_tangent_radial (t r : ℝ) (hr : 0<r) (y : Sphere) (u : TangentSpace I₂ y) :
    radialCovector (sphereAt t r hr y).val (mfderiv I₂ I₄ (sphereAt t r hr) y u)=0 := by
  rw [sphereAt_mfderiv,radialCovector_apply]
  simp only [radial_point_dir,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    PiLp.smul_apply,smul_eq_mul,spatialInsert_succ]
  calc
    (∑ i : Fin 3, y.val i * (r * sphereTangent y u i)) = r * (∑ i : Fin 3,y.val i * sphereTangent y u i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _=0 := by rw [sphereTangent_orthogonal,mul_zero]

theorem sphereAt_tangent_injective (t r : ℝ) (hr : 0<r) (y : Sphere) :
    Function.Injective (mfderiv I₂ I₄ (sphereAt t r hr) y) := by
  rw [sphereAt_mfderiv]
  intro u v h
  apply sphereTangent_injective y
  ext i
  have h' := congrArg (EuclideanSpace.proj (𝕜:=ℝ) i.succ) h
  change r*sphereTangent y u i=r*sphereTangent y v i at h'
  exact (mul_right_inj' hr.ne').mp h'

theorem sphereAt_spacelike (t r : ℝ) (hr : 0<r) (y : Sphere) (u : TangentSpace I₂ y) (hu : u≠0) :
    0 < metric.form (sphereAt t r hr y) (mfderiv I₂ I₄ (sphereAt t r hr) y u)
      (mfderiv I₂ I₄ (sphereAt t r hr) y u) := by
  rw [metric_eval]
  apply metricForm_spatial_pos (sphereAt t r hr y).property (sphereAt_tangent_time t r hr y u)
  intro h
  apply hu
  apply sphereAt_tangent_injective t r hr y
  rw [map_zero]
  exact h

/-- Native metric connection on the full open Schwarzschild manifold. -/
def connection : CovariantDerivative I₄ V₄ (TangentSpace I₄ : domain → Type) :=
  (AtlasConnection.existsCompatibleTorsionFree metric.toPseudoRiemannianMetric).choose

theorem connection_compatible : metric.toPseudoRiemannianMetric.Compatible connection :=
  (AtlasConnection.existsCompatibleTorsionFree metric.toPseudoRiemannianMetric).choose_spec.1

theorem connection_torsion : connection.torsion = 0 :=
  (AtlasConnection.existsCompatibleTorsionFree metric.toPseudoRiemannianMetric).choose_spec.2

theorem connection_smooth :
    ∀ U : Set domain, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ connection.toFun U :=
  PseudoRiemannianMetric.compatible_torsionFree_smooth metric.toPseudoRiemannianMetric connection
    connection_compatible connection_torsion

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
