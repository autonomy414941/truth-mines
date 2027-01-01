/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLiftCalculus
public import TruthMines.Core.Probability.VonMisesFisher.CircleSphere
import Mathlib.Tactic

/-! # Exact spherical averaging of the four-dimensional Newton kernel

The sphere is the genuine Euclidean two-sphere in the three radial
coordinates; the factor r² is the physical polar source Jacobian.
The canonical latitude marginal and orthogonal action yield the
closed logarithmic kernel away from the planar diagonal. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.SphericalRotationalAverage
open TruthMines.Core.Probability.VonMisesFisher

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- Source-Jacobian-weighted angular average of the true four-dimensional
Newton kernel, with meridional separation b. -/
def newtonSphere (a:E₃)(r b:ℝ):ℝ:=
  r^2 * ∫ w:UnitSphere 3, (‖a-r • (w:E₃)‖^2+b^2)⁻¹ ∂surfaceMeasure 3

def newtonPlanarSq (t r b:ℝ):ℝ:=(t-r)^2+b^2

theorem newtonSphere_nonneg (a:E₃)(r b:ℝ):0≤newtonSphere a r b:=
  mul_nonneg (sq_nonneg _) (integral_nonneg fun _=>inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private theorem newtonUnitSphere_norm (w:UnitSphere 3):‖(w:E₃)‖=1:=by
  simpa only [mem_sphere,dist_zero_right] using w.property

private theorem newtonSurfaceMass :
    (surfaceMeasure 3).real univ=4*Real.pi:=by
  rw [Measure.toSphere_real_apply_univ,Measure.real_def,EuclideanSpace.volume_ball_fin_three]
  norm_num [ENNReal.toReal_ofReal,show 0≤Real.pi*4/3 by positivity]
  ring

private theorem newtonSurface_normalized (f:UnitSphere 3→ℝ):
    (∫ w,f w ∂surfaceMeasure 3)=4*Real.pi*(∫ w,f w ∂uniformSphere E₃):=by
  let σ:=surfaceMeasure 3
  have hσ:σ univ≠0:=fun h=>(volume:Measure E₃).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  have he:σ=(σ univ) • uniformSphere E₃:=by
    rw [uniformSphere,smul_smul,ENNReal.mul_inv_cancel hσ (measure_ne_top _ _),one_smul]
  calc
    _=(∫ w,f w ∂σ):=rfl
    _=(σ univ).toReal*(∫ w,f w ∂uniformSphere E₃):=by
      conv_lhs => rw [he,integral_smul_measure,smul_eq_mul]
    _=_:=by rw [←Measure.real_def]; exact congrArg (fun q=>q*(∫ w,f w ∂uniformSphere E₃)) newtonSurfaceMass

theorem newtonSphere_zero (r b:ℝ):newtonSphere 0 r b=4*Real.pi*r^2/(r^2+b^2):=by
  unfold newtonSphere
  have E(w:UnitSphere 3):‖(0:E₃)-r•(w:E₃)‖^2=r^2:=by
    rw [zero_sub,norm_neg,norm_smul,newtonUnitSphere_norm w,mul_one,Real.norm_eq_abs,sq_abs]
  simp_rw [E]
  rw [integral_const,smul_eq_mul,newtonSurfaceMass]
  ring

theorem newtonSphere_rotate (a:E₃)(r b:ℝ)(U:E₃≃ₗᵢ[ℝ]E₃):
    newtonSphere (U a) r b=newtonSphere a r b:=by
  unfold newtonSphere
  congr 1
  let f:=fun w:UnitSphere 3=>(‖U a-r•(w:E₃)‖^2+b^2)⁻¹
  have H: (∫ w,f (sphereEquiv U w) ∂surfaceMeasure 3)=∫ w,f w ∂surfaceMeasure 3:=
    (measurePreserving_sphereEquiv U).integral_comp (sphereEquiv U).measurableEmbedding f
  rw [←H]
  apply integral_congr_ae
  filter_upwards with w
  change (‖U a-r•U (w:E₃)‖^2+b^2)⁻¹=(‖a-r•(w:E₃)‖^2+b^2)⁻¹
  rw [←map_smul,←map_sub,U.norm_map]

private theorem newtonSphere_axis_eq (t r b:ℝ)(w:UnitSphere 3):
    ‖t • basisFirst 2-r • (w:E₃)‖^2+b^2=
      newtonPlanarSq t r b+2*t*r*(1-(w:E₃) 0):=by
  rw [norm_sub_sq_real,norm_smul,norm_smul,norm_basisFirst,newtonUnitSphere_norm w,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    real_inner_smul_left,real_inner_smul_right,inner_basisFirst]
  unfold newtonPlanarSq
  ring

private theorem newton_latitude_integral {t r D:ℝ}(ht:0<t)(hr:0<r)(hD:0<D):
    (∫ θ in 0..Real.pi,Real.sin θ*(D+2*t*r*(1-Real.cos θ))⁻¹)=
      Real.log (1+4*t*r/D)/(2*t*r):=by
  let B:=fun θ:ℝ=>D+2*t*r*(1-Real.cos θ)
  have Bpos(θ:ℝ):0<B θ:=add_pos_of_pos_of_nonneg hD
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ)))
  have Bc:Continuous B:=by fun_prop
  have dB(θ:ℝ):HasDerivAt B (2*t*r*Real.sin θ) θ:=by
    unfold B
    convert ((hasDerivAt_const θ D).add (((Real.hasDerivAt_cos θ).const_sub 1).const_mul (2*t*r))) using 1
    ring
  have dF(θ:ℝ):HasDerivAt (fun s=>Real.log (B s)/(2*t*r))
      (Real.sin θ*(B θ)⁻¹) θ:=by
    convert (((Real.hasDerivAt_log (Bpos θ).ne').comp θ (dB θ)).div_const (2*t*r)) using 1
    · rfl
    · field_simp [(Bpos θ).ne',ht.ne',hr.ne']
  have hc:Continuous (fun θ=>Real.sin θ*(B θ)⁻¹):=
    Real.continuous_sin.mul (Bc.inv₀ fun θ=>(Bpos θ).ne')
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _=>dF θ) (hc.intervalIntegrable 0 Real.pi)
  change _=Real.log (1+4*t*r/D)/(2*t*r)
  rw [H]
  have eπ:B Real.pi=D+4*t*r:=by simp [B];ring
  have e0:B 0=D:=by simp [B]
  rw [eπ,e0,←sub_div,←Real.log_div (by positivity : D+4*t*r≠0) hD.ne']
  congr 2
  field_simp

private theorem newtonSphere_axis {t r b:ℝ}(ht:0<t)(hr:0<r)
    (hD:0<newtonPlanarSq t r b):
    newtonSphere (t•basisFirst 2) r b=
      (Real.pi*r/t)*Real.log (1+4*t*r/newtonPlanarSq t r b):=by
  let D:=newtonPlanarSq t r b
  let f:=fun θ:ℝ=>(D+2*t*r*(1-Real.cos θ))⁻¹
  have hB(θ:ℝ):0<D+2*t*r*(1-Real.cos θ):=add_pos_of_pos_of_nonneg hD
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ)))
  have hf:Continuous f:=(show Continuous (fun θ:ℝ=>D+2*t*r*(1-Real.cos θ)) by fun_prop).inv₀
    (fun θ=>(hB θ).ne')
  unfold newtonSphere
  rw [newtonSurface_normalized]
  have E(w:UnitSphere 3):(‖t•basisFirst 2-r•(w:E₃)‖^2+b^2)⁻¹=f (sphereLatitude 1 w):=by
    rw [newtonSphere_axis_eq]
    have hw:=abs_le.mp ((abs_coord_le_norm (w:E₃) 0).trans_eq (newtonUnitSphere_norm w))
    simp only [f,sphereLatitude,Real.cos_arccos hw.1 hw.2,D]
  simp_rw [E]
  rw [←integral_map (continuous_sphereLatitude 1).measurable.aemeasurable hf.aestronglyMeasurable,
    map_sphereLatitude_uniformSphere,integral_uniformLatitude,wallisIntegral_one]
  simp only [pow_one,f]
  rw [newton_latitude_integral ht hr hD]
  field_simp [ht.ne',hr.ne']
  ring

/-- Exact averaged true spherical kernel for positive target and source
radii, outside the single projected diagonal. -/
theorem newtonSphere_eq_log {a:E₃}{r b:ℝ}(ha:a≠0)(hr:0<r)
    (hD:0<newtonPlanarSq ‖a‖ r b):
    newtonSphere a r b=(Real.pi*r/‖a‖)*Real.log (1+4*‖a‖*r/newtonPlanarSq ‖a‖ r b):=by
  have ht:0<‖a‖:=norm_pos_iff.mpr ha
  let u:=‖a‖⁻¹•a
  have hu:‖u‖=1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_cancel₀ ht.ne']
  obtain ⟨U,hU⟩:=exists_linearIsometryEquiv_unit_to_unit hu (norm_basisFirst 2)
  have H:U a=‖a‖•basisFirst 2:=by
    calc
      _=U (‖a‖•u):=by congr 1; simp [u,smul_smul,mul_inv_cancel₀ ht.ne']
      _=_:=by rw [map_smul,hU]
  rw [←newtonSphere_rotate a r b U,H]
  exact newtonSphere_axis ht hr hD

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
