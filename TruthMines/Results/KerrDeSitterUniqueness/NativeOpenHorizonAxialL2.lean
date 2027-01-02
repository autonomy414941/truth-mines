/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialMeasure3
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskAbsoluteL2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonLogAxial3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonDensity3Harnack
import Mathlib.Tactic

/-! # Uniform true three-dimensional L² bound for the open-horizon logarithmic radius

The actual local planar L¹ and Dirichlet-energy bounds imply a
planar square-integral bound, and actual circular Haar integration
transfers it to the three-dimensional radial lift. The constants
are independent of the background, side, and center away from the
polar axes. No pointwise lower bound or further window estimate is
assumed. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem horizonLogAxial3_center_eq (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)(z:E₃):
    horizonLogAxial3 S right (z+nativeOpenHorizonCenter3 c)=
      nativeOpenHorizonP S T right c (radialFlatPoint3 z):=by
  have proj0:radialProj (nativeOpenHorizonCenter3 c)=0:=by
    ext i
    fin_cases i <;> simp [nativeOpenHorizonCenter3,radialProj_zero,radialProj_one]
  have center2:nativeOpenHorizonCenter3 c 2=c:=rfl
  unfold horizonLogAxial3 horizonAxialLift3 lift3 horizonAxialProfile radialPoint
  rw [map_add,proj0,add_zero]
  unfold nativeOpenHorizonP nativeOpenHorizonPull radialFlatPoint3
  rw [nativeOpenHorizon_target_p_eq]
  change Real.log (S.V (horizonOrbit S right (‖radialProj z‖,z 2+c)))=
      Real.log (S.V (horizonOrbit S right (‖radialProj z‖,c+z 2)))
  rw [add_comm (z 2) c]

theorem nativeOpenHorizonP_measurable (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ):
    Measurable (nativeOpenHorizonP S T right c):=by
  unfold nativeOpenHorizonP nativeOpenHorizonPull
  rw [nativeOpenHorizon_target_p_eq]
  have K:Continuous (fun z:E₂=>(z 0,c+z 1)):=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.prodMk
      (continuous_const.add (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous)
  exact Real.measurable_log.comp ((V_smooth S).continuous.measurable.comp
    ((horizonOrbit_smooth S right).continuous.measurable.comp K.measurable))

theorem nativeHorizonAxial3_L2_le_planar (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ)
    {R:ℝ}(hR:0<R)(hI:IntegrableOn (fun z=> (nativeOpenHorizonP S T right c z)^2) (ball 0 R)):
    IntegrableOn (fun z=>(horizonLogAxial3 S right z)^2) (ball (nativeOpenHorizonCenter3 c) R) ∧
      (∫ z in ball (nativeOpenHorizonCenter3 c) R,(horizonLogAxial3 S right z)^2)≤
        2*Real.pi*R*(∫ z in ball (0:E₂) R,(nativeOpenHorizonP S T right c z)^2):=by
  let C:=nativeOpenHorizonCenter3 c
  let f:=fun z:E₃=>(horizonLogAxial3 S right z)^2
  let g:=fun z:E₂=>(nativeOpenHorizonP S T right c z)^2
  have gm:Measurable g:=(nativeOpenHorizonP_measurable S T right c).pow_const 2
  have fm:Measurable f:=(Real.measurable_log.comp (horizonAxialLift3_smooth S right).continuous.measurable).pow_const 2
  have hShift:(∫⁻ z in ball C R,ENNReal.ofReal (f z))=
      ∫⁻ z in ball (0:E₃) R,ENNReal.ofReal (g (radialFlatPoint3 z)):=by
    rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator measurableSet_ball]
    rw [←lintegral_add_right_eq_self ((ball C R).indicator (fun z=>ENNReal.ofReal (f z))) C]
    apply lintegral_congr
    intro z
    have he:z+C∈ball C R↔z∈ball (0:E₃) R:=by
      simp [mem_ball,dist_eq_norm]
    by_cases hz:z∈ball (0:E₃) R
    · rw [indicator_of_mem hz,indicator_of_mem (he.mpr hz)]
      unfold f g
      rw [horizonLogAxial3_center_eq S T right c z]
    · rw [indicator_of_notMem hz,indicator_of_notMem (fun h=>hz (he.mp h))]
  have B:=radialFlatPoint3_lintegral_le (ENNReal.measurable_ofReal.comp gm) hR
  change (∫⁻ z in ball (0:E₃) R,ENNReal.ofReal (g (radialFlatPoint3 z)))≤
    ENNReal.ofReal (2*Real.pi*R)*(∫⁻ z in ball (0:E₂) R,ENNReal.ofReal (g z)) at B
  have hgI:IntegrableOn g (ball (0:E₂) R):=hI
  have gn:∀ᵐ z ∂volume.restrict (ball (0:E₂) R),0≤g z:=Eventually.of_forall fun _=>sq_nonneg _
  rw [←hShift,←ofReal_integral_eq_lintegral_ofReal hgI gn,
    ←ENNReal.ofReal_mul (by positivity:0≤2*Real.pi*R)] at B
  have fn:∀ᵐ z ∂volume.restrict (ball C R),0≤f z:=Eventually.of_forall fun _=>sq_nonneg _
  have fi:IntegrableOn f (ball C R):=
    ⟨fm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal fn).2 (lt_of_le_of_lt B ENNReal.ofReal_lt_top)⟩
  refine ⟨fi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal fi fn] at B
  have hnn:0≤2*Real.pi*R*(∫ z in ball (0:E₂) R,g z):=
    mul_nonneg (by positivity) (integral_nonneg fun _=>sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp B

theorem nativeOpenHorizon_axial3_L2_uniform {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ R>0,∃ B≥0,∀ (S:Space)(T:GlobalTwist S)(right:Bool)(c:ℝ),
      S.Λ=Λ→T.J=J→c∈Icc δ (Real.pi-δ)→
      IntegrableOn (fun z=>(horizonLogAxial3 S right z)^2) (ball (nativeOpenHorizonCenter3 c) R) ∧
      (∫ z in ball (nativeOpenHorizonCenter3 c) R,(horizonLogAxial3 S right z)^2)≤B:=by
  obtain ⟨R,hR,M,hM,H⟩:=nativeOpenHorizon_disk_bounds_local hΛ hJ hδ hδ'
  refine ⟨R,hR,2*Real.pi*R*diskAbsoluteL2Constant (0:E₂) R M,?_,?_⟩
  · exact mul_nonneg (by positivity) (diskAbsoluteL2Constant_nonneg _ _ _)
  · intro S T right c hΛS hJT hc
    obtain ⟨hp,hq,hs,hi,hqi,hgi,hm,hqm,hg,hsmall⟩:=H S T right c hΛS hJT hc
    obtain ⟨hI,hL2⟩:=disk_absolute_L2_bound (0:E₂) hR hM hp hi hm hg
    obtain ⟨h3,hB⟩:=nativeHorizonAxial3_L2_le_planar S T right c hR hI
    exact ⟨h3,hB.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
