/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedSmoothMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedAreaAttainment
import Mathlib.Tactic

/-! The actual attained family minimum has a genuine smooth regular
meridian with its two original pole germs and exact intrinsic area
length. No flow or splitting conclusion is used here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The minimizing actual family member, with precisely the regular
meridian obtained from its weighted intrinsic isometry. -/
structure ActualTranslatedCylinderMinimumMeridian (η Λ J a0 A:ℝ) where
  v:Fin 4→E₂→ℝ
  member:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A
  D:ℝ
  D_pos:0<D
  D_lower:a0/(2*Real.pi)≤D
  D_infimum:D=actualTranslatedCylinderPoleInfimum η Λ J a0 A
  D_distance:translatedCylinderPoleDistance J v=D
  c:ℝ
  C:ℝ
  c_pos:0<c
  c_le_C:c≤C
  density_bounds:∀p∈infiniteAreaStrip,
    c*Real.sin p.2≤completionDensity (translatedCylinderComparisonFields J v) p∧
      completionDensity (translatedCylinderComparisonFields J v) p≤C*Real.sin p.2
  γ:ℝ→OrbitPlane
  γ_principal:MapsTo γ (Ioo 0 D) ((univ:Set ℝ)×ˢIoo 0 Real.pi)
  γ_isometric:∀s∈Ioo 0 D,∀t∈Ioo 0 D,
    finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (γ s) (γ t)=|s-t|
  γ_time:∀t∈Ioo 0 D,c*(1-Real.cos (γ t).2)≤t∧t≤C*(1-Real.cos (γ t).2)∧
    c*(1+Real.cos (γ t).2)≤D-t∧D-t≤C*(1+Real.cos (γ t).2)
  R:ℝ
  R_pos:0<R
  x₀:ℝ
  x₁:ℝ
  x₀_box:x₀∈Ioo (-R) R
  x₁_box:x₁∈Ioo (-R) R
  β:ℝ→OrbitPlane
  β_smooth:∀t∈Icc 0 1,ContDiffAt ℝ ∞ β t
  β_zero:β 0=(x₀,0)
  β_one:β 1=(x₁,Real.pi)
  β_image:MapsTo β (Icc 0 1) (Ioo (-R) R×ˢIcc 0 Real.pi)
  β_principal:MapsTo β (Ioo 0 1) (Ioo (-R) R×ˢIoo 0 Real.pi)
  β_regular:∀t∈Icc 0 1,deriv β t≠0
  β_dx0:(deriv β 0).1=0
  β_dy0:0<(deriv β 0).2
  β_dx1:(deriv β 1).1=0
  β_dy1:0<(deriv β 1).2
  β_covers:∀s∈Ioo 0 D,∃t∈Ioo 0 1,β t=γ s
  β_reparam:∀t∈Ioo 0 1,β t=γ ((Real.sqrt D*Real.sin ((Real.pi/2)*t))^2)
  β_length:(∫t in (0:ℝ)..1,areaSpeed 1 (translatedCylinderComparisonFields J v) (β t) (deriv β t))=D

/-- The genuine family minimum is attained by a regular smooth
meridian, of area length equal to the actual infimum. -/
theorem actualTranslatedCylinderLimitFamily_minimum_meridian
    {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0<a0)
    (hFamily:(ActualTranslatedCylinderLimitFamily η Λ J a0 A).Nonempty):
    Nonempty (ActualTranslatedCylinderMinimumMeridian η Λ J a0 A):=by
  obtain ⟨v,hv,c,hc,C,hC,γ,hLower,hDensity,hDlo,_hDhi,hPole,_hLip,hTime,hIsom⟩:=
    actualTranslatedCylinderLimitFamily_infimum_attained hΛ hJ hδ hδπ hη hηπ ha0 hFamily
  let D:=actualTranslatedCylinderPoleInfimum η Λ J a0 A
  have hD:0<D:=(by positivity:0<2*c).trans_le hDlo
  have hCpos:0<C:=hc.trans_le hC
  let F:=translatedCylinderComparisonFields J v
  obtain ⟨hγ,hIso,hTime'⟩:=areaElapsedCurve_actual hD F γ hTime hIsom
  obtain ⟨R,hR,x₀,x₁,β,hx₀,hx₁,hSmooth,hβ0,hβ1,hImage,hPrincipal,hRegular,
    hdx0,hdy0,hdx1,hdy1,hCover,hReparam,hLen⟩:=
    actualTranslatedCylinder_family_isometric_smooth_meridian hΛ hJ hδ hδπ hη hηπ ha0.le
      hc hCpos hD hv γ (fun p hp=>(hDensity p hp).1) (fun p hp=>(hDensity p hp).2) hTime hIsom
  exact ⟨{
    v:=v,member:=hv,D:=D,D_pos:=hD,D_lower:=hLower,D_infimum:=rfl,D_distance:=hPole,
    c:=c,C:=C,c_pos:=hc,c_le_C:=hC,density_bounds:=hDensity,
    γ:=areaElapsedCurve γ D,γ_principal:=hγ,γ_isometric:=hIso,γ_time:=hTime',
    R:=R,R_pos:=hR,x₀:=x₀,x₁:=x₁,x₀_box:=hx₀,x₁_box:=hx₁,β:=β,
    β_smooth:=hSmooth,β_zero:=hβ0,β_one:=hβ1,β_image:=hImage,β_principal:=hPrincipal,
    β_regular:=hRegular,β_dx0:=hdx0,β_dy0:=hdy0,β_dx1:=hdx1,β_dy1:=hdy1,
    β_covers:=hCover,β_reparam:=hReparam,β_length:=hLen}⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
