/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualCompleteTransverseProduct
public import TruthMines.Results.KerrDeSitterUniqueness.NativeSplitScalarSubstaticTransport
import Mathlib.Tactic

/-! The actual smooth transverse profiles, with their pole values
and signed jump, on the same complete spatial product. Each
canonical coefficient agrees with its literal pulled-back field
on the open product. No ordinary differential equation is assumed
or concluded here. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

variable {η Λ J a0 A:ℝ}{H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A}
variable (N:ActualTranslatedCylinderNativeMinimumFlow H)
local notation "R₂" => H.minimum.splitR2
local notation "Φ" => N.completeSpatialMap
local notation "u" => N.completeLapse
local notation "g" => H.minimum.transverseSplitMetric
local notation "U" => (transversePackedPull N.completeSpatialMap (H.minimum.v 0))
local notation "V" => (transversePackedPull N.completeSpatialMap (translatedCylinderAxial H.minimum.v))
local notation "Yphys" => (transversePackedPull N.completeSpatialMap (translatedCylinderTwist J H.minimum.v))
local notation "ρ" => (transversePackedPull N.completeSpatialMap (translatedCylinderRho H.minimum.v))
local notation "P" => (transversePackedPull N.completeSpatialMap (translatedCylinderP H.minimum.v))
local notation "Q" => (transversePackedPull N.completeSpatialMap (translatedCylinderQ H.minimum.v))
local notation "O" => (Set.prod (Ioo (-1:ℝ) 1) (univ:Set ℝ))
local notation "K" => (Icc (-1:ℝ) 1)

/-- Real smooth extensions of the true meridian profiles, retaining
the exact complete immersed product and the original physical
fields. The classifier twist is the negative of the physical
twist throughout the admitted open product. -/
structure ActualCompleteSplitProfiles where
  α:ℝ→ℝ
  f:ℝ→ℝ
  Y:ℝ→ℝ
  chart:H.minimum.TransverseSplitChartData univ Φ u
  u_smooth:ContDiff ℝ ∞ u
  u_positive:∀x:ℝ,0<u x
  α_actual:EqOn α H.minimum.splitAlpha K
  f_actual:EqOn f H.minimum.splitF K
  Y_actual:EqOn Y H.minimum.splitY K
  smooth:∀z∈K,ContDiffAt ℝ ∞ α z∧ContDiffAt ℝ ∞ f z∧ContDiffAt ℝ ∞ Y z
  α_positive:∀z∈K,0<α z
  f_positive:∀z∈Ioo (-1:ℝ) 1,0<f z
  f_north:f (-1)=0
  f_south:f 1=0
  f_north_slope:deriv f (-1)=2
  f_south_slope:deriv f 1= -2
  Y_jump:Y 1-Y (-1)= -8*J
  metric:EqOn g (fun p=>Matrix.diagonal ![R₂/f p.1,(α p.1)^2]) O
  lapse:EqOn U (fun p=>α p.1*u p.2) O
  axial:EqOn V (fun p=>Real.sqrt (R₂*f p.1)) O
  twist:EqOn Yphys (fun p=>-Y p.1) O
  density:EqOn ρ (fun p=>U p*V p) O
  log_axial:EqOn P (fun p=>Real.log (V p)) O

theorem ActualTranslatedCylinderNativeMinimumFlow.actual_complete_split_profiles
    {δ₀:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    Nonempty (ActualCompleteSplitProfiles N):=by
  obtain ⟨us,up,C⟩:=N.complete_transverse_product hΛ hJ hδ₀ hδπ hη hηπ ha0
  obtain ⟨α,f,Y,ha,hf,hy,smooth,apos,f0,f1,df0,df1,jump⟩:=
    H.minimum.split_profiles_smooth_extensions hΛ hJ hδ₀ hδπ hη hηπ ha0
  refine ⟨{
    α:=α,f:=f,Y:=Y,chart:=C,u_smooth:=us,u_positive:=up,
    α_actual:=ha,f_actual:=hf,Y_actual:=hy,smooth:=smooth,α_positive:=apos
    f_positive:=fun z hz=>by rw [hf (Ioo_subset_Icc_self hz)];exact H.minimum.splitF_pos hz
    f_north:=f0,f_south:=f1,f_north_slope:=df0,f_south_slope:=df1,Y_jump:=jump
    metric:=?_,lapse:=?_,axial:=?_,twist:=?_
    density:=fun _ _=>rfl,log_axial:=fun _ _=>rfl}⟩
  · intro p hp
    have hK:p.1∈Icc (-1:ℝ) 1:=Ioo_subset_Icc_self hp.1
    change H.minimum.transverseSplitMetric p=Matrix.diagonal ![R₂/f p.1,(α p.1)^2]
    rw [ha hK,hf hK]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ActualTranslatedCylinderMinimumMeridian.transverseSplitMetric,
      TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative.sym2,Matrix.diagonal]
  · intro p hp
    change U p=α p.1*u p.2
    rw [ha (Ioo_subset_Icc_self hp.1)]
    exact C.lapse p hp
  · intro p hp
    change V p=Real.sqrt (R₂*f p.1)
    have pos:0<V p:=(C.scalar_substatic_transport hη ha0 hp).1.2.1
    rw [hf (Ioo_subset_Icc_self hp.1),←C.axial_sq p hp]
    rw [Real.sqrt_sq_eq_abs]
    change V p=|V p|
    rw [abs_of_pos pos]
  · intro p hp
    change Yphys p= -Y p.1
    rw [hy (Ioo_subset_Icc_self hp.1)]
    exact neg_eq_iff_eq_neg.mp (C.twist p hp)

/-- The exact covariant equations of these actual pulled-back
fields, including the lapse identity derived from the native
scalar equations. -/
theorem ActualCompleteSplitProfiles.equations (D:ActualCompleteSplitProfiles N)
    (hη:0<η)(ha0:0≤a0){p:OrbitPlane}(hp:p∈O):
    let B₂:=splitCoordinateTwistSq g V Yphys p
    (0<U p∧0<V p∧0<ρ p)∧
    splitCoordinateTrace g ρ p= -2*Λ*ρ p∧
    splitCoordinateTrace g P p= -splitCoordinateDot g ρ P p/ρ p-2*B₂-Λ∧
    splitCoordinateTrace g Q p= -splitCoordinateDot g P P p-B₂-Λ∧
    splitCoordinateTrace g Yphys p= -splitCoordinateDot g ρ Yphys p/ρ p+4*splitCoordinateDot g P Yphys p∧
    splitCoordinateLapseRatio g U V p=2*B₂-Λ∧
    (∀i j:OrbitSlot,splitCoordinateSubstaticBase g U V p i j=
      2*splitCoordinateTwistB V Yphys p i*splitCoordinateTwistB V Yphys p j)∧
    splitCoordinateSubstaticAngular g U V p=4*B₂:=
  D.chart.scalar_substatic_transport hη ha0 hp

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
