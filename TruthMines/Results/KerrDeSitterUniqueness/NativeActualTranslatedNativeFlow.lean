/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedOpenMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSmoothInfiniteOpticalWitness
import Mathlib.Tactic

/-! The actual minimizing meridian, with its true common smooth
initial domain, produces a local minimum flow which is literally a
native exponential family of the actual optical metric. No global
time extension is claimed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Function Metric
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- The actual geometrically rigid local minimum flow, retaining the
native smooth connection, actual normal initial data and maximal
geodesic realization of the very same map. -/
structure ActualTranslatedCylinderNativeMinimumFlow {η Λ J a0 A:ℝ}
    (H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A) where
  D:CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type)
  hreg:∀U:Set Plane,IsOpen U→ContMDiffCovariantDerivativeOn Plane ∞ D.toFun U
  b_smooth:ContDiff ℝ ∞ (translatedCylinderGlobalOpticalLog H.minimum.v)
  compatible:(conformalRiemannianMetric (μ:=1) (by norm_num) (translatedCylinderGlobalOpticalLog H.minimum.v) b_smooth).Compatible D
  torsion_free:D.torsion=0
  Udom:Set ℝ
  U_open:IsOpen Udom
  U_compact:Icc (0:ℝ) 1⊆Udom
  U_subset:Udom⊆Ioo (-H.ε) (1+H.ε)
  β_smooth:ContDiffOn ℝ ∞ H.minimum.β Udom
  normal_smooth:ContDiffOn ℝ ∞ (opticalNormalVelocity 1 1 (translatedCylinderGlobalOpticalLog H.minimum.v) H.minimum.β) Udom
  δ:ℝ
  δ_pos:0<δ
  native_domain:Udom×ˢIoo (-δ) δ⊆geodesicFamilyDomain D hreg H.minimum.β
      (opticalNormalVelocity 1 1 (translatedCylinderGlobalOpticalLog H.minimum.v) H.minimum.β)
  native_smooth:ContDiffOn ℝ ∞
    (geodesicNormalFamily D hreg H.minimum.β (opticalNormalVelocity 1 1 (translatedCylinderGlobalOpticalLog H.minimum.v) H.minimum.β))
      (Udom×ˢIoo (-δ) δ)
  native_radial:∀z∈Udom×ˢIoo (-δ) δ,
    let n:=opticalNormalVelocity 1 1 (translatedCylinderGlobalOpticalLog H.minimum.v) H.minimum.β
    z.2∈geodesicTimeDomain D hreg (planeTangent (H.minimum.β z.1) (n z.1))∧
      geodesicNormalFamily D hreg H.minimum.β n z=maximalGeodesic D hreg (planeTangent (H.minimum.β z.1) (n z.1)) z.2
  local_flow:ActualTranslatedCylinderLocalMinimumFlow H.minimum
  same_map:local_flow.φ=geodesicNormalFamily D hreg H.minimum.β
    (opticalNormalVelocity 1 1 (translatedCylinderGlobalOpticalLog H.minimum.v) H.minimum.β)
  same_time:local_flow.δ=δ

theorem ActualTranslatedCylinderOpenMinimumMeridian.exists_native_minimum_flow
    {η Λ J a0 A δ₀:ℝ}(H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A)
    (hΛ:0<Λ)(hJ:J≠0)(hδ₀:0<δ₀)(hδπ:δ₀<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    Nonempty (ActualTranslatedCylinderNativeMinimumFlow H):=by
  let G:=H.minimum
  let b:=translatedCylinderGlobalOpticalLog G.v
  let n:=opticalNormalVelocity 1 1 b G.β
  let S:=Ioo (-H.ε) (1+H.ε)
  obtain ⟨bs,e0,_,_,germ⟩:=actualTranslatedCylinder_globalOpticalLog hΛ hJ hδ₀ hδπ hη hηπ ha0 G.member
  have eπ(x y:ℝ):b (x,2*Real.pi-y)=b (x,y):=
    polarFoldExtension_evenPi (translatedCylinderOpticalLog G.v) x y
  have So:IsOpen S:=isOpen_Ioo
  have Ssub:Icc (0:ℝ) 1⊆S:=fun s hs=>⟨by linarith [hs.1,H.ε_pos],by linarith [hs.2,H.ε_pos]⟩
  have hβI:MapsTo G.β (Ioo 0 1) ((univ:Set ℝ)×ˢIoo 0 Real.pi):=
    fun _ ht=>⟨mem_univ _,(G.β_principal ht).2⟩
  have hβ0:(G.β 0).2=0:=by rw [G.β_zero]
  have hβ1:(G.β 1).2=Real.pi:=by rw [G.β_one]
  obtain ⟨D,hr,U,δ,comp,tor,Uo,Usub,UJ,Bs,Ns,d0,dom,φSmooth,rad,fam,initial⟩:=
    exists_smooth_infiniteStrip_native_optical_family (b:=b) (σ:=1) bs e0 eπ So Ssub H.smooth G.β_regular
      hβI hβ0 hβ1 G.β_dx0 G.β_dy0 G.β_dx1 G.β_dy1 (by norm_num)
  let φ:=geodesicNormalFamily D hr G.β n
  have actualFam:InfiniteStripOpticalFamily (translatedCylinderOpticalLog G.v) G.β φ δ:=
    actualTranslatedCylinder_opticalFamily_of_global hΛ hJ hδ₀ hδπ hη hηπ ha0 G.member fam
  have image:MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) (translatedCylinderOrbitStrip η):=by
    intro z hz
    have hp:=(actualFam.closedImage hz).2
    exact ⟨mem_univ _,⟨by linarith [hp.1],by linarith [hp.2]⟩⟩
  have ini(s:ℝ)(hs:s∈Icc 0 1):
      planeD 1 φ (s,0)=opticalNormalVelocity 1 1 (translatedCylinderOpticalLog G.v) G.β s:=by
    rw [initial s hs]
    have p: G.β s∈infiniteAreaStrip:=⟨mem_univ _,(G.β_image hs).2⟩
    change opticalNormalVelocity 1 1 b G.β s=opticalNormalVelocity 1 1 (translatedCylinderOpticalLog G.v) G.β s
    have E:b (G.β s)=translatedCylinderOpticalLog G.v (G.β s):=(germ _ p).self_of_nhds
    unfold opticalNormalVelocity conformalAreaPair
    rw [E]
  obtain ⟨L,hLφ,hLδ⟩:=G.local_minimum_flow_of_family hΛ hJ hδ₀ hδπ hη hηπ ha0 actualFam image ini
  exact ⟨{
    D:=D,hreg:=hr,b_smooth:=bs,compatible:=comp,torsion_free:=tor,
    Udom:=U,U_open:=Uo,U_compact:=Usub,U_subset:=UJ,β_smooth:=Bs,normal_smooth:=Ns,
    δ:=δ,δ_pos:=d0,native_domain:=dom,native_smooth:=φSmooth,native_radial:=rad,
    local_flow:=L,same_map:=hLφ,same_time:=hLδ}⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
