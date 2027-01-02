/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedLocalProduct
import Mathlib.Tactic

/-! The actual optical logarithm admits its genuine reflected smooth
representative on the full plane. A native optical family for that
representative is a family for the original signed fields by equality
of local germs. No completeness is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def translatedCylinderGlobalOpticalLog (v:Fin 4→E₂→ℝ):OrbitPlane→ℝ:=
  polarFoldExtension (translatedCylinderOpticalLog v)

/-- Global smooth optical logarithm determined by the same actual
principal data, agreeing with the original on its signed strip and
as an actual neighborhood germ at every closed principal point. -/
theorem actualTranslatedCylinder_globalOpticalLog {η Λ J a0 A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {v:Fin 4→E₂→ℝ}(hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A):
    let b:=translatedCylinderGlobalOpticalLog v
    ContDiff ℝ ∞ b∧(∀x y,b (x,-y)=b (x,y))∧
      (∀x y,b (x,Real.pi-y)=b (x,Real.pi+y))∧
      EqOn b (translatedCylinderOpticalLog v) (translatedCylinderOrbitStrip η)∧
      ∀p∈infiniteAreaStrip,b=ᶠ[𝓝 p] translatedCylinderOpticalLog v:=by
  intro b
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 hv
  obtain ⟨_,_,_,bs,be,_⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ hv.1 hv.2.1 hr
  have Eq:=polarFoldExtension_signed_agreement hη hηπ (translatedCylinderOpticalLog v) be
  refine ⟨polarFoldExtension_smooth hη hηπ _ bs be,polarFoldExtension_even0 _,?_,Eq,?_⟩
  · intro x y
    have H:=polarFoldExtension_evenPi (translatedCylinderOpticalLog v) x (Real.pi+y)
    rw [show 2*Real.pi-(Real.pi+y)=Real.pi-y by ring] at H
    exact H
  · intro p hp
    have pO:p∈translatedCylinderOrbitStrip η:=
      ⟨mem_univ _,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
    have H:∀ᶠ q in 𝓝 p,q∈translatedCylinderOrbitStrip η:=
      (show IsOpen (translatedCylinderOrbitStrip η) from isOpen_univ.prod isOpen_Ioo).mem_nhds pO
    exact H.mono (fun q hq=>Eq hq)

/-- Transport the same literal optical family only through true
local equality of the optical logarithms on its closed image. -/
theorem infiniteStripOpticalFamily_of_principal_germs {b b':OrbitPlane→ℝ}{β:ℝ→OrbitPlane}
    {φ:OrbitPlane→OrbitPlane}{δ:ℝ}(F:InfiniteStripOpticalFamily b β φ δ)
    (hEq:∀p∈infiniteAreaStrip,b=ᶠ[𝓝 p] b'):
    InfiniteStripOpticalFamily b' β φ δ:=by
  refine ⟨F.time_pos,F.regular,F.closedImage,F.interiorImage,F.axisEndpoints,F.tangent_nonzero,F.initial,?_,?_,?_⟩
  · intro z hz
    have H:=F.unit z hz
    unfold conformalAreaPair at H ⊢
    rw [(hEq _ (F.closedImage hz)).self_of_nhds] at H
    exact H
  · intro z hz
    have H:=F.orth z hz
    unfold conformalAreaPair at H ⊢
    rw [(hEq _ (F.closedImage hz)).self_of_nhds] at H
    exact H
  · intro z hz
    exact (F.acceleration z hz).trans (conformal_acceleration_congr (hEq _ (F.closedImage hz)) _ _)

/-- A native family for the global optical representative is a local
family for the true original optical fields, with the same map. -/
theorem actualTranslatedCylinder_opticalFamily_of_global {η Λ J a0 A δ ε:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {v:Fin 4→E₂→ℝ}(hv:v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A)
    {β:ℝ→OrbitPlane}{φ:OrbitPlane→OrbitPlane}
    (F:InfiniteStripOpticalFamily (translatedCylinderGlobalOpticalLog v) β φ ε):
    InfiniteStripOpticalFamily (translatedCylinderOpticalLog v) β φ ε:=
  infiniteStripOpticalFamily_of_principal_germs F
    (actualTranslatedCylinder_globalOpticalLog hΛ hJ hδ hδπ hη hηπ ha0 hv).2.2.2.2

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
