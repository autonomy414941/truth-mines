/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualGlobalOpticalLog
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInfiniteAreaStripOpenMeridian
import Mathlib.Tactic

/-! A genuine common smooth initial interval for the same attained
family member and same elapsed-time isometry. The signed exterior
branches are the true axis inverse graphs, not an arbitrary extension. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual attained meridian with a common open smooth domain
containing both poles and the full compact arc. -/
structure ActualTranslatedCylinderOpenMinimumMeridian (η Λ J a0 A:ℝ) where
  minimum:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A
  ε:ℝ
  ε_pos:0<ε
  smooth:ContDiffOn ℝ ∞ minimum.β (Ioo (-ε) (1+ε))

theorem ActualTranslatedCylinderMinimumMeridian.exists_open_meridian
    {η Λ J a0 A δ:ℝ}(G:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A)
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    ∃H:ActualTranslatedCylinderOpenMinimumMeridian η Λ J a0 A,
      H.minimum.v=G.v∧H.minimum.D=G.D∧H.minimum.γ=G.γ:=by
  let v:=G.v
  let F:=translatedCylinderComparisonFields J v
  obtain ⟨_,hr,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 G.member
  have hs:=G.member.1
  have hf:=G.member.2.1
  obtain ⟨As,Ae0,Aeπ,Apos,_,Afactor⟩:=translatedCylinder_globalAreaFactor (J:=J) hη hηπ hs hf hr
  let Af:=polarFoldExtension (translatedCylinderAreaFactor v)
  obtain ⟨_,_,_,_,_,hk⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ hs hf hr
  have axisPos(x:ℝ):0<Af (x,0)∧0<Af (x,Real.pi):=
    ⟨Apos _ ⟨mem_univ _,⟨le_rfl,Real.pi_pos.le⟩⟩,Apos _ ⟨mem_univ _,⟨Real.pi_pos.le,le_rfl⟩⟩⟩
  have eπ(x y:ℝ):Af (x,Real.pi-y)=Af (x,Real.pi+y):=by
    have E:=Aeπ x (Real.pi+y)
    rw [show 2*Real.pi-(Real.pi+y)=Real.pi-y by ring] at E
    exact E
  have hF:ContinuousOn (completionDensity F) infiniteAreaStrip:=by
    apply (((Real.contDiff_sin.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : OrbitPlane→ℝ))).mul As).continuous.continuousOn).congr
    exact Afactor
  obtain ⟨B,hB,HB⟩:=fixedSpin_translatedLimit_weight_derivative_bound (A:=A) hΛ hJ hδ hδπ hη
  obtain ⟨_,_,Q,hQ⟩:=G.member
  have hb:=HB Q.S Q.T Q.c Q.cosmological Q.spin Q.left_ceiling Q.right_ceiling
    Q.left_escape Q.right_escape v hs hQ
  obtain ⟨R,hR,ε,hε,x₀,x₁,β,hx₀,hx₁,hOpen,hSmooth,hβ0,hβ1,hImage,hPrincipal,hRegular,
    hdx0,hdy0,hdx1,hdy1,hCover,hReparam,hLen⟩:=
    infiniteAreaStrip_isometric_smooth_meridian_open G.c_pos (G.c_pos.trans_le G.c_le_C) hB G.D_pos F Af
      As Ae0 eπ axisPos Afactor hF (fun p hp=>(G.density_bounds p hp).1) (fun p hp=>(G.density_bounds p hp).2)
      (fun q hq=>hb q ⟨hq.1,Ioo_subset_Icc_self hq.2⟩) hk G.γ G.γ_principal G.γ_isometric G.γ_time
  let G':ActualTranslatedCylinderMinimumMeridian η Λ J a0 A:=
    {G with
      R:=R,R_pos:=hR,x₀:=x₀,x₁:=x₁,x₀_box:=hx₀,x₁_box:=hx₁,β:=β,
      β_smooth:=hSmooth,β_zero:=hβ0,β_one:=hβ1,β_image:=hImage,β_principal:=hPrincipal,
      β_regular:=hRegular,β_dx0:=hdx0,β_dy0:=hdy0,β_dx1:=hdx1,β_dy1:=hdy1,
      β_covers:=hCover,β_reparam:=hReparam,β_length:=hLen}
  exact ⟨{minimum:=G',ε:=ε,ε_pos:=hε,smooth:=hOpen},rfl,rfl,rfl⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
