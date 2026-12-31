/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLapseNormalFlowPointwise
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalProfileExtension
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalRectangularStrip
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalStripLength
import all TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalRectangularStrip
import Mathlib.Tactic

/-! # The actual compact lapse-normal family in the native spatial slice

The optical metric on the base is U⁻² times the spatial horizontal
metric. Its unit affine normal geodesics are precisely the lapse-normal
variation in the original slice. Use the existing compact exponential
and reflected-axis invariance results to construct a genuine short family.
-/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

local notation "D" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc (0:ℝ) Real.pi))

/-- The actual compact optical family. The differential conditions are
those of the true affine geodesic of the optical metric, and are
constructed by the existence theorem, not free data in the application. -/
structure LapseNormalFamily (S : Space) (β : ℝ→OrbitPlane)
    (φ : OrbitPlane→OrbitPlane) (δ : ℝ) : Prop where
  time_pos : 0<δ
  regular : ∀ z∈Icc 0 1 ×ˢ Ioo (-δ) δ, ContDiffAt ℝ 3 φ z
  closedImage : MapsTo φ (Icc 0 1 ×ˢ Ioo (-δ) δ) D
  interiorImage : MapsTo φ (Ioo 0 1 ×ˢ Ioo (-δ) δ) Exterior
  tangent_nonzero : ∀ z∈Icc 0 1 ×ˢ Ioo (-δ) δ, planeD 0 φ z≠0
  initial : ∀ s∈Icc 0 1, φ (s,0)=β s ∧ planeD 0 φ (s,0)=deriv β s
  unit : ∀ z∈Icc 0 1 ×ˢ Ioo (-δ) δ,
    conformalAreaPair S.μ (fun q=>S.a q-Real.log (S.U q))
      (φ z) (planeD 1 φ z) (planeD 1 φ z)=1
  orth : ∀ z∈Icc 0 1 ×ˢ Ioo (-δ) δ,
    conformalAreaPair S.μ (fun q=>S.a q-Real.log (S.U q))
      (φ z) (planeD 0 φ z) (planeD 1 φ z)=0
  acceleration : ∀ z∈Icc 0 1 ×ˢ Ioo (-δ) δ,
    planeD 1 (planeD 1 φ) z=conformalAcceleration S.μ (fun q=>S.a q-Real.log (S.U q))
      (φ z) (planeD 1 φ z)

private theorem native_lapse_optical_extension (S : Space) (W : GlobalTwist S)
    {β : ℝ→OrbitPlane} (hβ : ContinuousOn β (Icc 0 1))
    (hbx : ∀ t∈Icc 0 1,(β t).1∈Ioo (0:ℝ) Real.pi) :
    ∃ (b : OrbitPlane→ℝ) (O : Set OrbitPlane), ContDiff ℝ ∞ b ∧ IsOpen O ∧
      MapsTo β (Icc 0 1) O ∧ O⊆Ioo (0:ℝ) Real.pi ×ˢ (univ:Set ℝ) ∧
      (∀ p∈O,b p=S.a p-Real.log (S.U p)) ∧
      (∀ x y,b (x,-y)=b (x,y)) ∧ (∀ x y,b (x,2*Real.pi-y)=b (x,y)) := by
  obtain ⟨b,O,bs,Oo,im,sub,eq,h0,hπ,_⟩ :=
    compact_optical_profile_extension (F:=comparisonFields S W) S.u₀_smooth S.a_smooth
      (fun _=>rfl) rfl (uProfile_pos S)
      (fun x y=>(S.u₀_reflected x y).2.2.1) (fun x y=>(S.a_reflected x y).2.2.1)
      (fun x y=>(S.u₀_reflected x y).2.2.2) (fun x y=>(S.a_reflected x y).2.2.2)
      (fun _ hp=>V_pos S hp) hβ hbx
  exact ⟨b,O,bs,Oo,im,sub,eq,h0,hπ⟩

private theorem lapseFamily_from_optical (S : Space) {β : ℝ→OrbitPlane} {φ : OrbitPlane→OrbitPlane}
    {b : OrbitPlane→ℝ} {O : Set OrbitPlane} {J : Set ℝ} {δ ε : ℝ}
    (d0 : 0<δ) (dε : δ≤ε) (Jo : IsOpen J) (Jsub : Icc (0:ℝ) 1⊆J)
    (Oo : IsOpen O) (be : ∀ p∈O,b p=S.a p-Real.log (S.U p))
    (reg : ContDiffOn ℝ 3 φ (J×ˢIoo (-ε) ε))
    (im : MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) O)
    (closed : MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) D)
    (inner : MapsTo φ (Ioo 0 1×ˢIoo (-δ) δ) Exterior)
    (nz : ∀ z∈Icc 0 1×ˢIoo (-δ) δ, planeD 0 φ z≠0)
    (init : ∀ s∈Icc 0 1,φ (s,0)=β s ∧ planeD 0 φ (s,0)=deriv β s)
    (nat : ∀ z∈J×ˢIoo (-ε) ε,planeD 1 (planeD 1 φ) z=
       conformalAcceleration S.μ b (φ z) (planeD 1 φ z) ∧
       conformalAreaPair S.μ b (φ z) (planeD 1 φ z) (planeD 1 φ z)=1 ∧
       conformalAreaPair S.μ b (φ z) (planeD 0 φ z) (planeD 1 φ z)=0) :
    LapseNormalFamily S β φ δ := by
  have sub : Icc (0:ℝ) 1×ˢIoo (-δ) δ ⊆ J×ˢIoo (-ε) ε := fun z hz=>
    ⟨Jsub hz.1,⟨(neg_le_neg dε).trans_lt hz.2.1,hz.2.2.trans_le dε⟩⟩
  refine ⟨d0,fun z hz=>reg.contDiffAt ((Jo.prod isOpen_Ioo).mem_nhds (sub hz)),
    closed,inner,nz,init,?_,?_,?_⟩
  · intro z hz
    have U := (nat z (sub hz)).2.1
    change conformalAreaPair S.μ (fun q=>S.a q-Real.log (S.U q)) (φ z) _ _=1
    unfold conformalAreaPair at U ⊢
    dsimp only
    rw [←be _ (im hz)]
    exact U
  · intro z hz
    have U := (nat z (sub hz)).2.2
    unfold conformalAreaPair at U ⊢
    dsimp only
    rw [←be _ (im hz)]
    exact U
  · intro z hz
    have eq : b=ᶠ[𝓝 (φ z)] fun q=>S.a q-Real.log (S.U q) :=
      (show ∀ᶠ p in 𝓝 (φ z), p∈O from Oo.mem_nhds (im hz)).mono fun p hp=>be p hp
    exact (nat z (sub hz)).1.trans (conformal_acceleration_congr eq _ _)

/-- Existence of a genuine common normal flow of a compact regular
interior meridian, for either initial normal orientation. -/
theorem exists_lapseNormalFamily_interior (S : Space) (W : GlobalTwist S)
    {β : ℝ→OrbitPlane} {sign : ℝ} (hsign : sign^2=1)
    (hβ : ∀ s∈Icc 0 1,ContDiffAt ℝ ∞ β s)
    (nz : ∀ s∈Icc 0 1,deriv β s≠0)
    (himg : MapsTo β (Icc 0 1) Exterior) :
    ∃ δ φ, LapseNormalFamily S β φ δ ∧
      MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) Exterior := by
  obtain ⟨b,O,bs,Oo,Oim,Osub,be,b0,bπ⟩ :=
    native_lapse_optical_extension S W
      (fun s hs=>(hβ s hs).continuousAt.continuousWithinAt) (fun s hs=>(himg hs).1)
  obtain ⟨J,ε,φ,Jo,Jsub,ε0,reg,init,native⟩ :=
    true_compact_optical_family S.μ_pos.ne' hsign bs hβ nz
  let W0:=J×ˢIoo (-ε) ε
  let V:=W0∩φ⁻¹' (O∩Exterior)
  let V' := V∩{z:OrbitPlane|planeD 0 φ z≠0}
  have Wo : IsOpen W0 := Jo.prod isOpen_Ioo
  have Vo : IsOpen V := reg.continuousOn.isOpen_inter_preimage Wo
    (Oo.inter (isOpen_Ioo.prod isOpen_Ioo))
  have sc(z:OrbitPlane)(hz:z∈W0):ContinuousAt (planeD 0 φ) z:=
    (planeD_regular ((reg.contDiffAt (Wo.mem_nhds hz)).of_le (by norm_num)) 0).continuousAt
  have SC:ContinuousOn (planeD 0 φ) W0:=fun z hz=>(sc z hz).continuousWithinAt
  have V'o:IsOpen V':=(SC.mono inter_subset_left).isOpen_inter_preimage Vo
    (isOpen_compl_singleton (x:=(0:OrbitPlane)))
  have K:Icc (0:ℝ) 1×ˢ({0}:Set ℝ)⊆V':=by
    intro z hz
    have z0:z.2=0:=hz.2
    have zs:z.1∈J:=Jsub hz.1
    have zE:z=(z.1,0):=Prod.ext rfl z0
    refine ⟨⟨⟨zs,z0 ▸ ⟨neg_lt_zero.mpr ε0,ε0⟩⟩,?_⟩,?_⟩
    · change φ z∈O∩Exterior
      rw [zE,(init z.1 zs).1]
      exact ⟨Oim hz.1,himg hz.1⟩
    · change planeD 0 φ z≠0
      rw [zE,(init z.1 zs).2.1]
      exact nz z.1 hz.1
  obtain ⟨d,d0,ds⟩ := compact_time_strip V'o K
  let δ:=min d ε
  have δ0 : 0<δ := lt_min d0 ε0
  have sub : Icc (0:ℝ) 1×ˢIoo (-δ) δ ⊆ V' := fun z hz=>ds
    ⟨hz.1,⟨(neg_le_neg (min_le_left _ _)).trans_lt hz.2.1,hz.2.2.trans_le (min_le_left _ _)⟩⟩
  have im : MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) O := fun z hz=>(sub hz).1.2.1
  have inner : MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) Exterior := fun z hz=>(sub hz).1.2.2
  have cls : MapsTo φ (Icc 0 1×ˢIoo (-δ) δ) D :=
    fun z hz=>⟨Ioo_subset_Icc_self (inner hz).1,Ioo_subset_Icc_self (inner hz).2⟩
  refine ⟨δ,φ,?_,inner⟩
  exact lapseFamily_from_optical S δ0 (min_le_right _ _) Jo Jsub Oo be reg im cls
    (fun z hz=>inner ⟨Ioo_subset_Icc_self hz.1,hz.2⟩)
    (fun z hz=>(sub hz).2) (fun s hs=>⟨(init s (Jsub hs)).1,(init s (Jsub hs)).2.1⟩) native

/-- Existence of a genuine compact lapse-normal strip for a smooth
meridian from the lower to the upper axis. The true optical geodesic
ODE and the actual reflection prove that the endpoints remain on their
axes and that the whole punctured meridian is interior. -/
theorem exists_lapseNormalFamily_axes (S : Space) (W : GlobalTwist S)
    {β : ℝ→OrbitPlane} {sign : ℝ} (hsign : sign^2=1)
    (hβ : ∀ s∈Icc 0 1,ContDiffAt ℝ ∞ β s)
    (nz : ∀ s∈Icc 0 1,deriv β s≠0)
    (hbx : ∀ s∈Icc 0 1,(β s).1∈Ioo (0:ℝ) Real.pi)
    (hinner : MapsTo β (Ioo 0 1) Exterior)
    (b0 : (β 0).2=0)(b1 : (β 1).2=Real.pi)
    (dx0 : (deriv β 0).1=0)(dy0 : 0<(deriv β 0).2)
    (dx1 : (deriv β 1).1=0)(dy1 : 0<(deriv β 1).2) :
    ∃ δ φ, LapseNormalFamily S β φ δ ∧
      ∀ t∈Ioo (-δ) δ,(φ (0,t)).2=0∧(φ (1,t)).2=Real.pi := by
  obtain ⟨b,O,bs,Oo,im,osub,be,be0,beπ⟩ :=
    native_lapse_optical_extension S W (fun s hs=>(hβ s hs).continuousAt.continuousWithinAt) hbx
  obtain ⟨J,ε,φ,Jo,Jsub,ε0,reg,init,native⟩ :=
    true_compact_optical_family S.μ_pos.ne' hsign bs hβ nz
  obtain ⟨δ,δ0,δε,edge,closed,inner,Oim,nz'⟩ :=
    shrink_optical_rectangular_strip ε0 bs be0 beπ Jo Jsub Oo osub im hinner
      b0 b1 dx0 dy0 dx1 dy1 nz reg init (fun z hz=>(native z hz).1)
  exact ⟨δ,φ,lapseFamily_from_optical S δ0 δε Jo Jsub Oo be reg Oim closed inner nz'
    (fun s hs=>⟨(init s (Jsub hs)).1,(init s (Jsub hs)).2.1⟩) native,edge⟩

/-- Identity (6.5)/(3.1) for every regular interior point of the
actual compact lapse-normal family. -/
theorem LapseNormalFamily.flow_rates {S : Space} (W : GlobalTwist S)
    {β : ℝ→OrbitPlane} {φ : OrbitPlane→OrbitPlane} {δ : ℝ} (F : LapseNormalFamily S β φ δ)
    {z : OrbitPlane} (hz : z∈Ioo 0 1×ˢIoo (-δ) δ) :
    HasDerivAt (fun t=>lapseFlowExpansion S W φ (z.1,t))
      (-lapseFlowSecondFormSq S W φ z-2*(lapseFlowTwistNormal S W φ z)^2) z.2 ∧
    HasDerivAt (fun t=>lapseFlowDensity S W φ (z.1,t))
      (S.U (φ z)*lapseFlowMean S W φ z*lapseFlowDensity S W φ z) z.2 := by
  have sub : Ioo (0:ℝ) 1×ˢIoo (-δ) δ ⊆ Icc 0 1×ˢIoo (-δ) δ :=
    fun w hw=>⟨Ioo_subset_Icc_self hw.1,hw.2⟩
  have win : ∀ᶠ w in 𝓝 z, w∈Ioo (0:ℝ) 1×ˢIoo (-δ) δ :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  obtain ⟨e,a,_⟩:=lapseFlow_pointwise S W (F.interiorImage hz) (F.regular z (sub hz))
    (F.tangent_nonzero z (sub hz)) (win.mono fun w hw=>F.unit w (sub hw))
    (win.mono fun w hw=>F.orth w (sub hw)) (win.mono fun w hw=>F.acceleration w (sub hw))
  exact ⟨e,a⟩

end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
