module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RayBoost
public import TruthMines.Results.SubextremalKerrHorizonGluing.AttachTail

/-! Exact simultaneous attachment of the central nonlinear optical windows to both expanding connectors. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Rotation Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace RayFields.Connectors

variable {F G : Bool→RayFields X} {J K : X→Bool→DoubleNullJetData4} {r : ℕ} {μ σ : ℝ}
  (D : Connectors F G (r+1) μ σ) (C : CentralControl J K r σ)

def boostedLeft (c : Bool) : RayFields X := (D.left c).boost (Real.exp (-C.L))

def middle (c : Bool) : RayFields X := (C.pack.rays C.C c).scale σ

def assembled (c : Bool) : OpticalFields X :=
  ((OpticalFields.ofRay (D.boostedLeft C c)).paste (OpticalFields.ofRay (middle C c)) (-1) (D.δL/64)).paste
    (D.rightOptical c) 14 (D.δR/64)

theorem middle_pair (hσ : 0<σ) : RayFields.Pair (middle C) (-2) 15 (r+1) :=
  (C.pack.rays_pair C.represented C.pos C.stereo C.turn C.even).scale hσ

theorem left_boost_pair : RayFields.Pair (D.boostedLeft C) (-4-D.δL/2) (-1+D.δL/2) (r+1) :=
  D.leftPair.boost (Real.exp_pos _)

lemma middle_radius (c : Bool) (x : X) (z : Vec4) : (middle C c).φ x z=quietRadius σ x z := rfl

lemma middle_shape (c : Bool) (x : X) {z : Vec4}
    (hz : |z 1-(-1)|≤1/8 ∨ |z 1-14|≤1/8) (i : Fin 3) :
    (middle C c).S i x z=quietShape i x z := by
  have he := congrFun (C.pack.quiet_shape c x C.support hz) i
  fin_cases i <;> simpa [middle,RayFields.scale,WindowPack.rays,roundMetric,roundWeight4,angle,quietShape,Pi.smul_apply] using he

theorem central_germs (hσ : 0<σ)
    (hJ : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(J x c).Ω₀ (rayPt p (-1))=(D.left c).Ω x (rayPt p (-1)))
    (hK : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(K x c).Ω₀ (rayPt p 14)=(D.right c).Ω x (rayPt p 14)) :
    (∀ c,AnchorGerm (D.boostedLeft C c) (middle C c) c (-1) D.δL) ∧
    (∀ c,AnchorGerm (D.right c) (middle C c) c 14 D.δR) := by
  have hδL:=D.δLpos
  have hδR:=D.δRpos
  have hδLS:=D.δLsmall
  have hδRS:=D.δRsmall
  have hL : Pair (D.boostedLeft C) (-1-D.δL/4) (-1+D.δL/4) (r+1) :=
    (D.left_boost_pair C).restrict (by linarith) (by linarith)
  have hC₁ : Pair (middle C) (-1-D.δL/4) (-1+D.δL/4) (r+1) :=
    (middle_pair C hσ).restrict (by linarith) (by linarith)
  have hR : Pair D.right (14-D.δR/4) (14+D.δR/4) (r+1) :=
    D.rightPair.restrict (by linarith) (by linarith)
  have hC₂ : Pair (middle C) (14-D.δR/4) (14+D.δR/4) (r+1) :=
    (middle_pair C hσ).restrict (by linarith) (by linarith)
  have eL (c : Bool) : EndpointGerm (D.boostedLeft C c) (middle C c) c (-1) D.δL := by
    constructor
    filter_upwards [(D.centerStart c).intrinsic] with x hx z hz
    have hT : -1-D.δL/4<z 1 ∧ z 1< -1+D.δL/4:=hz.1.1
    have hq : |z 1-(-1)|≤1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨e0,e1,e2,e3⟩:=hx z hz
    exact ⟨e0.symm.trans (middle_radius C c x z).symm,
      e1.symm.trans (middle_shape C c x (Or.inl hq) 0).symm,
      e2.symm.trans (middle_shape C c x (Or.inl hq) 1).symm,
      e3.symm.trans (middle_shape C c x (Or.inl hq) 2).symm⟩
  have eR (c : Bool) : EndpointGerm (D.right c) (middle C c) c 14 D.δR := by
    constructor
    filter_upwards [(D.centerEnd c).intrinsic] with x hx z hz
    have hT : 14-D.δR/4<z 1 ∧ z 1<14+D.δR/4:=hz.1.1
    have hq : |z 1-14|≤1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨e0,e1,e2,e3⟩:=hx z hz
    exact ⟨e0.symm.trans (middle_radius C c x z).symm,
      e1.symm.trans (middle_shape C c x (Or.inr hq) 0).symm,
      e2.symm.trans (middle_shape C c x (Or.inr hq) 1).symm,
      e3.symm.trans (middle_shape C c x (Or.inr hq) 2).symm⟩
  constructor
  · intro c
    refine ⟨eL c,(hL.geo c).lapse_match (hC₁.geo c) (by omega) (a:=-1)
      (by change -1-D.δL/4< -1 ∧ -1< -1+D.δL/4; constructor <;> linarith) (eL c).intrinsic ?_⟩
    filter_upwards [hJ,C.leftLapse] with x hx hy p hp
    change Real.exp (-C.L)*(D.left c).Ω x (rayPt p (-1))=
      σ*C.pack.lapse (TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization.centerStart X) C.C c x (rayPt p (-1))
    rw [hy c p hp,hx c p hp]
  · intro c
    refine ⟨eR c,(hR.geo c).lapse_match (hC₂.geo c) (by omega) (a:=14)
      (by change 14-D.δR/4<14 ∧ 14<14+D.δR/4; constructor <;> linarith) (eR c).intrinsic ?_⟩
    filter_upwards [hK,C.rightLapse] with x hx hy p hp
    change (D.right c).Ω x (rayPt p 14)=σ*C.pack.lapse (TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization.centerStart X) C.C c x (rayPt p 14)
    rw [hy c p hp,hx c p hp]

theorem assembled_pair (hσ : 0<σ)
    (hJ : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(J x c).Ω₀ (rayPt p (-1))=(D.left c).Ω x (rayPt p (-1)))
    (hK : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(K x c).Ω₀ (rayPt p 14)=(D.right c).Ω x (rayPt p 14))
    (hG : OpticalFields.Pair (fun c=>OpticalFields.ofRay (G c)) 17 21 (r+1))
    (hGφ : ∀ c,Fixed (G c).φ) (hGS : ∀ c i,Fixed ((G c).S i)) :
    OpticalFields.Pair (D.assembled C) (-4-D.δL/2) 21 (r+1) := by
  let ε:=D.δL/64
  let η:=D.δR/64
  have hδL:=D.δLpos
  have hδR:=D.δRpos
  have hδLS:=D.δLsmall
  have hδRS:=D.δRsmall
  have hε : 0<ε := by dsimp [ε]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨hGL,hGR⟩:=D.central_germs C hσ hJ hK
  have hGeomL:=D.left_boost_pair C
  have hGeomC:=middle_pair C hσ
  have hGeomR:=D.rightPair
  have hL := hGeomL.optical.restrict (l':=-4-D.δL/2) (u':=-1+D.δL/8) le_rfl (by linarith)
  have hC := hGeomC.optical.restrict (l':=-1-D.δL/8) (u':=14+D.δR/8) (by linarith) (by linarith)
  have hR := (D.right_pair hG hGφ hGS).restrict (l':=14-D.δR/8) (u':=21) (by linarith) le_rfl
  have hL' (c : Bool) := (hGL c).toEndpointGerm.optical_eq (hGeomL.geo c).radiusFixed (hGeomC.geo c).radiusFixed
    (fun i=>by
      fin_cases i
      · exact (hGeomL.geo c).xxFixed
      · exact (hGeomL.geo c).xyFixed
      · exact (hGeomL.geo c).yyFixed)
    (fun i=>by
      fin_cases i
      · exact (hGeomC.geo c).xxFixed
      · exact (hGeomC.geo c).xyFixed
      · exact (hGeomC.geo c).yyFixed)
  have hC' : OpticalFields.Pair (fun c=>(OpticalFields.ofRay (D.boostedLeft C c)).paste
      (OpticalFields.ofRay (middle C c)) (-1) ε) (-4-D.δL/2) (14+D.δR/8) (r+1) := by
    apply hL.paste hC hε (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
      (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
    filter_upwards [(hGL false).lapse,(hGL true).lapse,hL' false,hL' true] with x h0 h1 h2 h3 c z hz hZ hZ'
    have hz' : z∈cylH4 (-1-D.δL/4) (-1+D.δL/4) :=
      ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
    cases c
    · exact ⟨h0 hz',h2 z hz'⟩
    · exact ⟨h1 hz',h3 z hz'⟩
  have hR' (c : Bool) := (hGR c).toEndpointGerm.optical_eq (hGeomR.geo c).radiusFixed (hGeomC.geo c).radiusFixed
    (fun i=>by
      fin_cases i
      · exact (hGeomR.geo c).xxFixed
      · exact (hGeomR.geo c).xyFixed
      · exact (hGeomR.geo c).yyFixed)
    (fun i=>by
      fin_cases i
      · exact (hGeomC.geo c).xxFixed
      · exact (hGeomC.geo c).xyFixed
      · exact (hGeomC.geo c).yyFixed)
  apply hC'.paste hR hη (by dsimp [η]; linarith) (by dsimp [η]; linarith)
    (by dsimp [η]; linarith) (by dsimp [η]; linarith)
  filter_upwards [(hGR false).lapse,(hGR true).lapse,hR' false,hR' true] with x h0 h1 h2 h3 c z hz hZ hZ'
  have hz' : z∈cylH4 (14-D.δR/4) (14+D.δR/4) :=
    ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  have ht : -1+2*ε≤z 1 := by dsimp [ε]; linarith [hz.1.1]
  have hright := D.right_before c x (z:=z) (by linarith [hz.1.2])
  have hF : ((OpticalFields.ofRay (D.boostedLeft C c)).paste (OpticalFields.ofRay (middle C c)) (-1) ε).Ω x z=
      (middle C c).Ω x z := pastedField_right hε ht
  have hT : ((OpticalFields.ofRay (D.boostedLeft C c)).paste (OpticalFields.ofRay (middle C c)) (-1) ε).triple x z=
      (OpticalFields.ofRay (middle C c)).triple x z := by
    funext i; exact pastedField_right hε ht
  rw [hF,hT,hright.1,hright.2]
  cases c
  · exact ⟨(h0 hz').symm,(h2 z hz').symm⟩
  · exact ⟨(h1 hz').symm,(h3 z hz').symm⟩

end RayFields.Connectors

end TruthMines.SubextremalKerrHorizonGluing.Collar
