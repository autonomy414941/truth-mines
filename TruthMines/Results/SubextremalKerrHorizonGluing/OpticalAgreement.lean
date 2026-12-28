module
public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralAttach

/-! Exact optical agreement on the overlapping genuine transport cylinders. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace OpticalFields

def SameAt (F G : OpticalFields X) (x : X) (z : Vec4) : Prop :=
  F.Ω x z=G.Ω x z ∧ F.triple x z=G.triple x z

theorem SameAt.symm {F G : OpticalFields X} {x : X} {z : Vec4} (h : F.SameAt G x z) :
    G.SameAt F x z := ⟨h.1.symm,h.2.symm⟩

theorem SameAt.trans {F G H : OpticalFields X} {x : X} {z : Vec4}
    (h : F.SameAt G x z) (k : G.SameAt H x z) : F.SameAt H x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

lemma paste_same_left {F G : OpticalFields X} {a δ : ℝ} (hδ : 0<δ) {x : X} {z : Vec4}
    (hz : z 1≤a+δ) : (F.paste G a δ).SameAt F x z :=
  ⟨pastedField_left hδ hz,funext fun i=>pastedField_left hδ hz⟩

lemma paste_same_right {F G : OpticalFields X} {a δ : ℝ} (hδ : 0<δ) {x : X} {z : Vec4}
    (hz : a+2*δ≤z 1) : (F.paste G a δ).SameAt G x z :=
  ⟨pastedField_right hδ hz,funext fun i=>pastedField_right hδ hz⟩

lemma paste_same_middle {F G : OpticalFields X} {a δ : ℝ} (hδ : 0<δ) {x : X} {z : Vec4}
    (hz : a-δ≤z 1 ∧ z 1≤a+3*δ) (h : F.SameAt G x z) :
    (F.paste G a δ).SameAt F x z :=
  ⟨pastedField_middle hδ hz h.1,funext fun i=>pastedField_middle hδ hz (congrFun h.2 i)⟩

end OpticalFields

namespace RayFields.Connectors

variable {F G : Bool→RayFields X} {J K : X→Bool→DoubleNullJetData4} {r : ℕ} {μ σ : ℝ}
  (D : Connectors F G (r+1) μ σ) (C : CentralControl J K r σ)

def leftPart (c : Bool) : OpticalFields X := OpticalFields.ofRay (D.boostedLeft C c)
def middlePart (_D : Connectors F G (r+1) μ σ) (c : Bool) : OpticalFields X := OpticalFields.ofRay (middle C c)

lemma assembled_left (c : Bool) (x : X) {z : Vec4} (hz : z 1≤-1+D.δL/64) :
    (D.assembled C c).SameAt (D.leftPart C c) x z := by
  have hε : 0<D.δL/64 := by linarith [D.δLpos]
  have hη : 0<D.δR/64 := by linarith [D.δRpos]
  have h₀ : z 1≤14+D.δR/64 := by linarith [D.δLsmall,D.δRpos]
  exact (OpticalFields.paste_same_left (F:=(D.leftPart C c).paste (D.middlePart C c) (-1) (D.δL/64))
    (G:=D.rightOptical c) hη h₀).trans (OpticalFields.paste_same_left hε hz)

theorem assembled_agreements (hσ : 0<σ)
    (hJ : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(J x c).Ω₀ (rayPt p (-1))=(D.left c).Ω x (rayPt p (-1)))
    (hK : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(K x c).Ω₀ (rayPt p 14)=(D.right c).Ω x (rayPt p 14)) :
    ∀ᶠ x in 𝓝 0,∀ c,
      (∀ z∈cylH4 (-1-D.δL/128) (14+D.δR/128),(D.assembled C c).SameAt (D.middlePart C c) x z) ∧
      (∀ z∈cylH4 (14-D.δR/128) 21,(D.assembled C c).SameAt (D.rightOptical c) x z) := by
  have hε : 0<D.δL/64 := by linarith [D.δLpos]
  have hη : 0<D.δR/64 := by linarith [D.δRpos]
  obtain ⟨hGL,hGR⟩ := D.central_germs C hσ hJ hK
  have hGeoL := D.left_boost_pair C
  have hGeoC := middle_pair C hσ
  have hGeoR := D.rightPair
  have hSF {H : Bool→RayFields X} {l u : ℝ} (h : Pair H l u (r+1)) (c : Bool) (i : Fin 3) :
      Fixed ((H c).S i) := by
    fin_cases i
    · exact (h.geo c).xxFixed
    · exact (h.geo c).xyFixed
    · exact (h.geo c).yyFixed
  have hLeft : ∀ᶠ x in 𝓝 0,∀ c z,z∈cylH4 (-1-D.δL/4) (-1+D.δL/4)→
      (D.leftPart C c).SameAt (D.middlePart C c) x z := by
    have h' (c : Bool) := (hGL c).toEndpointGerm.optical_eq (hGeoL.geo c).radiusFixed (hGeoC.geo c).radiusFixed
      (hSF hGeoL c) (hSF hGeoC c)
    filter_upwards [(hGL false).lapse,(hGL true).lapse,h' false,h' true] with x h0 h1 h2 h3 c z hz
    cases c
    · exact ⟨h0 hz,h2 z hz⟩
    · exact ⟨h1 hz,h3 z hz⟩
  have hRight : ∀ᶠ x in 𝓝 0,∀ c z,z∈cylH4 (14-D.δR/4) (14+D.δR/4)→
      (D.middlePart C c).SameAt (D.rightOptical c) x z := by
    have h' (c : Bool) := (hGR c).toEndpointGerm.optical_eq (hGeoR.geo c).radiusFixed (hGeoC.geo c).radiusFixed
      (hSF hGeoR c) (hSF hGeoC c)
    filter_upwards [(hGR false).lapse,(hGR true).lapse,h' false,h' true] with x h0 h1 h2 h3 c z hz
    have hR := D.right_before c x (z:=z) (by linarith [hz.1.2,D.δRsmall])
    cases c
    · exact ⟨(h0 hz).symm.trans hR.1.symm,(h2 z hz).symm.trans hR.2.symm⟩
    · exact ⟨(h1 hz).symm.trans hR.1.symm,(h3 z hz).symm.trans hR.2.symm⟩
  filter_upwards [hLeft,hRight] with x hL hR c
  let A := (D.leftPart C c).paste (D.middlePart C c) (-1) (D.δL/64)
  have hMiddle (z : Vec4) (hz : -1-D.δL/128<z 1) (hp : (z 2)^2+(z 3)^2<4) :
      A.SameAt (D.middlePart C c) x z := by
    by_cases h : -1+2*(D.δL/64)≤z 1
    · exact OpticalFields.paste_same_right hε h
    · have hz' : z∈cylH4 (-1-D.δL/4) (-1+D.δL/4) :=
        ⟨⟨by linarith [D.δLpos],by linarith [D.δLpos]⟩,hp⟩
      have hG := hL c z hz'
      exact (OpticalFields.paste_same_middle hε ⟨by linarith [D.δLpos],by linarith [D.δLpos]⟩ hG).trans hG
  constructor
  · intro z hz
    have he : (D.assembled C c).SameAt A x z := OpticalFields.paste_same_left hη (by linarith [hz.1.2,D.δRpos])
    exact he.trans (hMiddle z hz.1.1 hz.2)
  · intro z hz
    by_cases h : 14+2*(D.δR/64)≤z 1
    · exact OpticalFields.paste_same_right hη h
    · have hz' : z∈cylH4 (14-D.δR/4) (14+D.δR/4) :=
        ⟨⟨by linarith [hz.1.1,D.δRpos],by linarith [D.δRpos]⟩,hz.2⟩
      have hA : A.SameAt (D.middlePart C c) x z :=
        hMiddle z (by linarith [hz.1.1,D.δRsmall,D.δLpos]) hz.2
      have hG := hA.trans (hR c z hz')
      exact (OpticalFields.paste_same_middle hη ⟨by linarith [hz.1.1,D.δRpos],by linarith [D.δRpos]⟩ hG).trans hG

end RayFields.Connectors

end TruthMines.SubextremalKerrHorizonGluing.Collar
