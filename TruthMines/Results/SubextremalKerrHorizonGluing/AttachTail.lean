module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalPairs

/-! Exact optical attachment of the complete sacrificial Kerr tail to the right bridge. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Rotation Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace RayFields

theorem EndpointGerm.optical_eq {F H : RayFields X} {c : Bool} {t δ : ℝ}
    (h : EndpointGerm F H c t δ)
    (hF : Fixed F.φ) (hH : Fixed H.φ)
    (hS : ∀ i,Fixed (F.S i)) (hT : ∀ i,Fixed (H.S i)) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 (t-δ/4) (t+δ/4),
      (OpticalFields.ofRay F).triple x z=(OpticalFields.ofRay H).triple x z := by
  filter_upwards [h.intrinsic] with x hx z hz
  obtain ⟨e0,e1,e2,e3⟩:=hx (projH4 z) (Patch.project (P:=⟨c,t-δ/4,t+δ/4⟩) hz)
  rw [OpticalFields.ofRay_triple,OpticalFields.ofRay_triple]
  have he : F.φ x z=H.φ x z := by rw [←hF x z,←hH x z,e0]
  rw [he]
  congr 1
  funext i
  have hi : F.S i x z=H.S i x z := by
    rw [←hS i x z,←hT i x z]
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
  exact hi

namespace Connectors

variable {F G : Bool→RayFields X} {s : ℕ} {μ σ : ℝ} (D : Connectors F G s μ σ)

def leftOptical (c : Bool) : OpticalFields X := OpticalFields.ofRay (D.left c)
def rightOptical (c : Bool) : OpticalFields X :=
  (OpticalFields.ofRay (D.right c)).paste (OpticalFields.ofRay (G c)) (35/2) (D.δR/64)

theorem left_pair : OpticalFields.Pair D.leftOptical (-4-D.δL/2) (-1+D.δL/2) s :=
  D.leftPair.optical

theorem right_pair (hG : OpticalFields.Pair (fun c=>OpticalFields.ofRay (G c)) 17 21 s)
    (hGφ : ∀ c,Fixed (G c).φ) (hGS : ∀ c i,Fixed ((G c).S i)) :
    OpticalFields.Pair D.rightOptical (14-D.δR/2) 21 s := by
  let ε:=D.δR/64
  have hδ:=D.δRpos
  have hsmall:=D.δRsmall
  have hε : 0<ε := by dsimp [ε]; positivity
  have hL : OpticalFields.Pair (fun c=>OpticalFields.ofRay (D.right c)) (14-D.δR/2) (35/2+D.δR/8) s :=
    D.rightPair.optical.restrict le_rfl (by linarith)
  have hR : OpticalFields.Pair (fun c=>OpticalFields.ofRay (G c)) (35/2-D.δR/8) 21 s :=
    hG.restrict (by linarith) le_rfl
  have hGerm (c : Bool) : ∀ᶠ x in 𝓝 0,∀ z∈cylH4 (35/2-D.δR/4) (35/2+D.δR/4),
      (G c).Ω x z=(D.right c).Ω x z ∧
      (OpticalFields.ofRay (G c)).triple x z=(OpticalFields.ofRay (D.right c)).triple x z := by
    have hGeo := D.rightPair.geo c
    have hS (i : Fin 3) : Fixed ((D.right c).S i) := by
      fin_cases i
      · exact hGeo.xxFixed
      · exact hGeo.xyFixed
      · exact hGeo.yyFixed
    filter_upwards [(D.tail c).lapse,(D.tail c).toEndpointGerm.optical_eq (hGφ c) hGeo.radiusFixed (hGS c) hS]
      with x hx hy z hz
    exact ⟨hx hz,hy z hz⟩
  apply hL.paste hR hε (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
    (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
  filter_upwards [hGerm false,hGerm true] with x hx hy c z hz ht ht'
  have hZ : z∈cylH4 (35/2-D.δR/4) (35/2+D.δR/4) :=
    ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  cases c
  · exact ⟨(hx z hZ).1.symm,(hx z hZ).2.symm⟩
  · exact ⟨(hy z hZ).1.symm,(hy z hZ).2.symm⟩

lemma right_before (c : Bool) (x : X) {z : Vec4} (hz : z 1≤35/2) :
    (D.rightOptical c).Ω x z=(D.right c).Ω x z ∧
      (D.rightOptical c).triple x z=(OpticalFields.ofRay (D.right c)).triple x z := by
  have hδ:D.δR/64>0:=by linarith [D.δRpos]
  refine ⟨pastedField_left hδ (by linarith),?_⟩
  funext i
  exact pastedField_left hδ (by linarith)

lemma right_tail (c : Bool) (x : X) {z : Vec4} (hz : 18≤z 1) :
    (D.rightOptical c).Ω x z=(G c).Ω x z ∧
      (D.rightOptical c).triple x z=(OpticalFields.ofRay (G c)).triple x z := by
  have hδ:D.δR/64>0:=by linarith [D.δRpos]
  have hsmall:=D.δRsmall
  refine ⟨pastedField_right hδ (by linarith),?_⟩
  funext i
  exact pastedField_right hδ (by linarith)

end Connectors

end RayFields
end TruthMines.SubextremalKerrHorizonGluing.Collar
