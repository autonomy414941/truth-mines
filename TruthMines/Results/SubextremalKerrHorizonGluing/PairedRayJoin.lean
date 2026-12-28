module
public import TruthMines.Results.SubextremalKerrHorizonGluing.RayJunctionMatch
public import TruthMines.Results.SubextremalKerrHorizonGluing.PairedJunction

/-! Gluing an exact positive optical junction simultaneously on both charts. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction AreaJunction TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace RayFields

structure Pair (F : Bool→RayFields X) (l u : ℝ) (s : ℕ) : Prop where
  geo : ∀ c,(F c).Expanding (⟨c,l,u⟩:Patch) s
  stereo : ∀ᶠ x in 𝓝 0,∀ c p,(hp : normSq2 p≠0)→1/4<normSq2 p→normSq2 p<4→
    (F c).Matches (F (!c)) (RayAngularMap.stereo p hp) x l u
  turn : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
    (F c).Matches (F c) (RayAngularMap.turn p) x l u

lemma stereo_disk {p : Pt2} (h : 1/4<normSq2 p) : normSq2 (stereoTransition2 p)<4 := by
  rw [normSq2_stereoTransition2 (ne_of_gt (by linarith : 0<normSq2 p)),
    div_lt_iff₀ (by linarith :0<normSq2 p)]
  linarith

lemma Pair.all_regular {F : Bool→RayFields X} {l u : ℝ} {s : ℕ} (h : Pair F l u s) :
    ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(F c).Regular x p l u := by
  filter_upwards [regular (h.geo false),regular (h.geo true)] with x h0 h1 c p hp
  cases c
  · exact h0 p hp
  · exact h1 p hp

structure EndpointGerm (F H : RayFields X) (c : Bool) (t δ : ℝ) : Prop where
  intrinsic : ∀ᶠ x in 𝓝 0,∀ z∈(⟨c,t-δ/4,t+δ/4⟩:Patch).face,
    F.φ x z=H.φ x z ∧ F.S 0 x z=H.S 0 x z ∧ F.S 1 x z=H.S 1 x z ∧ F.S 2 x z=H.S 2 x z

structure AnchorGerm (F H : RayFields X) (c : Bool) (t δ : ℝ) : Prop extends EndpointGerm F H c t δ where
  lapse : ∀ᶠ x in 𝓝 0,EqOn (F.Ω x) (H.Ω x) (cylH4 (t-δ/4) (t+δ/4))

variable {F G : Bool→RayFields X} {l u l' u' a b eL eR : ℝ} {s : ℕ}

theorem Pair.join_exists (hL : Pair F l u s) (hR : Pair G l' u' s) (hs : 1≤s)
    (hab : a<b) (heL : 0<eL) (heR : 0<eR)
    (hloL : l<a-2*eL) (hhiL : a+2*eL<u)
    (hloR : l'<b-2*eR) (hhiR : b+2*eR<u')
    (hgap : ∀ c,CutLower c (fun x p=>onCut (fun _=>b) (G c).φ x p-onCut (fun _=>a) (F c).φ x p))
    (leftAnchor : Bool) :
    ∃ δ>0,δ≤eL ∧ δ≤eR ∧ δ≤1 ∧ a+2*δ<b-2*δ ∧
      let H:=fun c=>(F c).join (G c) a b eL eR δ (if leftAnchor then a else b)
      Pair H (a-δ/2) (b+δ/2) s ∧
        (∀ c,EndpointGerm (F c) (H c) c a δ) ∧
        (∀ c,EndpointGerm (G c) (H c) c b δ) ∧
        (if leftAnchor then ∀ c,AnchorGerm (F c) (H c) c a δ
          else ∀ c,AnchorGerm (G c) (H c) c b δ) := by
  let P:=fun c=>(⟨c,l,u⟩:Patch)
  let Q:=fun c=>(⟨c,l',u'⟩:Patch)
  obtain ⟨δ,hδ,hδL,hδR,hδ1,hsep,hSlope⟩:=sharedJunction_width hab
    (show ∀ c,ExpandingGeometry (P c) s (F c).Ω (F c).φ ((F c).S 0) ((F c).S 1) ((F c).S 2) from hL.geo)
    (show ∀ c,ExpandingGeometry (Q c) s (G c).Ω (G c).φ ((G c).S 0) ((G c).S 1) ((G c).S 2) from hR.geo)
    (fun _=>rfl) (fun _=>rfl) heL heR (fun _=>hloL) (fun _=>hhiL) (fun _=>hloR) (fun _=>hhiR) hgap
  let anchor:=if leftAnchor then a else b
  let H:=fun c=>(F c).join (G c) a b eL eR δ anchor
  let T:=fun c=>joinPatch c a b δ
  let VL:=fun c=>(⟨c,a-δ/4,a+δ/4⟩:Patch)
  let VR:=fun c=>(⟨c,b-δ/4,b+δ/4⟩:Patch)
  have hIT (c : Bool) := joined_intrinsic (hL.geo c) (hR.geo c) rfl rfl heL heR hloL hhiL hloR hhiR
    hδ hδL hδR hδ1 hsep (hSlope c)
  have hI (c : Bool) : JoinedIntrinsic (T c) s (H c).φ ((H c).S 0) ((H c).S 1) ((H c).S 2) := (hIT c).1
  have hTL (c : Bool) : (VL c).face⊆(T c).face := by
    intro z hz
    have ht : a-δ/4<z 1 ∧ z 1<a+δ/4:=hz.1.1
    exact ⟨⟨⟨by change a-δ/2<z 1; linarith [ht.1],by change z 1<b+δ/2; linarith [ht.2]⟩,hz.1.2⟩,hz.2⟩
  have hTR (c : Bool) : (VR c).face⊆(T c).face := by
    intro z hz
    have ht : b-δ/4<z 1 ∧ z 1<b+δ/4:=hz.1.1
    exact ⟨⟨⟨by change a-δ/2<z 1; linarith [ht.1],by change z 1<b+δ/2; linarith [ht.2]⟩,hz.1.2⟩,hz.2⟩
  have hEL (c : Bool) : (VL c).face⊆(P c).face := by
    intro z hz
    have ht : a-δ/4<z 1 ∧ z 1<a+δ/4:=hz.1.1
    exact ⟨⟨⟨by change l<z 1; linarith [ht.1],by change z 1<u; linarith [ht.2]⟩,hz.1.2⟩,hz.2⟩
  have hER (c : Bool) : (VR c).face⊆(Q c).face := by
    intro z hz
    have ht : b-δ/4<z 1 ∧ z 1<b+δ/4:=hz.1.1
    exact ⟨⟨⟨by change l'<z 1; linarith [ht.1],by change z 1<u'; linarith [ht.2]⟩,hz.1.2⟩,hz.2⟩
  have hGL (c : Bool) : EndpointGerm (F c) (H c) c a δ := by
    constructor
    filter_upwards [(hIT c).2.1] with x hx z hz
    obtain ⟨h0,h1,h2,h3⟩:=hx z (hTL c hz) (abs_le.mpr ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩)
    exact ⟨h0.symm,h1.symm,h2.symm,h3.symm⟩
  have hGR (c : Bool) : EndpointGerm (G c) (H c) c b δ := by
    constructor
    filter_upwards [(hIT c).2.2] with x hx z hz
    obtain ⟨h0,h1,h2,h3⟩:=hx z (hTR c hz) (abs_le.mpr ⟨by linarith [hz.1.1.1],by linarith [hz.1.1.2]⟩)
    exact ⟨h0.symm,h1.symm,h2.symm,h3.symm⟩
  have haT : a∈Ioo (a-δ/2) (b+δ/2) := ⟨by linarith,by linarith⟩
  have hbT : b∈Ioo (a-δ/2) (b+δ/2) := ⟨by linarith,by linarith⟩
  have hAG : (∀ c,(H c).Expanding (T c) s) ∧
      (if leftAnchor then ∀ c,AnchorGerm (F c) (H c) c a δ
        else ∀ c,AnchorGerm (G c) (H c) c b δ) := by
    cases leftAnchor
    · have hA : anchor=b := rfl
      have hBA : b≠a := ne_of_gt hab
      have hx (c : Bool) := (hI c).anchor (a:=b) (V:=VR c) (hR.geo c) hs hbT
        (show b∈Ioo l' u' from ⟨by linarith,by linarith⟩)
        (show b∈Ioo (b-δ/4) (b+δ/4) from ⟨by linarith,by linarith⟩) rfl rfl (hTR c) (hER c) (hGR c).intrinsic
      have hGeo (c : Bool) : (H c).Expanding (T c) s := by
        simpa [Expanding,H,RayFields.join,hA,hBA] using (hx c).1
      refine ⟨hGeo,fun c=>⟨hGR c,?_⟩⟩
      simpa [H,RayFields.join,hA,hBA,VR] using (hx c).2
    · have hA : anchor=a := rfl
      have hx (c : Bool) := (hI c).anchor (a:=a) (V:=VL c) (hL.geo c) hs haT
        (show a∈Ioo l u from ⟨by linarith,by linarith⟩)
        (show a∈Ioo (a-δ/4) (a+δ/4) from ⟨by linarith,by linarith⟩) rfl rfl (hTL c) (hEL c) (hGL c).intrinsic
      have hGeo (c : Bool) : (H c).Expanding (T c) s := by
        simpa [Expanding,H,RayFields.join,hA] using (hx c).1
      refine ⟨hGeo,fun c=>⟨hGL c,?_⟩⟩
      simpa [H,RayFields.join,hA,VL] using (hx c).2
  have hRegular : ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(H c).Regular x p (a-δ/2) (b+δ/2) := by
    filter_upwards [regular (hAG.1 false),regular (hAG.1 true)] with x h0 h1 c p hp
    cases c
    · exact h0 p hp
    · exact h1 p hp
  have hA : anchor=a ∨ anchor=b := by cases leftAnchor <;> simp [anchor]
  refine ⟨δ,hδ,hδL,hδR,hδ1,hsep,⟨hAG.1,?_,?_⟩,hGL,hGR,hAG.2⟩
  · filter_upwards [hL.stereo,hR.stereo,hL.all_regular,hR.all_regular,hRegular] with x hx hy hLF hRF hH c p hp hp0 hp1
    let q:=stereoTransition2 p
    have hq := stereo_disk hp0
    exact join_matches (hx c p hp hp0 hp1) (hy c p hp hp0 hp1)
      (hLF c p hp1) (hLF (!c) q hq) (hRF c p hp1) (hRF (!c) q hq)
      heL heR hloL hhiL hloR hhiR hA haT hbT (hH c p hp1) (hH (!c) q hq)
  · filter_upwards [hL.turn,hR.turn,hL.all_regular,hR.all_regular,hRegular] with x hx hy hLF hRF hH c p hp
    let q:=halfTurn2 p
    have hq : normSq2 q<4 := by simpa [q,turned_norm] using hp
    exact join_matches (hx c p hp) (hy c p hp) (hLF c p hp) (hLF c q hq) (hRF c p hp) (hRF c q hq)
      heL heR hloL hhiL hloR hhiR hA haT hbT (hH c p hp) (hH c q hq)

end RayFields

end TruthMines.SubextremalKerrHorizonGluing.Collar
