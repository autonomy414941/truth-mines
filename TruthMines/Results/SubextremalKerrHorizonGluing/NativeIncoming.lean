module
public import TruthMines.Results.SubextremalKerrHorizonGluing.IncomingEquals
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftCutCompatible

/-! The represented incoming BL-sphere data with exact length and affine boost weights. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {M a r v vK : ℝ} (B : NativeBL M a r v vK)
    (hM : 0≤M) (ha : |a|≤M) (hr : kerrOuterHorizonRadius M a<r)

def nativeCutField (c : Bool) (i : Fin 19) : Data X := onCut (fun _=>v) (B.field c i)

include hM ha hr in
lemma nativeCutField_rep (c : Bool) (i : Fin 19) (s : ℕ) :
    CutRep c s (B.nativeCutField (X:=X) c i) :=
  (B.field_rep hM ha hr c i).cut contDiff_const (B.center_mem c)

def incomingCut (μ ν : ℝ) (c : Bool) : IncomingCut X where
  b12 := fun x p=>ν*B.nativeCutField c 4 x p
  b13 := fun x p=>ν*B.nativeCutField c 5 x p
  k22 := fun x p=>(μ^2*ν)*B.nativeCutField c 6 x p
  k23 := fun x p=>(μ^2*ν)*B.nativeCutField c 7 x p
  k33 := fun x p=>(μ^2*ν)*B.nativeCutField c 8 x p
  w1 := fun x p=>ν*B.nativeCutField c 9 x p
  h22 := fun x p=>(μ^2*ν^2)*B.nativeCutField c 12 x p
  h23 := fun x p=>(μ^2*ν^2)*B.nativeCutField c 13 x p
  w2 := fun x p=>ν^2*B.nativeCutField c 15 x p

include hM ha hr in
theorem incomingCut_rep (μ ν : ℝ) (c : Bool) (s : ℕ) :
    (B.incomingCut (X:=X) μ ν c).Represented c s :=
  ⟨(B.nativeCutField_rep hM ha hr c 4 _).scale ν,
    (B.nativeCutField_rep hM ha hr c 5 _).scale ν,
    (B.nativeCutField_rep hM ha hr c 6 _).scale (μ^2*ν),
    (B.nativeCutField_rep hM ha hr c 7 _).scale (μ^2*ν),
    (B.nativeCutField_rep hM ha hr c 8 _).scale (μ^2*ν),
    (B.nativeCutField_rep hM ha hr c 9 _).scale ν,
    (B.nativeCutField_rep hM ha hr c 12 _).scale (μ^2*ν^2),
    (B.nativeCutField_rep hM ha hr c 13 _).scale (μ^2*ν^2),
    (B.nativeCutField_rep hM ha hr c 15 _).scale (ν^2)⟩

lemma incomingCut_matches (μ ν : ℝ) (c : Bool) (x : X)
    (Ω L N₁ N₂ : Field X) {z : Vec4} (h0 : z 0=0) (h1 : z 1=v) :
    sameIncoming ((B.incomingCut μ ν c).initial Ω L N₁ N₂ x)
      (lengthScaleJet μ (scaleUJetData4 ν (B.jet c))) z := by
  have hz : rayPt (angle z) v=z := by ext i;fin_cases i <;> simp [rayPt,angle,h0,h1]
  have hi : initSlice4 v z=z := by rw [initSlice4_eq_mkVec4]; exact hz
  have hmk : initSlice4 v (mkVec4 0 v (angle z).1 (angle z).2)=z := by
    change initSlice4 v (rayPt (angle z) v)=z
    rw [hz,hi]
  simp [sameIncoming,incomingCut,nativeCutField,IncomingCut.initial,onCut,field,jetComponent,
    incoming,freezeIncomingJet,projH4_eq_self h0,hz,hi,hmk,lengthScaleJet,scaleUJetData4] <;> (try ring) <;> simp

include hM ha hr in
theorem shift_compatible (ν : ℝ) (x : X) :
    ShiftCutCompatible (fun c x p=>ν*B.nativeCutField c 4 x p)
      (fun c x p=>ν*B.nativeCutField c 5 x p) x := by
  let d:=B.width/2
  have hd : 0<d := half_pos B.width_pos
  have h := boyerLindquistCollarEnd_spec (k:=3) (by omega) hM ha hr
    (δ₁:=B.width) (δ:=d) (v_lo':=v-d) (v_hi':=v+d) hd (by unfold d; linarith [B.width_pos]) le_rfl le_rfl
    B.seed B.turn B.stereo B.cut (w1_init:=fun _ _=>0) (w2_init:=fun _ _=>0)
    (fun _=>contDiffOn_const) (fun _=>contDiffOn_const)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  have hmem {p : Pt2} (hp : normSq2 p<4) : rayPt p v∈cylH4 (v-B.width) (v+B.width) :=
    rayPt_mem hp ⟨by linarith [B.width_pos],by linarith [B.width_pos]⟩
  have h0 (p : Pt2) : (rayPt p v) 0=0 := by simp [rayPt]
  have h1 (p : Pt2) : (rayPt p v) 1=v := by simp [rayPt]
  have hCut4 (c : Bool) (p : Pt2) :
      B.nativeCutField c 4 x p=(B.jet c).b12 (rayPt p v) := by
    change (B.incoming c).b12 (projH4 (rayPt p v))=(B.jet c).b12 (rayPt p v)
    rw [projH4_eq_self (h0 p)]
    change (B.jet c).b12 (initSlice4 v (rayPt p v))=(B.jet c).b12 (rayPt p v)
    simp [initSlice4_eq_mkVec4,rayPt]
  have hCut5 (c : Bool) (p : Pt2) :
      B.nativeCutField c 5 x p=(B.jet c).b13 (rayPt p v) := by
    change (B.incoming c).b13 (projH4 (rayPt p v))=(B.jet c).b13 (rayPt p v)
    rw [projH4_eq_self (h0 p)]
    change (B.jet c).b13 (initSlice4 v (rayPt p v))=(B.jet c).b13 (rayPt p v)
    simp [initSlice4_eq_mkVec4,rayPt]
  refine ⟨fun c p hp=>?_,fun z hp hq=>?_⟩
  · obtain ⟨e0,e1,_⟩ := (h.2.1 c).2 _ (hmem hp) (h0 p) (h1 p)
    change -(B.jet c).b12 (halfTurnPolar4 (rayPt p v))=(B.jet c).b12 (rayPt p v) at e0
    change -(B.jet c).b13 (halfTurnPolar4 (rayPt p v))=(B.jet c).b13 (rayPt p v) at e1
    simp only [rayPt_turn] at e0 e1
    simp only [hCut4,hCut5]
    change -(ν*(B.jet c).b12 (rayPt (halfTurn2 p) v))=ν*(B.jet c).b12 (rayPt p v) ∧
      -(ν*(B.jet c).b13 (rayPt (halfTurn2 p) v))=ν*(B.jet c).b13 (rayPt p v)
    exact ⟨by rw [←e0];ring,by rw [←e1];ring⟩
  · let p:=angle z
    let q:=rayPt p v
    have hq' : q∈annulusCylH4 (v-B.width) (v+B.width) (1/4) :=
      ⟨hmem hq,by simpa [q,rayPt,normSq2] using hp⟩
    obtain ⟨e0,e1,_⟩ := h.2.2.1.2 q hq' (h0 p) (h1 p)
    simp only [stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,q,rayPt_stereo] at e0 e1
    have j0 : stereoInvJac22 q=stereoInvJac22 z := by simp [q,p,rayPt,angle,stereoInvJac22,stereoJac22]
    have j1 : stereoInvJac23 q=stereoInvJac23 z := by simp [q,p,rayPt,angle,stereoInvJac23,stereoJac23]
    have j2 : stereoInvJac33 q=stereoInvJac33 z := by simp [q,p,rayPt,angle,stereoInvJac33,stereoJac33]
    simp only [hCut4,hCut5]
    change ν*(B.jet true).b12 q=stereoInvJac22 z*(ν*(B.jet false).b12 (rayPt (stereoTransition2 p) v))+
      stereoInvJac23 z*(ν*(B.jet false).b13 (rayPt (stereoTransition2 p) v)) ∧
      ν*(B.jet true).b13 q=stereoInvJac23 z*(ν*(B.jet false).b12 (rayPt (stereoTransition2 p) v))+
      stereoInvJac33 z*(ν*(B.jet false).b13 (rayPt (stereoTransition2 p) v))
    change (B.jet true).b12 q=stereoInvJac22 q*(B.jet false).b12 (rayPt (stereoTransition2 p) v)+
      stereoInvJac23 q*(B.jet false).b13 (rayPt (stereoTransition2 p) v) at e0
    change (B.jet true).b13 q=stereoInvJac23 q*(B.jet false).b12 (rayPt (stereoTransition2 p) v)+
      stereoInvJac33 q*(B.jet false).b13 (rayPt (stereoTransition2 p) v) at e1
    rw [j0,j1] at e0
    rw [j1,j2] at e1
    exact ⟨by rw [e0];ring,by rw [e1];ring⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL
