module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineIncomingData

/-! Chart compatibility of the actual inverse-neck data for all signs of the moving affine parameter. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar.IncomingCut

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem affineFrom_compatible {J : X→Bool→DoubleNullJetData4} {a : X→ℝ} {κ t l u l' u' : ℝ}
    {x : X} {r : ℕ} (hr : 2≤r)
    (hE : ∀ c,Einstein (⟨c,l,u⟩:Patch) r (J x c)) (hC : Correction.Compatible l u (J x))
    (ht : t∈Ioo l u) (F : Bool→OpticalFields X)
    (hG : ∀ c,∀ z∈(⟨c,l',u'⟩:Patch).face,z 1=a x→
      (F c).G 0 x z=(J x c).g22 (initSlice4 t z) ∧
      (F c).G 1 x z=(J x c).g23 (initSlice4 t z) ∧
      (F c).G 2 x z=(J x c).g33 (initSlice4 t z)) :
    IncomingCompatible l' u'
      (fun c=>(affineFrom (fun x=>J x c) a κ t).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) (a x) := by
  let I:=fun c=>(affineFrom (fun x=>J x c) a κ t).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x
  let K:=fun c=>affineFromJet (J x c) ((F c).Ω x) (a x) κ t
  have hIn (c : Bool) (z : Vec4) : sameIncoming (I c) (K c) z :=
    affineFrom_matches (fun x=>J x c) (F c) a κ t x z
  have hmem {z : Vec4} (hz : (z 2)^2+(z 3)^2<4) : initSlice4 t z∈cylH4 l u :=
    ⟨by simpa [initSlice4_eq_mkVec4] using ht,by simpa [initSlice4_eq_mkVec4] using hz⟩
  have hEq (c : Bool) (z : Vec4) (hz : z∈(⟨c,l',u'⟩:Patch).face) (h1 : z 1=a x) :
      IncomingEquals (I c) (K c) z := by
    obtain ⟨e1,e2,e3⟩:=hG c z hz h1
    have hw := hmem hz.1.2
    have hw0 : initSlice4 t z 0=0 := by simp [initSlice4_eq_mkVec4]
    have hn := normalH33_eq ((hE c).cd.of_le hr) (hE c).lapse (hE c).xx (hE c).det hw hw0
      ((hE c).ricci _ hw hw0 0 0)
    exact ⟨rfl,e1,e2,e3,hIn c z,affineFromJet_normal _ _ _ _ _ _ hn ((hE c).det _ hw).ne' ((hE c).xx _ hw).ne'⟩
  refine IncomingCompatible.of_reference (I:=I) (J:=K) hEq ?_ ?_
  · intro c z hz h1
    have htf : initSlice4 t (halfTurnPolar4 z)=halfTurnPolar4 (initSlice4 t z) := by
      ext i;fin_cases i <;> simp [initSlice4_eq_mkVec4,halfTurnPolar4]
    obtain ⟨_,_,_,_,e0,e1,e2,e3,e4,e5,_,_,e6,e7,_,e8,_⟩:=hC.turn c (initSlice4 t z) (hmem hz.1.2)
    obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩:=hIn c z
    unfold sameIncoming
    rw [f0,f1,f2,f3,f4,f5,f6,f7,f8]
    simp only [K,affineFromJet,freezeIncomingJet,scaleUJetData4,halfTurnJetData4,Function.comp_apply,htf] at ⊢
    simp only [halfTurnJetData4] at e0 e1 e2 e3 e4 e5 e6 e7 e8
    exact ⟨by rw [e0];ring,by rw [e1];ring,by rw [e2],by rw [e3],by rw [e4],by rw [e5],
      by rw [e6],by rw [e7],by rw [e8]⟩
  · intro z hz h0 h1
    let w:=initSlice4 t z
    have hw : w∈annulusCylH4 l u (1/4) := ⟨hmem hz.1.2,by simpa [w,initSlice4_eq_mkVec4] using hz.2⟩
    obtain ⟨_,_,_,_,e0,e1,e2,e3,e4,e5,_,_,e6,e7,eH,e8,_⟩:=hC.stereo w hw
    obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩:=hIn true z
    have j0 : stereoInvJac22 w=stereoInvJac22 z := by simp [w,stereoInvJac22,initSlice4_eq_mkVec4]
    have j1 : stereoInvJac23 w=stereoInvJac23 z := by simp [w,stereoInvJac23,initSlice4_eq_mkVec4]
    have j2 : stereoInvJac33 w=stereoInvJac33 z := by simp [w,stereoInvJac33,initSlice4_eq_mkVec4]
    have j3 : stereoJac22 w=stereoJac22 z := by simp [w,stereoJac22,initSlice4_eq_mkVec4]
    have j4 : stereoJac23 w=stereoJac23 z := by simp [w,stereoJac23,initSlice4_eq_mkVec4]
    have j5 : stereoJac33 w=stereoJac33 z := by simp [w,stereoJac33,initSlice4_eq_mkVec4]
    unfold sameIncoming
    rw [f0,f1,f2,f3,f4,f5,f6,f7,f8]
    simp only [K,affineFromJet,freezeIncomingJet,scaleUJetData4,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,Function.comp_apply,initSlice4_stereo] at ⊢
    simp only [stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,stereoPullSym23,stereoPullSym33,
      j0,j1,j2,j3,j4,j5] at e0 e1 e2 e3 e4 e5 e6 e7 e8 eH
    change (J x true).b12 (initSlice4 t z)=_ at e0
    change (J x true).b13 (initSlice4 t z)=_ at e1
    change (J x true).k22 (initSlice4 t z)=_ at e2
    change (J x true).k23 (initSlice4 t z)=_ at e3
    change (J x true).k33 (initSlice4 t z)=_ at e4
    change (J x true).w1 (initSlice4 t z)=_ at e5
    change (J x true).h22 (initSlice4 t z)=_ at e6
    change (J x true).h23 (initSlice4 t z)=_ at e7
    change (J x true).w2 (initSlice4 t z)=_ at e8
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [e0] <;> ring
    · rw [e1] <;> ring
    · rw [e2] <;> ring
    · rw [e3] <;> ring
    · rw [e4] <;> ring
    · rw [e5] <;> ring
    · rw [e6] <;> ring
    · rw [e7] <;> ring
    · rw [e8] <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Collar.IncomingCut
