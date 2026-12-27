module

public import TruthMines.Results.SubextremalKerrHorizonGluing.FullRayFlow

/-! The exact shift-only cut data used for the backward and forward first transport. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Rotation Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure ShiftCutCompatible (B C : Bool→Data X) (x : X) : Prop where
  turn : ∀ c p,normSq2 p<4→
    -(B c x (halfTurn2 p))=B c x p ∧ -(C c x (halfTurn2 p))=C c x p
  stereo : ∀ z : Vec4,1/4<normSq2 (angle z)→normSq2 (angle z)<4→
    B true x (angle z)=stereoInvJac22 z*B false x (stereoTransition2 (angle z))+
      stereoInvJac23 z*C false x (stereoTransition2 (angle z)) ∧
    C true x (angle z)=stereoInvJac23 z*B false x (stereoTransition2 (angle z))+
      stereoInvJac33 z*C false x (stereoTransition2 (angle z))

namespace ShiftCutCompatible

theorem scale {B C : Bool→Data X} {x : X} (h : ShiftCutCompatible B C x) (μ : ℝ) :
    ShiftCutCompatible (fun b x p=>μ*B b x p) (fun b x p=>μ*C b x p) x := by
  refine ⟨fun c p hp=>?_,fun z hp hq=>?_⟩
  · obtain ⟨h₀,h₁⟩:=h.turn c p hp
    exact ⟨by rw [←h₀];ring,by rw [←h₁];ring⟩
  · obtain ⟨h₀,h₁⟩:=h.stereo z hp hq
    exact ⟨by rw [h₀];ring,by rw [h₁];ring⟩

theorem of_compatible {J : X→Bool→DoubleNullJetData4} {x : X} {a l u : ℝ}
    (hJ : Correction.Compatible l u (J x)) (ha : a∈Ioo l u) :
    ShiftCutCompatible (fun c=>onCut (fun _=>a) (fun x=>(J x c).b12))
      (fun c=>onCut (fun _=>a) (fun x=>(J x c).b13)) x := by
  refine ⟨fun c p hp=>?_,fun z hp hq=>?_⟩
  · have h:=hJ.turn c (rayPt p a) (rayPt_mem hp ha)
    obtain ⟨_,_,_,_,h₀,h₁,_⟩:=h
    simp only [halfTurnJetData4,rayPt_turn] at h₀ h₁
    exact ⟨h₀.symm,h₁.symm⟩
  · let p:=angle z
    have hz : rayPt p a∈annulusCylH4 l u (1/4) := ⟨rayPt_mem hq ha,by simpa [rayPt,normSq2] using hp⟩
    obtain ⟨_,_,_,_,h₀,h₁,_⟩:=hJ.stereo _ hz
    have e0 : stereoInvJac22 (rayPt p a)=stereoInvJac22 z := by simp [stereoInvJac22,stereoJac22,rayPt,p,angle]
    have e1 : stereoInvJac23 (rayPt p a)=stereoInvJac23 z := by simp [stereoInvJac23,stereoJac23,rayPt,p,angle]
    have e2 : stereoInvJac33 (rayPt p a)=stereoInvJac33 z := by simp [stereoInvJac33,stereoJac33,rayPt,p,angle]
    simp only [stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,rayPt_stereo,e0,e1,e2] at h₀ h₁
    exact ⟨h₀,h₁⟩

end ShiftCutCompatible

namespace IncomingCut

theorem zeroShift_represented {B C : Data X} {c : Bool} {s : ℕ}
    (hB : CutRep c (s-1) B) (hC : CutRep c (s-1) C) :
    (zeroShift B C).Represented c s :=
  ⟨hB,hC,CutRep.const 0,CutRep.const 0,CutRep.const 0,CutRep.const 0,
    CutRep.const 0,CutRep.const 0,CutRep.const 0⟩

theorem zeroShift_compatible {B C : Bool→Data X} {F : Bool→OpticalFields X}
    {x : X} {l u a : ℝ} (h : ShiftCutCompatible B C x) :
    IncomingCompatible l u
      (fun c=>(zeroShift (B c) (C c)).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) a := by
  refine ⟨?_,?_⟩
  · intro c z hz ht
    obtain ⟨e0,e1⟩:=h.turn c (angle z) hz.1.2
    simp [sameIncoming,halfTurnJetData4,incomingJet,incomingRaw,initial,zeroShift,angle_turn,e0,e1]
  · intro z hz hz0 ht
    obtain ⟨e0,e1⟩:=h.stereo z hz.2 hz.1.2
    simp [sameIncoming,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,
      stereoPullSym23,stereoPullSym33,incomingJet,incomingRaw,normalH33,initial,zeroShift,Correction.angle_stereo,e0,e1,
      tracePair,squarePair]

end IncomingCut

end TruthMines.SubextremalKerrHorizonGluing.Collar
