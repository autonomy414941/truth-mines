module

public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalPairs
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalTensor
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrReferenceFlow

/-! Compatibility of the full realized vacuum jets on an arbitrary null cylinder. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open TruthMines.BlackHoleUniqueness Collar

def incomingRaw (I : VacuumJetInitialData4) : DoubleNullJetData4 :=
  { Ω₀ := I.Ω₀,g22 := I.g22,g23 := I.g23,g33 := I.g33,
    b12 := I.b12_init,b13 := I.b13_init,k22 := I.k22_init,k23 := I.k23_init,k33 := I.k33_init,
    w1 := I.w1_init,h22 := I.h22_init,h23 := I.h23_init,w2 := I.w2_init }

def incomingJet (I : VacuumJetInitialData4) : DoubleNullJetData4 :=
  { incomingRaw I with h33 := Optics.normalH33 (incomingRaw I) }

end TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Rotation Correction AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure IncomingCompatible (l u : ℝ) (I : Bool→VacuumJetInitialData4) (a : ℝ) : Prop where
  turn : ∀ c,∀ z∈(⟨c,l,u⟩:Patch).face,z 1=a→
    sameIncoming (I c) (halfTurnJetData4 (incomingJet (I c))) z
  stereo : ∀ z∈annulusCylH4 l u (1/4),z 0=0→z 1=a→
    sameIncoming (I true) (stereoPullbackJetData4 (incomingJet (I false))) z

lemma Realizes.incomingH33 {P : Patch} {r : ℕ} {I : VacuumJetInitialData4} {J : DoubleNullJetData4}
    {a : ℝ} (h : Realizes P r a I J) (hr : 3≤r) {z : Vec4} (hz : z∈P.face) (ha : z 1=a) :
    J.h33 z=(incomingJet I).h33 z := by
  have he := normalH33_eq (h.cd.of_le (by omega)) h.lapse h.xx h.det hz.1 hz.2
    (h.ricci z hz.1 hz.2 0 0)
  obtain ⟨a0,a1,a2,a3⟩ := h.seed z
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := h.start z hz ha
  rw [projH4_eq_self hz.2] at a0 a1 a2 a3
  rw [he]
  unfold incomingJet normalH33 incomingRaw
  rw [a1,a2,a3,b3,b4,b5,b6,b7,b8]

lemma Realizes.turn_start {I : VacuumJetInitialData4} {J : DoubleNullJetData4}
    {a l u : ℝ} {r : ℕ} {c : Bool} (h : Realizes (⟨c,l,u⟩:Patch) r a I J)
    (ht : ∀ z∈(⟨c,l,u⟩:Patch).face,z 1=a→sameIncoming I (halfTurnJetData4 (incomingJet I)) z) :
    ∀ z∈cylH4 l u,z 0=0→z 1=a→
      -J.b12 (halfTurnPolar4 z)=J.b12 z ∧ -J.b13 (halfTurnPolar4 z)=J.b13 z ∧
      J.k22 (halfTurnPolar4 z)=J.k22 z ∧ J.k23 (halfTurnPolar4 z)=J.k23 z ∧
      J.k33 (halfTurnPolar4 z)=J.k33 z ∧ J.w1 (halfTurnPolar4 z)=J.w1 z ∧
      J.h22 (halfTurnPolar4 z)=J.h22 z ∧ J.h23 (halfTurnPolar4 z)=J.h23 z ∧
      J.w2 (halfTurnPolar4 z)=J.w2 z := by
  intro z hz hz0 hz1
  have hz' : z∈(⟨c,l,u⟩:Patch).face := ⟨hz,hz0⟩
  have ht' : halfTurnPolar4 z∈(⟨c,l,u⟩:Patch).face :=
    ⟨halfTurnPolar4_mem_cylH4.mpr hz,by simp [halfTurnPolar4,hz0]⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := h.start z hz' hz1
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := h.start _ ht' (by simp [halfTurnPolar4,hz1])
  have hc := ht z hz' hz1
  unfold sameIncoming incomingJet incomingRaw halfTurnJetData4 at hc
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9,b1,b2,b3,b4,b5,b6,b7,b8,b9]
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := hc
  exact ⟨e1.symm,e2.symm,e3.symm,e4.symm,e5.symm,e6.symm,e7.symm,e8.symm,e9.symm⟩

lemma Realizes.stereo_start {I_N I_S : VacuumJetInitialData4} {J_N J_S : DoubleNullJetData4}
    {a l u : ℝ} {r : ℕ} (hr : 3≤r) (hn : Realizes (⟨true,l,u⟩:Patch) r a I_N J_N)
    (hs : Realizes (⟨false,l,u⟩:Patch) r a I_S J_S)
    (ht : ∀ z∈annulusCylH4 l u (1/4),z 0=0→z 1=a→sameIncoming I_N (stereoPullbackJetData4 (incomingJet I_S)) z) :
    ∀ z∈annulusCylH4 l u (1/4),z 0=0→z 1=a→
      let J' := stereoPullbackJetData4 J_S
      J_N.b12 z=J'.b12 z ∧ J_N.b13 z=J'.b13 z ∧
      J_N.k22 z=J'.k22 z ∧ J_N.k23 z=J'.k23 z ∧ J_N.k33 z=J'.k33 z ∧
      J_N.w1 z=J'.w1 z ∧ J_N.h22 z=J'.h22 z ∧ J_N.h23 z=J'.h23 z ∧ J_N.w2 z=J'.w2 z := by
  intro z hz hz0 hz1
  have hz' : z∈(⟨true,l,u⟩:Patch).face := ⟨hz.1,hz0⟩
  have ht' : stereoTransition4 z∈(⟨false,l,u⟩:Patch).face :=
    ⟨(stereoTransition4_mem_cylH4_of_annulus hz).1,by simp [stereoTransition4,hz0]⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := hn.start z hz' hz1
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := hs.start _ ht' (by simp [stereoTransition4,hz1])
  have hc := ht z hz hz0 hz1
  have bh := hs.incomingH33 hr ht' (by simp [stereoTransition4,hz1])
  unfold sameIncoming at hc
  simp only [incomingJet,incomingRaw,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
    stereoPullSym22,stereoPullSym23,stereoPullSym33] at hc ⊢
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9,b1,b2,b3,b4,b5,b6,b7,b8,b9,bh]
  exact hc

namespace OpticalFields

lemma rayPt_proj (z : Vec4) : projH4 z=rayPt (angle z) (z 1) := projH4_eq_mkVec4 z

lemma rayPt_proj_stereo (z : Vec4) : projH4 (stereoTransition4 z)=rayPt (stereoTransition2 (angle z)) (z 1) := by
  rw [rayPt_proj,Correction.angle_stereo]; simp [stereoTransition4]

lemma rayPt_proj_turn (z : Vec4) : projH4 (halfTurnPolar4 z)=rayPt (halfTurn2 (angle z)) (z 1) := by
  rw [rayPt_proj,angle_turn]; simp [halfTurnPolar4]

theorem realized_compatible {F : Bool→OpticalFields X} {C : Bool→IncomingCut X}
    {r : ℕ} {l u a : ℝ} {x : X} {J : Bool→DoubleNullJetData4} (hr : 3≤r) (ha : a∈Ioo l u)
    (hJ : ∀ c,Realizes (⟨c,l,u⟩:Patch) r a ((C c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) (J c))
    (hCut : IncomingCompatible l u (fun c=>(C c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) a)
    (hst : ∀ c p,1/4<normSq2 p→normSq2 p<4→∀ t∈Ioo l u,
      (F c).Ω x (rayPt p t)=(F (!c)).Ω x (rayPt (stereoTransition2 p) t) ∧
      (F c).triple x (rayPt p t)=pullAngular p ((F (!c)).triple x (rayPt (stereoTransition2 p) t)))
    (hturn : ∀ c p,normSq2 p<4→∀ t∈Ioo l u,
      (F c).Ω x (rayPt p t)=(F c).Ω x (rayPt (halfTurn2 p) t) ∧
      (F c).triple x (rayPt p t)=(F c).triple x (rayPt (halfTurn2 p) t)) :
    Correction.Compatible l u J := by
  have hseed (c : Bool) (z : Vec4) :
      (J c).Ω₀ z=(F c).Ω x (projH4 z) ∧ (J c).g22 z=(F c).G 0 x (projH4 z) ∧
      (J c).g23 z=(F c).G 1 x (projH4 z) ∧ (J c).g33 z=(F c).G 2 x (projH4 z) := (hJ c).seed z
  refine ⟨fun c=>?_,?_⟩
  · have hStage (z : Vec4) (hz : z∈cylH4 l u) :
        (J c).Ω₀ (halfTurnPolar4 z)=(J c).Ω₀ z ∧
        (J c).g22 (halfTurnPolar4 z)=(J c).g22 z ∧ (J c).g23 (halfTurnPolar4 z)=(J c).g23 z ∧
        (J c).g33 (halfTurnPolar4 z)=(J c).g33 z := by
      obtain ⟨e0,e1,e2,e3⟩:=hseed c z
      obtain ⟨f0,f1,f2,f3⟩:=hseed c (halfTurnPolar4 z)
      obtain ⟨h0,h1⟩:=hturn c (angle z) hz.2 (z 1) hz.1
      rw [e0,e1,e2,e3,f0,f1,f2,f3,rayPt_proj_turn,rayPt_proj]
      exact ⟨h0.symm,(congrFun h1 0).symm,(congrFun h1 1).symm,(congrFun h1 2).symm⟩
    have H:=hJ c
    have hc := (halfTurnPolar4_invariant_of_vacuum_jet ha (H.cd.of_le hr) H.lapse H.xx H.det H.proj
      hStage (H.turn_start (hCut.turn c)) H.ricci H.normal).1
    intro z hz
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩:=hc z hz
    exact ⟨a0.symm,a1.symm,a2.symm,a3.symm,a4.symm,a5.symm,a6.symm,a7.symm,a8.symm,a9.symm,a10.symm,a11.symm,a12.symm,a13.symm,a14.symm,a15.symm,a16.symm,a17.symm,a18.symm⟩
  · have hStage (z : Vec4) (hz : z∈annulusCylH4 l u (1/4)) :
        let K:=stereoPullbackJetData4 (J false)
        (J true).Ω₀ z=K.Ω₀ z ∧ (J true).g22 z=K.g22 z ∧ (J true).g23 z=K.g23 z ∧ (J true).g33 z=K.g33 z := by
      obtain ⟨e0,e1,e2,e3⟩:=hseed true z
      obtain ⟨f0,f1,f2,f3⟩:=hseed false (stereoTransition4 z)
      obtain ⟨h0,h1⟩:=hst true (angle z) hz.2 hz.1.2 (z 1) hz.1.1
      simp only [stereoPullbackJetData4,stereoPullSym22,stereoPullSym23,stereoPullSym33]
      rw [e0,e1,e2,e3,f0,f1,f2,f3,rayPt_proj_stereo,rayPt_proj]
      have eJ : stereoJac33 z= -stereoJac2D11 (angle z) := by unfold stereoJac33 stereoJac2D11 angle normSq2; ring
      rw [show stereoJac22 z=stereoJac2D11 (angle z) from rfl,show stereoJac23 z=stereoJac2D12 (angle z) from rfl,eJ]
      refine ⟨h0,congrFun h1 0,?_,?_⟩
      · have h:=congrFun h1 1
        simp [triple,pullAngular] at h
        rw [h];ring
      · have h:=congrFun h1 2
        simp [triple,pullAngular] at h
        rw [h];ring
    have hN:=hJ true
    have hS:=hJ false
    exact (stereoTransition4_compat_of_vacuum_jets ha (hN.cd.of_le hr) (hS.cd.of_le hr)
      hN.lapse hN.xx hN.det hS.lapse hS.xx hS.det hN.proj hS.proj hStage
      (Realizes.stereo_start hr hN hS hCut.stereo) hN.ricci hS.ricci hN.normal hS.normal).1

theorem Pair.realize {F : Bool→OpticalFields X} {C : Bool→IncomingCut X} {s r : ℕ} {l u : ℝ}
    (h : Pair F l u s) (hC : ∀ c,(C c).Represented c s) (hr : 3≤r) (hs : r+21≤s)
    {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha₀ : a 0∈Ioo l u)
    (hCut : ∀ᶠ x in 𝓝 0,IncomingCompatible l u
      (fun c=>(C c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) (a x)) :
    let J:=fun x c=>Collar.flow (⟨c,l,u⟩:Patch) (a x) ((C c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x)
    (∀ c,History (⟨c,l,u⟩:Patch) s (fun x=>J x c)) ∧
      ∀ᶠ x in 𝓝 0,(∀ c,Realizes (⟨c,l,u⟩:Patch) r (a x)
        ((C c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) (J x c)) ∧
      Correction.Compatible l u (J x) := by
  have hR (c : Bool) := IncomingCut.realize (P:=⟨c,l,u⟩) (s:=s) (r:=r)
    (C:=C c) (Ω:=(F c).Ω) (L:=(F c).G 0) (M:=(F c).G 1) (N:=(F c).G 2)
    (hC c) (h.geo c) hr hs ha ha₀
  refine ⟨fun c=>(hR c).1,?_⟩
  filter_upwards [(hR false).2,(hR true).2,h.stereo,h.turn,hCut,
    ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha₀)] with x h0 h1 hst ht hc ha'
  have hJ (c : Bool) : Realizes (⟨c,l,u⟩:Patch) r (a x)
      ((C c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x)
      (Collar.flow (⟨c,l,u⟩:Patch) (a x) ((C c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x)) := by
    cases c
    · exact h0
    · exact h1
  exact ⟨hJ,realized_compatible hr ha' hJ hc hst ht⟩

end OpticalFields
end TruthMines.SubextremalKerrHorizonGluing.Collar
