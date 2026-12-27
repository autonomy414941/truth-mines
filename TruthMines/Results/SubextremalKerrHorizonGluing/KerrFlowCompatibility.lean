module

public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrMetricCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseExperiment
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalTensor
public import TruthMines.Results.SubextremalKerrHorizonGluing.DoubleNullVacuumSolve
public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalJetTrace

/-!
# Full two-chart compatibility of the late vacuum experiments

Only geometrically compatible incoming transverse fields are needed.
The solved intrinsic seed is already compatible; the exact
nonlinear vacuum uniqueness propagates that compatibility to every
jet field of the realized solution.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

def incomingRaw (I : VacuumJetInitialData4) : DoubleNullJetData4 :=
  { Ω₀ := I.Ω₀,g22 := I.g22,g23 := I.g23,g33 := I.g33,
    b12 := I.b12_init,b13 := I.b13_init,k22 := I.k22_init,k23 := I.k23_init,k33 := I.k33_init,
    w1 := I.w1_init,h22 := I.h22_init,h23 := I.h23_init,w2 := I.w2_init }

def incomingJet (I : VacuumJetInitialData4) : DoubleNullJetData4 :=
  { incomingRaw I with h33 := normalH33 (incomingRaw I) }

lemma incomingH33_realizes {I : VacuumJetInitialData4} {J : DoubleNullJetData4}
    {a : ℝ} {c : Bool} (h : Realizes (Collar.center c) 3 a I J)
    {z : Vec4} (hz : z∈(Collar.center c).face) (ha : z 1=a) :
    J.h33 z=(incomingJet I).h33 z := by
  have he := normalH33_eq (h.cd.of_le (by omega)) h.lapse h.xx h.det hz.1 hz.2
    (h.ricci z hz.1 hz.2 0 0)
  obtain ⟨a0,a1,a2,a3⟩ := h.seed z
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := h.start z hz ha
  rw [projH4_eq_self hz.2] at a0 a1 a2 a3
  rw [he]
  unfold incomingJet normalH33 incomingRaw
  rw [a1,a2,a3,b3,b4,b5,b6,b7,b8]

structure IncomingCutCompatible (I : Bool→VacuumJetInitialData4) (a : ℝ) : Prop where
  turn : ∀ (c : Bool), ∀ z∈(Collar.center c).face,z 1=a→
    sameIncoming (I c) (halfTurnJetData4 (incomingJet (I c))) z
  stereo : ∀ z∈annulusCylH4 (1/2) (3/2) (1/4),z 0=0→z 1=a→
    sameIncoming (I true) (stereoPullbackJetData4 (incomingJet (I false))) z

lemma pulseFlow_seed {B : Correction.State X s→VacuumJetInitialData4} {c : Bool}
    (h : Incoming s c B) {a : ℝ} (ha : a∈Ioo (1/2:ℝ) (3/2)) (hs : 24≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ z,
      let J := pulseFlow b hb s c R B a x
      J.Ω₀ z=pulseLapse b hb s c x z ∧ J.g22 z=pulseMetric b hb s c R x 0 z ∧
      J.g23 z=pulseMetric b hb s c R x 1 z ∧ J.g33 z=pulseMetric b hb s c R x 2 z := by
  filter_upwards [(pulseFlow_spec b hb s c R h ha 3 le_rfl hs).2,
    pulseMetric_proj (X:=X) b hb s c R] with x hx hp z
  simpa only [pulseInitial,pulseLapse_proj,hp] using hx.seed z

lemma incomingTurn_propagate {I : VacuumJetInitialData4} {J : DoubleNullJetData4}
    {a : ℝ} {c : Bool} (h : Realizes (Collar.center c) 3 a I J)
    (ht : ∀ z∈(Collar.center c).face,z 1=a→
      sameIncoming I (halfTurnJetData4 (incomingJet I)) z) :
    ∀ z∈strip,z 0=0→z 1=a→
      -J.b12 (halfTurnPolar4 z)=J.b12 z ∧ -J.b13 (halfTurnPolar4 z)=J.b13 z ∧
      J.k22 (halfTurnPolar4 z)=J.k22 z ∧ J.k23 (halfTurnPolar4 z)=J.k23 z ∧
      J.k33 (halfTurnPolar4 z)=J.k33 z ∧ J.w1 (halfTurnPolar4 z)=J.w1 z ∧
      J.h22 (halfTurnPolar4 z)=J.h22 z ∧ J.h23 (halfTurnPolar4 z)=J.h23 z ∧
      J.w2 (halfTurnPolar4 z)=J.w2 z := by
  intro z hz hz0 hz1
  have hz' : z∈(Collar.center c).face := ⟨hz,hz0⟩
  have ht' : halfTurnPolar4 z∈(Collar.center c).face :=
    ⟨halfTurnPolar4_mem_cylH4.mpr hz,by simp [halfTurnPolar4,hz0]⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := h.start z hz' hz1
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := h.start _ ht' (by simp [halfTurnPolar4,hz1])
  have hc := ht z hz' hz1
  unfold sameIncoming incomingJet incomingRaw halfTurnJetData4 at hc
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9,b1,b2,b3,b4,b5,b6,b7,b8,b9]
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩ := hc
  exact ⟨e1.symm,e2.symm,e3.symm,e4.symm,e5.symm,e6.symm,e7.symm,e8.symm,e9.symm⟩

lemma incomingStereo_propagate {I_N I_S : VacuumJetInitialData4} {J_N J_S : DoubleNullJetData4}
    {a : ℝ} (hn : Realizes (Collar.center true) 3 a I_N J_N)
    (hs : Realizes (Collar.center false) 3 a I_S J_S)
    (ht : ∀ z∈annulusCylH4 (1/2) (3/2) (1/4),z 0=0→z 1=a→
      sameIncoming I_N (stereoPullbackJetData4 (incomingJet I_S)) z) :
    ∀ z∈annulusCylH4 (1/2) (3/2) (1/4),z 0=0→z 1=a→
      let J' := stereoPullbackJetData4 J_S
      J_N.b12 z=J'.b12 z ∧ J_N.b13 z=J'.b13 z ∧
      J_N.k22 z=J'.k22 z ∧ J_N.k23 z=J'.k23 z ∧ J_N.k33 z=J'.k33 z ∧
      J_N.w1 z=J'.w1 z ∧ J_N.h22 z=J'.h22 z ∧ J_N.h23 z=J'.h23 z ∧ J_N.w2 z=J'.w2 z := by
  intro z hz hz0 hz1
  have hz' : z∈(Collar.center true).face := ⟨hz.1,hz0⟩
  have ht' : stereoTransition4 z∈(Collar.center false).face :=
    ⟨(stereoTransition4_mem_cylH4_of_annulus hz).1,by simp [stereoTransition4,hz0]⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := hn.start z hz' hz1
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := hs.start _ ht' (by simp [stereoTransition4,hz1])
  have hc := ht z hz hz0 hz1
  have bh := incomingH33_realizes hs ht' (by simp [stereoTransition4,hz1])
  unfold sameIncoming at hc
  simp only [incomingJet,incomingRaw,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
    stereoPullSym22,stereoPullSym23,stereoPullSym33] at hc ⊢
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9,b1,b2,b3,b4,b5,b6,b7,b8,b9,bh]
  exact hc

theorem pulseFlow_compatible
    {B : Bool→Correction.State X s→VacuumJetInitialData4}
    (h : ∀ c,Incoming s c (B c)) {a : ℝ} (ha : a∈Ioo (1/2:ℝ) (3/2))
    (hs : 24≤s+1)
    (hc : ∀ᶠ x in 𝓝 0,IncomingCutCompatible (fun c=>pulseInitial b hb s c R (B c) x) a) :
    ∀ᶠ x in 𝓝 0,Compatible (1/2) (3/2) (fun c=>pulseFlow b hb s c R (B c) a x) := by
  filter_upwards [(pulseFlow_spec b hb s false R (h false) ha 3 le_rfl hs).2,
    (pulseFlow_spec b hb s true R (h true) ha 3 le_rfl hs).2,
    pulseFlow_seed b hb s R (h false) ha hs,pulseFlow_seed b hb s R (h true) ha hs,
    pulseMetric_turn (X:=X) b hb s R false,pulseMetric_turn (X:=X) b hb s R true,
    pulseMetric_stereo (X:=X) b hb s R,hc] with x hS hN heS heN htS htN hst hBC
  let J : Jets := fun c=>pulseFlow b hb s c R (B c) a x
  let I := fun c=>pulseInitial b hb s c R (B c) x
  have hJ (c : Bool) : Realizes (Collar.center c) 3 a (I c) (J c) := by
    cases c
    · exact hS
    · exact hN
  have hI : IncomingCutCompatible I a := hBC
  have he (c : Bool) (z : Vec4) :
      (J c).Ω₀ z=pulseLapse b hb s c x z ∧ (J c).g22 z=pulseMetric b hb s c R x 0 z ∧
      (J c).g23 z=pulseMetric b hb s c R x 1 z ∧ (J c).g33 z=pulseMetric b hb s c R x 2 z := by
    cases c
    · exact heS z
    · exact heN z
  have hturn (c : Bool) z (hz : z∈strip) (i : Fin 3) :
      pulseMetric b hb s c R x i (halfTurnPolar4 z)=pulseMetric b hb s c R x i z := by
    cases c
    · exact htS z hz i
    · exact htN z hz i
  refine ⟨fun c=>?_,?_⟩
  · have hstage (z : Vec4) (hz : z∈strip) :
        (J c).Ω₀ (halfTurnPolar4 z)=(J c).Ω₀ z ∧
        (J c).g22 (halfTurnPolar4 z)=(J c).g22 z ∧
        (J c).g23 (halfTurnPolar4 z)=(J c).g23 z ∧
        (J c).g33 (halfTurnPolar4 z)=(J c).g33 z := by
      obtain ⟨a0,a1,a2,a3⟩ := he c z
      obtain ⟨b0,b1,b2,b3⟩ := he c (halfTurnPolar4 z)
      rw [a0,a1,a2,a3,b0,b1,b2,b3]
      have hp : normSq2 (angle z)<4 := by simpa only [normSq2,angle] using hz.2
      exact ⟨pulseLapse_turn b hb s x c hp,hturn c z hz 0,hturn c z hz 1,hturn c z hz 2⟩
    have H := hJ c
    have hm := (halfTurnPolar4_invariant_of_vacuum_jet ha H.cd H.lapse H.xx H.det H.proj
      hstage (incomingTurn_propagate H (hI.turn c)) H.ricci H.normal).1
    intro z hz
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18⟩ := hm z hz
    exact ⟨a0.symm,a1.symm,a2.symm,a3.symm,a4.symm,a5.symm,a6.symm,a7.symm,a8.symm,a9.symm,
      a10.symm,a11.symm,a12.symm,a13.symm,a14.symm,a15.symm,a16.symm,a17.symm,a18.symm⟩
  · have hstage (z : Vec4) (hz : z∈annulusCylH4 (1/2) (3/2) (1/4)) :
        let K := stereoPullbackJetData4 (J false)
        (J true).Ω₀ z=K.Ω₀ z ∧ (J true).g22 z=K.g22 z ∧
        (J true).g23 z=K.g23 z ∧ (J true).g33 z=K.g33 z := by
      obtain ⟨a0,a1,a2,a3⟩ := he true z
      obtain ⟨b0,b1,b2,b3⟩ := he false (stereoTransition4 z)
      simp only [stereoPullbackJetData4,stereoPullSym22,stereoPullSym23,stereoPullSym33]
      rw [a0,a1,a2,a3,b0,b1,b2,b3]
      have hp : (1/4:ℝ)<normSq2 (angle z) := by simpa only [normSq2,angle] using hz.2
      have hq : normSq2 (angle z)<4 := by simpa only [normSq2,angle] using hz.1.2
      have hl := pulseLapse_stereo b hb s x hp.le hq.le
      have hm := hst z hz
      have h0 : stereoJac22 z=stereoJac2D11 (angle z) := rfl
      have h1 : stereoJac23 z=stereoJac2D12 (angle z) := rfl
      have h2 : stereoJac33 z= -stereoJac2D11 (angle z) := by
        unfold stereoJac33 stereoJac2D11 angle normSq2; ring
      rw [h0,h1,h2]
      refine ⟨hl.symm,(congrFun hm 0).symm,?_,?_⟩
      · have h := (congrFun hm 1).symm
        simp [pullAngular] at h
        rw [h]
        ring
      · have h := (congrFun hm 2).symm
        simp [pullAngular] at h
        rw [h]
        ring
    exact (stereoTransition4_compat_of_vacuum_jets ha hN.cd hS.cd hN.lapse hN.xx hN.det
      hS.lapse hS.xx hS.det hN.proj hS.proj hstage
      (incomingStereo_propagate hN hS hI.stereo) hN.ricci hS.ricci hN.normal hS.normal).1

end TruthMines.SubextremalKerrHorizonGluing.Correction
