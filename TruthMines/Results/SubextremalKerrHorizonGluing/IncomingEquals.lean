module

public import TruthMines.Results.SubextremalKerrHorizonGluing.VacuumGauge

/-! Preservation of the exact incoming cut tensor data, including the normal trace. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

structure IncomingEquals (I : VacuumJetInitialData4) (J : DoubleNullJetData4) (z : Vec4) : Prop where
  lapse : I.Ω₀ z=J.Ω₀ z
  xx : I.g22 z=J.g22 z
  xy : I.g23 z=J.g23 z
  yy : I.g33 z=J.g33 z
  incoming : sameIncoming I J z
  normal : J.h33 z=normalH33 J z

lemma IncomingEquals.h33 {I : VacuumJetInitialData4} {J : DoubleNullJetData4} {z : Vec4}
    (h : IncomingEquals I J z) : (incomingJet I).h33 z=J.h33 z := by
  obtain ⟨a,b,c,d,e,f,g,h',i⟩:=h.incoming
  rw [h.normal]
  simp only [incomingJet,incomingRaw,normalH33]
  rw [h.xx,h.xy,h.yy,c,d,e,f,g,h']

theorem IncomingCompatible.of_reference {l u a : ℝ} {I : Bool→VacuumJetInitialData4}
    {J : Bool→DoubleNullJetData4}
    (hEq : ∀ c,∀ z∈(⟨c,l,u⟩:Patch).face,z 1=a→IncomingEquals (I c) (J c) z)
    (hTurn : ∀ c,∀ z∈(⟨c,l,u⟩:Patch).face,z 1=a→sameIncoming (I c) (halfTurnJetData4 (J c)) z)
    (hStereo : ∀ z∈annulusCylH4 l u (1/4),z 0=0→z 1=a→
      sameIncoming (I true) (stereoPullbackJetData4 (J false)) z) :
    IncomingCompatible l u I a := by
  refine ⟨?_,?_⟩
  · intro c z hz h1
    have hw : halfTurnPolar4 z∈(⟨c,l,u⟩:Patch).face :=
      ⟨halfTurnPolar4_mem_cylH4.mpr hz.1,by simp [halfTurnPolar4,hz.2]⟩
    obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩:=(hEq c _ hw (by simp [halfTurnPolar4,h1])).incoming
    have he := hTurn c z hz h1
    simpa only [sameIncoming,halfTurnJetData4,incomingJet,incomingRaw,e1,e2,e3,e4,e5,e6,e7,e8,e9] using he
  · intro z hz h0 h1
    have hw : stereoTransition4 z∈(⟨false,l,u⟩:Patch).face :=
      ⟨(stereoTransition4_mem_cylH4_of_annulus hz).1,by simp [stereoTransition4,h0]⟩
    have h := hEq false _ hw (by simp [stereoTransition4,h1])
    obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9⟩:=h.incoming
    have he := hStereo z hz h0 h1
    simp only [sameIncoming,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33,incomingJet,incomingRaw] at he ⊢
    rw [e1,e2,e3,e4,e5,e6,e7,e8,e9]
    have h33 := h.h33
    simp only [incomingJet,incomingRaw] at h33
    rw [h33]
    exact he

lemma lengthScaleJet_normalH33 (J : DoubleNullJetData4) {σ : ℝ} (hσ : σ≠0) {z : Vec4}
    (hd : J.g22 z*J.g33 z-(J.g23 z)^2≠0) (hx : J.g22 z≠0) :
    normalH33 (lengthScaleJet σ J) z=σ^2*normalH33 J z := by
  simp only [normalH33,lengthScaleJet,tracePair,squarePair]
  have hD : σ^2*J.g22 z*(σ^2*J.g33 z)-(σ^2*J.g23 z)^2=
      σ^4*(J.g22 z*J.g33 z-(J.g23 z)^2) := by ring
  rw [hD]
  field_simp [hσ,hd,hx] <;> ring

lemma scaleUJet_normalH33 (J : DoubleNullJetData4) (μ : ℝ) {z : Vec4}
    (hd : J.g22 z*J.g33 z-(J.g23 z)^2≠0) (hx : J.g22 z≠0) :
    normalH33 (scaleUJetData4 μ J) z=μ^2*normalH33 J z := by
  simp only [normalH33,scaleUJetData4,tracePair,squarePair]
  field_simp [hd,hx] <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Collar
