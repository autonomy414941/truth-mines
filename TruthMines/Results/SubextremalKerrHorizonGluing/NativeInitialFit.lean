module
public import TruthMines.Results.SubextremalKerrHorizonGluing.PositiveNeckJoin
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalGaugeAlgebra

/-! The entire native BL collar, not only its central cut, is recovered at the initial end. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)


def initialWidth : ℝ := min (D.δL/8) (E.native.width/4)

lemma initialWidth_pos : 0<E.initialWidth D := lt_min (by linarith [D.δLpos]) (by linarith [E.native.width_pos])

theorem assembled_native_collar :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈cylH4 (-4-E.initialWidth D) (-4+E.initialWidth D),z 0=0→
      (D.assembled C c).Ω x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).Ω₀ z ∧
      (D.assembled C c).G 0 x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).g22 z ∧
      (D.assembled C c).G 1 x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).g23 z ∧
      (D.assembled C c).G 2 x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).g33 z := by
  filter_upwards [(D.initial false).lapse,(D.initial true).lapse,
    (D.initial false).intrinsic,(D.initial true).intrinsic] with x hf ht hi hj c z hz hz0
  have hdL : E.initialWidth D≤D.δL/8:=min_le_left _ _
  have hdN : E.initialWidth D≤E.native.width/4:=min_le_right _ _
  have hn : z∈cylH4 (-4-E.native.width) (-4+E.native.width) :=
    ⟨⟨by linarith [hz.1.1,E.native.width_pos],by linarith [hz.1.2,E.native.width_pos]⟩,hz.2⟩
  have hA : z∈(⟨c,-4-D.δL/4,-4+D.δL/4⟩:Patch).face :=
    ⟨⟨⟨by linarith [hz.1.1,D.δLpos],by linarith [hz.1.2,D.δLpos]⟩,hz.2⟩,hz0⟩
  have hB : ((E.native.rays c).scale μ).Ω x z=(D.left c).Ω x z := by
    cases c
    · exact hf hA.1
    · exact ht hA.1
  have hD : ((E.native.rays c).scale μ).φ x z=(D.left c).φ x z ∧
      ((E.native.rays c).scale μ).S 0 x z=(D.left c).S 0 x z ∧
      ((E.native.rays c).scale μ).S 1 x z=(D.left c).S 1 x z ∧
      ((E.native.rays c).scale μ).S 2 x z=(D.left c).S 2 x z := by
    cases c
    · exact hi z hA
    · exact hj z hA
  have hG := E.native.rays_at c x hn hz0
  have hP := D.assembled_left C c x (z:=z) (by linarith [hz.1.2,D.δLsmall])
  have hsqrt : Real.sqrt ((Real.exp (-C.L))^2)=Real.exp (-C.L) := Real.sqrt_sq (Real.exp_pos _).le
  obtain ⟨e0,e1,e2,e3⟩ := hG
  obtain ⟨f0,f1,f2,f3⟩ := hD
  refine ⟨?_,?_,?_,?_⟩
  · rw [hP.1]
    change Real.exp (-C.L)*(D.left c).Ω x z=_
    rw [←hB]
    change Real.exp (-C.L)*(μ*(OpticalFields.ofRay (E.native.rays c)).Ω x z)=_
    rw [e0]
    simp [NativeBL.scaledJet,lengthScaleJet,scaleUJetData4,hsqrt]
    ring
  · rw [show (D.assembled C c).G 0 x z=(D.leftPart C c).G 0 x z from congrFun hP.2 0]
    change ((D.left c).φ x z)^2*(D.left c).S 0 x z=_
    rw [←f0,←f1]
    change (μ*(E.native.rays c).φ x z)^2*(E.native.rays c).S 0 x z=_
    change (E.native.rays c).φ x z^2*(E.native.rays c).S 0 x z=(E.native.jet c).g22 z at e1
    simp only [NativeBL.scaledJet,lengthScaleJet,scaleUJetData4]
    rw [←e1];ring
  · rw [show (D.assembled C c).G 1 x z=(D.leftPart C c).G 1 x z from congrFun hP.2 1]
    change ((D.left c).φ x z)^2*(D.left c).S 1 x z=_
    rw [←f0,←f2]
    change (μ*(E.native.rays c).φ x z)^2*(E.native.rays c).S 1 x z=_
    change (E.native.rays c).φ x z^2*(E.native.rays c).S 1 x z=(E.native.jet c).g23 z at e2
    simp only [NativeBL.scaledJet,lengthScaleJet,scaleUJetData4]
    rw [←e2];ring
  · rw [show (D.assembled C c).G 2 x z=(D.leftPart C c).G 2 x z from congrFun hP.2 2]
    change ((D.left c).φ x z)^2*(D.left c).S 2 x z=_
    rw [←f0,←f3]
    change (μ*(E.native.rays c).φ x z)^2*(E.native.rays c).S 2 x z=_
    change (E.native.rays c).φ x z^2*(E.native.rays c).S 2 x z=(E.native.jet c).g33 z at e3
    simp only [NativeBL.scaledJet,lengthScaleJet,scaleUJetData4]
    rw [←e3];ring


theorem full_initial_fit {r : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤r) (hs : r+21≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈cylH4 (-4-E.initialWidth D) (-4+E.initialWidth D),
      let J:=E.fullHistory D C x c; let K:=E.native.scaledJet μ ((Real.exp (-C.L))^2) c
      J.Ω₀ z=K.Ω₀ z ∧ J.g22 z=K.g22 z ∧ J.g23 z=K.g23 z ∧ J.g33 z=K.g33 z ∧
      (z 0=0→z 1=(-4:ℝ)→J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z ∧
        J.k22 z=K.k22 z ∧ J.k23 z=K.k23 z ∧ J.k33 z=K.k33 z ∧ J.w1 z=K.w1 z ∧
        J.h22 z=K.h22 z ∧ J.h23 z=K.h23 z ∧ J.w2 z=K.w2 z) := by
  have hP:=E.fullOptical_pair D C hM ha₁ hr₁ ha ha0 hk hs
  filter_upwards [(E.fullHistory_spec D C hM ha₁ hr₁ hμ ha ha0 hk hs).2,
    E.assembled_native_collar D C] with x hF hS c z hz
  let J:=E.fullHistory D C x c
  let K:=E.native.scaledJet μ ((Real.exp (-C.L))^2) c
  have hdL : E.initialWidth D≤D.δL/8:=min_le_left _ _
  have hdN : E.initialWidth D≤E.native.width/4:=min_le_right _ _
  have hzF : z∈cylH4 (-4-D.δL/2) 21:=⟨⟨by linarith [hz.1.1,D.δLpos],by linarith [hz.1.2,D.δLsmall]⟩,hz.2⟩
  have hzN : z∈cylH4 (-4-E.native.width) (-4+E.native.width):=
    ⟨⟨by linarith [hz.1.1,E.native.width_pos],by linarith [hz.1.2,E.native.width_pos]⟩,hz.2⟩
  have hprojJ:=(hF.1 c).proj z hzF
  have hprojK:=lengthScaleJet_proj (projInvOn_scaleUJetData4 ((Real.exp (-C.L))^2) (nativeZeroJet_proj (E.native.seed c))) μ z hzN
  have hOpt:=(hF.1 c).optical_same (hP.geo c) (projH4 z)
  obtain ⟨u0,u1,u2,u3⟩:=hS c (projH4 z) (projH4_mem_cylH4.mpr hz) (projH4_zero _)
  obtain ⟨j0,j1,j2,j3,_⟩:=hprojJ
  obtain ⟨k0,k1,k2,k3,_⟩:=hprojK
  refine ⟨j0.symm.trans (hOpt.1.trans (u0.trans k0)),j1.symm.trans ((congrFun hOpt.2 0).trans (u1.trans k1)),
    j2.symm.trans ((congrFun hOpt.2 1).trans (u2.trans k2)),j3.symm.trans ((congrFun hOpt.2 2).trans (u3.trans k3)),?_⟩
  intro h0 h1
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩:=(hF.1 c).start z ⟨hzF,h0⟩ h1
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩:=E.native.incomingCut_matches μ ((Real.exp (-C.L))^2) c x
    (D.assembled C c).Ω ((D.assembled C c).G 0) ((D.assembled C c).G 1) ((D.assembled C c).G 2) h0 h1
  exact ⟨e0.trans f0,e1.trans f1,e2.trans f2,e3.trans f3,e4.trans f4,e5.trans f5,e6.trans f6,e7.trans f7,e8.trans f8⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
