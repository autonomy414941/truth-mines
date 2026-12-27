module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeCompatibility
public import TruthMines.Results.SubextremalKerrHorizonGluing.ConstituentHistories
public import TruthMines.Results.SubextremalKerrHorizonGluing.OpticalAgreement

/-! The full nonlinear optical geometry has exactly the prescribed physical BL cut. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {M a r v vK : ℝ} (B : NativeBL M a r v vK)

theorem rays_at (c : Bool) (x : X) {z : Vec4} (hz : z∈cylH4 (v-B.width) (v+B.width)) (h0 : z 0=0) :
    (OpticalFields.ofRay (B.rays c)).Ω x z=(B.jet c).Ω₀ z ∧
    (OpticalFields.ofRay (B.rays c)).G 0 x z=(B.jet c).g22 z ∧
    (OpticalFields.ofRay (B.rays c)).G 1 x z=(B.jet c).g23 z ∧
    (OpticalFields.ofRay (B.rays c)).G 2 x z=(B.jet c).g33 z := by
  have e (i : Fin 3) : B.field c (Fin.castLE (by decide) i+1) x z=
      ![(B.jet c).g22 z,(B.jet c).g23 z,(B.jet c).g33 z] i := by
    fin_cases i <;> simp [field,incoming,freezeIncomingJet,jetComponent,projH4_eq_self h0]
  have hd : 0<area (B.field c 1) (B.field c 2) (B.field c 3) x z := by
    have h : 0<(B.jet c).g22 z*(B.jet c).g33 z-((B.jet c).g23 z)^2 := nativeZeroJet_det_pos (B.seed c) hz
    simpa [area,field,incoming,freezeIncomingJet,jetComponent,projH4_eq_self h0] using h
  have hg (i : Fin 3) : (OpticalFields.ofRay (B.rays c)).G i x z=B.field c (Fin.castLE (by decide) i+1) x z :=
    metricShape_reconstruct x z hd
  exact ⟨by simp [OpticalFields.ofRay,rays,RayFields.ofMetric,field,jetComponent,incoming,freezeIncomingJet,projH4_eq_self h0],
    (hg 0).trans (e 0),(hg 1).trans (e 1),(hg 2).trans (e 2)⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)

theorem assembled_native :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈(⟨c,-4-D.δL/2,21⟩:Patch).face,z 1=(-4:ℝ)→
      (D.assembled C c).Ω x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).Ω₀ z ∧
      (D.assembled C c).G 0 x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).g22 z ∧
      (D.assembled C c).G 1 x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).g23 z ∧
      (D.assembled C c).G 2 x z=(E.native.scaledJet μ ((Real.exp (-C.L))^2) c).g33 z := by
  filter_upwards [(D.initial false).lapse,(D.initial true).lapse,
    (D.initial false).intrinsic,(D.initial true).intrinsic] with x hf ht hi hj c z hz h1
  have hn := E.native.cut_in_native hz.1.2 h1
  have hA : z∈(⟨c,-4-D.δL/4,-4+D.δL/4⟩:Patch).face :=
    ⟨⟨⟨by rw [h1];linarith [D.δLpos],by rw [h1];linarith [D.δLpos]⟩,hz.1.2⟩,hz.2⟩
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
  have hG := E.native.rays_at c x hn hz.2
  have hP := D.assembled_left C c x (z:=z) (by rw [h1];linarith [D.δLpos])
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

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
