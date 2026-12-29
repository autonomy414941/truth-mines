module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativePulseData
public import TruthMines.Results.SubextremalKerrHorizonGluing.TerminalFullAngular

/-! Exact endpoint tensors after the true nonlinear terminal correction. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

structure TerminalFit (b : ℝ) (hb : |b|<1) (J : Bool→DoubleNullJetData4) : Prop where
  seed : ∀ c,∀ z∈cylH4 (9/8) (3/2),
    (J c).Ω₀ z=(unitKerrVacJet b hb c).Ω₀ z ∧
    (J c).g22 z=(unitKerrVacJet b hb c).g22 z ∧
    (J c).g23 z=(unitKerrVacJet b hb c).g23 z ∧
    (J c).g33 z=(unitKerrVacJet b hb c).g33 z
  shift : ∀ c p,normSq2 p<4→
    (J c).b12 (terminal p)=(unitKerrVacJet b hb c).b12 (terminal p) ∧
    (J c).b13 (terminal p)=(unitKerrVacJet b hb c).b13 (terminal p)
  first : ∀ c p,normSq2 p<4→∀ i,
    K (J c) i (terminal p)=K (unitKerrVacJet b hb c) i (terminal p)
  second : ∀ c p,normSq2 p<4→∀ i,
    Pulse.H (J c) i (terminal p)=Pulse.H (unitKerrVacJet b hb c) i (terminal p)+
      2*((J c).w1 (terminal p)-(unitKerrVacJet b hb c).w1 (terminal p))*K (unitKerrVacJet b hb c) i (terminal p)

namespace EntranceSetup

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)
variable (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hs : 24≤s+1)

include hM ha₁ hr₁ hμ ha ha0 hs

theorem native_rightOptics :
    ∀ᶠ x in 𝓝 0,∀ c,∀ z∈cylH4 (9/8) (3/2),
      (E.nativeHistory D C x c).Ω₀ z=(unitKerrVacJet b hb c).Ω₀ z ∧
      (E.nativeHistory D C x c).g22 z=(unitKerrVacJet b hb c).g22 z ∧
      (E.nativeHistory D C x c).g23 z=(unitKerrVacJet b hb c).g23 z ∧
      (E.nativeHistory D C x c).g33 z=(unitKerrVacJet b hb c).g33 z := by
  filter_upwards [E.nativeHistory_optics D C hM ha₁ hr₁ hμ ha ha0 hs,
    eventually_all.mpr (fun c=>pulseRadius_right (X:=X) b hb s c R)] with x hO hR c z hz
  have hz' : z∈strip:=⟨⟨by linarith [hz.1.1],hz.1.2⟩,hz.2⟩
  have hq : (1/16:ℝ) < |z 1-1| := lt_of_lt_of_le (by linarith [hz.1.1]) (le_abs_self _)
  obtain ⟨hΩ,hG⟩:=hO c z hz'
  obtain ⟨g1,g2,g3⟩:=unitKerrVacJet_g_eq b hb c z
  have hmetric (i : Fin 3) : metricOf (E.nativeHistory D C x c) i z=referenceComponent b i (angle z) := by
    rw [hG i,pulseMetric,hR c z hz,pulseAngular_off b hb s c R x i hq]
    norm_num
  exact ⟨hΩ.trans ((pulseLapse_off b hb s c x hq).trans (unitKerrVacJet_Ω₀_eq b hb c z).symm),
    (hmetric 0).trans g1.symm,(hmetric 1).trans g2.symm,(hmetric 2).trans g3.symm⟩

theorem native_rightShift :
    ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→
      (E.nativeHistory D C x c).b12 (terminal p)=(unitKerrVacJet b hb c).b12 (terminal p) ∧
      (E.nativeHistory D C x c).b13 (terminal p)=(unitKerrVacJet b hb c).b13 (terminal p) := by
  filter_upwards [E.native_terminal_shift D C hM ha₁ hr₁ hμ ha ha0 hs] with x hx c p hp
  have hS:=unitKerr_shift_cut_full b hb c hp (t:=1/4) (by norm_num)
  have hC : boost (unitKerrKappa b) (1/4) (slicePt4 p)=terminal p:=right_cut _ _
  have h0 : slicePt4 p=rayPt p 1 := by ext i;fin_cases i<;>simp [slicePt4,rayPt]
  have h1 := hS.b12
  have h2 := hS.b13
  rw [hC,h0] at h1 h2
  obtain ⟨e1,e2⟩:=hx c p hp
  change (E.nativeHistory D C x c).b12 (terminal p)=_ at e1
  change (E.nativeHistory D C x c).b13 (terminal p)=_ at e2
  have he : affineTerminal b=Real.exp (unitKerrKappa b*(1/4)) := by unfold affineTerminal killingTime;congr 1;ring
  rw [he] at e1 e2
  exact ⟨e1.trans h1.symm,e2.trans h2.symm⟩

theorem native_terminal_fit :
    ∀ᶠ x in 𝓝 0,Vanishes (diffK (E.nativeHistory D C)) x→PureTrace b (diffH (E.nativeHistory D C)) x→
      TerminalFit b hb (E.nativeHistory D C x) := by
  let J:=E.nativeHistory D C
  have hA:=E.nativeHistory_spec D C hM ha₁ hr₁ hμ ha ha0 (k:=3) le_rfl hs
  have hBase:=E.nativeHistory_base D C hM ha₁ hr₁ hμ ha ha0 hs
  have hBaseG (c : Bool) (p : Pt2) (hp : normSq2 p<4) :
      (J 0 c).g22 (terminal p)=unitKerrHorG22 b p ∧ (J 0 c).g23 (terminal p)=unitKerrHorG23 b p ∧
        (J 0 c).g33 (terminal p)=unitKerrHorG33 b p := by
    obtain ⟨_,e1,e2,e3,_⟩:=hBase c (terminal p) (terminal_mem hp)
    obtain ⟨a1,a2,a3⟩:=unitKerrVacJet_g_eq b hb c (terminal p)
    exact ⟨e1.trans (by simpa [terminal] using a1),e2.trans (by simpa [terminal] using a2),
      e3.trans (by simpa [terminal] using a3)⟩
  filter_upwards [hA.2,E.native_rightOptics D C hM ha₁ hr₁ hμ ha ha0 hs,
    E.native_rightShift D C hM ha₁ hr₁ hμ ha ha0 hs] with x hx hS hB hK hH
  have hM' (c : Bool) (p : Pt2) (hp : normSq2 p<4) :
      (J x c).g22 (terminal p)=(J 0 c).g22 (terminal p) ∧
        (J x c).g23 (terminal p)=(J 0 c).g23 (terminal p) ∧ (J x c).g33 (terminal p)=(J 0 c).g33 (terminal p) := by
    have hz : terminal p∈cylH4 (9/8) (3/2):=⟨by norm_num [terminal],by simpa [terminal,normSq2] using hp⟩
    obtain ⟨_,e1,e2,e3⟩:=hS c (terminal p) hz
    obtain ⟨_,f1,f2,f3,_⟩:=hBase c (terminal p) (terminal_mem hp)
    exact ⟨e1.trans f1.symm,e2.trans f2.symm,e3.trans f3.symm⟩
  have hH':=terminal_full_angular (J:=J) (x:=x) (by norm_num : 2≤3)
    hx.1 hA.2.self_of_nhds.1 hBaseG hM' hK hH
  refine ⟨hS,hB,?_,?_⟩
  · intro c p hp i
    obtain ⟨_,_,_,_,_,_,e1,e2,e3,_⟩:=hBase c (terminal p) (terminal_mem hp)
    have he:=sub_eq_zero.mp (hK i c p hp)
    change K (J x c) i (terminal p)=K (J 0 c) i (terminal p) at he
    rw [he]
    fin_cases i
    · exact e1
    · exact e2
    · exact e3
  · intro c p hp i
    obtain ⟨_,_,_,_,_,_,k1,k2,k3,w1,_,_,e1,e2,e3⟩:=hBase c (terminal p) (terminal_mem hp)
    have he:=hH' i c p hp
    change Pulse.H (J x c) i (terminal p)-Pulse.H (J 0 c) i (terminal p)-
      2*((J x c).w1 (terminal p)-(J 0 c).w1 (terminal p))*K (J 0 c) i (terminal p)=0 at he
    rw [w1] at he
    fin_cases i
    · change (J x c).h22 (terminal p)-(J 0 c).h22 (terminal p)-_*(J 0 c).k22 (terminal p)=0 at he
      rw [e1,k1] at he
      change (J x c).h22 (terminal p)=(unitKerrVacJet b hb c).h22 (terminal p)+
        2*((J x c).w1 (terminal p)-(unitKerrVacJet b hb c).w1 (terminal p))*(unitKerrVacJet b hb c).k22 (terminal p)
      linarith only [he]
    · change (J x c).h23 (terminal p)-(J 0 c).h23 (terminal p)-_*(J 0 c).k23 (terminal p)=0 at he
      rw [e2,k2] at he
      change (J x c).h23 (terminal p)=(unitKerrVacJet b hb c).h23 (terminal p)+
        2*((J x c).w1 (terminal p)-(unitKerrVacJet b hb c).w1 (terminal p))*(unitKerrVacJet b hb c).k23 (terminal p)
      linarith only [he]
    · change (J x c).h33 (terminal p)-(J 0 c).h33 (terminal p)-_*(J 0 c).k33 (terminal p)=0 at he
      rw [e3,k3] at he
      change (J x c).h33 (terminal p)=(unitKerrVacJet b hb c).h33 (terminal p)+
        2*((J x c).w1 (terminal p)-(unitKerrVacJet b hb c).w1 (terminal p))*(unitKerrVacJet b hb c).k33 (terminal p)
      linarith only [he]

end EntranceSetup
end TruthMines.SubextremalKerrHorizonGluing.Correction
