module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeInitialFit

/-! Undo the entrance optical normalization and match the actual initial BL sphere. -/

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

def entranceNormal : ℝ := (Real.exp (-C.L))^2

lemma entranceNormal_pos : 0<E.entranceNormal D C := sq_pos_of_pos (Real.exp_pos _)

def entrancePhysical (σ : ℝ) (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  lengthScaleJet σ (scaleUJetData4 (E.entranceNormal D C)⁻¹ (E.joinedHistory D C x c))

theorem entrancePhysical_spec {k : ℕ} (hk : 3≤k) {σ : ℝ} (hσ : 0<σ) {x : State X s}
    (hE : ∀ c,Einstein (⟨c,-4-D.δL/2,lateHi b (a x)⟩:Patch) k (E.joinedHistory D C x c)) :
    ∀ c,Einstein (⟨c,-4-D.δL/2,lateHi b (a x)⟩:Patch) k (E.entrancePhysical D C σ x c) :=
  fun c=>((hE c).scaleU hk (inv_pos.mpr (E.entranceNormal_pos D C))).lengthScale hk hσ

theorem entrancePhysical_match {k : ℕ} (hk : 3≤k) {σ : ℝ}
    (hσ : 0<σ) (hμ : σ*μ=1) (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    {x : State X s} (hu : 21<lateHi b (a x))
    (hE : ∀ c,Einstein (⟨c,-4-D.δL/2,lateHi b (a x)⟩:Patch) k (E.joinedHistory D C x c))
    (hJ : ∀ c,JetDataEqOn4 (cylH4 (-4-D.δL/2) (41/2)) (E.joinedHistory D C x c) (E.fullHistory D C x c))
    (hF : ∀ c,∀ z∈cylH4 (-4-E.initialWidth D) (-4+E.initialWidth D),
      let J:=E.fullHistory D C x c; let K:=E.native.scaledJet μ ((Real.exp (-C.L))^2) c
      J.Ω₀ z=K.Ω₀ z ∧ J.g22 z=K.g22 z ∧ J.g23 z=K.g23 z ∧ J.g33 z=K.g33 z ∧
      (z 0=0→z 1=(-4:ℝ)→J.b12 z=K.b12 z ∧ J.b13 z=K.b13 z ∧
        J.k22 z=K.k22 z ∧ J.k23 z=K.k23 z ∧ J.k33 z=K.k33 z ∧ J.w1 z=K.w1 z ∧
        J.h22 z=K.h22 z ∧ J.h23 z=K.h23 z ∧ J.w2 z=K.w2 z)) :
    ∃ Φ, MapsStartToBoyerLindquistSphere4 (-4) vK r₁ Φ ∧
      MatchesMetricTwoJetAlong4 k (-4) (E.initialWidth D)
        (fun c=>jetDoubleNullMetric4 (E.entrancePhysical D C σ x c))
        (fun c=>kerrIngoingPolarMetric4 c M₁ a₁)
        (fun c=>jetDoubleNullDomain4 (-4-D.δL/2) (lateHi b (a x)) (E.entrancePhysical D C σ x c))
        (fun _=>kerrPositiveRadiusDomain4) Φ := by
  let δ:=E.initialWidth D
  let ν:=E.entranceNormal D C
  let J:=E.entrancePhysical D C σ x
  let K:=E.native.jet
  have hν : 0<ν:=E.entranceNormal_pos D C
  have hδ : 0<δ:=E.initialWidth_pos D
  have hδD : δ≤D.δL/8:=min_le_left _ _
  have hδN : δ≤E.native.width/4:=min_le_right _ _
  have hA:=E.entrancePhysical_spec D C hk hσ hE
  have hSpec:=boyerLindquistCollarEnd_spec hk hM ha₁ hr₁
    (v_lo':=-4-D.δL/2) (v_hi':=lateHi b (a x)) (δ:=δ) (δ₁:=E.native.width) (v₁:=-4) (vK₁:=vK)
    hδ (by linarith [E.native.width_pos]) (by linarith [D.δLpos]) (by linarith [D.δLsmall])
    E.native.seed E.native.turn E.native.stereo E.native.cut
    (w1_init:=fun _ _=>0) (w2_init:=fun _ _=>0) (fun _=>contDiffOn_const) (fun _=>contDiffOn_const)
    (by intros;rfl) (by intros;rfl) (by intros;rfl) (by intros;rfl)
  have hInv (c : Bool) : lengthScaleJet σ (scaleUJetData4 ν⁻¹ (E.native.scaledJet μ ν c))=K c := by
    unfold NativeBL.scaledJet
    rw [scaleU_lengthScale,lengthScaleJet_comp,hμ,lengthScaleJet_one,
      scaleU_comp _ _ (inv_pos.mpr hν),inv_mul_cancel₀ hν.ne',scaleUJet_one]
  have heq (c : Bool) {z : Vec4} (hz : z∈cylH4 (-4-δ) (-4+δ)) :
      let T:=E.joinedHistory D C x c; let S:=E.native.scaledJet μ ν c
      T.Ω₀ z=S.Ω₀ z ∧ T.g22 z=S.g22 z ∧ T.g23 z=S.g23 z ∧ T.g33 z=S.g33 z ∧
      (z 0=0→z 1=(-4:ℝ)→T.b12 z=S.b12 z ∧ T.b13 z=S.b13 z ∧ T.k22 z=S.k22 z ∧
        T.k23 z=S.k23 z ∧ T.k33 z=S.k33 z ∧ T.w1 z=S.w1 z ∧ T.h22 z=S.h22 z ∧ T.h23 z=S.h23 z ∧ T.w2 z=S.w2 z) := by
    have hzJ : z∈cylH4 (-4-D.δL/2) (41/2):=
      ⟨⟨by linarith [hz.1.1,D.δLpos],by linarith [hz.1.2,D.δLsmall]⟩,hz.2⟩
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,_,_,e10,e11,_,e12,_,_,_⟩:=hJ c z hzJ
    obtain ⟨f0,f1,f2,f3,h⟩:=hF c z hz
    refine ⟨e0.trans f0,e1.trans f1,e2.trans f2,e3.trans f3,?_⟩
    intro h0 h1
    obtain ⟨f4,f5,f6,f7,f8,f9,f10,f11,f12⟩:=h h0 h1
    exact ⟨e4.trans f4,e5.trans f5,e6.trans f6,e7.trans f7,e8.trans f8,e9.trans f9,
      e10.trans f10,e11.trans f11,e12.trans f12⟩
  refine ⟨_,hSpec.2.2.2.1,?_⟩
  apply hSpec.2.2.2.2 (J_bridge:=J) (fun c=>(hA c).cd.of_le hk)
    (fun c=>(hA c).lapse) (fun c=>(hA c).xx) (fun c=>(hA c).det) (fun c=>(hA c).proj)
    (fun c=>(hA c).ricci)
    (fun c z hz h0=>⟨(hA c).normal z hz h0 2 2,(hA c).normal z hz h0 2 3,(hA c).normal z hz h0 0 1⟩)
  · intro c z hz
    change (J c).Ω₀ z=(K c).Ω₀ z ∧ (J c).g22 z=(K c).g22 z ∧ (J c).g23 z=(K c).g23 z ∧ (J c).g33 z=(K c).g33 z
    rw [←hInv c]
    obtain ⟨e0,e1,e2,e3,_⟩:=heq c hz
    simp only [J,entrancePhysical,lengthScaleJet,scaleUJetData4,ν,e0,e1,e2,e3]
    trivial
  · intro c z hz h0 h1
    change (J c).b12 z=(K c).b12 z ∧ (J c).b13 z=(K c).b13 z ∧ (J c).k22 z=(K c).k22 z ∧
      (J c).k23 z=(K c).k23 z ∧ (J c).k33 z=(K c).k33 z ∧ (J c).w1 z=(K c).w1 z ∧
      (J c).h22 z=(K c).h22 z ∧ (J c).h23 z=(K c).h23 z ∧ (J c).w2 z=(K c).w2 z
    rw [←hInv c]
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩:=(heq c hz).2.2.2.2 h0 h1
    simp only [J,entrancePhysical,lengthScaleJet,scaleUJetData4,ν,e0,e1,e2,e3,e4,e5,e6,e7,e8]
    trivial

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
