module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeEndGauge
public import TruthMines.Results.SubextremalKerrHorizonGluing.HorizonCollar

/-! Match the corrected terminal jet to the genuine ingoing Kerr metric. -/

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

theorem unit_end_match {k : ℕ} (hk : 3≤k) {x : State X s}
    (hFit : TerminalFit b hb (E.nativeHistory D C x))
    (hE : ∀ c,Einstein (⟨c,1/4,5/4⟩:Patch) (k+11) (E.endHistory D C x c))
    (hC : Compatible (1/4) (5/4) (E.endHistory D C x)) :
    ∃ Φ, MapsEndToSubextremalKerrHorizon4 1 (1/16) 1 (unitKerrSpin b) Φ ∧
      MatchesMetricTwoJetAlong4 k 1 (1/16)
        (fun c=>jetDoubleNullMetric4 (E.endHistory D C x c))
        (fun c=>kerrIngoingPolarMetric4 c 1 (unitKerrSpin b))
        (fun c=>jetDoubleNullDomain4 (1/4) (5/4) (E.endHistory D C x c))
        (fun _=>kerrPositiveRadiusDomain4) Φ := by
  let J:=E.endHistory D C x
  let w1 (c : Bool) (z : Vec4):=(J c).w1 (collarInitSlice4 1 z)
  let w2 (c : Bool) (z : Vec4):=(J c).w2 (collarInitSlice4 1 z)
  have hmap : MapsTo (collarInitSlice4 1) (cylH4 0 2) (cylH4 (1/4) (5/4)) := by
    intro z hz
    exact ⟨by norm_num [collarInitSlice4],by simpa [collarInitSlice4] using hz.2⟩
  have hw1 (c : Bool) : ContDiffOn ℝ (((k+11:ℕ):ℕ∞):WithTop ℕ∞) (w1 c) (cylH4 0 2) :=
    (hE c).cd.hw1.comp (contDiff_collarInitSlice4 1).contDiffOn hmap
  have hw2 (c : Bool) : ContDiffOn ℝ (((k+4:ℕ):ℕ∞):WithTop ℕ∞) (w2 c) (cylH4 0 2) :=
    ((hE c).cd.of_le (by omega : k+4≤k+11)).hw2.comp (contDiff_collarInitSlice4 1).contDiffOn hmap
  have ht (c : Bool) (z : Vec4) (hz : z∈cylH4 0 2) (h0 : z 0=0) (h1 : z 1=1) :
      w1 c (halfTurnPolar4 z)=w1 c z ∧ w2 c (halfTurnPolar4 z)=w2 c z := by
    have hz' : z∈cylH4 (1/4) (5/4):=⟨by rw [h1];norm_num,hz.2⟩
    have hturn:=hC.turn c z hz'
    change (J c).w1 (collarInitSlice4 1 (halfTurnPolar4 z))=(J c).w1 (collarInitSlice4 1 z) ∧
      (J c).w2 (collarInitSlice4 1 (halfTurnPolar4 z))=(J c).w2 (collarInitSlice4 1 z)
    rw [show collarInitSlice4 1 z=z from collarInitSlice4_eq_self h0 h1,
      show collarInitSlice4 1 (halfTurnPolar4 z)=halfTurnPolar4 z from collarInitSlice4_eq_self
        (by simpa [halfTurnPolar4] using h0) (by simpa [halfTurnPolar4] using h1)]
    exact ⟨hturn.2.2.2.2.2.2.2.2.2.1.symm,hturn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
  have hst (z : Vec4) (hz : z∈annulusCylH4 0 2 (1/4)) (h0 : z 0=0) (h1 : z 1=1) :
      w1 true z=w1 false (stereoTransition4 z) ∧ w2 true z=w2 false (stereoTransition4 z) := by
    have hz' : z∈annulusCylH4 (1/4) (5/4) (1/4):=⟨⟨by rw [h1];norm_num,hz.1.2⟩,hz.2⟩
    have he:=hC.stereo z hz'
    have q0:=collarInitSlice4_eq_self h0 h1
    have q1 : collarInitSlice4 1 (stereoTransition4 z)=stereoTransition4 z :=
      collarInitSlice4_eq_self (by simpa [stereoTransition4] using h0) (by simpa [stereoTransition4] using h1)
    change (J true).w1 (collarInitSlice4 1 z)=(J false).w1 (collarInitSlice4 1 (stereoTransition4 z)) ∧
      (J true).w2 (collarInitSlice4 1 z)=(J false).w2 (collarInitSlice4 1 (stereoTransition4 z))
    rw [q0,q1]
    exact ⟨he.2.2.2.2.2.2.2.2.2.1,he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hSpec:=horizonCollarEnd_spec hk (v_lo:=0) (v_hi:=2) (v_lo':=1/4) (v_hi':=5/4)
    (v₃:=1) (δ:=1/16) (M_f:=1) (a_f:=unitKerrSpin b)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (abs_unitKerrSpin_lt_one hb).le
    hw1 hw2 (fun c z hz h0 h1=>(ht c z hz h0 h1).1) (fun c z hz h0 h1=>(ht c z hz h0 h1).2)
    (fun z hz h0 h1=>(hst z hz h0 h1).1) (fun z hz h0 h1=>(hst z hz h0 h1).2)
  let A (c : Bool):=unitKerrVacJet b hb c
  let B (c : Bool):=doubleNullCubicCollarJet4 (unitKerrSliceData b hb c) (hw1 c) (w2 c)
  let Φ (c : Bool):=doubleNullCubicCollarPhi4 (unitKerrSliceData b hb c) (hw1 c) (w2 c)
  have hSub {z : Vec4} (hz : z∈cylH4 (1-1/16) (1+1/16)) : z∈cylH4 0 2 :=
    ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  refine ⟨Φ,hSpec.2.2.2.1,?_⟩
  apply hSpec.2.2.2.2 (J_bridge:=J) (fun c=>(hE c).cd.of_le (by omega))
    (fun c=>(hE c).lapse) (fun c=>(hE c).xx) (fun c=>(hE c).det)
    (fun c=>(hE c).proj) (fun c=>(hE c).ricci)
    (fun c z hz h0=>⟨(hE c).normal z hz h0 2 2,(hE c).normal z hz h0 2 3,(hE c).normal z hz h0 0 1⟩)
  · intro c z hz
    have hh : z∈cylH4 (7/8) (5/4):=⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
    exact E.endHistory_seed D C hFit c hh
  · intro c z hz h0 h1
    change (J c).b12 z=(B c).b12 z ∧ (J c).b13 z=(B c).b13 z ∧
      (J c).k22 z=(B c).k22 z ∧ (J c).k23 z=(B c).k23 z ∧ (J c).k33 z=(B c).k33 z ∧
      (J c).w1 z=(B c).w1 z ∧ TraceDeterminesCut (J c) (B c) z ∧ (J c).w2 z=(B c).w2 z
    obtain ⟨b1,b2,k1,k2,k3,h1',h2',h3'⟩:=E.endHistory_incoming D C hFit c hz.2 h0 h1
    have hAcd : ContDiffOn ℝ (((k+11:ℕ):ℕ∞):WithTop ℕ∞)
        (unitKerrStatW1Init b hb c) (cylH4 0 2) :=
      (contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)
    have hAo:=doubleNullCubicCollarJet4_at_v0 (unitKerrSliceData b hb c) hAcd
      (w2_init:=fun _=>0) contDiffOn_const
    have hBo:=doubleNullCubicCollarJet4_at_v0 (unitKerrSliceData b hb c) (hw1 c) (hw2 c)
    obtain ⟨aw1,_⟩:=hAo.1 z (hSub hz) h0 h1
    obtain ⟨bw1,bw2⟩:=hBo.1 z (hSub hz) h0 h1
    obtain ⟨ah1,ah2,_⟩:=hAo.2 z (hSub hz) h0
    obtain ⟨bh1,bh2,_⟩:=hBo.2 z (hSub hz) h0
    let Z:=doubleNullCubicCollarJet4 (r:=k) (unitKerrSliceData b hb c)
      (w1_init:=fun _=>0) contDiffOn_const (fun _=>0)
    change (A c).w1 z=unitKerrStatW1Init b hb c z at aw1
    change (B c).w1 z=w1 c z at bw1
    change (B c).w2 z=w2 c z at bw2
    change (A c).h22 z=Z.h22 z+2*unitKerrStatW1Init b hb c (collarInitSlice4 1 z)*Z.k22 z at ah1
    change (A c).h23 z=Z.h23 z+2*unitKerrStatW1Init b hb c (collarInitSlice4 1 z)*Z.k23 z at ah2
    change (B c).h22 z=Z.h22 z+2*w1 c (collarInitSlice4 1 z)*Z.k22 z at bh1
    change (B c).h23 z=Z.h23 z+2*w1 c (collarInitSlice4 1 z)*Z.k23 z at bh2
    rw [collarInitSlice4_eq_self h0 h1,←aw1] at ah1 ah2
    rw [collarInitSlice4_eq_self h0 h1] at bh1 bh2
    have ew1 : w1 c z=(J c).w1 z := by simp [w1,collarInitSlice4_eq_self h0 h1]
    have ew2 : w2 c z=(J c).w2 z := by simp [w2,collarInitSlice4_eq_self h0 h1]
    rw [ew1] at bw1 bh1 bh2
    rw [ew2] at bw2
    have ek1 : Z.k22 z=(A c).k22 z:=rfl
    have ek2 : Z.k23 z=(A c).k23 z:=rfl
    rw [ek1] at ah1 bh1
    rw [ek2] at ah2 bh2
    refine ⟨b1,b2,k1,k2,k3,bw1.symm,?_,bw2.symm⟩
    intro _
    exact ⟨by linarith only [h1',ah1,bh1],by linarith only [h2',ah2,bh2]⟩

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
