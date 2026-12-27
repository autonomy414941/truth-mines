module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NativeIncoming

/-! Exact chart compatibility of all prescribed native BL transverse fields,
including the normal trace needed for stereographic covariance. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {M a r v vK : ℝ} (B : NativeBL M a r v vK)
    (hM : 0≤M) (ha : |a|≤M) (hr : kerrOuterHorizonRadius M a<r)

def scaledJet (μ ν : ℝ) (c : Bool) : DoubleNullJetData4 :=
  lengthScaleJet μ (scaleUJetData4 ν (B.jet c))

lemma cut_in_native {z : Vec4} (hz : (z 2)^2+(z 3)^2<4) (h1 : z 1=v) :
    z∈cylH4 (v-B.width) (v+B.width) :=
  ⟨⟨by rw [h1];linarith [B.width_pos],by rw [h1];linarith [B.width_pos]⟩,hz⟩

lemma scaledJet_normal {μ ν : ℝ} (hμ : 0<μ) (c : Bool) {z : Vec4}
    (hz : z∈cylH4 (v-B.width) (v+B.width)) (h0 : z 0=0) :
    (B.scaledJet μ ν c).h33 z=normalH33 (B.scaledJet μ ν c) z := by
  have hD := nativeZeroJet_det_pos (B.seed c) hz
  have hL := nativeZeroJet_xx_pos (B.seed c) hz
  have hRic : ricci4 (jetDoubleNullMetric4 (B.jet c)) z 0 0=0 :=
    doubleNullCubicCollarJet4_ricci_zero_on_H (B.seed c) (w1_init:=fun _=>0) (w2_init:=fun _=>0)
      contDiffOn_const contDiffOn_const hz h0 0 0
  have hN := normalH33_eq (nativeZeroJet_cd (B.seed c) 2)
    (fun w _=>nativeZeroJet_lapse_pos (B.seed c) w)
    (fun _ hw=>nativeZeroJet_xx_pos (B.seed c) hw)
    (fun _ hw=>nativeZeroJet_det_pos (B.seed c) hw) hz h0 hRic
  change (B.jet c).h33 z=normalH33 (B.jet c) z at hN
  unfold scaledJet
  rw [lengthScaleJet_normalH33 (scaleUJetData4 ν (B.jet c)) hμ.ne' hD.ne' hL.ne',scaleUJet_normalH33 (B.jet c) ν hD.ne' hL.ne',←hN]
  simp [lengthScaleJet,scaleUJetData4]

include hM ha hr in
theorem incomingCut_compatible {μ ν l u : ℝ} (hμ : 0<μ)
    (F : Bool→OpticalFields X) (x : X)
    (hSeed : ∀ c,∀ z∈(⟨c,l,u⟩:Patch).face,z 1=v→
      (F c).Ω x z=(B.scaledJet μ ν c).Ω₀ z ∧ (F c).G 0 x z=(B.scaledJet μ ν c).g22 z ∧
      (F c).G 1 x z=(B.scaledJet μ ν c).g23 z ∧ (F c).G 2 x z=(B.scaledJet μ ν c).g33 z) :
    IncomingCompatible l u
      (fun c=>(B.incomingCut μ ν c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) v := by
  let I := fun c=>(B.incomingCut μ ν c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x
  let J := B.scaledJet μ ν
  have hIn (c : Bool) (z : Vec4) (h0 : z 0=0) (h1 : z 1=v) : sameIncoming (I c) (J c) z :=
    B.incomingCut_matches μ ν c x _ _ _ _ h0 h1
  have hEq (c : Bool) (z : Vec4) (hz : z∈(⟨c,l,u⟩:Patch).face) (h1 : z 1=v) :
      IncomingEquals (I c) (J c) z := by
    obtain ⟨e0,e1,e2,e3⟩ := hSeed c z hz h1
    exact ⟨e0,e1,e2,e3,hIn c z hz.2 h1,B.scaledJet_normal hμ c (B.cut_in_native hz.1.2 h1) hz.2⟩
  let d:=B.width/2
  have hd : 0<d:=half_pos B.width_pos
  have h := boyerLindquistCollarEnd_spec (k:=3) (by omega) hM ha hr
    (δ₁:=B.width) (δ:=d) (v_lo':=v-d) (v_hi':=v+d) hd (by unfold d; linarith [B.width_pos]) le_rfl le_rfl
    B.seed B.turn B.stereo B.cut (w1_init:=fun _ _=>0) (w2_init:=fun _ _=>0)
    (fun _=>contDiffOn_const) (fun _=>contDiffOn_const)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  refine IncomingCompatible.of_reference (I:=I) (J:=J) hEq ?_ ?_
  · intro c z hz h1
    have hN:=B.cut_in_native hz.1.2 h1
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩:=(h.2.1 c).2 z hN hz.2 h1
    obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩:=hIn c z hz.2 h1
    simp only [sameIncoming,J,halfTurnJetData4] at f0 f1 f2 f3 f4 f5 f6 f7 f8 ⊢
    rw [f0,f1,f2,f3,f4,f5,f6,f7,f8]
    change -(B.jet c).b12 (halfTurnPolar4 z)=(B.jet c).b12 z at e0
    change -(B.jet c).b13 (halfTurnPolar4 z)=(B.jet c).b13 z at e1
    change (B.jet c).k22 (halfTurnPolar4 z)=(B.jet c).k22 z at e2
    change (B.jet c).k23 (halfTurnPolar4 z)=(B.jet c).k23 z at e3
    change (B.jet c).k33 (halfTurnPolar4 z)=(B.jet c).k33 z at e4
    change (B.jet c).w1 (halfTurnPolar4 z)=(B.jet c).w1 z at e5
    change (B.jet c).h22 (halfTurnPolar4 z)=(B.jet c).h22 z at e6
    change (B.jet c).h23 (halfTurnPolar4 z)=(B.jet c).h23 z at e7
    change (B.jet c).w2 (halfTurnPolar4 z)=(B.jet c).w2 z at e8
    simp [scaledJet,lengthScaleJet,scaleUJetData4,←e0,←e1,e2,e3,e4,e5,e6,e7,e8] <;> ring
  · intro z hz h0 h1
    have hN : z∈annulusCylH4 (v-B.width) (v+B.width) (1/4) :=
      ⟨B.cut_in_native hz.1.2 h1,hz.2⟩
    have eG := h.2.2.1.1 z hN
    obtain ⟨_,g0,g1,g2⟩:=eG
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩:=h.2.2.1.2 z hN h0 h1
    have eH := nativeZeroJet_stereo_h33 B.seed hN h0 ⟨g0,g1,g2,e2,e3,e4,e5,e6,e7⟩
    obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩:=hIn true z h0 h1
    unfold sameIncoming at *
    rw [f0,f1,f2,f3,f4,f5,f6,f7,f8]
    -- Each tensor component is homogeneous under the two constant gauges.
    simp only [J,scaledJet,lengthScaleJet,scaleUJetData4,stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,
      stereoPullSym22,stereoPullSym23,stereoPullSym33] at ⊢
    simp only [stereoPullbackJetData4,stereoPullVec2,stereoPullVec3,stereoPullSym22,stereoPullSym23,stereoPullSym33] at e0 e1 e2 e3 e4 e5 e6 e7 e8 eH
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      first
      | rw [show (B.jet true).b12 z=_ from e0]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).b13 z=_ from e1]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).k22 z=_ from e2]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).k23 z=_ from e3]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).k33 z=_ from e4]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).w1 z=_ from e5]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).h22 z=_ from e6]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).h23 z=_ from e7]; simp only [jet,nativeZeroJet] <;> ring
      | rw [show (B.jet true).w2 z=_ from e8]; simp only [jet,nativeZeroJet] <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Collar.NativeBL
