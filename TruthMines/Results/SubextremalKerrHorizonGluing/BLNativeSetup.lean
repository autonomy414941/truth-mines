module

public import TruthMines.Results.SubextremalKerrHorizonGluing.NormalTraceCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.ConformalFields
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalMetricScale

/-! The native BL collar, with represented exact incoming fields. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization TruthMines.BlackHoleUniqueness

structure NativeBL (M a r v vK : ℝ) where
  width : ℝ
  width_pos : 0<width
  expansion : ℝ
  expansion_pos : 0<expansion
  seed : ∀ c : Bool,OutgoingNullSliceData4 (v-width) (v+width) v 0
    kerrPositiveRadiusDomain4 (kerrIngoingPolarMetric4 c M a) (blSlicePhi0 c M a v vK r)
  turn : ∀ c z,z∈cylH4 (v-width) (v+width)  → 
    halfTurnPolar4 (blSlicePhi0 c M a v vK r z)=blSlicePhi0 c M a v vK r (halfTurnPolar4 z)
  stereo : ∀ z∈annulusCylH4 (v-width) (v+width) (1/4),
    (blSlicePhi0 true M a v vK r z 2)^2+(blSlicePhi0 true M a v vK r z 3)^2≠0 ∧
    stereoTransition4 (blSlicePhi0 true M a v vK r z)=blSlicePhi0 false M a v vK r (stereoTransition4 z)
  cut : ∀ c z,z∈cylH4 (v-width) (v+width)  →  z 1=v  → 
    blSlicePhi0 c M a v vK r z=mkVec4 vK r (z 2) (z 3) ∧
    sliceTangentVec4 (blSlicePhi0 c M a v vK r) 1 z=blOutgoingNullVec4 c M a r (z 2) (z 3)
  expanding : ∀ c z,z∈cylH4 (v-width) (v+width)  → 
    expansion≤pderiv4 1 (metricConformalPhi
      (collarG22 (kerrIngoingPolarMetric4 c M a) (blSlicePhi0 c M a v vK r))
      (collarG23 (kerrIngoingPolarMetric4 c M a) (blSlicePhi0 c M a v vK r))
      (collarG33 (kerrIngoingPolarMetric4 c M a) (blSlicePhi0 c M a v vK r))) z

theorem exists_nativeBL {M a r : ℝ} (hM : 0≤M) (ha : |a|≤M)
    (hr : kerrOuterHorizonRadius M a<r) (v vK : ℝ) :
    Nonempty (NativeBL M a r v vK) := by
  obtain ⟨d,e,hd,he,hS,hT,hC,hV,hE⟩ := exists_boyerLindquistExpandingCollarData4 hM ha hr v vK
  exact ⟨⟨d,hd,e,he,hS,hT,hC,hV,hE⟩⟩

namespace NativeBL

variable {M a r v vK : ℝ} (B : NativeBL M a r v vK)

def jet (c : Bool) : DoubleNullJetData4 := nativeZeroJet (B.seed c)

def incoming (c : Bool) : DoubleNullJetData4 := freezeIncomingJet v (B.jet c)

def patch (c : Bool) : Patch := ⟨c,v-B.width/4,v+B.width/4⟩

lemma center_mem (c : Bool) : v∈Ioo (B.patch c).lo (B.patch c).hi := by
  change v-B.width/4<v ∧ v<v+B.width/4
  constructor <;> linarith [B.width_pos]

lemma patch_sub (c : Bool) :
    cylH4 (B.patch c).lo (B.patch c).hi⊆cylH4 (v-B.width) (v+B.width) := by
  intro z hz
  change (v-B.width/4<z 1 ∧ z 1<v+B.width/4) ∧ (z 2)^2+(z 3)^2<4 at hz
  exact ⟨⟨by linarith [hz.1.1,B.width_pos],by linarith [hz.1.2,B.width_pos]⟩,hz.2⟩

variable (hM : 0≤M) (ha : |a|≤M) (hr : kerrOuterHorizonRadius M a<r)

include hM ha hr in
theorem incoming_stereo_true :
    JetDataEqOn4 (annulusCylH4 (v-B.width) (v+B.width) (1/4))
      (B.incoming true) (stereoPullbackJetData4 (B.incoming false)) := by
  let d:=B.width/2
  have hd : 0<d := half_pos B.width_pos
  have h := boyerLindquistCollarEnd_spec (k:=3) (by omega) hM ha hr
    (δ₁:=B.width) (δ:=d) (v_lo':=v-d) (v_hi':=v+d) hd (by unfold d; linarith [B.width_pos]) le_rfl le_rfl
    B.seed B.turn B.stereo B.cut (w1_init:=fun _ _=>0) (w2_init:=fun _ _=>0)
    (fun _=>contDiffOn_const) (fun _=>contDiffOn_const)
    (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  have h' := h.2.2
  apply freezeIncoming_stereo (a:=v) (J:=B.jet) (B.seed true).v₀_mem h'.1.1
  intro z hz h0 h1
  obtain ⟨e0,e1,e2,e3⟩ := h'.1.1 z hz
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8⟩ := h'.1.2 z hz h0 h1
  have h33 := nativeZeroJet_stereo_h33 B.seed hz h0 ⟨e1,e2,e3,f2,f3,f4,f5,f6,f7⟩
  exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,h33,f8⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : ℕ}

include hM ha hr in
theorem incoming_rep (c : Bool) (i : Fin 19) :
    Rep (X:=X) (B.patch c) s (fun _=>jetComponent (B.incoming c) i) := by
  let d:=B.width/4
  have hd : 0<d := by unfold d; linarith [B.width_pos]
  exact jetComponent_rep (a:=v) (δ:=d) hd (by unfold d; linarith [B.width_pos]) (by unfold d; linarith [B.width_pos])
    (by rfl) (by rfl) (fun c r=>freezeIncoming_cd (B.seed c).v₀_mem (nativeZeroJet_cd (B.seed c) r))
    (stereoCompatibility_both (B.incoming_stereo_true hM ha hr))
    (fun c=>freezeIncoming_proj (nativeZeroJet_proj (B.seed c))) i

def field (c : Bool) (i : Fin 19) (_ : X) (z : Vec4) :=
  jetComponent (B.incoming c) i (projH4 z)

lemma field_fixed (c : Bool) (i : Fin 19) : Fixed (B.field (X:=X) c i) := by
  intro x z; simp [field,projH4_idem]

include hM ha hr in
lemma field_rep (c : Bool) (i : Fin 19) : Rep (X:=X) (B.patch c) s (B.field c i) := by
  apply (B.incoming_rep hM ha hr c i).congr
  filter_upwards [near_face (P:=B.patch c) (X:=X)] with q hq
  simp [field,projH4_eq_self hq.2]

lemma field_lapse (c : Bool) (x : X) (z : Vec4) : B.field c 0 x z=1 := by
  simp [field,jetComponent,incoming,freezeIncomingJet,jet,nativeZeroJet,doubleNullCubicCollarJet4,collarOmega0]

lemma field_ray (c : Bool) :
    ∀ᶠ x in 𝓝 (0:X),∀ z∈(B.patch c).face,ricci4 (jetDoubleNullMetric4
      (stage0JetData4 (B.field c 0 x) (B.field c 1 x) (B.field c 2 x) (B.field c 3 x))) z 1 1=0 := by
  apply Eventually.of_forall
  intro x z hz
  have he : jetDoubleNullMetric4 (stage0JetData4 (B.field c 0 x) (B.field c 1 x)
      (B.field c 2 x) (B.field c 3 x))=jetDoubleNullMetric4 (B.jet c).toStage0 := by
    funext z; ext i j; fin_cases i <;> fin_cases j <;>
      simp [jetDoubleNullMetric4,doubleNullMetric4,stage0JetData4,DoubleNullJetData4.toStage0,
        jetOmega4,jetBeta2,jetBeta3,jetGamma22,jetGamma23,jetGamma33,field,jetComponent,incoming,
        freezeIncomingJet,projH4_idem]
  rw [he]
  exact nativeZeroJet_ray (B.seed c) (B.patch_sub c hz.1) hz.2

include hM ha hr in
lemma field_det_cut (c : Bool) :
    CutLower c (onCut (fun (_:X)=>v) (area (B.field c 1) (B.field c 2) (B.field c 3))) := by
  have hrp := pos_of_gt_kerrOuterHorizonRadius hM hr
  refine ⟨(4/25:ℝ)^2*r^4,by positivity,Eventually.of_forall ?_⟩
  intro x p hp
  let z:=mkVec4 0 v p.1 p.2
  have h := nativeBLZeroJet_det_lower hM ha hr (B.seed c) (z:=z)
    (by simpa [z,normSq2] using hp) (by simp [z])
  have h0 : projH4 z=z := projH4_eq_self (by simp [z])
  change (4/25:ℝ)^2*r^4≤B.field c 1 x z*B.field c 3 x z-(B.field c 2 x z)^2
  simpa [field,jetComponent,incoming,freezeIncomingJet,jet,h0] using h

include hM ha hr in
lemma field_xx_cut (c : Bool) :
    CutLower c (onCut (fun (_:X)=>v) (B.field c 1)) := by
  have hd := B.field_det_cut (X:=X) hM ha hr c
  obtain ⟨d,hd,hD⟩ := hd
  obtain ⟨C,hC,hC'⟩ := (B.field_rep (X:=X) (s:=0) hM ha hr c 3).uniform_abs
    ((B.center_mem c).1.trans (B.center_mem c).2)
  refine ⟨d/C,div_pos hd hC,?_⟩
  filter_upwards [hD,hC'] with x hx hy p hp
  let z:=mkVec4 0 v p.1 p.2
  have hz : z∈(B.patch c).face := ⟨⟨by simpa [z] using B.center_mem c,by simpa [z,normSq2] using hp⟩,by simp [z]⟩
  have hpL : 0<B.field c 1 x z := by
    have h := nativeZeroJet_xx_pos (B.seed c) (B.patch_sub c hz.1)
    simpa [field,jetComponent,incoming,freezeIncomingJet,jet,projH4_eq_self hz.2] using h
  have hb : B.field c 3 x z≤C := (le_abs_self _).trans (hy z hz)
  have hh := hx p hp
  change d≤B.field c 1 x z*B.field c 3 x z-(B.field c 2 x z)^2 at hh
  change d/C≤B.field c 1 x z
  apply (div_le_iff₀ hC).mpr
  nlinarith [mul_le_mul_of_nonneg_left hb hpL.le,sq_nonneg (B.field c 2 x z)]

end NativeBL
end TruthMines.SubextremalKerrHorizonGluing.Collar

