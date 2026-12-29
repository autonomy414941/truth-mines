module
public import TruthMines.Results.SubextremalKerrHorizonGluing.AssembledNative

/-! Solve the entire initial-to-affine characteristic bridge with all nine true BL cut fields. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def opticalView (J : DoubleNullJetData4) : OpticalFields X :=
  ⟨fun _=>J.Ω₀,fun i _ z=>![J.g22 z,J.g23 z,J.g33 z] i⟩

lemma Realizes.optical_same {P : Patch} {r s : ℕ} {a : ℝ} {J : DoubleNullJetData4}
    {F : OpticalFields X} {A : IncomingCut X} {x : X}
    (h : Realizes P r a (A.initial F.Ω (F.G 0) (F.G 1) (F.G 2) x) J) (hF : F.Piece P s) (z : Vec4) :
    (opticalView (X:=X) J).SameAt F x z := by
  obtain ⟨e0,e1,e2,e3⟩:=h.seed z
  refine ⟨e0.trans (hF.lapseFixed x z),?_⟩
  funext i
  fin_cases i
  · exact e1.trans (hF.xxFixed x z)
  · exact e2.trans (hF.xyFixed x z)
  · exact e3.trans (hF.yyFixed x z)

lemma opticalView_scaleU {J : DoubleNullJetData4} {F : RayFields X} {x : X} {z : Vec4} {θ : ℝ}
    (hθ : 0<θ) (h : (opticalView J).SameAt (OpticalFields.ofRay F) x z) :
    (opticalView (scaleUJetData4 (θ^2) J)).SameAt (OpticalFields.ofRay (F.boost θ)) x z := by
  refine ⟨?_,h.2⟩
  change Real.sqrt (θ^2)*J.Ω₀ z=θ*F.Ω x z
  rw [Real.sqrt_sq hθ.le]
  exact congrArg (θ*·) h.1

lemma opticalView_lengthScale {J : DoubleNullJetData4} {F : RayFields X} {x : X} {z : Vec4} {σ : ℝ}
    (h : (opticalView J).SameAt (OpticalFields.ofRay F) x z) :
    (opticalView (lengthScaleJet σ J)).SameAt (OpticalFields.ofRay (F.scale σ)) x z := by
  refine ⟨congrArg (σ*·) h.1,?_⟩
  funext i
  have e := congrFun h.2 i
  fin_cases i <;> simp [opticalView,OpticalFields.triple,OpticalFields.ofRay,RayFields.scale,lengthScaleJet] at e ⊢ <;>
    rw [e] <;> ring

lemma OpticalFields.SameAt.jet_tuple {J K : DoubleNullJetData4} {x : X} {z : Vec4}
    (h : (opticalView J).SameAt (opticalView K) x z) :
    J.Ω₀ z=K.Ω₀ z ∧ J.g22 z=K.g22 z ∧ J.g23 z=K.g23 z ∧ J.g33 z=K.g33 z :=
  ⟨h.1,congrFun h.2 0,congrFun h.2 1,congrFun h.2 2⟩

end TruthMines.SubextremalKerrHorizonGluing.Collar

namespace TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup

open Superposition Collar OpticalFields Optics Polarization Rotation AreaJunction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : ℝ} {hb : |b|<1} {s : ℕ} {R : X→L[ℝ] Potentials (s+8)}
    {a : State X s→ℝ} {M₁ a₁ r₁ vK μ : ℝ}
variable (E : EntranceSetup (X:=X) b hb s R a M₁ a₁ r₁ vK)
variable (D : RayFields.Connectors E.native.rays E.tail (s+1) μ E.σ)
variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)

theorem left_lapse_cut {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(E.leftHistory D x c).Ω₀ (rayPt p (-1))=(D.left c).Ω x (rayPt p (-1)) := by
  filter_upwards [(E.leftHistory_spec D hM ha₁ hr₁ hk hs).2] with x hx c p hp
  exact ((hx.1 c).optical_same (D.left_pair.geo c) (rayPt p (-1))).1

theorem right_lapse_cut {k : ℕ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    ∀ᶠ x in 𝓝 0,∀ c p,normSq2 p<4→(E.rightHistory D x c).Ω₀ (rayPt p 14)=(D.right c).Ω x (rayPt p 14) := by
  have hPair := D.right_pair (E.tail_pair ha ha0) E.tail_radius_fixed E.tail_shape_fixed
  filter_upwards [(E.rightHistory_spec D ha ha0 hk hs).2] with x hx c p hp
  exact ((hx.1 c).optical_same (hPair.geo c) (rayPt p 14)).1.trans (D.right_before c x (z:=rayPt p 14) (by norm_num [rayPt])).1

theorem fullOptical_pair {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    OpticalFields.Pair (D.assembled C) (-4-D.δL/2) 21 (s+1) :=
  D.assembled_pair C E.σpos (E.left_lapse_cut D hM ha₁ hr₁ hk hs)
    (E.right_lapse_cut D ha ha0 hk hs) (E.tail_pair ha ha0) E.tail_radius_fixed E.tail_shape_fixed

def fullIncoming (c : Bool) : IncomingCut (State X s) :=
  E.native.incomingCut μ ((Real.exp (-C.L))^2) c

def fullHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  Collar.flow (⟨c,-4-D.δL/2,21⟩:Patch) (-4)
    ((E.fullIncoming D C c).initial (D.assembled C c).Ω
      ((D.assembled C c).G 0) ((D.assembled C c).G 1) ((D.assembled C c).G 2) x)

theorem fullHistory_spec {k : ℕ} (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    (hμ : 0<μ) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0) (hk : 3≤k) (hs : k+21≤s+1) :
    (∀ c,History (⟨c,-4-D.δL/2,21⟩:Patch) (s+1) (fun x=>E.fullHistory D C x c)) ∧
    ∀ᶠ x in 𝓝 0,(∀ c,Realizes (⟨c,-4-D.δL/2,21⟩:Patch) k (-4)
      ((E.fullIncoming D C c).initial (D.assembled C c).Ω ((D.assembled C c).G 0) ((D.assembled C c).G 1)
        ((D.assembled C c).G 2) x) (E.fullHistory D C x c)) ∧
      Correction.Compatible (-4-D.δL/2) 21 (E.fullHistory D C x) := by
  have hRep : ∀ c,(E.fullIncoming D C c).Represented c (s+1) :=
    fun c=>E.native.incomingCut_rep hM ha₁ hr₁ μ ((Real.exp (-C.L))^2) c _
  have hCompat : ∀ᶠ x in 𝓝 0,IncomingCompatible (-4-D.δL/2) 21
      (fun c=>(E.fullIncoming D C c).initial (D.assembled C c).Ω
        ((D.assembled C c).G 0) ((D.assembled C c).G 1) ((D.assembled C c).G 2) x) (-4) :=
    (E.assembled_native D C).mono fun x hx=>E.native.incomingCut_compatible hM ha₁ hr₁ hμ (D.assembled C) x hx
  exact (E.fullOptical_pair D C hM ha₁ hr₁ ha ha0 hk hs).realize
    hRep hk hs contDiff_const ⟨by linarith [D.δLpos],by norm_num⟩ hCompat

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
