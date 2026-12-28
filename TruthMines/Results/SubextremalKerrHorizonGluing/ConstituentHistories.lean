module
public import TruthMines.Results.SubextremalKerrHorizonGluing.EntranceSetup
public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralShiftTransfer
public import TruthMines.Results.SubextremalKerrHorizonGluing.CentralAttach

/-! The actual three constituent first-transport histories used for nonlinear matching. -/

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

def leftIncoming (c : Bool) : IncomingCut (State X s) :=
  IncomingCut.zeroShift (E.native.nativeCutField c 4) (E.native.nativeCutField c 5)

def leftHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  Collar.flow (⟨c,-4-D.δL/2,-1+D.δL/2⟩:Patch) (-4)
    ((E.leftIncoming c).initial (D.leftOptical c).Ω
      ((D.leftOptical c).G 0) ((D.leftOptical c).G 1) ((D.leftOptical c).G 2) x)

theorem leftHistory_spec (hM : 0≤M₁) (ha₁ : |a₁|≤M₁)
    (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁) {k : ℕ} (hk : 3≤k) (hs : k+21≤s+1) :
    (∀ c,History (⟨c,-4-D.δL/2,-1+D.δL/2⟩:Patch) (s+1) (fun x=>E.leftHistory D x c)) ∧
    ∀ᶠ x in 𝓝 0,(∀ c,Realizes (⟨c,-4-D.δL/2,-1+D.δL/2⟩:Patch) k (-4)
      ((E.leftIncoming c).initial (D.leftOptical c).Ω ((D.leftOptical c).G 0) ((D.leftOptical c).G 1)
        ((D.leftOptical c).G 2) x) (E.leftHistory D x c)) ∧
      Correction.Compatible (-4-D.δL/2) (-1+D.δL/2) (E.leftHistory D x) := by
  have hRep (c : Bool) : (E.leftIncoming c).Represented c (s+1) :=
    IncomingCut.zeroShift_represented
      (E.native.nativeCutField_rep hM ha₁ hr₁ c 4 _)
      (E.native.nativeCutField_rep hM ha₁ hr₁ c 5 _)
  have hCompat : ∀ᶠ x in 𝓝 0,IncomingCompatible (-4-D.δL/2) (-1+D.δL/2)
      (fun c=>(E.leftIncoming c).initial (D.leftOptical c).Ω ((D.leftOptical c).G 0) ((D.leftOptical c).G 1)
        ((D.leftOptical c).G 2) x) (-4) := by
    apply Eventually.of_forall
    intro x
    apply IncomingCut.zeroShift_compatible
    simpa only [one_mul] using E.native.shift_compatible hM ha₁ hr₁ 1 x
  exact D.left_pair.realize hRep hk hs contDiff_const
    ⟨by linarith [D.δLpos],by linarith [D.δLpos]⟩ hCompat

theorem exists_control (hM : 0≤M₁) (ha₁ : |a₁|≤M₁)
    (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁) (ha : ContDiff ℝ ∞ a) (ha0 : a 0=0)
    {k : ℕ} (hk : 3≤k) (hs : k+21≤s+1) :
    Nonempty (CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ) := by
  have hL := E.leftHistory_spec D hM ha₁ hr₁ hk hs
  have hR := E.rightHistory_spec D ha ha0 hk hs
  exact exists_centralControl hL.1 hR.1 hk
    (hL.2.mono fun x hx c=>(hx.1 c).toEinstein)
    (hR.2.mono fun x hx c=>(hx.1 c).toEinstein)
    (hL.2.mono fun x hx=>hx.2) (hR.2.mono fun x hx=>hx.2)
    ⟨by linarith [D.δLpos],by linarith [D.δLpos]⟩
    ⟨by linarith [D.δRpos],by norm_num⟩ E.σpos

variable (C : CentralControl (E.leftHistory D) (E.rightHistory D) s E.σ)

def centralOptical (c : Bool) : OpticalFields (State X s) := OpticalFields.ofRay (C.pack.rays C.C c)

def centralIncoming (c : Bool) : IncomingCut (State X s) :=
  IncomingCut.shiftFromHistory (E.leftHistory D) (fun _=>-1) ((Real.exp (-C.L))^2) c

def centralHistory (x : State X s) (c : Bool) : DoubleNullJetData4 :=
  Collar.flow (centerPatch c) (-1)
    ((E.centralIncoming D C c).initial (E.centralOptical D C c).Ω
      ((E.centralOptical D C c).G 0) ((E.centralOptical D C c).G 1) ((E.centralOptical D C c).G 2) x)

theorem centralHistory_spec (hM : 0≤M₁) (ha₁ : |a₁|≤M₁) (hr₁ : kerrOuterHorizonRadius M₁ a₁<r₁)
    {k : ℕ} (hk : 3≤k) (hs : k+21≤s+1) :
    (∀ c,History (centerPatch c) (s+1) (fun x=>E.centralHistory D C x c)) ∧
    ∀ᶠ x in 𝓝 0,(∀ c,Realizes (centerPatch c) k (-1)
      ((E.centralIncoming D C c).initial (E.centralOptical D C c).Ω
        ((E.centralOptical D C c).G 0) ((E.centralOptical D C c).G 1) ((E.centralOptical D C c).G 2) x)
      (E.centralHistory D C x c)) ∧ Correction.Compatible (-2) 15 (E.centralHistory D C x) := by
  have hL := E.leftHistory_spec D hM ha₁ hr₁ hk hs
  have hA : (-1:ℝ)∈Ioo (-4-D.δL/2) (-1+D.δL/2) :=
    ⟨by linarith [D.δLpos],by linarith [D.δLpos]⟩
  have hRep : ∀ c,(E.centralIncoming D C c).Represented c (s+1) :=
    IncomingCut.shiftFromHistory_rep hL.1 (by omega) contDiff_const hA
  have hCompat : ∀ᶠ x in 𝓝 0,IncomingCompatible (-2) 15
      (fun c=>(E.centralIncoming D C c).initial (E.centralOptical D C c).Ω
        ((E.centralOptical D C c).G 0) ((E.centralOptical D C c).G 1) ((E.centralOptical D C c).G 2) x) (-1) :=
    IncomingCut.shiftFromHistory_compat (X:=State X s) (J:=E.leftHistory D)
      (a:=fun _=>-1) (μ:=(Real.exp (-C.L))^2) (F:=E.centralOptical D C) (t:=fun _=>-1)
      (hL.2.mono fun _ hx=>hx.2) contDiff_const hA
  exact (C.pack.rays_pair C.represented C.pos C.stereo C.turn C.even).optical.realize
    hRep hk hs contDiff_const (by norm_num) hCompat

end TruthMines.SubextremalKerrHorizonGluing.Correction.EntranceSetup
