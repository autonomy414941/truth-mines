module
public import TruthMines.Results.SubextremalKerrHorizonGluing.ShiftCutCompatible

/-! Realized first-transport data from an arbitrary represented compatible moving cut. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace IncomingCut

def shiftFromHistory (J : X→Bool→DoubleNullJetData4) (a : X→ℝ) (μ : ℝ) (c : Bool) :
    IncomingCut X :=
  zeroShift (fun x p=>μ*onCut a (fun x=>(J x c).b12) x p)
    (fun x p=>μ*onCut a (fun x=>(J x c).b13) x p)

theorem shiftFromHistory_rep {J : X→Bool→DoubleNullJetData4} {a : X→ℝ} {l u μ : ℝ} {s : ℕ}
    (h : ∀ c,History (⟨c,l,u⟩:Patch) s (fun x=>J x c))
    (hs : 1≤s) (ha : ContDiff ℝ ∞ a) (ha0 : a 0∈Ioo l u) (c : Bool) :
    (shiftFromHistory J a μ c).Represented c s :=
  zeroShift_represented
    (((h c).orders.b12.rep (s-1) (by omega)).cut ha ha0 |>.scale μ)
    (((h c).orders.b13.rep (s-1) (by omega)).cut ha ha0 |>.scale μ)

theorem shiftFromHistory_compat {J : X→Bool→DoubleNullJetData4} {a : X→ℝ}
    {l u l' u' μ : ℝ} {F : Bool→OpticalFields X} {t : X→ℝ}
    (h : ∀ᶠ x in 𝓝 0,Correction.Compatible l u (J x))
    (ha : ContDiff ℝ ∞ a) (ha0 : a 0∈Ioo l u) :
    ∀ᶠ x in 𝓝 0,IncomingCompatible l' u'
      (fun c=>(shiftFromHistory J a μ c).initial (F c).Ω ((F c).G 0) ((F c).G 1) ((F c).G 2) x) (t x) := by
  filter_upwards [h,ha.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds ha0)] with x hx ht
  have h' := (ShiftCutCompatible.of_compatible (J:=J) (x:=x) hx ht).scale μ
  exact IncomingCut.zeroShift_compatible (B:=fun c y p=>μ*onCut a (fun y=>(J y c).b12) y p)
    (C:=fun c y p=>μ*onCut a (fun y=>(J y c).b13) y p)
    ⟨h'.turn,h'.stereo⟩

end IncomingCut

end TruthMines.SubextremalKerrHorizonGluing.Collar
