module

public import TruthMines.Results.SubextremalKerrHorizonGluing.BLExpanding
public import TruthMines.Results.SubextremalKerrHorizonGluing.TorsionRep

/-! Realize the optical vacuum geometry from the nine actual incoming transverse cut fields. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar

open Superposition TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure IncomingCut (X : Type) where
  b12 : Data X
  b13 : Data X
  k22 : Data X
  k23 : Data X
  k33 : Data X
  w1 : Data X
  h22 : Data X
  h23 : Data X
  w2 : Data X

namespace IncomingCut

def zeroShift (B C : Data X) : IncomingCut X where
  b12 := B
  b13 := C
  k22 := fun _ _=>0
  k23 := fun _ _=>0
  k33 := fun _ _=>0
  w1 := fun _ _=>0
  h22 := fun _ _=>0
  h23 := fun _ _=>0
  w2 := fun _ _=>0

def fromJet (a : X→ℝ) (J : X→DoubleNullJetData4) : IncomingCut X where
  b12 := onCut a (fun x=>(J x).b12)
  b13 := onCut a (fun x=>(J x).b13)
  k22 := onCut a (fun x=>(J x).k22)
  k23 := onCut a (fun x=>(J x).k23)
  k33 := onCut a (fun x=>(J x).k33)
  w1 := onCut a (fun x=>(J x).w1)
  h22 := onCut a (fun x=>(J x).h22)
  h23 := onCut a (fun x=>(J x).h23)
  w2 := onCut a (fun x=>(J x).w2)

def initial (C : IncomingCut X) (Ω L M N : Field X) (x : X) : VacuumJetInitialData4 where
  Ω₀ := Ω x
  g22 := L x
  g23 := M x
  g33 := N x
  b12_init := fun z=>C.b12 x (angle z)
  b13_init := fun z=>C.b13 x (angle z)
  k22_init := fun z=>C.k22 x (angle z)
  k23_init := fun z=>C.k23 x (angle z)
  k33_init := fun z=>C.k33 x (angle z)
  w1_init := fun z=>C.w1 x (angle z)
  h22_init := fun z=>C.h22 x (angle z)
  h23_init := fun z=>C.h23 x (angle z)
  w2_init := fun z=>C.w2 x (angle z)

def Represented (C : IncomingCut X) (b : Bool) (s : ℕ) : Prop :=
  CutRep b (s-1) C.b12 ∧
  CutRep b (s-1) C.b13 ∧
  CutRep b (s-2) C.k22 ∧
  CutRep b (s-2) C.k23 ∧
  CutRep b (s-2) C.k33 ∧
  CutRep b (s-2) C.w1 ∧
  CutRep b (s-4) C.h22 ∧
  CutRep b (s-4) C.h23 ∧
  CutRep b (s-4) C.w2

variable {P : Patch} {s : ℕ} {Ω L M N : Field X}

theorem represented_initial {C : IncomingCut X} (h : C.Represented P.chart s)
    (hs : 9≤s) (hO : OpticalPiece P s Ω L M N) :
    Initial P s (C.initial Ω L M N) := by
  obtain ⟨hb12,hb13,hk22,hk23,hk33,hw1,hh22,hh23,hw2⟩:=h
  exact ⟨hO.seed,at_order (by omega : 1≤s) (hb12.slab P rfl),
    at_order (by omega : 1≤s) (hb13.slab P rfl),
    at_order (by omega : 2≤s) (hk22.slab P rfl),
    at_order (by omega : 2≤s) (hk23.slab P rfl),
    at_order (by omega : 2≤s) (hk33.slab P rfl),
    at_order (by omega : 2≤s) (hw1.slab P rfl),
    at_order (by omega : 4≤s) (hh22.slab P rfl),
    at_order (by omega : 4≤s) (hh23.slab P rfl),
    at_order (by omega : 4≤s) (hw2.slab P rfl)⟩

theorem realize {C : IncomingCut X} (h : C.Represented P.chart s)
    (hO : OpticalPiece P s Ω L M N) {r : ℕ} (hr : 3≤r) (hs : r+21≤s)
    {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0∈Ioo P.lo P.hi) :
    let J:=fun x=>Collar.flow P (a x) (C.initial Ω L M N x)
    History P s J ∧ ∀ᶠ x in 𝓝 0,Realizes P r (a x) (C.initial Ω L M N x) (J x) := by
  have hi:=represented_initial h (by omega) hO
  apply hi.realize hr hs ha ha0
  filter_upwards [hO.ray] with x hx z hz h0
  unfold solveVacuumStage0 initial
  rw [show (fun z=>Ω x (projH4 z))=Ω x from funext (hO.lapseFixed x),
      show (fun z=>L x (projH4 z))=L x from funext (hO.xxFixed x),
      show (fun z=>M x (projH4 z))=M x from funext (hO.xyFixed x),
      show (fun z=>N x (projH4 z))=N x from funext (hO.yyFixed x)]
  exact hx z ⟨hz,h0⟩

theorem of_history {J : X→DoubleNullJetData4} (h : History P s J)
    (hs : 9≤s) {a : X→ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0∈Ioo P.lo P.hi) :
    (fromJet a J).Represented P.chart s := by
  exact ⟨(h.orders.b12.rep (s-1) (by omega)).cut ha ha0,
    (h.orders.b13.rep (s-1) (by omega)).cut ha ha0,
    (h.orders.k22.rep (s-2) (by omega)).cut ha ha0,
    (h.orders.k23.rep (s-2) (by omega)).cut ha ha0,
    (h.orders.k33.rep (s-2) (by omega)).cut ha ha0,
    (h.orders.w1.rep (s-2) (by omega)).cut ha ha0,
    (h.orders.h22.rep (s-4) (by omega)).cut ha ha0,
    (h.orders.h23.rep (s-4) (by omega)).cut ha ha0,
    (h.orders.w2.rep (s-4) (by omega)).cut ha ha0⟩

end IncomingCut

end TruthMines.SubextremalKerrHorizonGluing.Collar
