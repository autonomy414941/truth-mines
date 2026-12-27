module
public import TruthMines.Results.SubextremalKerrHorizonGluing.NeckOpticalMatch

/-! Inverse neck boost on the nine incoming fields, represented even through the zero affine cut. -/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar.IncomingCut

open Superposition Optics Polarization Correction Pulse TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def affineFrom (J : X→DoubleNullJetData4) (a : X→ℝ) (κ t : ℝ) : IncomingCut X where
  b12 := fun x p=>κ⁻¹*onCut (fun _=>t) (fun x=>(J x).b12) x p
  b13 := fun x p=>κ⁻¹*onCut (fun _=>t) (fun x=>(J x).b13) x p
  k22 := fun x p=>a x*onCut (fun _=>t) (fun x=>(J x).k22) x p
  k23 := fun x p=>a x*onCut (fun _=>t) (fun x=>(J x).k23) x p
  k33 := fun x p=>a x*onCut (fun _=>t) (fun x=>(J x).k33) x p
  w1 := fun x p=>a x*onCut (fun _=>t) (fun x=>(J x).w1) x p
  h22 := fun x p=>a x^2*onCut (fun _=>t) (fun x=>(J x).h22) x p
  h23 := fun x p=>a x^2*onCut (fun _=>t) (fun x=>(J x).h23) x p
  w2 := fun x p=>a x^2*onCut (fun _=>t) (fun x=>(J x).w2) x p

theorem affineFrom_rep {J : X→DoubleNullJetData4} {a : X→ℝ} {κ t : ℝ} {P : Patch} {s : ℕ}
    (h : History P s J) (hs : 9≤s) (ha : ContDiff ℝ ∞ a) (ht : t∈Ioo P.lo P.hi) :
    (affineFrom J a κ t).Represented P.chart s := by
  have hD (n : ℕ) : CutRep P.chart n (fun x : X=>fun _=>a x) :=
    (Rep.scalar (P:=P) (s:=n) (a:=fun q:X×ℝ=>a q.1) (ha.comp contDiff_fst)).cut contDiff_const ht
  have hD2 (n : ℕ) : CutRep P.chart n (fun x : X=>fun _=>a x^2) := (hD n).pow 2
  exact ⟨((h.orders.b12.rep (s-1) (by omega)).cut contDiff_const ht).scale κ⁻¹,
    ((h.orders.b13.rep (s-1) (by omega)).cut contDiff_const ht).scale κ⁻¹,
    (hD _).mul ((h.orders.k22.rep (s-2) (by omega)).cut contDiff_const ht),
    (hD _).mul ((h.orders.k23.rep (s-2) (by omega)).cut contDiff_const ht),
    (hD _).mul ((h.orders.k33.rep (s-2) (by omega)).cut contDiff_const ht),
    (hD _).mul ((h.orders.w1.rep (s-2) (by omega)).cut contDiff_const ht),
    (hD2 _).mul ((h.orders.h22.rep (s-4) (by omega)).cut contDiff_const ht),
    (hD2 _).mul ((h.orders.h23.rep (s-4) (by omega)).cut contDiff_const ht),
    (hD2 _).mul ((h.orders.w2.rep (s-4) (by omega)).cut contDiff_const ht)⟩

/-- The representation of the inverse boost at the cut does not divide by the
    moving affine parameter. The lapse is supplied by the actual affine seed. -/
def affineFromJet (J : DoubleNullJetData4) (Ω : Vec4→ℝ) (α κ t : ℝ) : DoubleNullJetData4 :=
  { scaleUJetData4 α (freezeIncomingJet t J) with
    Ω₀ := Ω
    g22 := J.g22 ∘ initSlice4 t
    g23 := J.g23 ∘ initSlice4 t
    g33 := J.g33 ∘ initSlice4 t
    b12 := fun z=>κ⁻¹*J.b12 (initSlice4 t z)
    b13 := fun z=>κ⁻¹*J.b13 (initSlice4 t z) }

lemma affineFrom_matches (J : X→DoubleNullJetData4) (F : OpticalFields X)
    (a : X→ℝ) (κ t : ℝ) (x : X) (z : Vec4) :
    sameIncoming ((affineFrom J a κ t).initial F.Ω (F.G 0) (F.G 1) (F.G 2) x)
      (affineFromJet (J x) (F.Ω x) (a x) κ t) z := by
  simp [sameIncoming,affineFrom,initial,onCut,affineFromJet,scaleUJetData4,freezeIncomingJet,initSlice4_eq_mkVec4,angle]

lemma affineFromJet_normal (J : DoubleNullJetData4) (Ω : Vec4→ℝ) (α κ t : ℝ) (z : Vec4)
    (hN : J.h33 (initSlice4 t z)=normalH33 J (initSlice4 t z))
    (hd : J.g22 (initSlice4 t z)*J.g33 (initSlice4 t z)-(J.g23 (initSlice4 t z))^2≠0)
    (hl : J.g22 (initSlice4 t z)≠0) :
    (affineFromJet J Ω α κ t).h33 z=normalH33 (affineFromJet J Ω α κ t) z := by
  change α^2*J.h33 (initSlice4 t z)=normalH33 (scaleUJetData4 α J) (initSlice4 t z)
  rw [scaleUJet_normalH33 J α hd hl,hN]

end TruthMines.SubextremalKerrHorizonGluing.Collar.IncomingCut
