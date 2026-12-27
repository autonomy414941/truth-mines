/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Location
import Mathlib.Tactic.FinCases

/-!
# The moving first row of the Whittaker weight

The scalar order p gives tensor degree p plus the common shift.
For that degree, the remaining dominance condition is precisely the
strict ordering of the top two shifted exponents.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Raw

variable {r s : Raw} {p : ℤ}

public structure Match (r : Raw) (p : ℤ) (s : Raw) : Prop where
  frame : r.reset 0 = s.reset 0
  degree : (s.1.n : ℤ) = p + r.shift

namespace Match

variable (h : r.Match p s)
include h

public lemma start : r.start = s.start := congrArg (fun t : Raw => t.1.n) h.frame

public lemma shares : r.shares = s.shares := by
  simpa only [reset_shares] using congrArg Raw.shares h.frame

public lemma E : r.E = s.E := by rw [Raw.E,Raw.E,h.shares]

public lemma u : r.u = s.u := by simpa only [reset_u] using congrArg Raw.u h.frame

public lemma v : r.v = s.v := by simpa only [reset_v] using congrArg Raw.v h.frame

public lemma k : r.1.k = s.1.k := by
  simpa only [reset_k] using congrArg (fun t : Raw => t.1.k) h.frame

public lemma l : r.1.l = s.1.l := by
  simpa only [reset_l] using congrArg (fun t : Raw => t.1.l) h.frame

public lemma lower (hr : r.lower) : s.lower :=
  (s.reset_lower 0).mp (h.frame ▸ (r.reset_lower 0).mpr hr)

public lemma fits (hr : r.fits) : s.fits :=
  (s.reset_fits 0).mp (h.frame ▸ (r.reset_fits 0).mpr hr)

public lemma first (hr : r.Usable) (i : B) :
    (r.point.T i : ℤ) + p + r.point.κ i - r.point.b i + 2 = (s.wt i 0 : ℤ) := by
  have ht := s.first_row (h.lower hr.low) i
  rw [← h.u,← h.v,← h.k,← h.l] at ht
  have hn := h.degree
  obtain ⟨ha,hb,_,hc,_⟩ := r.orders hr i
  have hh := r.tail_add hr.low i
  omega

public lemma dominance (hr : r.Usable) : r.point.dominant p ↔ s.ordered := by
  have hl := h.lower hr.low
  rw [Base.dominant,ordered_iff]
  apply forall_congr'
  intro i
  have ht := h.first hr i
  obtain ⟨_,_,ha,_,_⟩ := r.orders hr i
  rw [h.u] at ha
  unfold Raw.u at ha
  have hh := hl i
  omega

public lemma highest (hr : r.Usable) (i : B) : r.point.highest p i = s.shape i := by
  obtain ⟨_,_,ha,_,hb⟩ := r.orders hr i
  rw [h.u] at ha
  rw [h.v] at hb
  have ht := h.first hr i
  funext j
  fin_cases j
  · change ((r.point.T i : ℤ) + p + r.point.κ i - r.point.b i).toNat = s.wt i 0 - 2
    omega
  · change r.point.T i - r.point.a i = s.u i
    omega
  · exact hb

end Match

public lemma own (r : Raw) : r.Match ((r.1.n : ℤ) - r.shift) r :=
  ⟨rfl,by omega⟩

public lemma admissible_slice (h : r.Usable) (he : r.early) :
    r.point.dominant ((r.1.n : ℤ) - r.shift) :=
  ((r.own).dominance h).mpr (h.order he)

public lemma slice_cutoff (h : r.Usable) (he : r.early) (i : B) :
    r.J i ≤ r.point.κ i := by
  have hd := admissible_slice h he i
  rw [r.J_small h he]
  have hl := (r.initial h he).1
  omega

end Raw

end TruthMines.Results.TripleProductBasic
