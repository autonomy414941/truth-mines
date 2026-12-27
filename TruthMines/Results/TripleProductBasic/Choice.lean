/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Rectangles

/-!
# The final integral allocation

On an initial slice use the capped shares, with the one exceptional
adjustment. For a ray only its lower rows matter. We store one
representative at the first available nonnegative scalar order.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Raw

variable (r : Raw)

public structure Usable : Prop where
  low : r.lower
  fit : r.fits
  order : r.early → r.ordered

@[expose] public def anchor : Prop :=
  r.Usable ∧ r.1.n ≤ max r.E r.start

@[expose] public def alloc : Orders :=
  if r.early then (if r.exception then r.reduced else r.capped) else r.shares

@[expose] public def shift := size r.alloc

public lemma usable_of_ordered (h : r.ordered) (hf : r.fits) : r.Usable :=
  ⟨r.lower_of_ordered h,hf,fun _ => h⟩

public lemma safe (h : r.Usable) : r.Safe r.alloc := by
  by_cases he : r.early
  · rw [alloc,ite_eq_left he]
    split
    next hx => exact (r.reduced_properties (h.order he) h.fit he hx).1
    next => exact r.capped_safe (h.order he) h.fit
  · rw [alloc,ite_eq_right he]
    exact r.shares_safe h.fit

public lemma stable (he : ¬r.early) : r.shift = r.E := by
  rw [shift,alloc,ite_eq_right he]
  rfl

public lemma initial (h : r.Usable) (he : r.early) :
    r.1.n < r.shift ∧ r.shift < r.cost ∧ r.shift ≤ size r.capped := by
  have ho := h.order he
  have ht := r.capped_total ho h.fit
  have hl := r.capped_large h.fit he
  rw [shift,alloc,ite_eq_left he]
  split
  next hx =>
    obtain ⟨_,hh,hc⟩ := r.reduced_properties ho h.fit he hx
    unfold exception at hx
    omega
  next hx =>
    unfold exception cost at hx
    unfold cost
    omega

public lemma early_iff (h : r.Usable) : r.early ↔ r.1.n < r.shift := by
  by_cases he : r.early
  · exact iff_of_true he (r.initial h he).1
  · rw [r.stable he]
    rfl

public lemma saving (h : r.Usable) (he : r.early) :
    2 * r.shift + size r.1.k + size r.1.l < 160 * (r.cost - r.shift) := by
  obtain ⟨_,h₁,h₂⟩ := r.initial h he
  have h₃ := r.capped_total (h.order he) h.fit
  have h₄ := r.capped_bound
  unfold cost at *
  omega

public lemma alloc_stable (he : ¬r.early) : r.alloc = r.shares := ite_eq_right he

end Raw

public abbrev Atom := {r : Raw // r.anchor}

end TruthMines.Results.TripleProductBasic
