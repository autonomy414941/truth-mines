/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Allocation

/-!
# Short initial intervals of the expansion

Before the stable range, cap the shares while keeping their sum
strictly larger than the tensor degree. This will place the Fourier
cutoff in the integer ring.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Raw

variable (r : Raw)

public lemma row_sum (h : r.ordered) (i : B) :
    2 * r.u i + r.v i ≤ r.1.n + r.1.k i + 2 * r.1.l i := by
  have hh := r.lower_of_ordered h
  have he := r.first_row hh i
  obtain ⟨ha,hb⟩ := r.ordered_iff.mp h i
  unfold u v at *
  omega

public lemma tail_bound (h : r.ordered) (i : B) :
    3 * r.tail i ≤ 2 * r.1.n + 2 * r.1.k i + r.1.l i := by
  have hl := r.lower_of_ordered h
  have hh := r.row_sum h i
  have hv := r.v_le hl i
  have ht := r.tail_add hl i
  omega

@[expose] public def cap := r.1.n / 2 + 1

@[expose] public def capped : Orders := fun i => min (r.shares i) (r.1.k i + r.cap)

private lemma rest_lower (i : B) :
    min (rest r.shares i) r.cap ≤ rest r.capped i := by
  by_cases h : ∀ j, j ≠ i → r.capped j = r.shares j
  · rw [rest_congr i h]
    exact min_le_left _ _
  push Not at h
  obtain ⟨j,hj,hne⟩ := h
  apply le_trans _ (le_rest r.capped hj)
  unfold capped at *
  omega

public lemma capped_safe (ho : r.ordered) (hf : r.fits) : r.Safe r.capped := by
  have h := r.shares_safe hf
  refine ⟨?_,fun i => (min_le_left _ _).trans (h.limit i),?_⟩
  · intro i
    have hh := r.row_sum ho i
    have he := h.room i
    unfold capped cap
    omega
  · intro i
    have hl := r.rest_lower i
    have he := h.balance i
    have hr := rest_add r.shares i
    have hr' := rest_add r.capped i
    have hd : r.capped i = min (r.shares i) (r.1.k i + r.cap) := rfl
    omega

public lemma capped_large (hf : r.fits) (he : r.early) : r.1.n < size r.capped := by
  by_cases h : ∀ i, r.capped i = r.shares i
  · rw [funext h]
    exact he
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ha : r.capped i = min (r.shares i) (r.1.k i + r.cap) := rfl
  have hs := (r.shares_safe hf).balance i
  have hc : r.1.n < 2 * r.cap := by unfold cap; omega
  have hr := rest_add r.shares i
  have hl := r.rest_lower i
  have ht := rest_add r.capped i
  omega

public lemma capped_bound : size r.capped ≤ 3 * (r.1.n / 2 + 1) + size r.1.k := by
  rw [size_three,size_three]
  have h (i) : r.capped i ≤ r.1.k i + (r.1.n / 2 + 1) := min_le_right _ _
  have := h 0
  have := h 1
  have := h 2
  omega

public lemma capped_total (ho : r.ordered) (hf : r.fits) :
    3 * size r.capped ≤ 6 * r.1.n + 2 * size r.1.k + size r.1.l := by
  have hl i := (r.capped_safe ho hf).limit i
  rw [size_three,size_three,size_three]
  have := r.tail_bound ho 0
  have := r.tail_bound ho 1
  have := r.tail_bound ho 2
  have := hl 0
  have := hl 1
  have := hl 2
  omega

end Raw

end TruthMines.Results.TripleProductBasic
