/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.MovingRow

/-!
# A single ray for every tail

A positive bottom order occurs in at most one block. In that block
the tensor coordinate is a unit, so the integral over the corresponding
last root can delay the ray to its exact starting degree.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Finset

namespace Raw

variable {r : Raw} {p : ℤ}

public lemma unique_bottom (h : r.Usable) (he : ¬r.early) {i : B}
    (hi : r.point.b i ≠ 0) : r.point.κ i = 0 ∧ size r.point.b = r.point.b i := by
  obtain ⟨_,hk,_,hb,_⟩ := r.orders h i
  rw [r.alloc_stable he] at hb hk
  rw [r.stable he] at hk
  have hs : r.shares i < r.tail i := by omega
  have ht := r.tight hs
  refine ⟨by omega,?_⟩
  apply sum_eq_single i
  · intro j _ hj
    have hl := (r.orders h j).2.2.2.1
    rw [r.alloc_stable he,r.other_full hs j hj] at hl
    omega
  · simp

public lemma anchor_limit (ha : r.anchor) (he : ¬r.early) :
    r.1.n ≤ r.shift + size r.point.b := by
  have hs := r.stable he
  have hn := ha.2
  have ht := r.tail_sum ha.1
  have hh := r.start_le_total ha.1.low
  omega

@[expose] public def guard (r : Raw) (p : ℤ) : Prop :=
  0 ≤ p ∧ ∀ i, (r.J i : ℤ) ≤ p + r.point.κ i

@[expose] public def emits (r : Raw) (p : ℤ) : Prop :=
  if r.early then p = (r.1.n : ℤ) - r.shift else r.guard p

public lemma guard_iff (ha : r.anchor) (he : ¬r.early) :
    r.guard p ↔ 0 ≤ p ∧ (r.1.n : ℤ) ≤ p + r.shift ∧ r.point.dominant p := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_,?_⟩
    · have hs := anchor_limit ha he
      by_cases hz : ∀ i, r.point.b i = 0
      · rw [show size r.point.b = 0 by simp [size,hz]] at hs
        omega
      push Not at hz
      obtain ⟨i,hi⟩ := hz
      obtain ⟨hc,hb⟩ := unique_bottom ha.1 he hi
      have hj := h i
      unfold J at hj
      omega
    · intro i
      have := (r.J_bounds i).1
      have := h i
      omega
  · rintro ⟨hp,hl,hd⟩
    refine ⟨hp,fun i => ?_⟩
    have := hd i
    unfold J
    omega

public lemma emits_dominant (ha : r.anchor) (hp : r.emits p) : r.point.dominant p := by
  unfold emits at hp
  split at hp
  next he => exact hp.symm ▸ admissible_slice ha.1 he
  next he => exact ((guard_iff ha he).mp hp).2.2

public lemma emits_start (ha : r.anchor) (hp : r.emits p) :
    (r.1.n : ℤ) ≤ p + r.shift := by
  unfold emits at hp
  split at hp
  next => omega
  next he => exact ((guard_iff ha he).mp hp).2.1

end Raw

end TruthMines.Results.TripleProductBasic
