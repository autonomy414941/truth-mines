/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.RayCutoff

/-!
# Canonical representatives for scalar orders

Clamp the first tensor cell so the representative stores either a
single initial term or the start of the ray. The starting order may
precede the first dominant Whittaker weight.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Raw

variable (s : Raw)

@[expose] public def root : Raw := s.reset (min (s.1.tri 0) (s.E - s.start))
@[expose] public def pos : ℤ := s.1.n - (s.root.shift : ℤ)

public lemma root_degree : s.root.1.n = min s.1.n (max s.E s.start) := by
  rw [root,reset_n]
  have := s.n_eq
  omega

public lemma root_match : s.root.Match s.pos s := by
  refine ⟨?_,?_⟩
  · rw [root,reset_reset]
  · unfold pos
    omega

public lemma root_early : s.root.early ↔ s.early := by
  rw [early,early,s.root_match.E,s.root_degree]
  omega

public lemma root_eq (he : s.early) : s.root = s := by
  refine ext_center _ s.root_match.frame ?_
  rw [root_degree]
  unfold early at he
  omega

public lemma root_anchor (ho : s.ordered) (hf : s.fits) : s.root.anchor := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rw [root,reset_lower]
    exact s.lower_of_ordered ho
  · rw [root,reset_fits]
    exact hf
  · intro he
    rwa [s.root_eq (s.root_early.mp he)]
  · rw [s.root_match.E,s.root_match.start,s.root_degree]
    exact min_le_right _ _

public lemma root_emits (ho : s.ordered) (hf : s.fits) : s.root.emits s.pos := by
  have ha := s.root_anchor ho hf
  have hd := (s.root_match.dominance ha.1).mpr ho
  rw [emits]
  split
  next h =>
    unfold pos
    rw [s.root_eq (s.root_early.mp h)]
  next h =>
    rw [guard_iff ha h]
    have h₁ := s.root_degree
    have h₂ := s.root.stable h
    have h₃ := s.root_match.E
    have h₄ := mt s.root_early.mpr h
    unfold early at h₄
    have h₅ := s.root_match.degree
    exact ⟨by omega,by omega,hd⟩

variable {s} {r : Raw} {p : ℤ}

public lemma Match.unique (hm : r.Match p s) (ha : r.anchor) (hp : r.emits p) :
    s.root = r ∧ s.pos = p := by
  suffices he : s.root = r by
    refine ⟨he,?_⟩
    rw [pos,he,hm.degree]
    omega
  apply ext_center _ (s.root_match.frame.trans hm.frame.symm)
  have hn := hm.degree
  have hh := ha.2
  rw [hm.E,hm.start] at hh
  rw [root_degree]
  unfold emits at hp
  split at hp
  next => omega
  next he =>
    have hl := ((guard_iff ha he).mp hp).2.1
    unfold early at he
    have := hm.E
    have := hm.start
    have := r.start_le_n
    omega

public lemma output (ha : r.anchor) (hp : r.emits p) :
    ∃ s, r.Match p s ∧ s.ordered ∧ s.fits := by
  have hb := emits_start ha hp
  have hl := r.start_le_n
  let d := (p + r.shift - r.start).toNat
  have hm : r.Match p (r.reset d) := by
    refine ⟨(r.reset_reset d 0).symm,?_⟩
    rw [reset_n]
    unfold d
    omega
  exact ⟨_,hm,(hm.dominance ha.1).mp (emits_dominant ha hp),hm.fits ha.1.fit⟩

end Raw

end TruthMines.Results.TripleProductBasic
