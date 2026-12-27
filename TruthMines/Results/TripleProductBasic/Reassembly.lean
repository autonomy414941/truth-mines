/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Anchors
public import TruthMines.Results.TripleProductBasic.Cancellation

/-!
# Reassembling the series without a conditional interchange

A contributing pair of an orbital shell and a physical summand
recovers exactly one signed table. Vanishing Schur values and
attenuations are allowed on both sides.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

namespace Good

@[expose] public def data (s : Good) : (Base × ℤ) × Atom :=
  ((s.val.root.point,s.val.pos),⟨s.val.root,s.val.root_anchor s.property.1 s.property.2⟩)

public lemma injective_data : Function.Injective data := by
  intro s t he
  have hp : s.val.pos = t.val.pos := congrArg (fun d => d.1.2) he
  have hr : s.val.root = t.val.root := congrArg (fun d => d.2.val) he
  have hs := s.val.root_match
  have ht := t.val.root_match
  apply Subtype.ext
  apply Raw.ext_center
  · rw [← hs.frame,← ht.frame,hr]
  · have hh := hs.degree
    rw [hp,hr,← ht.degree] at hh
    exact_mod_cast hh

end Good

public theorem reassemble {P : Parameters} {S : ℂ} (A : Weights) (hc : P.cone S)
    (C : ℂ) (f : (Base × ℤ) × Atom → ℂ)
    (hs : ∀ x p (a : Atom), f ((x,p),a) ≠ 0 → x = a.val.point ∧ a.val.emits p)
    (hv : ∀ s : Good, f s.data = P.summand S A s.val * C) :
    HasSum f (P.euler S A * C) := by
  have hh := (good_sum A hc).mul_right C
  refine (hasSum_iff_hasSum_of_ne_zero_bij
    (g := fun s : Good => P.summand S A s.val * C)
    (fun t => Good.data t.val) (Good.injective_data.comp Subtype.val_injective) ?_
    (fun t => hv t.val)).mpr hh
  rintro ⟨⟨x,p⟩,a⟩ hn
  obtain ⟨rfl,hp⟩ := hs x p a hn
  obtain ⟨s,hm,ho,hf⟩ := Raw.output a.property hp
  obtain ⟨hr,he⟩ := hm.unique a.property hp
  let g : Good := ⟨s,ho,hf⟩
  have hd : g.data = ((a.val.point,p),a) :=
    Prod.ext (Prod.ext (congrArg Raw.point hr) he) (Subtype.ext hr)
  have hne : P.summand S A g.val * C ≠ 0 := by
    rw [← hv,hd]
    exact hn
  exact ⟨⟨g,hne⟩,hd⟩

end TruthMines.Results.TripleProductBasic
