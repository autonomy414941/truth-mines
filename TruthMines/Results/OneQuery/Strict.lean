-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Records

/-!
# Strict one-bit advice

A second invocation of the decoder gates the random branch by a positive
test for the scale certificate. This makes the bound valid even on scales
where the sampler by itself need not have bounded error.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

theorem strict (H : TwoToOne A) (T : AllTrials A) {L : Lang X} (h : CoNP A X L) :
    Split A X L := by
  let K := compl L
  have hk : NP A X K := h
  obtain ⟨R,hr,⟨a⟩⟩ := alternative H hk T
  obtain ⟨d⟩ := decoder H a.flag hk
  obtain ⟨g⟩ := decoder H hk d.short
  let U := gap a.ready d.refute
  let gate : Lang X := fun n x => g.useOn n (x,())
  have hg : P A X gate := g.fast.comp (.pair .arg .unit)
  let C : Lang X := fun n x => gate n x ∧ ¬K n x
  let D : Lang X := fun n x => ¬d.useOn n ((),x)
  have hd : P A X D := (d.fast.comp (.pair .unit .arg)).neg
  have hu : CoNP A .unit U :=
    (a.flag.either d.short).congr (fun _ _ => by unfold compl U gap; tauto)
  have hc : CoRP A X C := by
    let M : Lang (X ⊗ₛ R) := fun n t => gate n t.1 ∧ ¬a.test n (t.2,t.1)
    have hm : P A _ M := hg.lift.both (a.fast.comp (.pair (.snd .arg) (.fst .arg))).neg
    refine ⟨R,hr,M,hm,?_,?_⟩
    · rintro n x ⟨e,hx⟩ r
      exact ⟨e,fun y => hx (a.checked n r x y)⟩
    · intro n x hC
      by_cases e : gate n x
      · have hx : K n x := byContradiction (fun h' => hC ⟨e,h'⟩)
        have h0 := d.sound n () (g.checked n x () e)
        exact ((a.works n h0).weaken (by decide : 3 ≤ 16)).mono
          (fun _ t => ⟨x,hx,t.2⟩)
      · exact Rare.never (fun _ t => e t.1)
  have he (n) (t : U n ()) (x) : D n x ↔ L n x := by
    exact (not_congr (d.exactOn n () t.1 t.2 x)).trans not_not
  refine ⟨_,C,D,U,a.short.either g.short,hc,hd,hu,?_,he⟩
  intro n x
  constructor
  · intro hl
    have hn : ¬K n x := not_not_intro hl
    by_cases e : a.ready n ()
    · exact .inl (.inl (a.complete n e x hn))
    by_cases t : d.refute n ()
    · by_cases r : g.refute n x
      · exact .inl (.inr r)
      · exact .inr (.inl ⟨(g.exactOn n x hn r ()).mpr t,hn⟩)
    · exact .inr (.inr ⟨⟨e,t⟩,(he n ⟨e,t⟩ x).mpr hl⟩)
  · rintro ((v | v) | ⟨_,v⟩ | ⟨t,v⟩)
    · exact not_not.mp (a.sound n x v)
    · exact not_not.mp (g.sound n x v)
    · exact not_not.mp v
    · exact (he n t x).mp v

end
end TruthMines.Results.OneQuery
