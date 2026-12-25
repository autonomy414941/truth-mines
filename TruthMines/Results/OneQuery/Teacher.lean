-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Hits

/-!
# Candidate selection and verified counterexamples

The candidate selector is a uniform witness search. It need only work
on nonempty cells, and all its outputs are safe to try because the
underlying positive tests are checked.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset Sampling

namespace Learn

variable {A : Oracle} {X : Shape} {D : Lang (X ⊗ₛ X)} {K : Lang X}

structure Selector (A : Oracle) {X : Shape} (D : Lang (X ⊗ₛ X)) where
  propose : Map (tape X ⊗ₛ state X) (slate X)
  fast : Access A _ _ propose
  hit : ∀ n r, lucky D n r → ∀ s x, heavy D n s x →
    found D n (propose n (r,s),x)

theorem selector (H : TwoToOne A) (h : P A _ D) : Nonempty (Selector A D) := by
  let U := state X ⊗ₛ matrix X ⊗ₛ .idx (levels X)
  let V : Lang (U ⊗ₛ X) := fun n t => fits D n (t.1.1,t.2) ∧
    pass (m := X.width.val n) (k := (levels X).val n) (pack X n t.2) t.1.2.2 t.1.2.1
  have v : P A _ V := .both ((fits_poly h).comp (.pair (.fst (.fst .arg)) (.snd .arg)))
    (pass_poly (X := X) (.encode (.snd .arg)) (.snd (.snd (.fst .arg))) (.fst (.snd (.fst .arg))))
  obtain ⟨choose,hc,g⟩ := choose_witness H v
  let W := tape X ⊗ₛ state X
  let Y := (W ⊗ₛ .idx (tries X)) ⊗ₛ .idx (levels X)
  let j : Map Y U := fun _ t => (t.1.1.2,t.1.1.1 t.1.2,t.2)
  have f : Poly A Y U j := .pair (.snd (.fst (.fst .arg))) (.pair
    (.get (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) (.snd .arg))
  let P : Map W (slate X) := fun n w i k => choose n (w.2,w.1 i,k)
  have fast : Access A W (slate X) P := (hc.pre f).vec.vec
  refine ⟨P,fast,?_⟩
  intro n r luck s x big
  obtain ⟨i,hi⟩ := luck (s,x)
  obtain ⟨k,c,ht,hc',alone⟩ := hi big
  have a := mem_filter.mp ht
  let t : El U n := (s,r i,k)
  have w : V n (t,c) := ⟨in_keep.mp a.1,hc'⟩
  have b := g n t ⟨c,w⟩
  have e : choose n t = c := alone _ (in_keep.mpr b.1) b.2
  exact ⟨i,k,show D n (choose n t,x) from by rw [e]; exact a.2⟩

def counter (K : Lang X) (D : Lang (X ⊗ₛ X)) : Lang (slate X ⊗ₛ X) :=
  fun n t => K n t.2 ∧ ¬found D n t

theorem counter_np (hk : NP A _ K) (h : P A _ D) : NP A _ (counter K D) :=
  hk.pull.both (found_poly h).neg.np

structure Teacher (A : Oracle) {X : Shape} (K : Lang X) (D : Lang (X ⊗ₛ X)) where
  give : Map (slate X) (.bit ⊗ₛ X)
  fast : Access A _ _ give
  reports : ∀ n l, (give n l).1 ↔ project (counter K D) n l
  correct : ∀ n l, (give n l).1 → counter K D n (l,(give n l).2)

theorem teacher (H : TwoToOne A) (hk : NP A _ K) (h : P A _ D) :
    Nonempty (Teacher A K D) := by
  have z := counter_np hk h
  obtain ⟨Y,v,hv,e⟩ := z
  have test := (counter_np hk h).ex
  let L := slate X
  let V : Lang (L ⊗ₛ X ⊗ₛ Y) := fun n t => v n ((t.1,t.2.1),t.2.2)
  have hv' : P A _ V := hv.comp (.pair (.pair (.fst .arg) (.fst (.snd .arg)))
    (.snd (.snd .arg)))
  obtain ⟨w,hw,out⟩ := choose_witness H hv'
  refine ⟨_,test.one.access.pair H (hw.post H (.fst .arg)),fun _ _ => Iff.rfl,?_⟩
  intro n l b
  have q : project (counter K D) n l := b
  rw [e] at q ⊢
  obtain ⟨x,y,g⟩ := q
  exact ⟨(w n l).2,out n l ⟨(x,y),g⟩⟩

end Learn

end
end TruthMines.Results.OneQuery
