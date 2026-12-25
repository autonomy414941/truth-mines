-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Parallel

/-!
# Functions whose individual bits admit a signed query

Parallel access lets one feed the whole result to another signed test,
including a test that still has access to the original input.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical

variable {A : Oracle} {X Y Z : Shape} {p : Bound}

def Access (A : Oracle) (X Y : Shape) (f : Map X Y) :=
  One A (X ⊗ₛ .idx Y.width) (fun n t => pack Y n (f n t.1) t.2)

theorem Poly.access {f : Map X Y} (h : Poly A X Y f) : Access A X Y f :=
  (Poly.get h.encode.lift (.snd .arg)).np.one

theorem One.access {f : Lang X} (h : One A X f) : Access A X .bit f :=
  h.comp (.fst .arg)

namespace Access

variable {f : Map X Y} {g : Map X Z}

theorem pre {a : Map Z X} (h : Access A X Y f) (u : Poly A Z X a) :
    Access A Z Y (fun n z => f n (a n z)) := by
  unfold Access at *
  exact h.comp (.pair u.lift (.snd .arg))

theorem read (H : TwoToOne A) (h : Access A X Y f)
    {L : Lang (X ⊗ₛ Y)} (u : One A _ L) :
    One A X (fun n x => L n (x,f n x)) := by
  have hu := u.comp (X := X ⊗ₛ bits Y.width)
    (.pair (.fst .arg) (.decode Y (.snd .arg)))
  unfold Access at h
  refine (parallel H h hu).congr ?_
  intro n x
  change L n (x,unpack Y n (pack Y n (f n x))) ↔ L n (x,f n x)
  rw [unpack_pack]

theorem comp (H : TwoToOne A) {k : Map Y Z} (u : Access A Y Z k) (h : Access A X Y f) :
    Access A X Z (fun n x => k n (f n x)) := by
  unfold Access at u ⊢
  have lifted := h.pre (Z := X ⊗ₛ .idx Z.width) (.fst .arg)
  exact lifted.read H (u.comp (.pair (.snd .arg) (.snd (.fst .arg))))

theorem post (H : TwoToOne A) {k : Map Y Z} (h : Access A X Y f) (u : Poly A Y Z k) :
    Access A X Z (fun n x => k n (f n x)) := u.access.comp H h

theorem pair (H : TwoToOne A) (h : Access A X Y f) (u : Access A X Z g) :
    Access A X (Y ⊗ₛ Z) (fun n x => (f n x,g n x)) := by
  let I := Shape.idx (Y ⊗ₛ Z).width
  let D := X ⊗ₛ I
  let E := (D ⊗ₛ Y) ⊗ₛ Z
  have test : P A E (fun n t => pack (Y ⊗ₛ Z) n (t.1.2,t.2) t.1.1.2) :=
    .get (.encode (.pair (.snd (.fst .arg)) (.snd .arg))) (.snd (.fst (.fst .arg)))
  have a := h.pre (Z := D) (.fst .arg)
  have b := u.pre (Z := D ⊗ₛ Y) (.fst (.fst .arg))
  exact a.read H (b.read H test.np.one)

theorem vec {u : Map (X ⊗ₛ .idx p) Y} (h : Access A _ Y u) :
    Access A X (.vec p Y) (fun n x i => u n (x,i)) := by
  let D := X ⊗ₛ .idx (p*Y.width)
  have j := (Poly.splitIndex (A := A) p Y.width).pull (X := X)
  unfold Access at h ⊢
  exact h.comp (X := D) (.pair (.pair (.fst .arg) j.fst) j.snd)

end Access

end
end TruthMines.Results.OneQuery
