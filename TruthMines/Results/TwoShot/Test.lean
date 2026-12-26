module

public import TruthMines.Results.TwoShot.Machine

/-!
# Lemmas for the single-object two-shot test
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Contest
variable {x : Contest P T} {r : Replies P T} {q : Queries P T}
  {v : P → Option T.Reply} {need : P → P → Prop} {b : Bool}
  {F S : Set P} {s : T.State}

theorem Hist.req (h : x.Hist r q v need b F S s) :
    ∀ i ∈ S, ∀ j, need j i → j ∈ F := by
  induction h with
  | nil => simp
  | first _ i _ _ _ ih => exact fun p hp j hj => .inr (ih p hp j hj)
  | second _ _ _ _ pre _ ih =>
    rintro p (rfl | hp)
    · exact pre
    · exact ih p hp

theorem Hist.weaken {w : P → P → Prop} (h : x.Hist r q v need b F S s)
    (hw : ∀ j i, i ∈ S → w j i → need j i) : x.Hist r q v w b F S s := by
  induction h with
  | nil => exact .nil
  | first _ i f l a ih => exact .first (ih hw) i f l a
  | second _ i f l d a ih =>
    exact .second (ih fun j p hp => hw j p (.inr hp)) i f l
      (fun j hj => d j (hw j i (.inl rfl) hj)) a

end Contest

end TruthMines.Results.TwoShot
