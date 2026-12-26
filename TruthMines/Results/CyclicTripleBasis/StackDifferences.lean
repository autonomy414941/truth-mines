module

public import TruthMines.Results.CyclicTripleBasis.StackSums

/-! # High digits of differences

Keep the exact signed sum of the low representatives. This costs a
factor of at most four per component and accounts for all carries.
-/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {a b : ℕ} [NeZero a] [NeZero b]

omit [NeZero a] in
private lemma stack_four (x y z w : ZMod a) (u v r s : ZMod b) :
    stack x u - stack y v + (stack z r - stack w s) =
      (((x.val : ℤ) - y.val + ((z.val : ℤ) - w.val) : ℤ) : ZMod (a*b)) +
      up a b (u - v + (r - s)) := by
  unfold stack
  rw [map_add, map_sub, map_sub]
  push_cast
  abel

private lemma eq_stack_four {x y z w X Y Z W : ZMod a} {u v r s U V R S : ZMod b}
    (h : fourCode x y z w = fourCode X Y Z W)
    (g : u - v + (r - s) = U - V + (R - S)) :
    stack x u - stack y v + (stack z r - stack w s) =
    stack X U - stack Y V + (stack Z R - stack W S) := by
  rw [stack_four, stack_four, fourCode_eq h, g]

private lemma eq_stack_pairs {x y z w X Y Z W : ZMod a} {u v r s U V R S : ZMod b}
    (h : fourCode x y z w = fourCode X Y Z W)
    (g : u + r - (v + s) = U + R - (V + S)) :
    stack x u + stack z r - (stack y v + stack w s) =
    stack X U + stack Z R - (stack Y V + stack W S) := by
  rw [add_sub_add_comm, add_sub_add_comm]
  apply eq_stack_four h
  rw [add_sub_add_comm, add_sub_add_comm] at g
  exact g

namespace Block

variable {T : Type} (B D : Block T)

lemma high_overlap (i j w : T) :
    (outputs (overlap (B.join D).A i j w)).card ≤
    (outputs (overlap D.A i j w)).card * (4 * B.q) := by
  let f := overlap (B.join D).A i j w
  let g (x : (B.join D).U × (B.join D).U × (B.join D).U × (B.join D).U) :=
    (output (overlap D.A i j w) (x.1.2, x.2.1.2, x.2.2.1.2, x.2.2.2.2),
      fourCode (B.A i x.1.1) (B.A j x.2.1.1) (B.A w x.2.2.1.1) (B.A w x.2.2.2.1))
  have H := outputs_bound f g (by
    intro x y he
    obtain ⟨hl, hh⟩ := Prod.mk.inj he
    exact eq_stack_four hh (congrArg Subtype.val hl))
  simpa only [f, Fintype.card_coe, Fintype.card_fin, Fintype.card_prod] using H

lemma high_concurrence (i : ThreePairs T) :
    (outputs (concurrence (B.join D).A i)).card ≤
    (outputs (concurrence D.A i)).card * (4 * B.q) ^ 2 := by
  let f := concurrence (B.join D).A i
  let d (x : (B.join D).U × (B.join D).U) := (x.1.2, x.2.2)
  let c (j : T × T) (x y : (B.join D).U × (B.join D).U) :=
    fourCode (B.A j.1 x.1.1) (B.A i.2.2.1 y.1.1) (B.A j.2 x.2.1) (B.A i.2.2.2 y.2.1)
  let g (x : ThreePairs (B.join D).U) :=
    (output (concurrence D.A i) (d x.1, d x.2.1, d x.2.2),
      c i.1 x.1 x.2.2, c i.2.1 x.2.1 x.2.2)
  have H := outputs_bound f g (by
    intro x y he
    obtain ⟨hl, hh⟩ := Prod.mk.inj he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hh
    have hg := congrArg Subtype.val hl
    exact Prod.ext (eq_stack_pairs h₁ (congrArg Prod.fst hg))
      (eq_stack_pairs h₂ (congrArg Prod.snd hg)))
  simpa only [f, Fintype.card_coe, Fintype.card_fin, Fintype.card_prod, pow_two] using H

end Block

end TruthMines.Results.CyclicTripleBasis
