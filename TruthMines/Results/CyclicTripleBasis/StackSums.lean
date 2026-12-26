module

public import TruthMines.Results.CyclicTripleBasis.Stack

/-! # Coverage and low digit obstructions survive stacking -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {T U G : Type}

noncomputable def output [Fintype U] (f : U → G) (u : U) : outputs f :=
  ⟨f u, mem_outputs.mpr ⟨u, rfl⟩⟩

namespace Block

instance (B : Block T) : NeZero B.q := ⟨B.pos.ne'⟩

variable (B D : Block T)

abbrev join : Block T where
  q := B.q * D.q
  U := B.U × D.U
  fin := inferInstance
  pos := Nat.mul_pos B.pos D.pos
  nonempty := inferInstance
  size := by rw [Fintype.card_prod, mul_pow]; exact Nat.mul_le_mul B.size D.size
  A := fun i x => stack (B.A i x.1) (D.A i x.2)

lemma join_sums (i j k : T) : sumCount B.A i j k * sumCount D.A i j k ≤
    sumCount (B.join D).A i j k := by
  classical
  let S := outputs (sums B.A i j k)
  let V := outputs (sums D.A i j k)
  let W := outputs (sums (B.join D).A i j k)
  choose u hu using fun x : S => mem_outputs.mp x.2
  choose v hv using fun y : V => mem_outputs.mp y.2
  let y (x : S) (t : V) : (B.join D).U × (B.join D).U × (B.join D).U :=
    (((u x).1, (v t).1), ((u x).2.1, (v t).2.1), ((u x).2.2, (v t).2.2))
  let f (z : S × V) : W := output _ (y z.1 z.2)
  have he (x : S) (t : V) :
      down B.q D.q (f (x, t)).val = x.val := by
    change down B.q D.q (stack (B.A i (u x).1) (D.A i (v t).1) +
        stack (B.A j (u x).2.1) (D.A j (v t).2.1) +
        stack (B.A k (u x).2.2) (D.A k (v t).2.2)) = _
    rw [map_add, map_add, down_stack, down_stack, down_stack]
    exact hu x
  have hh (x : S) (t : V) :
      (f (x, t)).val = ((B.A i (u x).1).val : ZMod (B.q * D.q)) +
        (B.A j (u x).2.1).val + (B.A k (u x).2.2).val + up B.q D.q t.val := by
    conv_rhs => rw [← hv t]
    change stack (B.A i (u x).1) (D.A i (v t).1) +
        stack (B.A j (u x).2.1) (D.A j (v t).2.1) +
        stack (B.A k (u x).2.2) (D.A k (v t).2.2) = _
    unfold sums stack
    rw [map_add, map_add]
    abel
  have hinj : Function.Injective f := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ h
    have H := congrArg Subtype.val h
    have hx : x = x' := Subtype.ext ((he x t).symm.trans
      ((congrArg (down B.q D.q) H).trans (he x' t')))
    subst x'
    rw [hh, hh] at H
    exact Prod.ext rfl (Subtype.ext (up_inj (add_left_cancel H)))
  simpa only [sumCount, S, V, W, Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hinj

lemma low_overlap (i j w : T) :
    (outputs (overlap (B.join D).A i j w)).card ≤
    (outputs (overlap B.A i j w)).card * D.q := by
  let f := overlap (B.join D).A i j w
  let g (x : (B.join D).U × (B.join D).U × (B.join D).U × (B.join D).U) :=
    output (overlap B.A i j w) (x.1.1, x.2.1.1, x.2.2.1.1, x.2.2.2.1)
  have h (x) : down B.q D.q (f x) = (g x).val := by
    simp only [f, g, overlap, output, join, map_add, map_sub, down_stack]
  have H := outputs_bound f (fun x => (g x, quotientDigit (a := B.q) (b := D.q) (f x)))
    (by
      intro x y he
      obtain ⟨hl, hh⟩ := Prod.mk.inj he
      exact eq_of_digits (by rw [h, h, hl]) hh)
  simpa only [f, Fintype.card_coe, Fintype.card_fin, Fintype.card_prod] using H

lemma low_concurrence (i : ThreePairs T) :
    (outputs (concurrence (B.join D).A i)).card ≤
    (outputs (concurrence B.A i)).card * D.q ^ 2 := by
  let f := concurrence (B.join D).A i
  let b (x : (B.join D).U × (B.join D).U) : B.U × B.U := (x.1.1, x.2.1)
  let g (x : ThreePairs (B.join D).U) := output (concurrence B.A i) (b x.1, b x.2.1, b x.2.2)
  have h (x) : (down B.q D.q (f x).1, down B.q D.q (f x).2) = (g x).val := by
    simp only [f, g, concurrence, output, differences, pairSum, join, b,
      map_add, map_sub, down_stack]
  let d := quotientDigit (a := B.q) (b := D.q)
  have H := outputs_bound f (fun x => (g x, d (f x).1, d (f x).2))
    (by
      intro x y he
      obtain ⟨hl, hh⟩ := Prod.mk.inj he
      have ha := Prod.mk.inj ((h x).trans ((congrArg Subtype.val hl).trans (h y).symm))
      exact Prod.ext (eq_of_digits ha.1 (Prod.mk.inj hh).1) (eq_of_digits ha.2 (Prod.mk.inj hh).2))
  simpa only [f, Fintype.card_coe, Fintype.card_fin, Fintype.card_prod, pow_two] using H

end Block

end TruthMines.Results.CyclicTripleBasis
