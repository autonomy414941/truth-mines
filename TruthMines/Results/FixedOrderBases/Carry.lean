module

public import TruthMines.Results.FixedOrderBases.Layers
public import TruthMines.Results.CyclicTripleBasis.StackSums

/-! # Lifting sparse tests through the high digit of a cyclic group -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

theorem rare_slice {X Y : Type} [AddCommGroup X] [Fintype X] [Fintype Y] [Nonempty Y]
    {ε : ℝ} {P : X → Prop} (f : Y → X)
    (h : ∀ x, Rare ε (fun y => P (x + f y))) : Rare ε P := by
  have he : ∑ x, hits (fun y => P (x + f y)) = Fintype.card Y * hits P := by
    unfold hits
    rw [sum_comm]
    have hh (y : Y) : (∑ x, if P (x + f y) then (1 : ℝ) else 0) =
        ∑ x, if P x then (1 : ℝ) else 0 :=
      Equiv.sum_comp (Equiv.addRight (f y)) (fun x => if P x then (1 : ℝ) else 0)
    simp_rw [hh]
    simp
  unfold Rare
  apply le_of_mul_le_mul_left _
    (show (0 : ℝ) < Fintype.card Y by exact_mod_cast Fintype.card_pos (α := Y))
  rw [← he]
  apply le_trans (sum_le_sum (fun x _ => h x))
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

variable {a b : ℕ} [NeZero a] [NeZero b]

lemma stack_inj {x u : ZMod a} {y v : ZMod b} (he : stack x y = stack u v) :
    x = u ∧ y = v := by
  have hx : x = u := by simpa only [down_stack] using congrArg (down a b) he
  subst u
  exact ⟨rfl, up_inj (add_left_cancel he)⟩

lemma stack_exists (x : ZMod (a*b)) : ∃ l : ZMod a, ∃ u : ZMod b, stack l u = x := by
  let f (z : ZMod a × ZMod b) := stack z.1 z.2
  have hh : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => Prod.ext (stack_inj h).1 (stack_inj h).2, by simp [ZMod.card]⟩
  obtain ⟨⟨l, u⟩, hu⟩ := hh.2 x
  exact ⟨l, u, hu⟩

lemma up_nat (a : ℕ) (u : ℕ) : up a b u = (a : ZMod (a*b)) * u := by
  change (a : ZMod (a*b)) * (((u : ZMod b).val : ℕ) : ZMod (a*b)) = _
  rw [ZMod.val_natCast]
  have hm : (a : ZMod (a*b)) * b = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
  have he := congrArg (Nat.cast : ℕ → ZMod (a*b)) (Nat.mod_add_div u b)
  rw [Nat.cast_add, Nat.cast_mul] at he
  have hh := congrArg ((a : ZMod (a*b)) * ·) he
  rw [mul_add, ← mul_assoc, hm, zero_mul, add_zero] at hh
  exact hh

lemma carry_stack {T : Type} (S : Finset T) (l : ZMod a) (v x : ZMod b)
    (u : T → ZMod a) (w : T → ZMod b) {l' : ZMod a} {y : ZMod b}
    (h : stack l' y = stack l v + up a b x + ∑ i ∈ S, stack (u i) (w i)) :
    ∃ c : Fin (S.card + 1), y = v + (c.val : ℕ) + x + ∑ i ∈ S, w i := by
  let z := l.val + ∑ i ∈ S, (u i).val
  have hz : z < a * (S.card + 1) := by
    have hu := sum_le_card_nsmul S (fun i => (u i).val) a (fun i _ => (u i).val_lt.le)
    rw [smul_eq_mul] at hu
    unfold z
    rw [mul_add, mul_one, mul_comm a S.card]
    have := l.val_lt
    omega
  have ht : stack (z : ZMod a) (v + ((z / a : ℕ) : ZMod b) + x + ∑ i ∈ S, w i) =
      stack l v + up a b x + ∑ i ∈ S, stack (u i) (w i) := by
    have he : ((z % a : ℕ) : ZMod (a*b)) + a * ((z / a : ℕ) : ZMod (a*b)) = z := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    unfold stack
    rw [ZMod.val_natCast, map_add, map_add, map_add, map_sum, up_nat, sum_add_distrib]
    have hs : (z : ZMod (a*b)) = l.val + ∑ i ∈ S, ((u i).val : ZMod (a*b)) := by
      simp [z]
    linear_combination he + hs
  exact ⟨⟨z / a, Nat.div_lt_of_lt_mul hz⟩, (stack_inj (h.trans ht.symm)).2⟩

end TruthMines.Results.FixedOrderBases
