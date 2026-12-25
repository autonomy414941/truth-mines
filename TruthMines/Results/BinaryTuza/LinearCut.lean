module

public import TruthMines.Results.BinaryTuza.Geometry
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-!
# Averaging over linear functionals

An elementary double count suffices. For each nonzero column, adding a fixed
unit vector interchanges the functionals giving the two possible values.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza.Cut

open Finset Geometry

variable {α : Type} {n : ℕ}

def bit (f x : Point n) : ZMod 2 := ∑ i, f i * x i

lemma bit_add (f x y : Point n) : bit f (x + y) = bit f x + bit f y := by
  simp only [bit, Pi.add_apply, mul_add, sum_add_distrib]

lemma even {M : Geometry n α} {x y z : α} (ht : M.Triple x y z) (f : Point n) :
    bit f (M.col x) = 0 ∨ bit f (M.col y) = 0 ∨ bit f (M.col z) = 0 := by
  rw [← ht, bit_add]
  exact (show ∀ a b : ZMod 2, a = 0 ∨ b = 0 ∨ a + b = 0 by decide) _ _

private lemma half (x : Point n) (hx : x ≠ 0) (b : ZMod 2) :
    2 * (univ.filter fun f => bit f x = b).card = Fintype.card (Point n) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have he : x i = 1 :=
    (show ∀ t : ZMod 2, t ≠ 0 → t = 1 by decide) _ hi
  let u : Point n := fun j => if j = i then 1 else 0
  have hu : bit u x = 1 := by simp [bit, u, ite_mul, he]
  have H : (univ.filter fun f => bit f x = b).card =
      (univ.filter fun f => ¬bit f x = b).card := by
    refine card_equiv (Equiv.addLeft u) fun f => ?_
    have hf : bit (u + f) x = 1 + bit f x := by
      conv_rhs => rw [← hu]
      simp only [bit, Pi.add_apply, add_mul, sum_add_distrib]
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addLeft, hf]
    exact (show ∀ a b : ZMod 2, a = b ↔ ¬ 1 + a = b by decide) _ _
  rw [two_mul]
  exact (congrArg ((univ.filter fun f => bit f x = b).card + ·) H).trans
    ((card_filter_add_card_filter_not (s := univ) (fun f => bit f x = b)).trans card_univ)

def part (M : Geometry n α) (s : Finset α) (b : ZMod 2) (f : Point n) : Finset α :=
  s.filter (fun x => bit f (M.col x) = b)

private lemma total (M : Geometry n α) (s : Finset α) (b : ZMod 2) :
    2 * (∑ f, (part M s b f).card) = Fintype.card (Point n) * s.card := by
  simp only [part, card_filter]
  rw [sum_comm, mul_sum, mul_comm (Fintype.card _)]
  refine sum_const_nat fun i _ => ?_
  rw [← card_filter]
  exact half _ (M.nz i) b

variable [DecidableEq α]

/-- Two lists of elements, paid on opposite outcomes. -/
def payment (M : Geometry n α) (A B : Finset α) (f : Point n) : Finset α :=
  part M A 0 f ∪ part M B 1 f

lemma average (M : Geometry n α) (A B : Finset α) :
    ∃ f, 2 * (payment M A B f).card ≤ A.card + B.card := by
  obtain ⟨f, -, hf⟩ := exists_min_image univ
    (fun f => (payment M A B f).card) univ_nonempty
  refine ⟨f, Nat.le_of_mul_le_mul_left (c := Fintype.card (Point n)) ?_ Fintype.card_pos⟩
  have h : (∑ _ : Point n, (payment M A B f).card) ≤
      ∑ g, ((part M A 0 g).card + (part M B 1 g).card) :=
    sum_le_sum fun g hg => (hf _ hg).trans (card_union_le ..)
  rw [sum_const_nat (fun _ _ => rfl), card_univ, sum_add_distrib] at h
  rw [mul_left_comm, mul_add, ← total M A 0, ← total M B 1, ← mul_add]
  exact Nat.mul_le_mul_left _ h

end TruthMines.Results.BinaryTuza.Cut
