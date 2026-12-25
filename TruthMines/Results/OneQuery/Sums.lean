-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Counting
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact counts and independent trials
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset

def pool {α : Type} [Fintype α] (p : α → Prop) := univ.filter p

variable {α β ι : Type} [Fintype α] [Fintype β] {s t : α → Prop}

theorem Count.same (h : ∀ x, s x ↔ t x) : Count s = Count t :=
  congrArg Count (funext fun x => propext (h x))

theorem Count.congr (e : α ≃ β) {v : β → Prop} (h : ∀ x, s x ↔ v (e x)) :
    Count s = Count v := by
  unfold Count
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv h)

theorem Count.partition (s t : α → Prop) :
    Count (fun x => s x ∧ t x) + Count (fun x => s x ∧ ¬t x) = Count s := by
  unfold Count
  have u := card_filter_add_card_filter_not (s := univ.filter s) t
  refine Eq.trans ?_ u
  apply congrArg₂ (· + ·) <;> congr 1 <;> ext x <;> simp

theorem Count.half (f : α → α) (hf : Function.Involutive f)
    (h : ∀ x, s x ↔ s (f x)) (g : ∀ x, t x ↔ ¬t (f x)) :
    2 * Count (fun x => s x ∧ t x) = Count s := by
  have y : Count (fun x => s x ∧ t x) = Count (fun x => s x ∧ ¬t x) :=
    Count.congr (hf.toPerm f) (fun x => and_congr (h x) (g x))
  rw [two_mul]
  exact (congrArg (_ + ·) y).trans (Count.partition s t)

theorem Count.union (I : Finset ι) (p : ι → α → Prop) :
    Count (fun x => ∃ i ∈ I, p i x) ≤ ∑ i ∈ I, Count (p i) := by
  unfold Count
  have e : pool (fun x => ∃ i ∈ I, p i x) =
      I.biUnion (fun i => univ.filter (p i)) := by ext; simp [pool]
  have u := congrArg Finset.card e
  exact le_trans u.le card_biUnion_le

theorem Count.disjoint (I : Finset ι) (p : ι → α → Prop)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x, p i x → ¬p j x) :
    Count (fun x => ∃ i ∈ I, p i x) = ∑ i ∈ I, Count (p i) := by
  unfold Count
  have e : pool (fun x => ∃ i ∈ I, p i x) =
      I.biUnion (fun i => univ.filter (p i)) := by ext; simp [pool]
  refine (congrArg Finset.card e).trans (card_biUnion ?_)
  intro i hi j hj ne
  exact disjoint_left.mpr fun x a b => h i hi j hj ne x (mem_filter.mp a).2 (mem_filter.mp b).2

theorem Count.univ_union [Fintype ι] (p : ι → α → Prop) :
    Count (fun x => ∃ i, p i x) ≤ ∑ i, Count (p i) := by
  simpa using Count.union univ p

variable [Fintype ι] [DecidableEq ι]

theorem Count.product (p : ι → α → Prop) :
    Count (fun x : ι → α => ∀ i, p i (x i)) = ∏ i, Count (p i) := by
  unfold Count
  have e : pool (fun x : ι → α => ∀ i, p i (x i)) =
      Fintype.piFinset (fun i => univ.filter (p i)) := by ext; simp [pool]
  exact (congrArg Finset.card e).trans (Fintype.card_piFinset _)

theorem Count.power (p : α → Prop) :
    Count (fun x : ι → α => ∀ i, p (x i)) = Count p ^ Fintype.card ι := by
  simpa using Count.product (fun _ : ι => p)

theorem Count.rows (I : Finset ι) (p : α → Prop) {q : ℕ}
    (h : q * Count p = Fintype.card α) :
    q ^ I.card * Count (fun x : ι → α => ∀ i ∈ I, p (x i)) = Fintype.card (ι → α) := by
  let w : ι → ℕ := fun i => if i ∈ I then q else 1
  have hw : ∏ i, w i = q ^ I.card := by
    simp [w]
  let t := fun (i : ι) (x : α) => i ∈ I → p x
  have e (i : ι) : w i * Count (t i) = Fintype.card α := by
    by_cases b : i ∈ I
    · simpa [w,t,b] using h
    · simp [w,t,b,Count.total]
  change q ^ I.card * Count (fun x : ι → α => ∀ i, t i (x i)) = _
  rw [← hw, Count.product t,← prod_mul_distrib,Fintype.card_fun,← card_univ (α := ι),← prod_const]
  exact Fintype.prod_congr _ _ e

private theorem repeat_le {a b m : ℕ} (h : 16*a ≤ 15*b) :
    2^m * a^(16*m) ≤ b^(16*m) := by
  have k : 2*a^16 ≤ b^16 := by
    have u := Nat.pow_le_pow_left h 16
    rw [Nat.mul_pow,Nat.mul_pow] at u
    have v : 2*15^16 ≤ 16^16 := by decide
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16^16 by decide)
    calc
      16^16*(2*a^16) = 2*(16^16*a^16) := by ring
      _ ≤ 2*(15^16*b^16) := Nat.mul_le_mul_left _ u
      _ = 2*15^16*b^16 := (Nat.mul_assoc _ _ _).symm
      _ ≤ 16^16*b^16 := Nat.mul_le_mul_right _ v
  rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left k m

/-- Simultaneous success for a family of at most 2^m events. -/
theorem simultaneous {m k : ℕ} (hk : k = 16*(m+4)) (p : β → α → Prop)
    (size : Fintype.card β ≤ 2^m)
    (hit : ∀ i, Fintype.card α ≤ 16 * Count (p i)) :
    Rare 16 (fun f : Fin k → α => ∃ i, ∀ j, ¬p i (f j)) := by
  let miss := fun (i : β) (f : Fin k → α) => ∀ j, ¬p i (f j)
  let N := Fintype.card (Fin k → α)
  have bound (i : β) : 2^(m+4) * Count (miss i) ≤ N := by
    have h := Count.split (p i)
    have u := hit i
    have r := repeat_le (m := m+4)
      (show 16*Count (fun x => ¬p i x) ≤ 15*Fintype.card α by omega)
    unfold miss N
    rw [Count.power (fun x => ¬p i x),Fintype.card_fun,Fintype.card_fin,hk]
    exact r
  unfold Rare
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m from Nat.pow_pos (by decide))
  calc
    2^m * (16 * Count (fun f : Fin k → α => ∃ i, miss i f)) =
      2^(m+4) * Count (fun f => ∃ i, miss i f) := by rw [pow_add,mul_assoc]; rfl
    _ ≤ 2^(m+4) * ∑ i, Count (miss i) := Nat.mul_le_mul_left _ (Count.univ_union miss)
    _ = ∑ i, 2^(m+4) * Count (miss i) := mul_sum _ _ _
    _ ≤ ∑ _ : β, N := sum_le_sum (fun i _ => bound i)
    _ = Fintype.card β * N := by simp
    _ ≤ 2^m * N := Nat.mul_le_mul_right _ size

end
end TruthMines.Results.OneQuery
