-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.OneQuery.Sums

/-!
# A counting form of amplification

For a fixed shift the exponential moment of the number of errors is at
most (4/3)^k. Sixteen trials per bit suffice even after taking a union
over all shifts. Only natural-number inequalities are needed.
-/

@[expose] public section
namespace TruthMines.Results.OneQuery
noncomputable section

open Classical Finset

namespace Majority

variable {α : Type} [Fintype α]

private theorem pool_sound {p : α → Prop} {a} (h : a ∈ pool p) : p a :=
  (mem_filter.mp h).2

theorem moment (p : α → Prop) (k : ℕ) :
    (∑ f : Fin k → α, 2 ^ Count (fun i => p (f i))) =
    (Fintype.card α + Count p)^k := by
  let w : α → ℕ := fun a => if p a then 2 else 1
  have E : (∑ a, w a) = Fintype.card α + Count p := by
    have e (a) : w a = 1 + (if p a then 1 else 0) := by
      by_cases t : p a <;> simp [w,t]
    simp only [e,sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
    unfold Count
    rw [card_filter]
  have F (f : Fin k → α) : (∏ i, w (f i)) = 2 ^ Count (fun i => p (f i)) := by
    unfold w Count
    rw [prod_ite (p := fun i => p (f i)) (fun _ => 2) (fun _ => 1)]
    simp
  have h := Fintype.prod_sum (fun (_ : Fin k) (x : α) => w x)
  simpa only [F,E,prod_const,card_univ,Fintype.card_fin] using h.symm

theorem weighted (p : α → Prop) (k t : ℕ) :
    2^t * Count (fun f : Fin k → α => t ≤ Count (fun i => p (f i))) ≤
      (Fintype.card α + Count p)^k := by
  rw [← moment]
  let bad := fun f : Fin k → α => t ≤ Count (fun i => p (f i))
  let T := pool bad
  calc
    _ = ∑ _ ∈ T, 2^t := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]; rfl
    _ ≤ ∑ f ∈ T, 2^Count (fun i => p (f i)) := by
      apply sum_le_sum
      intro f hf
      exact Nat.pow_le_pow_right (by decide) (pool_sound (p := bad) hf)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem decay {m N b : ℕ} (hm : 0 < m) (hn : 0 < N) (h : 3*b ≤ N) :
    2^m * (N+b)^(16*m) < 2^(8*m) * N^(16*m) := by
  have a : 3 * (N+b) ≤ 4*N := by omega
  have u := Nat.pow_le_pow_left a (16*m)
  rw [Nat.mul_pow,Nat.mul_pow] at u
  have k : 2^m * 4^(16*m) < 3^(16*m) * 2^(8*m) := by
    rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow,← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by decide) hm.ne'
  apply Nat.lt_of_mul_lt_mul_left (a := 3^(16*m))
  calc
    _ = 2^m * (3^(16*m) * (N+b)^(16*m)) := mul_left_comm _ _ _
    _ ≤ 2^m * (4^(16*m) * N^(16*m)) := Nat.mul_le_mul_left _ u
    _ = 2^m * 4^(16*m) * N^(16*m) := (mul_assoc _ _ _).symm
    _ < 3^(16*m) * 2^(8*m) * N^(16*m) := Nat.mul_lt_mul_of_pos_right k (Nat.pow_pos hn)
    _ = _ := mul_assoc _ _ _

variable [Nonempty α]

theorem few_bad {m : ℕ} (hm : 0 < m) {p : α → Prop} (h : Rare 3 p) :
    2^m * Count (fun f : Fin (16*m) → α => 8*m ≤ Count (fun i => p (f i))) <
      Fintype.card (Fin (16*m) → α) := by
  rw [Fintype.card_fun,Fintype.card_fin]
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(8*m))
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (weighted p _ _)).trans_lt (decay hm Fintype.card_pos h)

def cover (m : ℕ) (mix : α → α → α) (p : α → Prop) :=
  ∃ f : Fin (16*m) → α, ∀ y, ¬8*m ≤ Count (fun i => ¬p (mix y (f i)))

theorem cover_yes {m : ℕ} (hm : 0 < m) (limit : Fintype.card α ≤ 2^m)
    {mix : α → α → α} (right : ∀ y, Function.Involutive (mix y))
    {p : α → Prop} (h : Rare 3 (fun z => ¬p z)) : cover m mix p := by
  let D := Fin (16*m) → α
  let B := fun (y : α) (f : D) => 8*m ≤ Count (fun i => ¬p (mix y (f i)))
  have u (y : α) : 2^m * Count (B y) < Fintype.card D := by
    have e : Count (fun a => ¬p (mix y a)) = Count (fun a => ¬p a) :=
      Count.congr ((right y).toPerm _) (fun _ => Iff.rfl)
    apply few_bad (p := fun a => ¬p (mix y a)) hm
    unfold Rare
    rw [e]
    exact h
  have v : 2^m * Count (fun f => ∃ y, B y f) < 2^m * Fintype.card D := by
    calc
      _ ≤ 2^m * ∑ y, Count (B y) := Nat.mul_le_mul_left _ (Count.univ_union B)
      _ = ∑ y, 2^m * Count (B y) := mul_sum _ _ _
      _ < ∑ _ : α, Fintype.card D := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => u y)
      _ = Fintype.card α * Fintype.card D := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ limit
  by_contra! contra
  have e : (fun f => ∃ y, B y f) = fun _ => True := by
    funext f
    exact propext (iff_true_intro (byContradiction (fun a => contra ⟨f,fun y t => a ⟨y,t⟩⟩)))
  rw [e, Count.total] at v
  exact lt_irrefl _ v

omit [Nonempty α] in
private theorem count_swap {β : Type} [Fintype β] (q : α → β → Prop) :
    (∑ a, Count (q a)) = ∑ b, Count (fun a => q a b) := by
  simp only [Count,card_filter]
  exact sum_comm

theorem cover_no {m : ℕ} {mix : α → α → α}
    (left : ∀ z, Function.Involutive (fun y => mix y z))
    {p : α → Prop} (h : Rare 3 p) : ¬cover m mix p := by
  rintro ⟨f,g⟩
  let b := Count (fun a => ¬p a)
  have u : Fintype.card α ≤ 2*b := by
    have e := Count.split p
    unfold Rare at h
    unfold b
    omega
  let q := fun y i => ¬p (mix y (f i))
  have v (i) : Count (fun y => q y i) = b :=
    Count.congr ((left (f i)).toPerm _) (fun _ => Iff.rfl)
  have f0 : Fintype.card α * (8*m) < Fintype.card α * (8*m) := by
    calc
      _ ≤ (2*b)*(8*m) := Nat.mul_le_mul_right _ u
      _ = (16*m)*b := by ring
      _ = ∑ _ : Fin (16*m), b := by simp
      _ = ∑ i, Count (fun y => q y i) := (sum_congr rfl fun i _ => v i).symm
      _ = ∑ y, Count (q y) := (count_swap q).symm
      _ < ∑ _ : α, 8*m := sum_lt_sum_of_nonempty univ_nonempty (fun y _ =>
        Nat.lt_of_not_ge (g y))
      _ = _ := by simp
  exact (lt_irrefl _ f0)

end Majority

end
end TruthMines.Results.OneQuery
