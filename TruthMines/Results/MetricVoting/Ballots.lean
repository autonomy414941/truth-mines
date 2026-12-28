module

public import TruthMines.Results.MetricVoting.Model
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Five indistinguishable completions

Each voter names a fixed block first. A cyclic shift chooses two consecutive
blocks as the hidden pair. In the table the two are 0 and 1. Each table entry
gives the position of a block, ignoring the tail. The tail always goes between
positions 1 and 2, forwards on one ballot per starting block and backwards on
the other. The pair occupies consecutive positions on all ten ballots.
-/

@[expose] public section

namespace TruthMines.MetricVoting

open Finset

abbrev Block := Fin 5

def table : Block → Bool → Block → Block
  | 0, false => ![0,1,2,3,4]
  | 0, true  => ![0,1,4,3,2]
  | 1, false => ![1,0,2,3,4]
  | 1, true  => ![1,0,4,3,2]
  | 2, false => ![2,3,0,1,4]
  | 2, true  => ![4,3,0,2,1]
  | 3, false => ![2,3,4,0,1]
  | 3, true  => ![4,3,1,0,2]
  | 4, false => ![2,3,1,4,0]
  | 4, true  => ![4,3,2,1,0]

def slot (r : Block) (v : Voter) (i : Block) : Block :=
  table (v.1 - r) v.2 (i - r)

private theorem slot_inj : ∀ (r : Block) (v : Voter) (i j : Block),
    slot r v i = slot r v j → i = j := by decide +kernel

theorem slot_zero : ∀ (r : Block) (v : Voter) (i : Block),
    (slot r v i).val = 0 ↔ i = v.1 := by decide +kernel

private theorem slot_count : ∀ (r i j : Block), i ≠ j →
    (∑ v : Voter, if (slot r v i).val < (slot r v j).val then 1 else 0 : ℕ) = 5 := by
  decide +kernel

private theorem slot_early : ∀ (r i : Block),
    (∑ v : Voter, if (slot r v i).val < 2 then 1 else 0 : ℕ) = 4 := by
  decide +kernel

theorem slot_late : ∀ (r i : Block),
    (∑ v : Voter, if 2 ≤ (slot r v i).val then 1 else 0 : ℕ) = 6 := by
  decide +kernel

variable {k n : ℕ}

def start (k n : ℕ) (s : Block) : ℕ :=
  s.val * k + if s.val < 2 then 0 else n

theorem start_step (i j : Block) (h : i.val < j.val) : start k n i + k ≤ start k n j := by
  have hh := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val from h)
  rw [Nat.add_mul, one_mul] at hh
  unfold start
  split_ifs <;> omega

theorem before_tail (s : Block) (h : s.val < 2) : start k n s + k ≤ 2 * k := by
  have hh := Nat.mul_le_mul_right k (show s.val ≤ 1 by omega)
  simp only [start, h, ↓reduceIte]
  omega

theorem after_tail (s : Block) (h : 2 ≤ s.val) : 2 * k + n ≤ start k n s := by
  have hh := Nat.mul_le_mul_right k h
  simp only [start, Nat.not_lt.mpr h, ↓reduceIte]
  omega

def ballot (k n : ℕ) (r : Block) : Profile (Candidate k n)
  | v, .inl (i, a) => start k n (slot r v i) + a.val
  | v, .inr j => 2 * k + (if v.2 then j.rev else j).val

private theorem head_order (r : Block) (v : Voter) (i j : Block) (a b : Fin k)
    (hne : i ≠ j) :
    ballot k n r v (.inl (i,a)) < ballot k n r v (.inl (j,b)) ↔ (slot r v i).val < (slot r v j).val := by
  have ne : (slot r v i).val ≠ (slot r v j).val := fun h => hne (slot_inj r v i j (Fin.ext h))
  simp only [ballot]
  rcases ne.lt_or_gt with h|h
  · have := start_step (k := k) (n := n) _ _ h
    omega
  · have := start_step (k := k) (n := n) _ _ h
    omega

theorem head_tail (r : Block) (v : Voter) (i : Block) (a : Fin k) (j : Fin n) :
    ballot k n r v (.inl (i,a)) < ballot k n r v (.inr j) ↔ (slot r v i).val < 2 := by
  simp only [ballot]
  rcases lt_or_ge (slot r v i).val 2 with h|h
  · have := before_tail (k := k) (n := n) _ h
    omega
  · have := after_tail (k := k) (n := n) _ h
    omega

theorem tail_head (r : Block) (v : Voter) (j : Fin n) (i : Block) (a : Fin k) :
    ballot k n r v (.inr j) < ballot k n r v (.inl (i,a)) ↔ 2 ≤ (slot r v i).val := by
  simp only [ballot]
  rcases lt_or_ge (slot r v i).val 2 with h|h
  · have := before_tail (k := k) (n := n) _ h
    omega
  · have := after_tail (k := k) (n := n) _ h
    omega

theorem ballot_valid (k n : ℕ) (r : Block) : Valid (ballot k n r) := by
  intro v
  constructor
  · rintro (⟨i,a⟩|j) (⟨l,b⟩|t) h
    · by_cases hi : i = l
      · subst l; simp [ballot] at h; simp [Fin.ext h]
      · have ho := head_order (n := n) r v i l a b hi
        have hp := head_order (n := n) r v l i b a (Ne.symm hi)
        have hne : (slot r v i).val ≠ (slot r v l).val := fun he => hi (slot_inj _ _ _ _ (Fin.ext he))
        omega
    · have := head_tail r v i a t
      have := tail_head r v t i a
      omega
    · have := tail_head r v j l b
      have := head_tail r v l b j
      omega
    · simp only [ballot, Nat.add_left_cancel_iff] at h
      split at h <;> simp_all [Fin.ext_iff]; omega
  · rintro (⟨i,a⟩|j) <;> simp only [Candidate, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, ballot]
    · have := Nat.mul_le_mul_right k (show (slot r v i).val ≤ 4 by omega)
      unfold start
      split <;> omega
    · omega

theorem tail_votes (r : Block) (j : Fin n) (i : Block) (a : Fin k) :
    votes (ballot k n r) (.inr j) (.inl (i,a)) = 6 := by
  simp only [votes, tail_head, slot_late]

theorem tail_tie (k : ℕ) (r : Block) (j t : Fin n) (hne : j ≠ t) :
    votes (ballot k n r) (.inr j) (.inr t) = 5 := by
  have ne : j.val ≠ t.val := fun h => hne (Fin.ext h)
  have he (i : Fin 5) : (∑ b : Bool, if ballot k n r (i,b) (.inr j) <
      ballot k n r (i,b) (.inr t) then 1 else 0 : ℕ) = 1 := by
    simp [ballot]
    split_ifs <;> omega
  rw [votes, Fintype.sum_prod_type]
  simp only [he]
  simp

private theorem prefix_rank (r : Block) (v : Voter) (i : Block) (a : Fin k) :
    min k (ballot k n r v (.inl (i,a))) = if i = v.1 then a.val else k := by
  simp only [ballot]
  by_cases h : i = v.1
  · have hs := (slot_zero r v i).mpr h
    rw [ite_eq_left h]
    simp [start, hs]
  · have hs := mt (slot_zero r v i).mp h
    have hu := Nat.mul_le_mul_right k (show 1 ≤ (slot r v i).val by omega)
    rw [ite_eq_right h]
    unfold start
    omega

theorem ballot_agree (k n : ℕ) (r s : Block) : Agree k (ballot k n r) (ballot k n s) := by
  constructor
  · rintro v (⟨i,a⟩|j)
    · rw [prefix_rank, prefix_rank]
    · rfl
  · rintro (⟨i,a⟩|j) (⟨l,b⟩|t)
    · by_cases hi : i = l
      · subst l; simp [votes, ballot]
      · simp only [votes, head_order _ _ i l _ _ hi, slot_count _ i l hi]
    · simp only [votes, head_tail, slot_early]
    · rw [tail_votes, tail_votes]
    · rfl

end TruthMines.MetricVoting
