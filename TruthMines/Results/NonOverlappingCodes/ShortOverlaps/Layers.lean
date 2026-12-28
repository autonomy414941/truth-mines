/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ShortOverlaps.Counting

/-!
# Exact count in terms of pairs straddling the cutoff

At length k no word survives both exclusions. Scaling this
inclusion–exclusion identity by the number of extensions and
subtracting eliminates all pairs of combined length at most k.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ShortOverlaps

open Finset SecondOrder
noncomputable section

variable {q k n m i j : ℕ} {u v w : List (Fin q)}
variable {L R : ℕ → Finset (List (Fin q))} {C : Finset (List (Fin q))}

/-- Contribution from all pairs of classes whose combined length
is above k and no larger than the word length n. -/
def crossing (q k n : ℕ) (l r : ℕ → ℕ) :=
  ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k,
    if k < i+j ∧ i+j ≤ n then l i * r j * q^(n-i-j) else 0

namespace System

variable (s : System k L R)
include s

lemma trim (hm : m ≤ k) : System m L R :=
  ⟨fun i hi hu => s.cover i hi (hu.trans hm),fun i hi hu => s.disj i hi (hu.trans hm)⟩

lemma empty (hk : 1 ≤ k) : free L R k k = ∅ := by
  apply eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨hl,ha⟩ := mem_free.mp hw
  have he : w ∈ L k ∪ R k := by
    rw [s.cover k hk le_rfl]
    exact mem_free.mpr ⟨hl,fun i hi hu => ha i hi (by omega)⟩
  rcases mem_union.mp he with h|h
  · exact (ha k hk le_rfl).2 _ h ⟨[],by simp⟩
  · exact (ha k hk le_rfl).1 _ h ⟨[],by simp⟩

lemma crossing_count (hk : 1 ≤ k) (hn : k ≤ n) :
    (free L R k n).card = crossing q k n (fun i => (L i).card) (fun j => (R j).card) := by
  let z (m i j : ℕ) :=
    if i+j ≤ m then (L i).card * (R j).card * q^(m-i-j) else 0
  have hs : (∑ i ∈ Icc 1 k, ((L i).card + (R i).card)*q^(n-i)) =
      q^n + (∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, z k i j)*q^(n-k) := by
    have hu := congrArg (· * q^(n-k)) (s.count (n := k) le_rfl)
    simp only [s.empty hk,card_empty,zero_add,add_mul (q^k),← pow_add,
      Nat.add_sub_of_le hn] at hu
    refine Eq.trans ?_ hu
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have := mem_Icc.mp hi
    rw [mul_assoc,← pow_add,show k-i+(n-k) = n-i by omega]
  have ht : (∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, z n i j) =
      (∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k, z k i j)*q^(n-k) +
        crossing q k n (fun i => (L i).card) (fun j => (R j).card) := by
    rw [crossing,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold z
    by_cases h : i+j ≤ k
    · rw [ite_eq_left (h.trans hn),ite_eq_left h,ite_eq_right (by omega),add_zero,
        mul_assoc _ (q^_),← pow_add,show k-i-j+(n-k) = n-i-j by omega]
    simp [h,show k < i+j by omega]
  have hf := s.count hn
  rw [hs] at hf
  unfold z at ht
  rw [ht,← add_assoc (q^n),add_comm (free L R k n).card] at hf
  exact Nat.add_left_cancel hf

lemma available (hk : 1 ≤ k) :
    (free L R k (k+1)).card = ∑ i ∈ Icc 1 k, (L i).card * (R (k+1-i)).card := by
  rw [s.crossing_count hk (by omega),crossing]
  refine sum_congr rfl fun i hi => ?_
  have := mem_Icc.mp hi
  rw [sum_eq_single (k+1-i)]
  · rw [ite_eq_left (by omega),Nat.sub_self,pow_zero,mul_one]
  · intro j _ hne
    exact ite_eq_right (by omega)
  · intro h
    exact (h (mem_Icc.mpr ⟨by omega,by omega⟩)).elim

lemma step (hi : 2 ≤ i) (hu : i ≤ k) :
    (L i).card + (R i).card = ∑ j ∈ Icc 1 (i-1), (L j).card * (R (i-j)).card := by
  have he := (s.trim (show i-1 ≤ k by omega)).available (by omega)
  rw [Nat.sub_add_cancel (by omega)] at he
  rw [← card_union_of_disjoint (s.disj i (by omega) hu),s.cover i (by omega) hu,he]

end System

end

end TruthMines.NonOverlappingCodes.ShortOverlaps
