module

public import TruthMines.Results.AvoidingLower.Machine

/-!
# The cost of clearing the cycle

At a block boundary give each occupied cycle point weight `3L + 2` and
the middle point weight `2L + 1`. Every block has length at least the
weight it loses. A final run of `false` letters cannot clear a target.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AvoidingLower

variable {k m : ℕ}

private def weight (S : Finset (State k m)) : ℕ :=
  #(S ∩ cycle k m) * (3 * (m / 2) + 2) + if middle ∈ S then 2 * (m / 2) + 1 else 0

/-- Before the block the entry and the targets form the cycle. -/
private lemma before (S : Finset (State k m)) :
    weight S = #(S ∩ targets k m) * (3 * (m / 2) + 2) +
      (if entry ∈ S then 3 * (m / 2) + 2 else 0) +
      (if middle ∈ S then 2 * (m / 2) + 1 else 0) := by
  unfold weight cycle
  by_cases hx : entry ∈ S
  · have he : S ∩ insert entry (targets k m) = insert entry (S ∩ targets k m) := by
      ext z
      simp only [mem_inter, mem_insert]
      grind
    rw [he, card_insert_of_notMem (by simp [entry, path, target]), ite_eq_left hx, Nat.add_mul, one_mul]
  · have he : S ∩ insert entry (targets k m) = S ∩ targets k m := by
      ext z
      simp only [mem_inter, mem_insert]
      grind
    rw [he, ite_eq_right hx, add_zero]

/-- Targets rotate injectively into the cycle away from its first point. -/
private lemma after (S : Finset (State k m)) (r : ℕ) :
    let T := (machine k m).image S (block r)
    #(S ∩ targets k m) * (3 * (m / 2) + 2) +
      (if first ∈ T then 3 * (m / 2) + 2 else 0) +
      (if middle ∈ T then 2 * (m / 2) + 1 else 0) ≤ weight T := by
  intro T
  let I := S ∩ targets k m
  let U := (machine k m).image I (block r)
  have hc : #U = #I := by
    refine card_image_of_injOn ?_
    intro x hx y hy he
    obtain ⟨i, rfl⟩ := mem_targets.mp (mem_inter.mp (show x ∈ I from hx)).2
    obtain ⟨j, rfl⟩ := mem_targets.mp (mem_inter.mp (show y ∈ I from hy)).2
    dsimp only at he
    rw [block_target, block_target] at he
    exact congrArg target (next_injective he)
  have hsub : U ⊆ T ∩ cycle k m := by
    intro x hx
    refine mem_inter.mpr ⟨(machine k m).image_subset_image inter_subset_left _ hx, ?_⟩
    obtain ⟨y, hy, rfl⟩ := (machine k m).mem_image.mp hx
    obtain ⟨i, rfl⟩ := mem_targets.mp (mem_inter.mp hy).2
    rw [block_target]
    exact next_mem i
  have hn : first ∉ U := by
    intro h
    obtain ⟨y, hy, he⟩ := (machine k m).mem_image.mp h
    obtain ⟨i, rfl⟩ := mem_targets.mp (mem_inter.mp hy).2
    rw [block_target] at he
    exact next_ne_first _ he
  unfold weight
  apply Nat.add_le_add_right
  by_cases hf : first ∈ T
  · have hft : first ∈ T ∩ cycle k m :=
      mem_inter.mpr ⟨hf, mem_insert_of_mem (target_mem _)⟩
    have hh := card_le_card (insert_subset hft hsub)
    rw [card_insert_of_notMem hn, hc] at hh
    rw [ite_eq_left hf, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hh
  · rw [ite_eq_right hf, add_zero]
    exact Nat.mul_le_mul_right _ (hc ▸ card_le_card hsub)

private lemma exchange (S : Finset (State k m)) (r : ℕ) :
    let T := (machine k m).image S (block r)
    (if entry ∈ S then 3 * (m / 2) + 2 else 0) + (if middle ∈ S then 2 * (m / 2) + 1 else 0) ≤
      r + 1 + (if first ∈ T then 3 * (m / 2) + 2 else 0) +
        (if middle ∈ T then 2 * (m / 2) + 1 else 0) := by
  intro T
  have hx (h : entry ∈ S) : (if m / 2 ≤ r ∧ r < 2 * (m / 2) then middle else first) ∈ T :=
    (machine k m).mem_image.mpr ⟨entry, h, block_entry r⟩
  have hy (h : middle ∈ S) : (if r < m / 2 then middle else first) ∈ T :=
    (machine k m).mem_image.mpr ⟨middle, h, block_middle r⟩
  split_ifs at hx hy ⊢ <;> first | omega | grind

private lemma block_bound (S : Finset (State k m)) (r : ℕ) :
    weight S ≤ r + 1 + weight ((machine k m).image S (block r)) := by
  rw [before]
  have h := after S r
  have he := exchange S r
  dsimp only at h he
  omega

/-- Consume one block at a time, carrying the unfinished final run in
`r`. No charge is needed for an unfinished run at the end of the word. -/
private lemma word_bound (w : List Bool) (r : ℕ) (S : Finset (State k m))
    (h : Disjoint ((machine k m).image S (List.replicate r false ++ w)) (targets k m)) :
    weight S ≤ r + w.length + ((3 * (m / 2) + 2) + (2 * (m / 2) + 1)) := by
  induction w generalizing r S with
  | nil =>
    have he : S ∩ targets k m = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hs, ht⟩ := mem_inter.mp hx
      obtain ⟨i, rfl⟩ := mem_targets.mp ht
      apply disjoint_left.mp h _ ht
      rw [List.append_nil]
      exact (machine k m).mem_image.mpr ⟨_, hs, advance_target i r⟩
    rw [before, he, card_empty, zero_mul]
    split_ifs <;> omega
  | cons a w ih =>
    cases a with
    | false =>
      have he : List.replicate r false ++ false :: w = List.replicate (r + 1) false ++ w := by
        rw [List.replicate_add, List.append_assoc]
        rfl
      rw [he] at h
      have := ih (r + 1) S h
      rw [List.length_cons]
      omega
    | true =>
      have he : List.replicate r false ++ true :: w = block r ++ w := by
        rw [block, List.append_assoc]
        rfl
      rw [he, Automaton.image_append] at h
      have := ih 0 _ h
      have hb := block_bound S r
      rw [List.length_cons]
      omega

/-- For `k + 1` targets, clearing them all requires at least
`(k + 1) * (3 * ⌊m / 2⌋ + 2)` letters. -/
theorem length_lower (w : List Bool)
    (h : Disjoint ((machine k m).image univ w) (targets k m)) :
    (k + 1) * (3 * (m / 2) + 2) ≤ w.length := by
  have hw := word_bound w 0 univ h
  rw [before, univ_inter, card_targets, zero_add] at hw
  simp only [mem_univ, ↓reduceIte] at hw
  omega

end TruthMines.Results.AvoidingLower
