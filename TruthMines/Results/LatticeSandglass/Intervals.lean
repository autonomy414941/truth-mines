module

public import TruthMines.Results.LatticeSandglass.Cover
public import TruthMines.Results.LatticeSandglass.Slices

/-!
# Sizes of principal intervals

Write M for the number of copies of each message type, s for
the number of visible positions. In the absence of private
objects or attributes the two intervals have sizes at most
8(s+1)M and 27·2^s·3^(n−s) M. Otherwise one side has at most
eight elements, and a coarse bound on the other suffices.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.LatticeSandglass

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem one_le_copies (n : ℕ) : 1 ≤ copies n := Nat.pow_pos (by decide)

theorem coarse (s : Set (Model n)) :
    Fintype.card s ≤ 19*3^n*copies n := by
  have hn : n ≤ 3^n := (Nat.lt_two_pow_self (n := n)).le.trans
    (Nat.pow_le_pow_left (by decide) _)
  have he : copies n ≤ 3^n*copies n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  linarith only [total s,he,one_le_copies n,Nat.mul_le_mul_right (copies n) hn]

theorem below {c : Model n} (hi : ∀ i, Sum.inl i ∉ c.extent) :
    Fintype.card (Set.Iic c) ≤ 8*((slots c).card+1)*copies n := by
  have he := cover (Set.Iic c) ∅ (low c)
    (fun _ hd i hh _ ↦ False.elim (hi i (extent_subset_extent_iff.mpr hd hh)))
    (fun _ hd j _ hj ↦ by
      obtain ⟨l,hl⟩ := mem_low.mp hj
      exact mem_low.mpr ⟨l,extent_subset_extent_iff.mpr hd hl⟩)
  rw [card_empty] at he
  refine he.trans ?_
  linarith only [low_le c,one_le_copies n]

theorem above {c : Model n} (hj : ∀ j, Sum.inl j ∉ c.intent) :
    Fintype.card (Set.Ici c) ≤
      27*(2^(slots c).card * 3^(n-(slots c).card))*copies n := by
  have he := cover (Set.Ici c) (high c) ∅
    (fun _ hd i _ hi ↦ by
      obtain ⟨k,hk⟩ := mem_high.mp hi
      exact mem_high.mpr ⟨k,intent_subset_intent_iff.mpr hd hk⟩)
    (fun _ hd j hh _ ↦ False.elim (hj j (intent_subset_intent_iff.mpr hd hh)))
  rw [card_empty] at he
  have hh : copies n ≤ (2^(slots c).card * 3^(n-(slots c).card))*copies n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  refine he.trans ?_
  linarith only [high_le c,hh,one_le_copies n]

private theorem binary (s : ℕ) : (s+2)*2^s ≤ 2*3^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ,pow_succ]
    linarith only [ih,Nat.zero_le (s*2^s)]

private theorem cost (s : ℕ) (hs : s ≤ n) : (s+1)*(2^s * 3^(n-s)) ≤ 2*3^n := by
  have hh := Nat.mul_le_mul_right (3^(n-s)) (binary s)
  rw [mul_assoc 2,← pow_add,Nat.add_sub_of_le hs] at hh
  linarith only [hh,Nat.zero_le (2^s*3^(n-s))]

private theorem small (n : ℕ) : 8*(19*3^n*copies n) ≤ 432*3^n*(copies n)^2 := by
  have hh : copies n ≤ copies n ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (one_le_copies n)
  linarith only [Nat.mul_le_mul_left (3^n) hh,Nat.zero_le (3^n*copies n)]

theorem sand_bound (c : Model n) :
    sand c ≤ 432*3^n*(copies n)^2 := by
  unfold sand
  by_cases hi : ∃ i, Sum.inl i ∈ c.extent
  · obtain ⟨i,hi⟩ := hi
    rw [mul_comm]
    exact (Nat.mul_le_mul (few_above hi) (coarse _)).trans (small n)
  by_cases hj : ∃ j, Sum.inl j ∈ c.intent
  · obtain ⟨j,hj⟩ := hj
    exact (Nat.mul_le_mul (few_below hj) (coarse _)).trans (small n)
  refine (Nat.mul_le_mul (below (not_exists.mp hi)) (above (not_exists.mp hj))).trans ?_
  have hs : (slots c).card ≤ n := by simpa using card_le_univ (slots c)
  linarith only [Nat.mul_le_mul_right (copies n ^ 2) (cost _ hs)]


end TruthMines.Results.LatticeSandglass
