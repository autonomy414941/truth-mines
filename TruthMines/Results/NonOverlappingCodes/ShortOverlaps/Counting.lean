/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ShortOverlaps.Events

/-!
# Inclusion–exclusion at the two ends

The estimate at lengths below 2k requires the actual intersection
counts. In particular there is no contribution from lengths i and j
with i+j larger than the word length.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ShortOverlaps

open Finset SecondOrder
noncomputable section

variable {q k n m i j : ℕ} {u v w : List (Fin q)}
variable {L R : ℕ → Finset (List (Fin q))} {C : Finset (List (Fin q))}

namespace System

variable (s : System k L R)
include s

private lemma all_free (hn : k ≤ n) :
    free L R k n = allWords q n \
      ((Icc 1 k).biUnion (back L n) ∪ (Icc 1 k).biUnion (front R n)) := by
  ext w
  rw [mem_free,mem_sdiff,mem_allWords_iff,mem_union,mem_biUnion,mem_biUnion]
  refine and_congr_right fun hw => ?_
  constructor
  · intro h
    rintro (⟨i,hi,hb⟩|⟨i,hi,hf⟩)
    · obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      obtain ⟨_,v,hv,hs⟩ := (s.mem_back hl hu hn).mp hb
      exact (h i hl hu).2 _ hv hs
    · obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      obtain ⟨_,v,hv,hp⟩ := (s.mem_front hl hu hn).mp hf
      exact (h i hl hu).1 _ hv hp
  · intro h i hi hu
    exact ⟨fun u hR hp => h (.inr ⟨i,mem_Icc.mpr ⟨hi,hu⟩,
      (s.mem_front hi hu hn).mpr ⟨hw,u,hR,hp⟩⟩),
      fun u hL hs => h (.inl ⟨i,mem_Icc.mpr ⟨hi,hu⟩,
        (s.mem_back hi hu hn).mpr ⟨hw,u,hL,hs⟩⟩)⟩

private lemma joint_card (hn : k ≤ n) (hi : i ∈ Icc 1 k) (hj : j ∈ Icc 1 k) :
    (back L n i ∩ front R n j).card =
      if i+j ≤ n then (L i).card * (R j).card * q^(n-i-j) else 0 := by
  obtain ⟨hil,hik⟩ := mem_Icc.mp hi
  obtain ⟨hjl,hjk⟩ := mem_Icc.mp hj
  rw [inter_comm,s.joint hjl hjk hil hik hn,add_comm j i]
  split
  · rw [card_wordConcat_of_fixed_left_length (a := j) (fun _ hw => s.right_len hjl hjk hw),
      card_wordConcat_of_fixed_left_length (a := n-j-i) (fun _ => mem_allWords_iff.mp),
      card_allWords,show n-j-i = n-i-j by omega]
    ring
  · exact card_empty

private lemma joint_sum (hn : k ≤ n) :
    ((Icc 1 k).biUnion (back L n) ∩ (Icc 1 k).biUnion (front R n)).card =
      ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k,
        if i+j ≤ n then (L i).card * (R j).card * q^(n-i-j) else 0 := by
  rw [biUnion_inter,card_biUnion]
  · refine sum_congr rfl fun i hi => ?_
    rw [inter_biUnion,card_biUnion]
    · exact sum_congr rfl fun j hj => s.joint_card hn hi hj
    · exact fun a ha b hb hab => (s.fronts_disjoint hn ha hb hab).mono
        inter_subset_right inter_subset_right
  · exact fun a ha b hb hab => (s.backs_disjoint hn ha hb hab).mono
      inter_subset_left inter_subset_left

lemma count (hn : k ≤ n) :
    (free L R k n).card +
      ∑ i ∈ Icc 1 k, ((L i).card + (R i).card)*q^(n-i) =
    q^n + ∑ i ∈ Icc 1 k, ∑ j ∈ Icc 1 k,
      if i+j ≤ n then (L i).card * (R j).card * q^(n-i-j) else 0 := by
  let X := (Icc 1 k).biUnion (back L n)
  let Y := (Icc 1 k).biUnion (front R n)
  have hs : X ∪ Y ⊆ allWords q n := by
    intro w hw
    apply mem_allWords_iff.mpr
    rcases mem_union.mp hw with hx|hy
    · obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hx
      exact ((s.mem_back (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hn).mp hb).1
    · obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hy
      exact ((s.mem_front (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hn).mp hf).1
  have ht : ∑ i ∈ Icc 1 k, ((L i).card+(R i).card)*q^(n-i) = X.card + Y.card := by
    unfold X Y
    rw [card_biUnion (s.backs_disjoint hn),card_biUnion (s.fronts_disjoint hn),← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rw [front,back,card_wordConcat_of_fixed_left_length (a := n-i)
      (fun _ => mem_allWords_iff.mp),card_wordConcat_of_fixed_left_length (a := i)
      (fun _ hw => s.right_len hl hu hw),card_allWords]
    ring
  rw [s.all_free hn,ht,← s.joint_sum hn,← card_allWords,← card_union_add_card_inter,← add_assoc]
  exact congrArg (· + (X ∩ Y).card) (card_sdiff_add_card_eq_card hs)

end System

end

end TruthMines.NonOverlappingCodes.ShortOverlaps
