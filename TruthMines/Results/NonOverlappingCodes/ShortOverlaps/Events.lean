/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ShortOverlaps.System

/-!
# Disjointness and intersections of excluded ends

Two excluded prefixes of distinct lengths cannot occur together.
The same holds for suffixes. A prefix and suffix of the two
excluded types cannot have even one position in common.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ShortOverlaps

open Finset SecondOrder
noncomputable section

open List

variable {q k n m i j : ℕ} {u v w : List (Fin q)}
variable {L R : ℕ → Finset (List (Fin q))} {C : Finset (List (Fin q))}

/-- Words with an excluded prefix of length i. -/
def front (R : ℕ → Finset (List (Fin q))) (n i : ℕ) :=
  wordConcat (R i) (allWords q (n-i))

/-- Words with an excluded suffix of length i. -/
def back (L : ℕ → Finset (List (Fin q))) (n i : ℕ) :=
  wordConcat (allWords q (n-i)) (L i)

namespace System

variable (s : System k L R)
include s

lemma separate (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hu : u ∈ R i) (hv : v ∈ L j) (hw : w ≠ []) (hs : w <:+ u) (hp : w <+: v) :
    False := by
  have ht := List.length_pos_iff.mpr hw
  have h1 := hs.length_le.trans (s.right_len hi hik hu).le
  have h2 := hp.length_le.trans (s.left_len hj hjk hv).le
  have hR := (mem_free.mp (s.right hi hik hu)).2
  have hL := (mem_free.mp (s.left hj hjk hv)).2
  have hf : w ∈ free L R (w.length-1) w.length := by
    refine mem_free.mpr ⟨rfl,?_⟩
    intro m hm hm'
    exact ⟨fun a ha h => (hL m hm (by omega)).1 a ha (h.trans hp),
      fun b hb h => (hR m hm (by omega)).2 b hb (h.trans hs)⟩
  rw [← s.cover _ ht (by omega)] at hf
  rcases mem_union.mp hf with ha | hb
  · rcases h1.eq_or_lt with he|hl
    · have hwu := hs.eq_of_length (he.trans (s.right_len hi hik hu).symm)
      rw [he,hwu] at ha
      exact Finset.disjoint_left.mp (s.disj i hi hik) ha hu
    exact (hR _ ht (by omega)).2 _ ha hs
  · rcases h2.eq_or_lt with he|hl
    · have hwv := hp.eq_of_length (he.trans (s.left_len hj hjk hv).symm)
      rw [he,hwv] at hb
      exact Finset.disjoint_left.mp (s.disj j hj hjk) hv hb
    exact (hL _ ht (by omega)).1 _ hb hp

lemma mem_front (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k ≤ n) :
    w ∈ front R n i ↔ w.length = n ∧ ∃ u ∈ R i, u <+: w := by
  rw [front,mem_wordConcat]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    refine ⟨?_,u,hu,prefix_append _ _⟩
    rw [length_append,s.right_len hi hik hu,mem_allWords_iff.mp hv]
    omega
  · rintro ⟨hn,u,hu,v,rfl⟩
    rw [length_append,s.right_len hi hik hu] at hn
    exact ⟨u,hu,v,mem_allWords_iff.mpr (by omega),rfl⟩

lemma mem_back (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k ≤ n) :
    w ∈ back L n i ↔ w.length = n ∧ ∃ u ∈ L i, u <:+ w := by
  rw [back,mem_wordConcat]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    refine ⟨?_,v,hv,suffix_append _ _⟩
    rw [length_append,s.left_len hi hik hv,mem_allWords_iff.mp hu]
    omega
  · rintro ⟨hn,u,hu,v,rfl⟩
    rw [length_append,s.left_len hi hik hu] at hn
    exact ⟨v,mem_allWords_iff.mpr (by omega),u,hu,rfl⟩

lemma fronts_disjoint (hkn : k ≤ n) :
    (↑(Icc 1 k) : Set ℕ).PairwiseDisjoint (front R n) := by
  intro i hi j hj hne
  obtain ⟨hi,hik⟩ := mem_Icc.mp hi
  obtain ⟨hj,hjk⟩ := mem_Icc.mp hj
  apply Finset.disjoint_left.mpr
  intro w hu hv
  obtain ⟨_,u,hu,hp⟩ := (s.mem_front hi hik hkn).mp hu
  obtain ⟨_,v,hv,hs⟩ := (s.mem_front hj hjk hkn).mp hv
  rcases prefix_or_prefix_of_prefix hp hs with h|h
  · have := h.length_le
    rw [s.right_len hi hik hu,s.right_len hj hjk hv] at this
    exact ((mem_free.mp (s.right hj hjk hv)).2 i hi (by omega)).1 u hu h
  · have := h.length_le
    rw [s.right_len hi hik hu,s.right_len hj hjk hv] at this
    exact ((mem_free.mp (s.right hi hik hu)).2 j hj (by omega)).1 v hv h

lemma backs_disjoint (hkn : k ≤ n) :
    (↑(Icc 1 k) : Set ℕ).PairwiseDisjoint (back L n) := by
  intro i hi j hj hne
  obtain ⟨hi,hik⟩ := mem_Icc.mp hi
  obtain ⟨hj,hjk⟩ := mem_Icc.mp hj
  apply Finset.disjoint_left.mpr
  intro w hu hv
  obtain ⟨_,u,hu,hp⟩ := (s.mem_back hi hik hkn).mp hu
  obtain ⟨_,v,hv,hs⟩ := (s.mem_back hj hjk hkn).mp hv
  rcases suffix_or_suffix_of_suffix hp hs with h|h
  · have := h.length_le
    rw [s.left_len hi hik hu,s.left_len hj hjk hv] at this
    exact ((mem_free.mp (s.left hj hjk hv)).2 i hi (by omega)).2 u hu h
  · have := h.length_le
    rw [s.left_len hi hik hu,s.left_len hj hjk hv] at this
    exact ((mem_free.mp (s.left hi hik hu)).2 j hj (by omega)).2 v hv h

lemma joint (hi : 1 ≤ i) (hik : i ≤ k) (hj : 1 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n) :
    front R n i ∩ back L n j =
      if i+j ≤ n then wordConcat (R i) (wordConcat (allWords q (n-i-j)) (L j)) else ∅ := by
  ext w
  rw [mem_inter,s.mem_front hi hik hkn,s.mem_back hj hjk hkn]
  constructor
  · rintro ⟨⟨hn,u,hu,x,rfl⟩,_,v,hv,hv'⟩
    have hl := s.left_len hj hjk hv
    rw [length_append,s.right_len hi hik hu] at hn
    rcases suffix_append_cases hv' with ⟨y,rfl⟩|⟨_,a,ha,he,hau⟩
    · rw [length_append] at hn
      rw [ite_eq_left (by omega)]
      exact mem_wordConcat.mpr ⟨u,hu,_,mem_wordConcat.mpr
        ⟨y,mem_allWords_iff.mpr (by omega),v,hv,rfl⟩,rfl⟩
    · exact (s.separate hi hik hj hjk hu hv ha hau ⟨x,he.symm⟩).elim
  · intro h
    split at h
    next ht =>
      obtain ⟨u,hu,x,hx,rfl⟩ := mem_wordConcat.mp h
      obtain ⟨a,ha,v,hv,rfl⟩ := mem_wordConcat.mp hx
      have hl : (u ++ (a ++ v)).length = n := by
        rw [length_append,length_append,mem_allWords_iff.mp ha,s.left_len hj hjk hv,
          s.right_len hi hik hu]
        omega
      exact ⟨⟨hl,u,hu,prefix_append _ _⟩,hl,v,hv,⟨u++a,append_assoc _ _ _⟩⟩
    next => simp at h

end System

end

end TruthMines.NonOverlappingCodes.ShortOverlaps
