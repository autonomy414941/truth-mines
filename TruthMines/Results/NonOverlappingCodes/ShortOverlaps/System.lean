/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.SecondOrder.Scaling

/-!
# A partition of possible short overlaps

At level i we consider all length-i words still available after
the earlier exclusions. For a given code we put its possible
prefixes on the left. A right word then excludes a prefix and
a left word excludes a suffix.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ShortOverlaps

open Finset SecondOrder
noncomputable section

open List

variable {q k n m i j : ℕ} {u v w : List (Fin q)}
variable {L R : ℕ → Finset (List (Fin q))} {C : Finset (List (Fin q))}

/-- No prefix of length one through k of a codeword can be a
suffix of a codeword, including the same word. -/
def Restricted (k n : ℕ) (C : Finset (List (Fin q))) : Prop :=
  (∀ w ∈ C, w.length = n) ∧
  ∀ u ∈ C, ∀ v ∈ C, ∀ w, 1 ≤ w.length → w.length ≤ k → w <+: u → w <:+ v → False

/-- All words with no right prefix and no left suffix at levels 1 through k. -/
def free (L R : ℕ → Finset (List (Fin q))) (k n : ℕ) : Finset (List (Fin q)) := by
  classical
  exact (allWords q n).filter fun w => ∀ i, 1 ≤ i → i ≤ k →
    (∀ u ∈ R i, ¬ u <+: w) ∧ (∀ v ∈ L i, ¬ v <:+ w)

lemma mem_free : w ∈ free L R k n ↔ w.length = n ∧ ∀ i, 1 ≤ i → i ≤ k →
    (∀ u ∈ R i, ¬ u <+: w) ∧ (∀ v ∈ L i, ¬ v <:+ w) := by
  simp only [free,Finset.mem_filter,mem_allWords_iff]

/-- At each level up through k, split exactly the words that have
avoided the earlier exclusions. -/
structure System (k : ℕ) (L R : ℕ → Finset (List (Fin q))) : Prop where
  cover : ∀ i, 1 ≤ i → i ≤ k → L i ∪ R i = free L R (i-1) i
  disj : ∀ i, 1 ≤ i → i ≤ k → Disjoint (L i) (R i)

lemma free_congr {A B : ℕ → Finset (List (Fin q))}
    (h : ∀ i, 1 ≤ i → i ≤ k → L i = A i ∧ R i = B i) :
    free L R k n = free A B k n := by
  ext w
  rw [mem_free,mem_free]
  refine and_congr_right fun _ => ?_
  refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hu => ?_
  rw [(h i hi hu).1,(h i hi hu).2]

namespace System

variable (s : System k L R)
include s

lemma left (hi : 1 ≤ i) (hu : i ≤ k) (hw : w ∈ L i) : w ∈ free L R (i-1) i := by
  rw [← s.cover i hi hu]
  exact mem_union_left _ hw

lemma right (hi : 1 ≤ i) (hu : i ≤ k) (hw : w ∈ R i) : w ∈ free L R (i-1) i := by
  rw [← s.cover i hi hu]
  exact mem_union_right _ hw

lemma left_len (hi : 1 ≤ i) (hu : i ≤ k) (hw : w ∈ L i) : w.length = i :=
  (mem_free.mp (s.left hi hu hw)).1

lemma right_len (hi : 1 ≤ i) (hu : i ≤ k) (hw : w ∈ R i) : w.length = i :=
  (mem_free.mp (s.right hi hu hw)).1

lemma extend {X Y : Finset (List (Fin q))}
    (hc : X ∪ Y = free L R k (k+1)) (hd : Disjoint X Y) :
    ∃ A B, System (k+1) A B ∧ A (k+1) = X ∧ B (k+1) = Y ∧
      ∀ i, 1 ≤ i → i ≤ k → A i = L i ∧ B i = R i := by
  let A (i : ℕ) := if i=k+1 then X else L i
  let B (i : ℕ) := if i=k+1 then Y else R i
  have he (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ k) : A i = L i ∧ B i = R i := by
    simp [A,B,show i ≠ k+1 by omega]
  refine ⟨A,B,⟨?_,?_⟩,by simp [A],by simp [B],he⟩
  · intro i hi hu
    rw [free_congr (A := L) (B := R) (fun j hj hj' => he j hj (by omega))]
    rcases eq_or_ne i (k+1) with rfl|hne
    · simp [A,B,hc]
    rw [(he i hi (by omega)).1,(he i hi (by omega)).2]
    exact s.cover i hi (by omega)
  · intro i hi hu
    rcases eq_or_ne i (k+1) with rfl|hne
    · simpa [A,B] using hd
    rw [(he i hi (by omega)).1,(he i hi (by omega)).2]
    exact s.disj i hi (by omega)

end System

lemma cover_code (hc : Restricted k n C) :
    ∃ L R, System k L R ∧ C ⊆ free L R k n := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => ∅,fun _ => ∅,⟨by intros; omega,by intros; omega⟩,?_⟩
    exact fun w hw => mem_free.mpr ⟨hc.1 w hw,by intros; omega⟩
  | succ k ih =>
    obtain ⟨L,R,s,hs⟩ := ih ⟨hc.1,fun u hu v hv w h1 h2 => hc.2 u hu v hv w h1 (by omega)⟩
    let T := free L R k (k+1)
    let X := T.filter fun w => ∃ u ∈ C, w <+: u
    let Y := T \ X
    have hu : X ∪ Y = T := union_sdiff_of_subset (filter_subset _ _)
    obtain ⟨A,B,s',hx,hy,he⟩ := s.extend hu (Finset.disjoint_left.mpr fun _ hw hy => (mem_sdiff.mp hy).2 hw)
    refine ⟨A,B,s',?_⟩
    intro w hw
    refine mem_free.mpr ⟨hc.1 _ hw,?_⟩
    intro i hi hki
    rcases eq_or_ne i (k+1) with rfl|hne
    · rw [hx,hy]
      constructor
      · intro v hv hpre
        have h := mem_sdiff.mp hv
        exact h.2 (mem_filter.mpr ⟨h.1,w,hw,hpre⟩)
      · intro v hv hsuf
        obtain ⟨ht,u,hu,hpre⟩ := mem_filter.mp hv
        have hl := (mem_free.mp ht).1
        exact hc.2 u hu w hw v (by omega) (by omega) hpre hsuf
    rw [(he i hi (by omega)).1,(he i hi (by omega)).2]
    exact (mem_free.mp (hs hw)).2 i hi (by omega)

end

end TruthMines.NonOverlappingCodes.ShortOverlaps
