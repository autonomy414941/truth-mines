/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ShortOverlaps.Main

/-!
# Realizing an arbitrary profile under a short-overlap restriction

The number of words still available when a level is split equals
the required sum of the two integer counts. Every resulting system
gives a code by taking all the surviving length-n words.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.OverlapTransition

open Finset SecondOrder ShortOverlaps
noncomputable section

open List

variable {q k n m i j h a b l : ℕ} {d t c x y : ℝ}
variable {A B : ℕ → ℝ}

variable {L R : ℕ → Finset (List (Fin q))}

lemma free_code (s : System k L R) (n : ℕ) : Restricted k n (free L R k n) := by
  refine ⟨fun _ hw => (mem_free.mp hw).1,?_⟩
  intro u hu v hv w hw hwk hp hs
  have ha := (mem_free.mp hu).2
  have hb := (mem_free.mp hv).2
  have hf : w ∈ L w.length ∪ R w.length := by
    rw [s.cover _ hw hwk]
    refine mem_free.mpr ⟨rfl,?_⟩
    intro i hi hu'
    exact ⟨fun a h h' => (ha i hi (by omega)).1 _ h (h'.trans hp),
      fun b h h' => (hb i hi (by omega)).2 _ h (h'.trans hs)⟩
  rcases mem_union.mp hf with h|h
  · exact (hb _ hw hwk).2 _ h hs
  · exact (ha _ hw hwk).1 _ h hp

lemma realize (F : FeasibleProfile q (k+1)) (hm : m ≤ k) :
    ∃ L R : ℕ → Finset (List (Fin q)), System m L R ∧
      ∀ i, 1 ≤ i → i ≤ m → (L i).card = F.l i ∧ (R i).card = F.r i := by
  induction m with
  | zero =>
    exact ⟨fun _ => ∅,fun _ => ∅,⟨by intros; omega,by intros; omega⟩,by intros; omega⟩
  | succ m ih =>
    obtain ⟨L,R,s,he⟩ := ih (by omega)
    have ht : (free L R m (m+1)).card = F.l (m+1) + F.r (m+1) := by
      by_cases hz : m = 0
      · subst m
        have h0 : free L R 0 1 = allWords q 1 := by
          ext w
          rw [mem_free,mem_allWords_iff]
          exact ⟨And.left,fun hw => ⟨hw,by intros; omega⟩⟩
        rw [h0,card_allWords,pow_one,F.level1_sum]
      rw [s.available (by omega),F.level_step (m+1) (by omega) (by omega),Nat.add_sub_cancel]
      refine sum_congr rfl fun i hi => ?_
      have := mem_Icc.mp hi
      rw [(he i (by omega) (by omega)).1,(he (m+1-i) (by omega) (by omega)).2]
    obtain ⟨X,hx,hxc⟩ := exists_subset_card_eq
      (show F.l (m+1) ≤ (free L R m (m+1)).card by omega)
    have hy : (free L R m (m+1) \ X).card = F.r (m+1) := by
      rw [card_sdiff_of_subset hx]; omega
    obtain ⟨S,T,s',hs,ht',he'⟩ := s.extend (union_sdiff_of_subset hx)
      (Finset.disjoint_left.mpr fun _ hw hy => (mem_sdiff.mp hy).2 hw)
    refine ⟨S,T,s',?_⟩
    intro i hi hu
    rcases eq_or_ne i (m+1) with rfl|hne
    · rw [hs,ht']
      exact ⟨hxc,hy⟩
    rw [(he' i hi (by omega)).1,(he' i hi (by omega)).2]
    exact he i hi (by omega)

theorem attained (F : FeasibleProfile q (k+1)) (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ C : Finset (List (Fin q)), Restricted k n C ∧ C.card = crossing q k n F.l F.r := by
  obtain ⟨L,R,s,he⟩ := realize F (m := k) le_rfl
  refine ⟨free L R k n,free_code s n,?_⟩
  rw [s.crossing_count hk hn]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  dsimp only
  rw [(he i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).1,
    (he j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2]

/-- Largest size of a length-n q-ary code forbidding overlaps 1 through k. -/
def optimum (q k n : ℕ) : ℕ := by
  classical
  exact ((allWords q n).powerset.filter (Restricted k n)).sup Finset.card

lemma le_optimum {C : Finset (List (Fin q))} (hc : Restricted k n C) :
    C.card ≤ optimum q k n := by
  classical
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨mem_powerset.mpr (fun w hw => mem_allWords_iff.mpr (hc.1 w hw)),hc⟩

lemma optimum_profile (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : k ≤ n) :
    ∃ F : FeasibleProfile q (k+1), optimum q k n = crossing q k n F.l F.r := by
  classical
  let S := (allWords q n).powerset.filter (Restricted k n)
  have he : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨by simp,by simp [Restricted]⟩⟩
  obtain ⟨C,hC,hmax⟩ := Finset.exists_max_image S Finset.card he
  have htop : optimum q k n ≤ C.card := Finset.sup_le fun D hD => hmax D hD
  have hf : ∃ F : FeasibleProfile q (k+1), C.card ≤ crossing q k n F.l F.r := by
    rcases C.eq_empty_or_nonempty with h|h
    · refine ⟨FeasibleProfile.ofBlackburnSplit q (k+1) 1 (by omega) le_rfl (by omega),?_⟩
      simp [h]
    exact profile_bound hk hn (Finset.mem_filter.mp hC).2 h
  obtain ⟨F,hF⟩ := hf
  obtain ⟨D,hD,hd⟩ := attained F hk hn
  exact ⟨F,le_antisymm (htop.trans hF) (hd.ge.trans (le_optimum hD))⟩

end

end TruthMines.NonOverlappingCodes.OverlapTransition
