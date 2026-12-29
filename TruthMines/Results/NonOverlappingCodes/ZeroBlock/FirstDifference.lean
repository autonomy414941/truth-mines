/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Digits

/-!
# A bound for every suffix family

Every allowed word beats the equally long prefix of the last
forbidden word. Take the first differing position, where a zero
becomes a one. What follows is itself an allowed word.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

open List
variable {k z n i j m r h a b : ℕ} {u v w : Word}

lemma above (hw : w.length = k) (hm : val w+1 = m) (hv : v ∈ allowed k m j)
    (hj : 1 ≤ j) (hk : j ≤ k) : val (w.take j) < val v := by
  obtain ⟨hl,ha⟩ := mem_allowed.mp hv
  by_contra! h
  let p := v ++ replicate (k-j) 0
  have hp : p.length = k := by simp [p,hl,Nat.add_sub_of_le hk]
  refine ha p hp ?_ v (by rintro rfl; simp at hl; omega) (prefix_append _ _) (suffix_refl _)
  have he := val_append (w.take j) (w.drop j)
  rw [take_append_drop,length_drop,hw] at he
  unfold p
  rw [val_append,val_zeros,length_replicate]
  have hu := Nat.mul_le_mul_right (2^(k-j)) h
  omega

private lemma first (hv : v.length ≤ w.length) (h : val (w.take v.length) < val v) :
    ∃ i ∈ Icc 1 v.length, places w i = 1 ∧ ∃ u : Word, v = w.take (i-1) ++ 1 :: u := by
  induction v generalizing w with
  | nil => simp [val] at h
  | cons a v ih =>
    cases w with
    | nil => simp at hv
    | cons b w =>
      simp only [length_cons, Nat.succ_le_succ_iff] at hv
      simp only [length_cons,take_succ_cons,val,length_take,min_eq_left hv] at h
      by_cases he : a=b
      · subst b
        obtain ⟨i,hi,hi',u,hu⟩ := ih hv (by omega)
        have := mem_Icc.mp hi
        obtain ⟨i,rfl⟩ : ∃ r, i=r+1 := ⟨i-1, by omega⟩
        refine ⟨i+1+1,mem_Icc.mpr ⟨by omega,by rw [length_cons]; omega⟩,?_,u,?_⟩
        · simpa [places] using hi'
        · simp [hu]
      have he' : b = 0 ∧ a = 1 := by
        have := val_bound v
        fin_cases a <;> fin_cases b <;> norm_num at *; omega
      obtain ⟨rfl,rfl⟩ := he'
      exact ⟨1,by simp,by simp [places],v,by simp⟩

lemma suffix_bound (hw : w.length = k) (hm : val w+1 = m) (hj : j ≤ k) :
    (allowed k m j).card ≤ count (places w) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j=0
    · subst j
      refine le_trans (card_le_card (show allowed k m 0 ⊆ allWords 2 0 from ?_)) ?_
      · exact fun _ h => mem_allWords_iff.mpr (mem_allowed.mp h).1
      simp [card_allWords]
    let C (i : ℕ) := if places w i = 1 then
      (allowed k m (j-i)).image (fun u => w.take (i-1) ++ 1 :: u) else ∅
    have hc : allowed k m j ⊆ (Icc 1 j).biUnion C := by
      intro v hv
      obtain ⟨hl,ha⟩ := mem_allowed.mp hv
      have hh := above hw hm hv (by omega) hj
      rw [← hl] at hh
      obtain ⟨i,hi,hb,u,he⟩ := first (by omega) hh
      rw [hl] at hi
      have := mem_Icc.mp hi
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rw [show C i = _ from ite_eq_left hb]
      refine mem_image.mpr ⟨u,mem_allowed.mpr ⟨?_,?_⟩,he.symm⟩
      · rw [he,length_append,length_take,length_cons,hw] at hl
        omega
      intro p hp hx t ht ht' hs
      exact ha p hp hx t ht ht' (hs.trans ⟨w.take (i-1) ++ [1],by simp [he]⟩)
    rw [count_step _ (by omega : 1 ≤ j)]
    refine (card_le_card hc).trans (card_biUnion_le.trans (Finset.sum_le_sum fun i hi => ?_))
    have := mem_Icc.mp hi
    by_cases h : places w i = 1
    · rw [show C i = _ from ite_eq_left h,h,one_mul]
      exact card_image_le.trans (ih (j-i) (by omega) (by omega))
    simp [C,h]

end

end TruthMines.NonOverlappingCodes.ZeroBlock
