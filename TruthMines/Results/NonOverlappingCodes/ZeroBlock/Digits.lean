/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Constructions
public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Series

/-!
# Digits of the complementary threshold
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

open List
variable {k z n i j m r h a b : ℕ} {u v w : Word}

/-- The ones of the complement mark positions where we can first
exceed the threshold word. Indices start at one. -/
def places (w : Word) (i : ℕ) : ℕ := if w[i-1]? = some 0 then 1 else 0

lemma places_bits (hw : w.length = k) (hm : val w < 2^(k-1)) (hk : 1 ≤ k) :
    Bits (places w) k := by
  refine ⟨?_,fun i => by unfold places; split <;> omega,?_⟩
  · cases w with
    | nil => simp at hw; omega
    | cons b w =>
      rw [length_cons] at hw
      rw [show k-1=w.length by omega,val] at hm
      fin_cases b <;> norm_num [places] at *
  intro i hi
  simp [places, getElem?_eq_none (show w.length ≤ i-1 by omega)]

private lemma shift (b : Fin 2) (w : Word) :
    share (places (b::w)) (w.length+1) = ((b.val:ℝ)+share (places w) w.length)/2 := by
  let A := scaled (places (b::w)) (1/2)
  let B := scaled (places w) (1/2)
  have he : ∑ i ∈ Icc 1 (w.length+1), A i = A 1 + (∑ i ∈ Icc 1 w.length, B i)/2 := by
    have hu : Icc 1 (w.length+1) = insert 1 (Icc 2 (w.length+1)) := by
      ext i
      simp only [mem_Icc,Finset.mem_insert]
      omega
    rw [hu,sum_insert (by simp),sum_div]
    congr 1
    symm
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · simp only [mem_Icc]; intros; omega
    · intros; omega
    · intro j hj
      have := mem_Icc.mp hj
      exact ⟨j-1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i hi
      obtain ⟨i,rfl⟩ : ∃ r, i=r+1 := ⟨i-1, by have := mem_Icc.mp hi; omega⟩
      simp only [A,B,scaled,places,Nat.add_sub_cancel,getElem?_cons_succ,pow_succ _ (i+1)]
      ring
  have ha : A 1 = (1-(b.val:ℝ))/2 := by fin_cases b <;> norm_num [A,scaled,places]
  rw [ha] at he
  unfold share rest
  unfold A B at he
  linarith only [he]

lemma places_share (w : Word) :
    share (places w) w.length * 2^w.length = (val w:ℝ)+1 := by
  induction w with
  | nil => simp [share,val]
  | cons b w ih =>
    rw [length_cons,shift,pow_succ,val]
    push_cast
    linarith only [ih]

end

end TruthMines.NonOverlappingCodes.ZeroBlock
