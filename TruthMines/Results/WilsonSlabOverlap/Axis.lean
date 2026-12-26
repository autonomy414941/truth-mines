module

public import TruthMines.Results.WilsonSlabOverlap.SlabGraph

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

variable {n : ℕ}

@[simp] theorem axis_self (x : ZMod n) : axisDist x x = 0 := by simp [axisDist]

theorem axis_symm (x y : ZMod n) : axisDist x y = axisDist y x := min_comm _ _

variable [NeZero n]

theorem axis_lift (x y : ZMod n) :
    ∃ k : ℤ, x - y = (k : ZMod n) ∧ k.natAbs = axisDist x y := by
  rcases le_total (x-y).val (y-x).val with h|h
  · exact ⟨((x-y).val : ℤ),by simp,by rw [axisDist,min_eq_left h,Int.natAbs_natCast]⟩
  · exact ⟨-((y-x).val : ℤ),by simp,by rw [axisDist,min_eq_right h,Int.natAbs_neg,Int.natAbs_natCast]⟩

omit [NeZero n] in
theorem axis_le {x y : ZMod n} {k : ℤ} (hk : x - y = (k : ZMod n)) :
    axisDist x y ≤ k.natAbs := by
  have h (u v : ZMod n) (r : ℕ) (hr : u-v = (r : ZMod n)) : axisDist u v ≤ r := by
    rw [axisDist, hr, ZMod.val_natCast]
    exact (min_le_left _ _).trans (Nat.mod_le _ _)
  rcases le_total 0 k with hp|hp
  · refine h _ _ _ ?_
    rw [hk]
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod n))
      (Int.eq_natAbs_of_nonneg hp)
  · rw [axis_symm]
    refine h _ _ _ ?_
    rw [← neg_sub, hk, ← Int.cast_neg]
    simpa only [Int.natAbs_neg, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod n))
      (Int.eq_natAbs_of_nonneg (neg_nonneg.mpr hp))

theorem axis_tri (x y z : ZMod n) : axisDist x z ≤ axisDist x y + axisDist y z := by
  obtain ⟨k,hk,dk⟩ := axis_lift x y
  obtain ⟨l,hl,dl⟩ := axis_lift y z
  rw [← dk, ← dl]
  exact le_trans (axis_le (by rw [Int.cast_add,← hk,← hl,sub_add_sub_cancel]))
    (Int.natAbs_add_le k l)

theorem axis_step (x y : ZMod n) : axisDist x y ≤ axisDist (x + 1) y + 1 := by
  have h : axisDist x (x+1) ≤ (-1 : ℤ).natAbs :=
    axis_le (by simp)
  exact (axis_tri x (x+1) y).trans (by rw [add_comm]; exact Nat.add_le_add_left h _)

theorem neighbor_dist (a : Fin 4) (y : Site n) (e : Edge n) (k : Port) :
    axisDist (e.1 a) (y a) ≤ axisDist ((neighbor e k).1 a) (y a) + 1 := by
  rcases k with ⟨i,_|_⟩
  · by_cases he : a = i.succ
    · subst a
      have h : axisDist (e.1 i.succ) (e.1 i.succ - 1) ≤ (1 : ℤ).natAbs :=
        axis_le (by simp)
      simp only [neighbor, Bool.false_eq_true, ↓reduceIte, back, Function.update_self]
      exact (axis_tri _ _ _).trans (Nat.add_le_add_right h _ |>.trans_eq (Nat.add_comm _ _))
    · simp [neighbor,back,Function.update_of_ne he]
  · by_cases he : a = i.succ
    · subst a
      simpa [neighbor,shiftSite] using axis_step (e.1 i.succ) (y i.succ)
    · simp [neighbor,shiftSite, Function.update_of_ne he]

end TruthMines.Results.WilsonSlabOverlap
