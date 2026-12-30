module

public import TruthMines.Results.ChainSandglass.Cut
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Continuous range of the two weight sums

With d+1 letters, the masses u and d+2−u can be realized
simultaneously for any real u between 1 and d+1.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset Real
open scoped Classical

variable {d : ℕ}

private theorem first_sum (l h : Letter d) (he : h.val = l.val+1) (t : ℝ) :
    ∑ x, Cut.r l h t x = l.val+1+t := by
  have hh : l < h := by change l.val < h.val; rw [he]; exact Nat.lt_succ_self _
  have hx (x : Letter d) : Cut.r l h t x = (if x ≤ l then 1 else 0) +
      (if x = h then t else 0) := by
    by_cases h₁ : x = h
    · subst x
      simp [Cut.r,hh.not_ge]
    simp [Cut.r,h₁]
  have hs : (univ.filter fun x ↦ x ≤ l) = Finset.Iic l := by ext; simp
  simp_rw [hx]
  rw [sum_add_distrib,sum_boole,hs,Fin.card_Iic,sum_ite_eq']
  simp

private theorem second_sum (l : Letter d) (t : ℝ) :
    ∑ y, Cut.s l t y = d-l.val + (1-t) := by
  have hy (y : Letter d) : Cut.s l t y = (if l < y then 1 else 0) +
      (if y = l then 1-t else 0) := by
    by_cases h₁ : y = l
    · subst y
      simp [Cut.s]
    simp [Cut.s,h₁]
  have hs : (univ.filter fun y ↦ l < y) = Finset.Ioi l := by ext; simp
  simp_rw [hy]
  rw [sum_add_distrib,sum_boole,hs,Fin.card_Ioi,sum_ite_eq']
  simp [Nat.cast_sub (Nat.le_of_lt_succ l.isLt)]

private theorem locate (hd : 0 < d) {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ d+1) :
    ∃ l h : Letter d, h.val = l.val+1 ∧ l.val+1 ≤ u ∧ u ≤ l.val+2 := by
  let k := min ⌊u-1⌋₊ (d-1)
  have hk : k < d := lt_of_le_of_lt (min_le_right ..) (by omega)
  refine ⟨⟨k,by omega⟩,⟨k+1,by omega⟩,rfl,?_,?_⟩
  · have hh : (k:ℝ) ≤ ⌊u-1⌋₊ := by exact_mod_cast (show k ≤ ⌊u-1⌋₊ from min_le_left ..)
    change (k:ℝ)+1 ≤ u
    linarith [Nat.floor_le (sub_nonneg.mpr hl)]
  change u ≤ (k:ℝ)+2
  unfold k
  rcases le_total ⌊u-1⌋₊ (d-1) with h|h
  · rw [min_eq_left h]
    linarith [Nat.lt_floor_add_one (u-1)]
  rw [min_eq_right h,Nat.cast_sub hd,Nat.cast_one]
  linarith

theorem realize {u : ℝ} (hl : 1 ≤ u) (hu : u ≤ d+1) :
    ∃ T : Test d, ∑ x, T.r x = u ∧ ∑ y, T.s y = d+2-u := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · have he : u = 1 := by norm_num at hu; linarith
    refine ⟨single 0 0,?_⟩
    simp [single,delta_sum,he]
    norm_num
  obtain ⟨l,h,he,h₁,h₂⟩ := locate hd hl hu
  let t := u-(l.val+1)
  refine ⟨Cut.test he (show 0 ≤ t by unfold t; linarith) (by unfold t; linarith),?_,?_⟩
  · change ∑ x, Cut.r l h t x = u
    rw [first_sum l h he]
    unfold t
    ring
  change ∑ y, Cut.s l t y = _
  rw [second_sum]
  unfold t
  ring


end TruthMines.ChainSandglass
