/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Quadratic

/-!
# Balancing the total at a single position

The comparison polynomial is allowed a fractional adjustment at z+1.
A separate inequality accounts for the cost of the missing digits.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

/-- The mean for unit total mass if levels through z are filled
and the entire discrepancy is put at z+1, allowing either sign. -/
def balance (z : ℕ) (u : ℝ) :=
  (z:ℝ)+1 + ∑ i ∈ Icc 1 z, ((i:ℝ)-(z+1))*u^i

def height (z : ℕ) (u y : ℝ) :=
  (∑ i ∈ Icc 1 (z+1), u^i) - ((z:ℝ)+1)*y

lemma balance_succ (z : ℕ) (u : ℝ) :
    balance (z+1) u = balance z u + 1 - ∑ i ∈ Icc 1 (z+1), u^i := by
  have he : (∑ i ∈ Icc 1 z, ((i:ℝ)-((z+1:ℝ)+1))*u^i) =
      (∑ i ∈ Icc 1 z, ((i:ℝ)-(z+1))*u^i) - ∑ i ∈ Icc 1 z, u^i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  unfold balance
  rw [sum_Icc_succ_top (by omega : 1 ≤ z+1),sum_Icc_succ_top (f := fun i => u^i) (by omega),
    Nat.cast_succ,he]
  ring

lemma height_eq (hu : 2*u=1+y) (z : ℕ) :
    (1-u)*balance z u = height z u y := by
  unfold height
  induction z with
  | zero => simp [balance]; linarith
  | succ z ih =>
    rw [balance_succ,sum_Icc_succ_top (by omega : 1 ≤ z+1+1),Nat.cast_succ]
    linarith only [ih,hu,geom_sum u (z+1)]

lemma mean_center (f : AtRoot D k u y) (z : ℕ) :
    mean D k u = (z:ℝ)+1 + ∑ i ∈ Icc 1 k, ((i:ℝ)-(z+1))*scaled D u i := by
  have h := f.unit
  unfold rest at h
  simp_rw [sub_mul]
  rw [sum_sub_distrib,← mul_sum,show ∑ i ∈ Icc 1 k, scaled D u i = 1 by linarith]
  unfold mean
  ring

lemma run_sum (hk : z ≤ k) (U : ℕ → ℝ) (u : ℝ) :
    ∑ i ∈ Icc 1 k, U i * scaled (initial z) u i = ∑ i ∈ Icc 1 z, U i * u^i := by
  have hs : Icc 1 z ⊆ Icc 1 k := Icc_subset_Icc_right hk
  rw [← sum_subset hs (by
    intro i hi hnot
    have := mem_Icc.mp hi
    simp only [mem_Icc] at hnot
    simp [scaled,initial,show ¬i ≤ z by omega])]
  refine sum_congr rfl fun i hi => ?_
  simp [scaled,initial,(mem_Icc.mp hi).2]

namespace Family
variable (p : Family z k d t)
include p

lemma height_at : height z t d = 1-z*d := by
  have hh : ∑ i ∈ Icc 1 z, t^i = 1 := by
    apply mul_left_cancel₀ (by linarith [p.t_hi] : 1-t ≠ 0)
    rw [geom_sum,p.root,mul_one]
    linarith [p.eq]
  rw [height,sum_Icc_succ_top (by omega),hh,p.root]
  ring

lemma mean_at : (1-d)*mean (initial z) k t = 2*(1-z*d) := by
  have he : mean (initial z) k t = balance z t := by
    rw [mean_center p.at_root z,run_sum p.z_le,balance]
  rw [he,← p.height_at,← height_eq p.eq]
  linarith only [congrArg (fun x => x*balance z t) p.eq]

end Family

end

end TruthMines.NonOverlappingCodes.ZeroBlock
