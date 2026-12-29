/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ZeroBlock.Residual

/-!
# Geometric decay of the residuals and the adjusted recurrence
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

variable {k z n i j m r h a b : ℕ} {d t u x y : ℝ}
variable {D : ℕ → ℕ}

namespace AtRoot
variable (f : AtRoot D k t y) (hy : y ≤ 1/10^6)
include f hy

lemma small_t : t ≤ 51/100 := by linarith [f.eq]

lemma rem_upper (hj : j ≤ k) :
    (1-t)*rest (scaled D t) j ≤ t^(j+1) := by
  have he := rest_diff (scaled D t) hj
  rw [f.unit,sub_zero] at he
  have hu : rest (scaled D t) j ≤ ∑ i ∈ Icc (j+1) k, t^i := by
    rw [he]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (pow_nonneg f.t_pos.le _)
      (by exact_mod_cast f.cap i)
  have hg := rest_diff (fun i => t^i) hj
  unfold rest at hg
  have ht := f.small_t hy
  linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 1-t),
    congrArg (fun x => (1-t)*x) hg, geom_sum t k,geom_sum t j,pow_nonneg f.t_pos.le (k+1)]

lemma beyond_upper (hj : j ≤ k) :
    0 ≤ beyond (scaled D t) k j ∧ beyond (scaled D t) k j ≤ 4*t^j := by
  refine ⟨sum_nonneg fun i hi => f.leftover (mem_Icc.mp hi).2,?_⟩
  have ht := f.t_pos
  induction hj using Nat.decreasingInduction with
  | self => simp [beyond]; positivity
  | of_succ j hj ih =>
    have he : beyond (scaled D t) k j =
        rest (scaled D t) (j+1) + beyond (scaled D t) k (j+1) := by
      have hh : Icc (j+1) k = insert (j+1) (Icc (j+2) k) := by
        ext i
        simp only [mem_Icc,mem_insert]
        omega
      rw [beyond,hh,sum_insert (by simp),beyond]
    rw [he]
    have hu := f.rem_upper hy hj
    rw [pow_succ t (j+1)] at hu
    have hh := f.small_t hy
    have hl := f.leftover hj
    have hr : rest (scaled D t) (j+1) ≤ 2*t^(j+1) := by
      linarith only [hu,mul_le_mul_of_nonneg_right hh hl,
        mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le (j+1)),pow_nonneg ht.le (j+1)]
    rw [pow_succ] at hr ih
    linarith only [hr,ih,mul_le_mul_of_nonneg_left hh (pow_nonneg ht.le j),pow_nonneg ht.le j]

private lemma coeff (hi : 1 ≤ i) (hik : i ≤ k) :
    |t*rest (scaled D t) (i-1)-rest (scaled D t) i| ≤ min (3*y) (t^i) := by
  have hl := f.toBits.geom f.t_pos.le f.hi (i-1)
  have hu := f.rem_upper hy (show i-1 ≤ k by omega)
  have he := rest_step (scaled D t) (i-1)
  rw [show i-1+1=i by omega] at hl hu he
  have hv := f.rem_upper hy hik
  rw [pow_succ] at hv
  have h0 := mul_nonneg (sub_nonneg.mpr f.hi) (f.leftover (by omega : i-1 ≤ k))
  have hr := f.pos
  have ht := f.small_t hy
  have hp := pow_nonneg f.t_pos.le i
  have hd : D i = 0 ∨ D i = 1 := by have := f.cap i; omega
  rw [le_min_iff,abs_le,abs_le]
  rcases hd with hd|hd <;> rw [scaled,hd] at he <;> norm_num at he
  · have hh : t^i ≤ 3*y := by
      rw [he] at hv
      linarith only [hl,hv,f.eq,mul_le_mul_of_nonneg_left ht hp,hp]
    constructor <;> constructor <;> linarith only [he,h0,hu,hh,hp,hr]
  constructor <;> constructor <;> linarith only [he,h0,hu,hl,hp,hr,f.eq]

lemma coeff_small (hi : 1 ≤ i) (hik : i ≤ k) :
    |t*rest (scaled D t) (i-1)-rest (scaled D t) i| ≤ 1/100*(18/25:ℝ)^i := by
  obtain ⟨h1,h2⟩ := le_min_iff.mp (f.coeff hy hi hik)
  have hh := mul_le_mul h1 h2 (abs_nonneg _) (by linarith [f.pos])
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,mul_comm i,pow_mul]
  have hu := pow_le_pow_left₀ f.t_pos.le
    (show t ≤ (18/25:ℝ)^2 by linarith [f.small_t hy]) i
  rw [sq]
  exact hh.trans (mul_le_mul (by linarith) hu (pow_nonneg f.t_pos.le _) (by positivity))

end AtRoot

end

end TruthMines.NonOverlappingCodes.ZeroBlock
