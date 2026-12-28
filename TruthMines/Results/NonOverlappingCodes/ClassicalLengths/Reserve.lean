/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Close

/-!
# If the right mass runs low, the left keeps a reserve initially

Summing the contributions of the last two indices in the
cumulative convolution gives a stronger estimate than a bound on
individual coefficients. It forces a lower bound for the left
residual mass throughout the initial interval in this case.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

variable {k n i j r m : ℕ} {d t : ℝ}
variable {A B W : ℕ → ℝ} {M : ℝ} {h : ℕ}

private lemma lag (B : ℕ → ℝ) (hi : i ≤ h) :
    (∑ j ∈ Icc (i+1) h, B (j-1)) + B h = B i + ∑ j ∈ Icc (i+1) h, B j := by
  induction h, hi using Nat.le_induction with
  | base => simp
  | succ h hu ih =>
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),Nat.add_sub_cancel]
    linarith

namespace Close

variable (p : Close k n r A B W d t)
include p

private lemma last_two (hm : 2 ≤ m) (hu : m ≤ n/2) :
    B m + 49/100 * B (m-1) ≤ d + rest A m := by
  obtain ⟨j,rfl⟩ : ∃ j, m=j+1 := ⟨m-1,by omega⟩
  have hc := p.f.cumulative (m := j+1) (by omega) hu
  rw [sum_Icc_succ_top (by omega),Nat.sub_self,rest_zero,mul_one] at hc
  have ht : B j * rest A (j+1-j) ≤ ∑ i ∈ Icc 1 j, B i * rest A (j+1-i) := by
    refine single_le_sum (f := fun i => B i * rest A (j+1-i)) (fun i _ => ?_)
      (mem_Icc.mpr ⟨by omega,le_rfl⟩)
    exact mul_nonneg (p.f.right _) (p.f.rem_nonneg (by omega))
  rw [show j+1-j = 1 by omega,rest_one,p.a1] at ht
  rw [Nat.add_sub_cancel]
  linarith only [ht,hc,mul_le_mul_of_nonneg_right p.t_hi (p.f.right j)]

theorem reserve (hy : rest B (n/2) < 1/20) (hi : i ≤ 2*r+20000) :
    d/100 ≤ rest A i := by
  let q := 2*r+20000
  let h := n/2
  have hq : q ≤ h := p.many
  have hq1 : 1 ≤ q := by unfold q; omega
  have hyq := p.y_early hq1 le_rfl
  have hk : (h:ℝ)*d ≤ 11/20 := by
    have hh : 2*(h:ℝ) ≤ n := by exact_mod_cast (show 2*h ≤ n by unfold h; omega)
    linarith only [mul_le_mul_of_nonneg_right hh p.pos.le,p.hi]
  refine le_trans ?_ (rest_anti p.f.left (show i ≤ q from hi))
  by_contra! hsmall
  have hs : ∑ j ∈ Icc (q+1) h, (B j + 49/100 * B (j-1)) ≤ 101/100*((h:ℝ)*d) := by
    calc
      _ ≤ ∑ _j ∈ Icc (q+1) h, 101/100*d := by
        refine sum_le_sum fun j hj => ?_
        have hu := mem_Icc.mp hj
        linarith only [hsmall,p.last_two (m := j) (by omega) hu.2,
          rest_anti p.f.left (by omega : q ≤ j)]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_add_right]
        have hh : ((h-q:ℕ):ℝ) ≤ h := by exact_mod_cast Nat.sub_le h q
        linarith only [mul_le_mul_of_nonneg_right hh p.pos.le]
  rw [sum_add_distrib,← mul_sum] at hs
  have hb : B h ≤ 10^8*d := p.b_cap (by unfold q at hq; omega) le_rfl
  change rest B h < 1/20 at hy
  linarith only [hy,hyq,hk,hs,hb,p.tiny,lag B hq,rest_diff B hq,p.f.right q]

end Close

end

end TruthMines.NonOverlappingCodes.ClassicalLengths
