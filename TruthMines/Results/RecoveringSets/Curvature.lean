module

public import TruthMines.Core.InformationTheory.DyadicLog
public import TruthMines.Core.InformationTheory.BinaryEntropy
public import TruthMines.Results.SandglassCoupling.Gain
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two upper bounds from binary entropy curvature

The second derivative of binary entropy in nats is at most −4.
The resulting quadratic tangent (`binEntropy_quadratic_upper`) at one half
bounds conditional variances from below. At one quarter it controls the
cost of the two outputs even when the marginal of the input is biased.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory
open TruthMines.Sandglass.Antithetic

theorem quadratic {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1) :
    binEntropy x ≤ (1-x) * (-log (1-y)) + x * (-log y) - 2*(x-y)^2 :=
  binEntropy_quadratic_upper hx hx' hy hy'

theorem half {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    binEntropy x ≤ 0.193148 + 2 * variance x := by
  have h := quadratic hx hu (y := 1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num,one_div,log_inv] at h
  unfold variance
  linarith only [h,log_two_lt_d9]

theorem quarter {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    binEntropy x ≤ 0.562345 + 1.0986 * (x-1/4) - 2*(x-1/4)^2 := by
  have h := quadratic hx hu (y := 1/4) (by norm_num) (by norm_num)
  have hl : -log (1-1/4) ≤ 0.28769 := by
    rw [← log_inv,show ((1:ℝ)-1/4)⁻¹=4/3 by norm_num]
    have hh := Grid.log_upper (n := 4) (d := 3) (x := 287690000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at hh
    linarith only [hh]
  have hr : -log (1/4) ≤ 1.386295 := by
    rw [one_div,log_inv,neg_neg,show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  linarith only [h,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hr hx,hu]

end TruthMines.RecoveringSets
