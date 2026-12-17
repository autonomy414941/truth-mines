module

public import TruthMines.CollatzNonDescent.Prices
public import Mathlib.Analysis.Complex.ExponentialBounds
import TruthMines.Sandglass.Log

/-!
# Four binary weights

The one-word estimates use probabilities 0.64 and 0.615. The two
coupled laws use 0.75 and 0.733 on agreeing bits, respectively. All
exponents are rounded down in the weights. We certify the logarithms
by the kernel-checked integer estimates of `Sandglass.Grid`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Real TruthMines.Sandglass

private theorem tilt_of_logs (d w p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (h₀ : log (1/(1-p)) ≤ d) (h₁ : log (1/p) ≤ d-w) : Tilt d w := by
  rw [one_div,log_inv] at h₀ h₁
  have ha := exp_le_exp.mpr (show -d ≤ log (1-p) by linarith)
  have hb := exp_le_exp.mpr (show w-d ≤ log p by linarith)
  rw [exp_log (by linarith)] at ha
  rw [exp_log hp] at hb
  unfold Tilt
  linarith

private theorem coupled_of_logs (d w l : ℝ) (h : Tilt d w)
    (hl : 0 ≤ l) (hu : w/2-d+l ≤ -0.693148) : CoupledTilt d w l := by
  refine ⟨h,?_,hl⟩
  have hh := exp_le_exp.mpr (show w/2-d+l ≤ -log 2 by linarith [log_two_lt_d9])
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2)] at hh
  linarith

theorem initial_tilt : Tilt 1.021652 0.575364 := by
  apply tilt_of_logs _ _ 0.64 (by norm_num) (by norm_num)
  · have h := Grid.log_upper (n := 100) (d := 36) (x := 1021652000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h
  · have h := Grid.log_upper (n := 100) (d := 64) (x := 446288000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h

theorem final_tilt : Tilt 0.954512 0.468378 := by
  apply tilt_of_logs _ _ 0.615 (by norm_num) (by norm_num)
  · have h := Grid.log_upper (n := 1000) (d := 385) (x := 954512000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h
  · have h := Grid.log_upper (n := 1000) (d := 615) (x := 486134000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h

theorem short_list_tilt : CoupledTilt 1.386295 1.098612 0.143841 := by
  apply coupled_of_logs _ _ _ _ (by norm_num) (by norm_num)
  apply tilt_of_logs _ _ 0.75 (by norm_num) (by norm_num)
  · have h := Grid.log_upper (n := 100) (d := 25) (x := 1386295000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h
  · have h := Grid.log_upper (n := 100) (d := 75) (x := 287683000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h

theorem long_list_tilt : CoupledTilt 1.320507 1.009897 0.122410 := by
  apply coupled_of_logs _ _ _ _ (by norm_num) (by norm_num)
  apply tilt_of_logs _ _ 0.733 (by norm_num) (by norm_num)
  · have h := Grid.log_upper (n := 1000) (d := 267) (x := 1320507000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h
  · have h := Grid.log_upper (n := 1000) (d := 733) (x := 310610000) (by decide +kernel)
    norm_num [Grid.val,Grid.scale] at *
    exact h

end TruthMines.CollatzNonDescent
