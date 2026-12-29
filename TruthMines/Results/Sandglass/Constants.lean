module

public import TruthMines.Core.InformationTheory.DyadicLog
public import TruthMines.Results.Sandglass.Side

/-!
# Rational bounds used for the supporting lines
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

open TruthMines.Core.InformationTheory.Grid

theorem growth_lower : 0.792539 ≤ log (2.209 : ℝ) := by
  have hh := log_lower (n := 2209) (d := 1000) (x := 792539000) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

theorem base_lower : 1.049822 ≤ log (1+odds) := by
  have hh := log_lower (n := 20) (d := 7) (x := 1049822000) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale,odds] at hh ⊢
  exact hh

theorem odds_upper : log odds ≤ 0.6190394 := by
  have hh := log_upper (n := 13) (d := 7) (x := 619039400) (by decide +kernel)
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale,odds] at hh ⊢
  exact hh

theorem diff_intercept : -log (1 - 0.195) ≤ 0.2169131 := by
  have hh := log_upper (n := 200) (d := 161) (x := 216913100) (by decide +kernel)
  rw [← log_inv]
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

theorem diff_slope : log (1 - 0.195) - log 0.195 ≤ 1.417843 := by
  have hh := log_upper (n := 161) (d := 39) (x := 1417843000) (by decide +kernel)
  rw [← log_div (by norm_num) (by norm_num)]
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

theorem mask_intercept : -log (1 - 0.307) ≤ 0.3667254 := by
  have hh := log_upper (n := 1000) (d := 693) (x := 366725400) (by decide +kernel)
  rw [← log_inv]
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

theorem mask_slope : log (1 - 0.307) - log 0.307 ≤ 0.8141824 := by
  have hh := log_upper (n := 693) (d := 307) (x := 814182400) (by decide +kernel)
  rw [← log_div (by norm_num) (by norm_num)]
  norm_num [TruthMines.Core.InformationTheory.Grid.val,scale] at hh ⊢
  exact hh

end TruthMines.Sandglass
