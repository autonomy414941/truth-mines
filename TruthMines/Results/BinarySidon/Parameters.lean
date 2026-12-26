module

public import TruthMines.Results.BinarySidon.Restrictions
public import TruthMines.Core.InformationTheory.DyadicLog
public import TruthMines.Core.InformationTheory.BinaryEntropy

/-!
# Certified constants for the binary seed
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

def bias : ℝ := 0.00944
def angle : ℝ := 0.1033138
def induced : ℝ := spatial bias angle

theorem bias_range : bias ∈ Set.Ioo (0:ℝ) 1 := by norm_num [bias]

theorem angle_range : angle ∈ Set.Ioo (0:ℝ) 1 := by norm_num [angle]

theorem induced_val : induced = 0.110803235456 := by norm_num [induced, spatial, bias, angle]

theorem induced_range : induced ∈ Set.Ioo (0:ℝ) 1 := by norm_num [induced_val]

theorem contrast_lower : 0.70110609 ≤ contrast (seed bias angle) := by
  have ha : √(1-bias) ≤ (0.99526881:ℝ) := by
    exact (sqrt_le_iff).mpr (by norm_num [bias])
  have hb : (0.09715966:ℝ) ≤ √bias :=
    le_sqrt (by norm_num) bias_range.1.le |>.mpr (by norm_num [bias])
  have he : 0 ≤ √(1-bias) - √bias :=
    sub_nonneg.mpr (sqrt_le_sqrt (by norm_num [bias]))
  have h := pow_le_pow_left₀ he
    (by linarith : √(1-bias) - √bias ≤ (0.99526881:ℝ) - 0.09715966) 2
  rw [seed_contrast bias_range angle_range, angle]
  linarith

private theorem entropy_eq (p : ℝ) :
    binEntropy p = p * log p⁻¹ + (1-p) * log (1-p)⁻¹ := by
  simp only [binEntropy_eq_neg_mul_log, log_inv]
  ring

theorem entropy_upper : binEntropy bias ≤ 0.053412129 := by
  have ha := Grid.log_upper (n := 100000) (d := 944) (x := 4662799299) (by decide +kernel)
  have hb := Grid.log_upper (n := 100000) (d := 99056) (x := 9484840) (by decide +kernel)
  rw [entropy_eq, bias]
  norm_num [Grid.val, Grid.scale] at ha hb ⊢
  linarith

theorem entropy_lower : 0.348191405 ≤ binEntropy induced := by
  have ha := Grid.log_lower (n := 1000000000000) (d := 110803235456) (x := 2199999304)
    (by decide +kernel)
  have hb := Grid.log_lower (n := 1000000000000) (d := 889196764544) (x := 117436735)
    (by decide +kernel)
  rw [entropy_eq, induced_val]
  norm_num [Grid.val, Grid.scale] at ha hb ⊢
  linarith

theorem entropy_gap :
    binEntropy bias - binEntropy induced + 3*tol ≤ -0.42527654 * log 2 := by
  have h := Grid.log_upper (n := 2) (d := 1) (x := 693147181) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at h
  rw [tol]
  linarith [entropy_upper, entropy_lower]

end TruthMines.Results.BinarySidon
