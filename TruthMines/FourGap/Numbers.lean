module

public import TruthMines.FourGap.Budget
public import TruthMines.TripleGap.Numbers

/-!
# Choosing the suffix fraction and verifying a rate below two fifths
-/

@[expose] public section

noncomputable section

namespace TruthMines.FourGap

open Finset Function Real
open scoped Classical

open EvenSums TripleGap Sandglass.Grid

def fraction : ℝ := 0.64315220
def exponent : ℝ := 0.27684473

private theorem r_upper : r < 0.7071067812 := by
  nlinarith [r_pos, r_sq]

private theorem mu_upper : mu ≤ 0.48528138 := by
  have hr := r_pos
  unfold mu beta
  rw [show 4 * (r / (3 + 4 * r)) = (4 * r) / (3 + 4 * r) by ring]
  exact (div_le_iff₀ (by positivity : 0 < 3 + 4 * r)).mpr (by linarith [r_upper])

theorem suffix_estimate : fraction * S4 ≤ 2 * exponent := by
  have hu := log_upper (n := 3) (d := 2) (x := 405465109) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hu
  have hh := mul_le_mul mu_upper hu (log_nonneg (by norm_num)) (by norm_num)
  unfold S4 fraction exponent
  linarith [log_L.2]

theorem head_estimate : log (8 / 3 : ℝ) - fraction * log L ≤ 2 * exponent := by
  have hh := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hh
  unfold fraction exponent
  linarith [log_L.1]

theorem slack : exponent < 0.3994026 * log 2 := by
  have hl := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Sandglass.Grid.val, Sandglass.Grid.scale] at hl
  unfold exponent
  linarith

theorem slack_two_fifths : exponent < (2 / 5 : ℝ) * log 2 := by
  have h2 : (0 : ℝ) < log 2 := log_pos (by norm_num)
  linarith [slack]

end TruthMines.FourGap
