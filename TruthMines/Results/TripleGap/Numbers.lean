module

public import TruthMines.Results.TripleGap.Budget
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Choosing the suffix fraction and verifying a rate below one half
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

def fraction : ℝ := 0.43419261
def exponent : ℝ := 0.346233399

private theorem bounds_r : 0.7071067811 < r ∧ r < 0.7071067812 := by
  constructor <;> nlinarith [r_pos,r_sq]

theorem log_L : 0.664134883 ≤ log L ∧ log L ≤ 0.664134888 := by
  have hh := log_lower (n := 1942809041) (d := 1000000000) (x := 664134883) (by decide +kernel)
  have he := log_upper (n := 1942809042) (d := 1000000000) (x := 664134888) (by decide +kernel)
  have h1 : (1942809041:ℝ) / 1000000000 ≤ L := by unfold L; linarith [bounds_r.1]
  have h2 : L ≤ (1942809042:ℝ) / 1000000000 := by unfold L; linarith [bounds_r.2]
  norm_num [Grid.val, Grid.scale] at hh he h1 h2 ⊢
  exact ⟨hh.trans (log_le_log (by norm_num) h1), (log_le_log L_pos h2).trans he⟩

private theorem beta_upper : beta ≤ 0.121320345 := by
  have := r_pos
  exact (div_le_iff₀ (by positivity : 0 < 3+4*r)).mpr (by linarith [bounds_r.2])

theorem suffix_estimate : fraction * S ≤ exponent := by
  have hu := log_upper (n := 3) (d := 1) (x := 1098612290) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hu
  have hh := mul_le_mul beta_upper hu (log_nonneg (by norm_num)) (by norm_num)
  unfold S fraction exponent
  linarith [log_L.2]

theorem head_estimate : log (8/3:ℝ) - fraction * log L ≤ 2 * exponent := by
  have hh := log_upper (n := 8) (d := 3) (x := 980829254) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hh
  unfold fraction exponent
  linarith [log_L.1]

theorem slack : exponent < 0.49950921 * log 2 := by
  have hl := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hl
  unfold exponent
  linarith

end TruthMines.Results.TripleGap
