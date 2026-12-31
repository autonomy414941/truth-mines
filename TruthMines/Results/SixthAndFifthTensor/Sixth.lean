module

public import TruthMines.Results.SixthAndFifthTensor.Statement
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit polynomial certificates across all three twist branches of `Claim.sixthSymmetric`
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SixthAndFifthTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

variable {ι : Type}

/-- An affine function `z ↦ A + z * B` nonnegative at `±r` (`r ≥ 0`) is nonnegative
across every `z` with `z² ≤ r²`. -/
lemma affine_interval_nonneg {r z A B : ℝ} (hr : 0 ≤ r) (hz : z ^ 2 ≤ r ^ 2)
    (hpos : 0 ≤ A + r * B) (hneg : 0 ≤ A - r * B) :
    0 ≤ A + z * B := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hz0 : z = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa using hz) (sq_nonneg z))
    subst hz0; simpa using hpos
  · have h1 : 0 ≤ r + z := by
      by_contra! hlt
      have hgt : 0 < r - z := by linarith
      nlinarith [mul_neg_of_neg_of_pos hlt hgt]
    have h2 : 0 ≤ r - z := by
      by_contra! hlt
      have hgt : 0 < r + z := by linarith
      nlinarith [mul_neg_of_neg_of_pos hlt hgt]
    have hcomb : 0 ≤ (r + z) * (A + r * B) + (r - z) * (A - r * B) :=
      add_nonneg (mul_nonneg h1 hpos) (mul_nonneg h2 hneg)
    have hid : (r + z) * (A + r * B) + (r - z) * (A - r * B) = (A + z * B) * (2 * r) := by
      ring
    rw [hid] at hcomb
    exact nonneg_of_mul_nonneg_left hcomb (by positivity)

private lemma sixth_branch1_nonneg {x : Fin 1 → ι → ℝ} {lam : ι → ℝ}
    (hlam : ∀ j, lam j = 1) (j : ι) :
    0 ≤ 1 + 1 * adj (x 0) j + 1 * eighthQuot (x 0) j +
      3 * (lam j * (adj (x 0) j * fourth (x 0) j)) := by
  have hl := hlam j
  have hsq : 0 ≤ (x 0 j * (x 0 j - 2)) ^ 2 := sq_nonneg _
  rw [hl]
  unfold eighthQuot eighth adj fourth
  linarith [hsq]

private lemma sixth_branch2_nonneg {x : Fin 1 → ι → ℝ} {lam : ι → ℝ}
    (hlam : ∀ j, |lam j| ≤ 1) (j : ι) :
    0 ≤ 1 + 1 * adj (x 0) j + 3 * fourth (x 0) j +
      3 * ((adj (x 0) j - 1) * fourth (x 0) j) + 1 * eighthQuot (x 0) j +
      1 * lam j + 1 * (lam j * adj (x 0) j) + 1 * (lam j * eighthQuot (x 0) j) +
      3 * (lam j * (adj (x 0) j * fourth (x 0) j)) := by
  have h1 : 0 ≤ 1 + lam j := by linarith [(abs_le.mp (hlam j)).1]
  have h2 : 0 ≤ (1 + lam j) * (x 0 j * (x 0 j - 2)) ^ 2 := mul_nonneg h1 (sq_nonneg _)
  unfold eighthQuot eighth adj fourth
  linarith [h2]

private lemma sixth_branch3_nonneg {x : Fin 1 → ι → ℝ} {lam : ι → ℝ} (j : ι) :
    0 ≤ 2 + 1 * (fourth (x 0) j * fourth (x 0) j) +
      2 * adj (x 0) j + 2 * fourth (x 0) j +
      2 * (2 * lam j ^ 2 - 1) +
      2 * ((2 * lam j ^ 2 - 1) * adj (x 0) j) +
      2 * ((2 * lam j ^ 2 - 1) * fourth (x 0) j) +
      4 * (lam j * (adj (x 0) j * fourth (x 0) j)) := by
  have hsq : 0 ≤ (fourth (x 0) j + 2 * lam j * adj (x 0) j) ^ 2 := sq_nonneg _
  unfold adj fourth at hsq ⊢
  linarith [hsq]

/-- Explicit proof of `Claim.sixthSymmetric`. -/
theorem prove_sixthSymmetric : Claim.sixthSymmetric := by
  intro ι L m x lam f hL hsys h hh hh' hz
  obtain ⟨⟨⟨hm, _, h1, hadj, hfourth, hBsq, hquot, _, _, _⟩, heighth⟩,
    hlam_abs, hbranch, hf⟩ := hsys
  let u : ℝ := 1 / (100000000 * L)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have huL : u * L = 1 / 100000000 := by unfold u; field_simp
  have hw : ∀ j, 0 ≤ u * m u j := fun j => mul_nonneg hu.le (hm u hu hu' j)
  rcases hbranch with hlam1 | ⟨hlam0, hlamAdj, hlamEighth⟩ | ⟨hsq0, hsqAdj, hsqFourth⟩
  · have b1 := (companion_bound hL hu hu' huL h1).constant 1 (by norm_num)
    have b2 := (companion_bound hL hu hu' huL (hadj 0)).scale 1 (by norm_num)
    have b3 := (companion_bound hL hu hu' huL (heighth 0)).scale 1 (by norm_num)
    have b4 := (target_bound hL hu hu' huL hh hh' hf hz).scale 3 (by norm_num)
    have btot := ((b1.add b2).add b3).add b4
    exact btot.reject hw (fun j => sixth_branch1_nonneg hlam1 j) (by norm_num)
  · have b1 := (companion_bound hL hu hu' huL h1).constant 1 (by norm_num)
    have b2 := (companion_bound hL hu hu' huL (hadj 0)).scale 1 (by norm_num)
    have b3 := (companion_bound hL hu hu' huL (hfourth 0)).scale 3 (by norm_num)
    have b4 := (companion_bound hL hu hu' huL (hquot 0)).scale 3 (by norm_num)
    have b5 := (companion_bound hL hu hu' huL (heighth 0)).scale 1 (by norm_num)
    have b6 := (companion_bound hL hu hu' huL hlam0).scale 1 (by norm_num)
    have b7 := (companion_bound hL hu hu' huL hlamAdj).scale 1 (by norm_num)
    have b8 := (companion_bound hL hu hu' huL hlamEighth).scale 1 (by norm_num)
    have b9 := (target_bound hL hu hu' huL hh hh' hf hz).scale 3 (by norm_num)
    have btot := (((((((b1.add b2).add b3).add b4).add b5).add b6).add b7).add b8).add b9
    exact btot.reject hw (fun j => sixth_branch2_nonneg hlam_abs j) (by norm_num)
  · have b1 := (companion_bound hL hu hu' huL h1).constant 2 (by norm_num)
    have b2 := (companion_bound hL hu hu' huL (hBsq 0)).scale 1 (by norm_num)
    have b3 := (companion_bound hL hu hu' huL (hadj 0)).scale 2 (by norm_num)
    have b4 := (companion_bound hL hu hu' huL (hfourth 0)).scale 2 (by norm_num)
    have b5 := (companion_bound hL hu hu' huL hsq0).scale 2 (by norm_num)
    have b6 := (companion_bound hL hu hu' huL hsqAdj).scale 2 (by norm_num)
    have b7 := (companion_bound hL hu hu' huL hsqFourth).scale 2 (by norm_num)
    have b8 := (target_bound hL hu hu' huL hh hh' hf hz).scale 4 (by norm_num)
    have btot := ((((((b1.add b2).add b3).add b4).add b5).add b6).add b7).add b8
    exact btot.reject hw (fun j => sixth_branch3_nonneg j) (by norm_num)

end TruthMines.Results.SixthAndFifthTensor
