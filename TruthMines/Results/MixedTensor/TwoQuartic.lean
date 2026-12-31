module

public import TruthMines.Results.MixedTensor.ExactModel
import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.EulerHalfDisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit effective zero-free interval for coincident-quartic mixed products

Under `CoincidentPair (x 0) (x 1)` and `t² ≤ adj(x₀)² * fourth(x₁)²`, the
linear combination
`3 + 2 * adj(x₀) + 2 * adj(x₁) + 5 * adj(x₀) * adj(x₁) + 4 * fourth(x₁)² + 8 * t`
is pointwise nonnegative while its companion pole allowance is `3 + 4 = 7 < 8`,
giving the explicit zero-free width `1 / (10^14 * L)`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MixedTensor

open TruthMines.Core.NumberTheory.Analytic.EulerHalfDisk TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.GL2Trace

/-- Pointwise `7 < 8` certificate for `twoQuarticCoincident`. -/
lemma twoQuartic_nonneg {ι : Type} {x : Fin 2 → ι → ℝ} {t : ι → ℝ}
    (hx : ∀ i j, 0 ≤ x i j)
    (ht : ∀ j, t j ^ 2 ≤ (MixedKind.twoQuarticCoincident).boundTrace x j)
    (hc : CoincidentPair (x 0) (x 1)) (j : ι) :
    0 ≤ 3 + 2 * adj (x 0) j + 2 * adj (x 1) j +
      5 * (adj (x 0) j * adj (x 1) j) +
      4 * (fourth (x 1) j * fourth (x 1) j) + 8 * t j := by
  have htj := ht j
  simp only [MixedKind.boundTrace] at htj
  rcases coincident_dichotomy hc j with heq | ⟨hsum, hprod, _, hB1, _⟩
  · have ha : adj (x 1) j = adj (x 0) j := by unfold adj; rw [heq]
    have hx0 := hx 0 j
    have ha0 : -1 ≤ adj (x 0) j := by unfold adj; linarith
    have hfac : 0 ≤ (adj (x 0) j + 1) * (adj (x 0) j + 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hpair : 0 ≤ adj (x 0) j ^ 2 + fourth (x 1) j ^ 2 + 2 * t j := by
      by_contra! hneg
      have hpos : 0 < adj (x 0) j ^ 2 + fourth (x 1) j ^ 2 - 2 * t j := by
        linarith [sq_nonneg (adj (x 0) j), sq_nonneg (fourth (x 1) j)]
      have hmul := mul_neg_of_neg_of_pos hneg hpos
      nlinarith [hmul, htj, sq_nonneg (adj (x 0) j ^ 2 - fourth (x 1) j ^ 2)]
    rw [ha]
    linarith
  · rw [hB1, zero_pow (by decide), mul_zero] at htj
    have ht0 : t j = 0 := sq_eq_zero_iff.mp (le_antisymm htj (sq_nonneg _))
    rw [hB1, ht0]
    linarith

/-- Explicit effective proof of `Claim.twoQuarticCoincident`. -/
lemma prove_twoQuarticCoincident : Claim.twoQuarticCoincident := by
  intro ι L m x t f hL hsys h hh hh' hz
  obtain ⟨⟨hm, hx, h1, hadj, _, hBsq, _, _, hadjAdj, _⟩, ht, hc, hf⟩ := hsys
  let u : ℝ := 1 / (100000000 * L)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have huL : u * L = 1 / 100000000 := by unfold u; field_simp
  have b1 := (companion_bound hL hu hu' huL h1).constant 3 (by norm_num)
  have b2 := (companion_bound hL hu hu' huL (hadj 0)).scale 2 (by norm_num)
  have b3 := (companion_bound hL hu hu' huL (hadj 1)).scale 2 (by norm_num)
  have b4 := (companion_bound hL hu hu' huL
    (hadjAdj 0 1 (by decide))).scale 5 (by norm_num)
  have b5 := (companion_bound hL hu hu' huL (hBsq 1)).scale 4 (by norm_num)
  have b6 := (target_bound hL hu hu' huL hh hh' hf hz).scale 8 (by norm_num)
  have btot := ((((b1.add b2).add b3).add b4).add b5).add b6
  exact btot.reject (fun j => mul_nonneg hu.le (hm u hu hu' j))
    (twoQuartic_nonneg hx ht hc) (by norm_num)

end TruthMines.Results.MixedTensor
