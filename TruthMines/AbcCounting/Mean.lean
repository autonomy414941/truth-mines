-- SPDX-License-Identifier: Apache-2.0
-- The endpoint height calculation adapts openai/math (commit 0a7d702b),
-- Vojta.Unbounded.LinearForms.JointRadicalBound, for rational clusters.
import TruthMines.AbcCounting.Local
import TruthMines.Core.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound

/-!
# The cost of the endpoint frame

The mean endpoint score of a fraction is the height of its odds ratio.
Over the rationals this recovers the log denominator up to log 2.
The augmented tuple has height at most a fixed multiple of the
largest log denominator plus a constant.
-/

open Real TruthMines.Core.NumberTheory ABC.Effective Transcendence.Arith
open Transcendence.Arith.Gauge hiding height
open Vojta.Unbounded.LinearForms Finset

noncomputable section

namespace AbcCounting

variable {ι : Type}

lemma height_frac {t : RawTriple} (ht : Admissible t) :
    height (frac t) = log t.2.2 := by
  simp [height_eq, logHeight_frac ht]

lemma log_sum_le {t : RawTriple} (ht : Admissible t) :
    log t.2.2 ≤ log 2 + height ((1 - frac t) / frac t) := by
  have hx := (frac_pos ht).ne'
  have heq : 1 + (1 - frac t) / frac t = (frac t)⁻¹ := by field_simp; ring
  simpa only [heq, height_inv, height_frac ht, height_one, zero_add] using
    height_add_le 1 ((1 - frac t) / frac t)

private lemma endpoint_mean (x : Option ι → ℚ) (i : Option ι) :
    HasMean (fun v : Place ℚ => -log (v.abv (values x (index (endpoints x v) (some i)))))
      (height ((1 - x i) / x i)) := by
  have heq : (fun v : Place ℚ => -log (v.abv (values x (index (endpoints x v) (some i))))) =
      fun v => log (max (v.abv (1 - x i)) (v.abv (x i))) -
        log (v.abv (x i)) - log (v.abv (1 - x i)) := by
    funext v
    rw [endpoints, index]
    by_cases h : v.abv (1 - x i) ≤ v.abv (x i)
    · rw [decide_eq_true h, values, max_eq_right h]
      ring
    · rw [decide_eq_false h, values, max_eq_left (le_of_not_ge h)]
      ring
  rw [heq]
  simpa only [abv_place, sub_zero] using
    (((ABC.hasMean_height_div (1 - x i) (x i)).sub (hasMean_log (x i))).sub
      (hasMean_log (1 - x i)))

variable [Fintype ι]

lemma score_mean (x : Option ι → ℚ) :
    HasMean (fun v => score x v (endpoints x v))
      (∑ i, height ((1 - x i) / x i)) :=
  hasMean_sum (s := univ) (fun i _ => endpoint_mean x i)

lemma loss_eq (x : Option ι → ℚ) (v : Place ℚ) (b : Choice ι) :
    ∑ j : Axis ι, lam (values x) v (index b j) =
      Fintype.card (Axis ι) * log (v.abvMax (values x)) + score x v b := by
  simp only [lam, sub_eq_add_neg, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  congr 1
  rw [Fintype.sum_option, index, values, map_one, log_one, neg_zero, zero_add]
  rfl

lemma tuple_bound {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    {H : ℝ} (hH : 0 ≤ H) (hc : ∀ i, log (y i).2.2 ≤ H) :
    projectiveHeight (values (frac ∘ y)) ≤ Fintype.card (Label ι) * (log 2 + 2 * H) := by
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  have hx (i) : height ((frac ∘ y) i) ≤ H := (height_frac (hy i)).le.trans (hc i)
  have hl : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine sum_le_sum fun j _ => ?_
  rcases j with (_ | ⟨i, _ | _⟩) | i
  · rw [values, height_one]
    positivity
  · rw [values]
    linarith [hx i]
  · rw [values]
    apply (height_sub_le _ _).trans
    rw [height_one]
    linarith [hx i]
  · rw [values]
    apply (height_sub_le _ _).trans
    linarith [hx none, hx (some i)]

end AbcCounting
