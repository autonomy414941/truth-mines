-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b), Vojta.Unbounded.LinearForms.JointRadicalBound,
-- for TruthMines.Core (rational cluster endpoint heights and affine-chart avoidance).
module

public import TruthMines.Core.NumberTheory.AbcCounting.PlaceFrames
public import TruthMines.Core.NumberTheory.ABC.Curve.HomogeneousEvaluation
public import TruthMines.Core.NumberTheory.Arith.AlgHeight.Operations
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Endpoint-frame height mean and affine-chart exceptional-hypersurface avoidance

Adaptations of the endpoint odds-ratio height calculation and the affine-chart Nullstellensatz
sampling argument from `Vojta.Unbounded.LinearForms.JointRadicalBound` to rational clusters of
`abc` fractions:

* **Endpoint score mean and projective tuple height**: `height_frac`, `log_sum_le`, `score_mean`,
  `loss_eq`, and `tuple_bound`.
* **Dehomogenized cluster sampling**: `sample` extracts a centre and a tuple of satellites indexed
  by `ι`, each distinct from the centre, from any sufficiently large finite rational cluster while
  avoiding a given nonzero homogeneous exceptional polynomial `P : MvPolynomial (Axis ι) ℚ`.
-/

@[expose] public noncomputable section

open Real MvPolynomial Finset
  TruthMines.Core.NumberTheory
  TruthMines.Core.NumberTheory.ABC.Effective
  TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms
open TruthMines.Core.NumberTheory.Arith.Gauge hiding height

namespace TruthMines.Core.NumberTheory.AbcCounting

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

private def chart (P : MvPolynomial (Axis ι) ℚ) : MvPolynomial (Option ι) ℚ :=
  bind₁ (fun i => i.elim 1 X) P

private lemma on_chart (P : MvPolynomial (Axis ι) ℚ) (x : Option ι → ℚ) :
    eval x (chart P) = aeval (values x ∘ index identityFrame) P := by
  rw [← aeval_eq_eval, chart, aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp [values, index, identityFrame]

private lemma chart_ne {P : MvPolynomial (Axis ι) ℚ} {d : ℕ} (hP : P ≠ 0)
    (hd : P.IsHomogeneous d) : chart P ≠ 0 := by
  intro h
  apply mul_ne_zero hP (X_ne_zero none)
  apply (hd.mul (isHomogeneous_X _ _)).eq_zero_of_forall_eval_eq_zero
  intro v
  rw [map_mul, eval_X]
  by_cases hv : v none = 0
  · rw [hv, mul_zero]
  let x (i : Option ι) := v (some i) / v none
  have he : v none • (values x ∘ index identityFrame) = v := by
    funext j
    cases j <;> simp [identityFrame, index, values, x, mul_div_cancel₀ _ hv]
  have hw : aeval (values x ∘ index identityFrame) P = 0 := by
    rw [← on_chart, h, map_zero]
  rw [← aeval_eq_eval]
  nth_rw 1 [← he]
  rw [TruthMines.Core.NumberTheory.ABC.Curve.aeval_smul hd, hw, mul_zero, zero_mul]

section FiniteSatellites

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

/-- Every sufficiently large set of distinct fractions admits a centre and satellites outside
the homogeneous exceptional equation. -/
theorem sample {P : MvPolynomial (Axis ι) ℚ} {d : ℕ} (hP : P ≠ 0)
    (hd : P.IsHomogeneous d) :
    ∃ B : ℕ, ∀ {α : Type} (s : Finset α) (f : α → ℚ),
      Set.InjOn f s → B < #s →
      ∃ y : Option ι → α, (∀ i, y i ∈ s) ∧ (∀ i, f (y none) ≠ f (y (some i))) ∧
        aeval (values (f ∘ y) ∘ index identityFrame) P ≠ 0 := by
  classical
  let Q : MvPolynomial (Option ι) ℚ :=
    chart P * ∏ i : ι, (X none - X (some i))
  have hQ : Q ≠ 0 := by
    apply mul_ne_zero (chart_ne hP hd)
    exact prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr
      (X_injective.ne (by simp))
  refine ⟨Q.totalDegree, ?_⟩
  intro α s f hinj hsize
  have he : ∃ x : Option ι → ℚ, (∀ i, x i ∈ s.image f) ∧ eval x Q ≠ 0 := by
    by_contra! h
    apply hQ
    apply eq_zero_of_eval_zero_at_prod_finset Q (fun _ => s.image f) _ h
    intro i
    rw [card_image_of_injOn hinj]
    exact (degreeOf_le_totalDegree Q i).trans_lt hsize
  obtain ⟨x, hx, hn⟩ := he
  choose y hy he using fun i => mem_image.mp (hx i)
  have heq : f ∘ y = x := funext he
  simp only [Q, map_mul, map_prod, map_sub, eval_X] at hn
  obtain ⟨hp, hdiff⟩ := mul_ne_zero_iff.mp hn
  refine ⟨y, hy, fun i => ?_, ?_⟩
  · rw [he, he]
    exact sub_ne_zero.mp (prod_ne_zero_iff.mp hdiff i (mem_univ i))
  · rwa [heq, ← on_chart]

end FiniteSatellites

end TruthMines.Core.NumberTheory.AbcCounting
