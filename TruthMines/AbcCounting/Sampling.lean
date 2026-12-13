-- SPDX-License-Identifier: Apache-2.0
-- The affine-chart argument adapts openai/math (commit 0a7d702b),
-- Vojta.Unbounded.LinearForms.JointRadicalBound, to cluster sampling.
import TruthMines.AbcCounting.Frames
import TruthMines.Core.NumberTheory.ABC.Curve.HomogeneousEvaluation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.CharZero.Infinite

/-!
# Avoiding the exceptional hypersurface inside a cluster

The linear forms estimate has one exceptional equation. Dehomogenizing
at the coordinate of 1 and adjoining the forbidden coincidences with
the centre gives one nonzero polynomial. Its degree bounds the size of
any cluster from which no legal configuration can be drawn.
-/

open MvPolynomial Finset

noncomputable section

namespace AbcCounting

variable {ι : Type}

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

variable [Fintype ι]

/-- Every sufficiently large set of distinct fractions admits a centre
and satellites outside the homogeneous exceptional equation. -/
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

end AbcCounting
