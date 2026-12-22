module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.BigOperators.Fin

/-!
# Test functions with at most quadratic growth

Young's inequality compares a test increment with a squared transport
cost and a moment of just the comparison field. Both the unbounded
Lipschitz class and a two-plaquette product fit this estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

/-- The test class for the Wasserstein-1 comparison with sum cost. -/
def SumLipschitz (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ x y, |F x - F y| ≤ ∑ i, |x i - y i|

theorem SumLipschitz.continuous {F : (ι → ℝ) → ℝ} (h : SumLipschitz F) :
    Continuous F := by
  apply LipschitzWith.continuous (K := (Fintype.card ι : NNReal))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  refine (h x y).trans ?_
  have hl : ∀ i : ι, |x i - y i| ≤ dist x y := by
    intro i
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y i
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)

/-- A test with a Young bound uniform in the free splitting parameter. -/
structure QuadraticTest (F : (ι → ℝ) → ℝ) : Prop where
  continuous : Continuous F
  bound : ∀ x y (s : ℝ), 0 < s → s ≤ 1 →
    |F x - F y| ≤ ∑ i, (s * (1 + (y i) ^ 2) + (x i - y i) ^ 2 / s)

private theorem young {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    2 * |a * b| ≤ s * b ^ 2 + a ^ 2 / s := by
  rw [← mul_le_mul_iff_right₀ hs, mul_add, mul_div_cancel₀ _ hs.ne', abs_mul]
  nlinarith only [sq_nonneg (s * |b| - |a|), sq_abs a, sq_abs b,
    show (s * |b|) ^ 2 = s ^ 2 * b ^ 2 by rw [mul_pow, sq_abs]]

theorem SumLipschitz.quadratic {F : (ι → ℝ) → ℝ} (h : SumLipschitz F) :
    QuadraticTest F := by
  refine ⟨h.continuous, fun x y s hs _ => (h x y).trans ?_⟩
  apply Finset.sum_le_sum
  intro i _
  have ht := young hs (x i - y i) 1
  rw [mul_one, one_pow, mul_one] at ht
  linarith only [ht, abs_nonneg (x i - y i), mul_nonneg hs.le (sq_nonneg (y i))]

theorem evaluation (i : ι) : QuadraticTest (fun x : ι → ℝ => x i) := by
  apply SumLipschitz.quadratic
  intro x y
  exact Finset.single_le_sum (f := fun j => |x j - y j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

private theorem error_product {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) (a b : ℝ) :
    2 * |a * b| ≤ a ^ 2 / s + b ^ 2 / s := by
  have ht := young hs a b
  have hb : s * b ^ 2 ≤ b ^ 2 / s :=
    (mul_le_of_le_one_left (sq_nonneg b) h1).trans (le_div_self (sq_nonneg b) hs h1)
  linarith only [ht, hb]

/-- In particular the same test class controls untruncated product moments. -/
theorem pair_product : QuadraticTest (fun x : Fin 2 → ℝ => x 0 * x 1) := by
  refine ⟨by fun_prop, ?_⟩
  intro x y s hs h1
  let a := x 0 - y 0
  let b := x 1 - y 1
  have he : x 0 * x 1 - y 0 * y 1 = a * b + a * y 1 + b * y 0 := by
    unfold a b
    ring
  rw [Fin.sum_univ_two, he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  change |a * b| + |a * y 1| + |b * y 0| ≤
    s * (1 + y 0 ^ 2) + a ^ 2 / s + (s * (1 + y 1 ^ 2) + b ^ 2 / s)
  linarith only [error_product hs h1 a b, young hs a (y 1), young hs b (y 0), hs,
    mul_nonneg hs.le (sq_nonneg (y 0)), mul_nonneg hs.le (sq_nonneg (y 1))]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
