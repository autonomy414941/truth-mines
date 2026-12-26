/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The area defect for a degenerate electrovacuum horizon

These integral lemmas take the integrated trace equation and the electric flux
as inputs. The geometric derivation of those equations is separate.
-/

open MeasureTheory Set

namespace TruthMines.RotatingThroat

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {e b twistSq : X → ℝ} {Q : ℝ}

/-- The defect has a sum-of-squares expression also valid when the charge vanishes. -/
public theorem charge_defect
    (he : Integrable e μ)
    (htr : Integrable (fun x => e x ^ 2 + b x ^ 2 + twistSq x) μ)
    (hflux : ∫ x, e x ∂μ = 4 * Real.pi * Q)
    (hGB : (∫ x, e x ^ 2 + b x ^ 2 + twistSq x ∂μ) = 4 * Real.pi) :
    (∫ x, (1 - Q * e x) ^ 2 + Q ^ 2 * (b x ^ 2 + twistSq x) ∂μ) =
      μ.real univ - 4 * Real.pi * Q ^ 2 := by
  have h (x : X) : (1 - Q * e x) ^ 2 + Q ^ 2 * (b x ^ 2 + twistSq x) =
      (1 - (2 * Q) * e x) + Q ^ 2 * (e x ^ 2 + b x ^ 2 + twistSq x) := by ring
  simp_rw [h]
  have hu : Integrable (fun x => 1 - (2 * Q) * e x) μ :=
    (integrable_const (1 : ℝ)).sub (he.const_mul (2 * Q))
  rw [integral_add hu
      (htr.const_mul (Q ^ 2)), integral_sub (integrable_const _) (he.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, hflux, hGB]
  ring

public theorem charge_area_le
    (he : Integrable e μ)
    (htr : Integrable (fun x => e x ^ 2 + b x ^ 2 + twistSq x) μ)
    (hflux : ∫ x, e x ∂μ = 4 * Real.pi * Q)
    (hGB : (∫ x, e x ^ 2 + b x ^ 2 + twistSq x ∂μ) = 4 * Real.pi)
    (ht : ∀ x, 0 ≤ twistSq x) :
    4 * Real.pi * Q ^ 2 ≤ μ.real univ := by
  rw [← sub_nonneg, ← charge_defect he htr hflux hGB]
  exact integral_nonneg fun x => add_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (ht x)))

/-- At limiting unit charge the upper area bound forces the electric density to
be identically one and both magnetic density and normal twist to vanish. -/
public theorem unit_charge_rigidity [TopologicalSpace X] [μ.IsOpenPosMeasure]
    (he : Integrable e μ)
    (htr : Integrable (fun x => e x ^ 2 + b x ^ 2 + twistSq x) μ)
    (hflux : ∫ x, e x ∂μ = 4 * Real.pi)
    (hGB : (∫ x, e x ^ 2 + b x ^ 2 + twistSq x ∂μ) = 4 * Real.pi)
    (ht : ∀ x, 0 ≤ twistSq x) (ce : Continuous e) (cb : Continuous b)
    (ct : Continuous twistSq) (harea : μ.real univ ≤ 4 * Real.pi) :
    ∀ x, e x = 1 ∧ b x = 0 ∧ twistSq x = 0 := by
  let F := fun x => (1 - 1 * e x) ^ 2 + (1 : ℝ) ^ 2 * (b x ^ 2 + twistSq x)
  have hfi : Integrable F μ := by
    have hi := ((integrable_const (1 : ℝ)).sub (he.const_mul 2)).add htr
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    change 1 - 2 * e x + (e x ^ 2 + b x ^ 2 + twistSq x) = F x
    unfold F
    ring
  have hc : Continuous F := by
    unfold F
    exact (continuous_const.sub (continuous_const.mul ce)).pow 2 |>.add
      (continuous_const.mul ((cb.pow 2).add ct))
  have hn : 0 ≤ F := fun x => add_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (ht x)))
  have hi : (∫ x, F x ∂μ) ≤ 0 := by
    have hf := charge_defect (Q := 1) he htr (by simpa using hflux) hGB
    exact hf.trans_le (by simpa using sub_nonpos.mpr harea)
  intro x
  have hz : F x = 0 := by
    by_contra h
    exact (not_lt.mpr hi) (integral_pos_of_integrable_nonneg_nonzero hc hfi hn h)
  simp only [F, one_pow, one_mul] at hz
  have h1 : (1 - e x) ^ 2 = 0 := by nlinarith [ht x, sq_nonneg (b x)]
  have h2 : b x ^ 2 = 0 := by nlinarith [ht x]
  exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).symm,
    sq_eq_zero_iff.mp h2, by linarith⟩

end TruthMines.RotatingThroat
