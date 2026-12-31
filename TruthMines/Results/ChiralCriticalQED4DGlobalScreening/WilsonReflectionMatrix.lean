/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonSpinBlocks
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredReflectionMatrix
import Mathlib.Tactic.Ring

/-!
# Wilson reflected half matrix

The selected-axis gamma has the given diagonal form. Conjugation by
its negative preserves the axial projectors and interchanges the
transverse projectors. The reflected half matrix is consequently the
actual adjoint, not just a determinant of the same sign.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

private theorem negativeSpin_one_entry (i j : Fin 4) :
    negativeSpinPhase i * (1 : Matrix (Fin 4) (Fin 4) ℂ) i j * negativeSpinPhase j =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  by_cases h : i = j
  · subst j
    simp [negativeSpinPhase_sq]
  · simp [h]

private theorem negativeSpin_gamma_entry (α μ : Fin 4) (i j : Fin 4) :
    negativeSpinPhase i * axisGamma α μ i j * negativeSpinPhase j =
      if μ = α then axisGamma α μ i j else -axisGamma α μ i j := by
  have h := congrFun (congrFun (negativeSpin_axisGamma α μ) i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  by_cases hμ : μ = α <;> simpa only [hμ, ite_true, ite_false, Matrix.neg_apply] using h

private theorem negativeSpin_plus_entry (α μ : Fin 4) (i j : Fin 4) :
    negativeSpinPhase i * (1 + axisGamma α μ) i j * negativeSpinPhase j =
      if μ = α then (1 + axisGamma α μ) i j else (1 - axisGamma α μ) i j := by
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_add, add_mul,
    negativeSpin_one_entry, negativeSpin_gamma_entry]
  by_cases h : μ = α <;> simp only [h, ite_true, ite_false]; ring

private theorem negativeSpin_minus_entry (α μ : Fin 4) (i j : Fin 4) :
    negativeSpinPhase i * (1 - axisGamma α μ) i j * negativeSpinPhase j =
      if μ = α then (1 - axisGamma α μ) i j else (1 + axisGamma α μ) i j := by
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_sub, sub_mul,
    negativeSpin_one_entry, negativeSpin_gamma_entry]
  by_cases h : μ = α <;> simp only [h, ite_true, ite_false]; ring

private theorem star_axisGamma_entry (α μ : Fin 4) (i j : Fin 4) :
    star (axisGamma α μ j i) = axisGamma α μ i j :=
  congrFun (congrFun (axisGamma_hermitian α μ) i) j

private theorem star_plusGamma_entry (α μ : Fin 4) (i j : Fin 4) :
    star ((1 + axisGamma α μ) j i) = (1 + axisGamma α μ) i j := by
  rw [Matrix.add_apply, Matrix.add_apply, star_add, star_axisGamma_entry]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

private theorem star_minusGamma_entry (α μ : Fin 4) (i j : Fin 4) :
    star ((1 - axisGamma α μ) j i) = (1 - axisGamma α μ) i j := by
  rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, star_axisGamma_entry]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem wilson_reflectHop (α μ : Fin 4) (U : Link4D L → ℂ)
    (x y : Site4D L) (i j : Fin 4) :
    negativeSpinPhase i *
      ((if axisReflectSite α y = shiftSite (axisReflectSite α x) μ then
          U (axisReflectSite α x, μ) * (1 + axisGamma α μ) i j else 0) +
        (if axisReflectSite α x = shiftSite (axisReflectSite α y) μ then
          star (U (axisReflectSite α y, μ)) * (1 - axisGamma α μ) i j else 0)) *
      negativeSpinPhase j =
      star ((if x = shiftSite y μ then
          axisReflectLinks α U (y, μ) * (1 + axisGamma α μ) j i else 0) +
        (if y = shiftSite x μ then
          star (axisReflectLinks α U (x, μ)) * (1 - axisGamma α μ) j i else 0)) := by
  have hs₁ : star (if x = shiftSite y μ then
          axisReflectLinks α U (y, μ) * (1 + axisGamma α μ) j i else 0) =
        if x = shiftSite y μ then
          star (axisReflectLinks α U (y, μ)) * (1 + axisGamma α μ) i j else 0 := by
    by_cases h : x = shiftSite y μ
    · rw [ite_eq_left h, ite_eq_left h, star_mul, star_plusGamma_entry]
      ring
    · simp [h]
  have hs₂ : star (if y = shiftSite x μ then
          star (axisReflectLinks α U (x, μ)) * (1 - axisGamma α μ) j i else 0) =
        if y = shiftSite x μ then
          axisReflectLinks α U (x, μ) * (1 - axisGamma α μ) i j else 0 := by
    by_cases h : y = shiftSite x μ
    · rw [ite_eq_left h, ite_eq_left h, star_mul, star_star, star_minusGamma_entry]
      ring
    · simp [h]
  rw [star_add, hs₁, hs₂]
  by_cases hμ : μ = α
  · subst μ
    simp only [reflect_forward_axis α x y, reflect_forward_axis α y x]
    rw [mul_add, add_mul]
    congr 1
    · by_cases h : x = shiftSite y α
      · rw [ite_eq_left h, ite_eq_left h]
        simp only [axisReflectLinks, axisReflectPartner, ite_true, star_star]
        have hR : axisReflectSite α x = unshiftSite (axisReflectSite α y) α := by
          rw [h, axisReflectSite_shift_axis]
        rw [← hR]
        calc
          _ = U (axisReflectSite α x, α) *
              (negativeSpinPhase i * (1 + axisGamma α α) i j * negativeSpinPhase j) := by ring
          _ = _ := by rw [negativeSpin_plus_entry, ite_eq_left rfl]
      · simp [h]
    · by_cases h : y = shiftSite x α
      · rw [ite_eq_left h, ite_eq_left h]
        simp only [axisReflectLinks, axisReflectPartner, ite_true]
        have hR : axisReflectSite α y = unshiftSite (axisReflectSite α x) α := by
          rw [h, axisReflectSite_shift_axis]
        rw [← hR]
        calc
          _ = star (U (axisReflectSite α y, α)) *
              (negativeSpinPhase i * (1 - axisGamma α α) i j * negativeSpinPhase j) := by ring
          _ = _ := by rw [negativeSpin_minus_entry, ite_eq_left rfl]
      · simp [h]
  · simp only [reflect_forward_other α μ hμ x y, reflect_forward_other α μ hμ y x]
    rw [mul_add, add_mul, add_comm
      (if x = shiftSite y μ then star (axisReflectLinks α U (y, μ)) *
        (1 + axisGamma α μ) i j else 0)]
    congr 1
    · by_cases h : y = shiftSite x μ
      · rw [ite_eq_left h, ite_eq_left h]
        simp only [axisReflectLinks, axisReflectPartner, hμ, ite_false]
        calc
          _ = U (axisReflectSite α x, μ) *
              (negativeSpinPhase i * (1 + axisGamma α μ) i j * negativeSpinPhase j) := by ring
          _ = _ := by rw [negativeSpin_plus_entry, ite_eq_right hμ]
      · simp [h]
    · by_cases h : x = shiftSite y μ
      · rw [ite_eq_left h, ite_eq_left h]
        simp only [axisReflectLinks, axisReflectPartner, hμ, ite_false]
        calc
          _ = star (U (axisReflectSite α y, μ)) *
              (negativeSpinPhase i * (1 - axisGamma α μ) i j * negativeSpinPhase j) := by ring
          _ = _ := by rw [negativeSpin_minus_entry, ite_eq_right hμ]
      · simp [h]

omit [∀ μ, NeZero (L μ)] in
/-- Entrywise exact reflection on the actual Wilson matrix in the
chosen spin basis. -/
theorem wilsonSpinMatrix_reflect_entry (α : Fin 4) (κ : ℝ) (U : Link4D L → ℂ)
    (x y : Site4D L) (i j : Fin 4) :
    negativeSpinPhase i * wilsonSpinMatrix (axisGamma α) κ U
      (axisReflectSite α x,i) (axisReflectSite α y,j) * negativeSpinPhase j =
      star (wilsonSpinMatrix (axisGamma α) κ (axisReflectLinks α U) (y,j) (x,i)) := by
  rw [wilsonSpinMatrix_entry, wilsonSpinMatrix_entry, star_sub, star_mul, star_sum,
    show star (κ : ℂ) = (κ : ℂ) from Complex.conj_ofReal _]
  have hdiag : negativeSpinPhase i *
      (if (axisReflectSite α x,i) = (axisReflectSite α y,j) then (1:ℂ) else 0) *
      negativeSpinPhase j = star (if (y,j) = (x,i) then (1:ℂ) else 0) := by
    by_cases hxy : x = y
    · subst y
      by_cases hij : i = j
      · subst j
        simp [negativeSpinPhase_sq]
      · simp [Prod.ext_iff, hij, Ne.symm hij]
    · have hR : axisReflectSite α x ≠ axisReflectSite α y :=
        fun h ↦ hxy (reflectSite_injective α h)
      simp [Prod.ext_iff, hR, Ne.symm hxy]
  rw [mul_sub, sub_mul]
  rw [hdiag]
  congr 1
  calc
    _ = (κ : ℂ) * (negativeSpinPhase i *
        (∑ μ : Fin 4,
          ((if axisReflectSite α y = shiftSite (axisReflectSite α x) μ then
              U (axisReflectSite α x, μ) * (1 + axisGamma α μ) i j else 0) +
            (if axisReflectSite α x = shiftSite (axisReflectSite α y) μ then
              star (U (axisReflectSite α y, μ)) * (1 - axisGamma α μ) i j else 0))) *
        negativeSpinPhase j) := by ring
    _ = _ := by
      rw [mul_comm _ (κ : ℂ)]
      apply congrArg (fun z : ℂ ↦ (κ : ℂ) * z)
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ ↦ wilson_reflectHop α μ U x y i j

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
