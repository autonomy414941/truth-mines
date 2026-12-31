/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonReflectionMatrix
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredTwoCutBlocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual Wilson two-cut determinant

The two Wilson chiral projectors select complementary spin labels on
the two sides of each cut. All crossing entries are precisely
diagonal in the common reflected site-spin label, with coefficient
`2κ` or `-2κ` and their actual link phases.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

abbrev HalfSpin (L : Fin 4 → ℕ) (α : Fin 4) (M : ℕ) :=
  PosAxisSite (L := L) α M × Fin 4

/-- The genuine two site-spin halves, using a common positive half
label and the genuine reflection on the opposite half. -/
def halfSpinEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M) :
    HalfSpin L α M ⊕ HalfSpin L α M ≃ Site4D L × Fin 4 :=
  (Equiv.sumProdDistrib (PosAxisSite (L := L) α M) (PosAxisSite (L := L) α M)
    (Fin 4)).symm.trans (Equiv.prodCongr (halfSiteEquiv α M hL hM) (Equiv.refl _))

theorem halfSpinEquiv_inl (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (p : HalfSpin L α M) : halfSpinEquiv α M hL hM (Sum.inl p) = (p.1.1,p.2) := rfl

theorem halfSpinEquiv_inr (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (p : HalfSpin L α M) :
    halfSpinEquiv α M hL hM (Sum.inr p) = (axisReflectSite α p.1.1,p.2) := rfl

/-- Actual positive half of the axis-basis Wilson matrix. -/
def wilsonPositiveBlock (α : Fin 4) (M : ℕ) (κ : ℝ) (U : Link4D L → ℂ) :
    Matrix (HalfSpin L α M) (HalfSpin L α M) ℂ :=
  (wilsonSpinMatrix (axisGamma α) κ U).submatrix
    (fun p ↦ (p.1.1,p.2)) (fun p ↦ (p.1.1,p.2))

/-- The true upper crossing coefficient. -/
def wilsonCrossC (α : Fin 4) (M : ℕ) (κ : ℝ) (U : Link4D L → ℂ)
    (p : HalfSpin L α M) : ℂ :=
  if (p.1.1 α).val = 1 then
    if 2 ≤ p.2.val then (2 * (κ : ℂ)) * star (U (unshiftSite p.1.1 α,α)) else 0
  else if (p.1.1 α).val = M then
    if p.2.val < 2 then -(2 * (κ : ℂ)) * U (p.1.1,α) else 0
  else 0

/-- The true lower crossing coefficient before its conjugation. -/
def wilsonCrossD (α : Fin 4) (M : ℕ) (κ : ℝ) (U : Link4D L → ℂ)
    (p : HalfSpin L α M) : ℂ :=
  if (p.1.1 α).val = 1 then
    if p.2.val < 2 then (2 * (κ : ℂ)) * star (U (unshiftSite p.1.1 α,α)) else 0
  else if (p.1.1 α).val = M then
    if 2 ≤ p.2.val then -(2 * (κ : ℂ)) * U (p.1.1,α) else 0
  else 0

private theorem wilson_upperCross (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (κ : ℝ) (U : Link4D L → ℂ) (x y : PosAxisSite (L := L) α M) (i j : Fin 4) :
    wilsonSpinMatrix (axisGamma α) κ U (x.1,i) (axisReflectSite α y.1,j) *
      negativeSpinPhase j = -(Matrix.diagonal (wilsonCrossC α M κ U) (x,i) (y,j)) := by
  have hneq : x.1 ≠ axisReflectSite α y.1 := fun h ↦
    ((axisReflectSite_pos_iff α M hL hM y.1).mp (h ▸ x.property)) y.property
  have hM1 : M ≠ 1 := by omega
  have h1M : 1 ≠ M := by omega
  rw [wilsonSpinMatrix_entry]
  simp only [Prod.mk.injEq, hneq, false_and, ite_false, zero_sub,
    positive_to_negative_forward_iff α M hL hM x y,
    positive_to_negative_backward_iff α M hL hM x y]
  rw [Finset.sum_eq_single α]
  · by_cases hxy : x = y
    · subst y
      simp only [true_and, and_true, axisGamma_at_axis]
      by_cases hfirst : (x.1 α).val = 1
      · have hsecond : ¬(x.1 α).val = M := by omega
        rw [firstCut_reflect_eq_unshift α x.1 hfirst]
        fin_cases i <;> fin_cases j <;>
          norm_num [hfirst, hsecond, hM1, h1M, euclideanGamma, negativeSpinPhase, wilsonCrossC,
            Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring
      · by_cases hsecond : (x.1 α).val = M
        · fin_cases i <;> fin_cases j <;>
            norm_num [hfirst, hsecond, hM1, h1M, euclideanGamma, negativeSpinPhase, wilsonCrossC,
              Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply] <;> ring
        · simp [hfirst, hsecond, wilsonCrossC, Matrix.diagonal_apply]
    · simp [hxy]
  · intro μ _ hμ
    simp [hμ]
  · simp

private theorem wilson_lowerCross (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (κ : ℝ) (U : Link4D L → ℂ) (x y : PosAxisSite (L := L) α M) (i j : Fin 4) :
    negativeSpinPhase i * wilsonSpinMatrix (axisGamma α) κ U (axisReflectSite α x.1,i) (y.1,j) =
      Matrix.diagonal (fun p ↦ star (wilsonCrossD α M κ U p)) (x,i) (y,j) := by
  have hneq : y.1 ≠ axisReflectSite α x.1 := fun h ↦
    ((axisReflectSite_pos_iff α M hL hM x.1).mp (h ▸ y.property)) x.property
  have hM1 : M ≠ 1 := by omega
  have h1M : 1 ≠ M := by omega
  rw [wilsonSpinMatrix_entry]
  simp only [Prod.mk.injEq, Ne.symm hneq, false_and, ite_false, zero_sub,
    positive_to_negative_forward_iff α M hL hM y x,
    positive_to_negative_backward_iff α M hL hM y x]
  rw [Finset.sum_eq_single α]
  · by_cases hxy : x = y
    · subst y
      simp only [true_and, and_true, axisGamma_at_axis]
      by_cases hfirst : (x.1 α).val = 1
      · have hsecond : ¬(x.1 α).val = M := by omega
        rw [firstCut_reflect_eq_unshift α x.1 hfirst]
        fin_cases i <;> fin_cases j <;>
          norm_num [hfirst, hsecond, hM1, h1M, euclideanGamma, negativeSpinPhase, wilsonCrossD,
            Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, star_mul,
            Complex.conj_ofReal, star_ofNat] <;> simp only [map_ofNat] <;> ring
      · by_cases hsecond : (x.1 α).val = M
        · fin_cases i <;> fin_cases j <;>
            norm_num [hfirst, hsecond, hM1, h1M, euclideanGamma, negativeSpinPhase, wilsonCrossD,
              Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, star_mul,
              Complex.conj_ofReal, star_ofNat] <;> simp only [map_ofNat] <;> ring
        · simp [hfirst, hsecond, wilsonCrossD, Matrix.diagonal_apply]
    · simp [hxy, Ne.symm hxy]
  · intro μ _ hμ
    simp [hμ]
  · simp

private def wilsonHalfPhase (α : Fin 4) (M : ℕ) : HalfSpin L α M ⊕ HalfSpin L α M → ℂ :=
  Sum.elim (fun _ ↦ 1) (fun p ↦ negativeSpinPhase p.2)

omit [∀ μ, NeZero (L μ)] in
private theorem wilsonHalfPhase_unit (α : Fin 4) (M : ℕ) (p : HalfSpin L α M ⊕ HalfSpin L α M) :
    star (wilsonHalfPhase α M p) * wilsonHalfPhase α M p = 1 := by
  cases p with
  | inl x => simp [wilsonHalfPhase]
  | inr x => exact (by rw [negativeSpinPhase_star, negativeSpinPhase_sq] :
      star (negativeSpinPhase x.2) * negativeSpinPhase x.2 = 1)

/-- Actual Wilson determinant as a two-cut block determinant,
including both complementary spin selections. -/
theorem wilsonLinkMatrix_twoCut (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (κ : ℝ) (U : Link4D L → ℂ) :
    (wilsonLinkMatrix κ U).det =
      (Matrix.fromBlocks (wilsonPositiveBlock α M κ U)
        (-Matrix.diagonal (wilsonCrossC α M κ U))
        (Matrix.diagonal (fun p ↦ star (wilsonCrossD α M κ U p)))
        (wilsonPositiveBlock α M κ (axisReflectLinks α U))ᴴ).det := by
  let D := (wilsonSpinMatrix (axisGamma α) κ U).submatrix
    (halfSpinEquiv α M hL hM) (halfSpinEquiv α M hL hM)
  let u := wilsonHalfPhase (L := L) α M
  let B := Matrix.fromBlocks (wilsonPositiveBlock α M κ U)
    (-Matrix.diagonal (wilsonCrossC α M κ U))
    (Matrix.diagonal (fun p ↦ star (wilsonCrossD α M κ U p)))
    (wilsonPositiveBlock α M κ (axisReflectLinks α U))ᴴ
  have hB (p q) : B p q = star (u p) * D p q * u q := by
    cases p with
    | inl x =>
      cases q with
      | inl y => simp [B, D, u, wilsonPositiveBlock, wilsonHalfPhase, halfSpinEquiv_inl]
      | inr y =>
        by_cases he : x = y
        · subst y
          simpa [B, D, u, wilsonHalfPhase, halfSpinEquiv_inl, halfSpinEquiv_inr] using
            (wilson_upperCross α M hL hM κ U x.1 x.1 x.2 x.2).symm
        · simpa [B, D, u, wilsonHalfPhase, halfSpinEquiv_inl, halfSpinEquiv_inr,
            Matrix.diagonal_apply, he] using
            (wilson_upperCross α M hL hM κ U x.1 y.1 x.2 y.2).symm
    | inr x =>
      cases q with
      | inl y =>
        simpa [B, D, u, wilsonHalfPhase, halfSpinEquiv_inl, halfSpinEquiv_inr,
          negativeSpinPhase_star] using
          (wilson_lowerCross α M hL hM κ U x.1 y.1 x.2 y.2).symm
      | inr y =>
        simpa [B, D, u, wilsonPositiveBlock, wilsonHalfPhase, halfSpinEquiv_inr,
          negativeSpinPhase_star, Matrix.conjTranspose_apply] using
          (wilsonSpinMatrix_reflect_entry α κ U x.1.1 y.1.1 x.2 y.2).symm
  have hdet := det_phase_conjugate D B u (wilsonHalfPhase_unit α M) hB
  change (wilsonLinkMatrix κ U).det = B.det
  rw [hdet, ← wilsonSpinMatrix_axis_det α κ U]
  exact (Matrix.det_submatrix_equiv_self (halfSpinEquiv α M hL hM) _).symm

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
