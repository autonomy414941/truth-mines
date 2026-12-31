/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredReflectionMatrix
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TwoCutNeutralTuples
import Mathlib.Tactic.Ring

/-!
# Actual staggered two-cut block determinant

The half-space indices are the genuine site subsets. Its two opposite
off-diagonal blocks are diagonal crossing matrices with coefficients
`+1/2` and `-1/2`; the negative diagonal block is the adjoint of the
reflected positive half matrix.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- A common positive-half label for each of the two actual halves. -/
def halfSiteEquiv (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M) :
    PosAxisSite (L := L) α M ⊕ PosAxisSite (L := L) α M ≃ Site4D L :=
  (Equiv.sumCongr (Equiv.refl _) (axisPosNegEquiv α M hL hM)).trans
    (Equiv.sumCompl (AxisPosSite α M))

theorem halfSiteEquiv_inl (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x : PosAxisSite (L := L) α M) : halfSiteEquiv α M hL hM (Sum.inl x) = x.1 := rfl

theorem halfSiteEquiv_inr (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (x : PosAxisSite (L := L) α M) :
    halfSiteEquiv α M hL hM (Sum.inr x) = axisReflectSite α x.1 := rfl

/-- The actual positive half staggered block. -/
def staggeredPositiveBlock (α : Fin 4) (M : ℕ) (m : ℝ) (U : Link4D L → ℂ) :
    Matrix (PosAxisSite (L := L) α M) (PosAxisSite (L := L) α M) ℂ :=
  (staggeredLinkMatrix m U).submatrix Subtype.val Subtype.val

/-- The upper crossing coefficient at the first cut uses the reverse
link phase and the second cut uses the forward link phase. -/
def staggeredCrossCoefficient (α : Fin 4) (M : ℕ) (U : Link4D L → ℂ)
    (x : PosAxisSite (L := L) α M) : ℂ :=
  if (x.1 α).val = 1 then ((1 / 2 : ℝ) : ℂ) * star (U (unshiftSite x.1 α, α))
  else if (x.1 α).val = M then -((1 / 2 : ℝ) : ℂ) * U (x.1, α)
  else 0

private theorem staggered_upperCross (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (m : ℝ) (U : Link4D L → ℂ) (x y : PosAxisSite (L := L) α M) :
    staggeredLinkMatrix m U x.1 (axisReflectSite α y.1) * (↑(staggeredEta y.1 α) : ℂ) =
      -(Matrix.diagonal (staggeredCrossCoefficient α M U) x y) := by
  have hneq : x.1 ≠ axisReflectSite α y.1 := fun h ↦
    ((axisReflectSite_pos_iff α M hL hM y.1).mp (h ▸ x.property)) y.property
  unfold staggeredLinkMatrix
  simp only [hneq, ite_false, zero_add]
  simp only [positive_to_negative_forward_iff α M hL hM x y,
    positive_to_negative_backward_iff α M hL hM x y]
  rw [Finset.sum_eq_single α]
  · by_cases hxy : x = y
    · subst y
      have hs : (↑(staggeredEta x.1 α) : ℂ) * (↑(staggeredEta x.1 α) : ℂ) = 1 :=
        by exact_mod_cast staggeredEta_sq x.1 α
      simp only [true_and, and_true, ite_true, Matrix.diagonal_apply, staggeredCrossCoefficient]
      by_cases hfirst : (x.1 α).val = 1
      · have hsecond : ¬(x.1 α).val = M := by omega
        simp only [hfirst, show ¬1 = M by omega, ite_true, ite_false, zero_sub]
        rw [firstCut_reflect_eq_unshift α x.1 hfirst]
        calc
          _ = -(((1 / 2 : ℝ) : ℂ) * star (U (unshiftSite x.1 α, α))) *
            ((↑(staggeredEta x.1 α) : ℂ) * (↑(staggeredEta x.1 α) : ℂ)) := by ring
          _ = _ := by rw [hs, mul_one]
      · by_cases hsecond : (x.1 α).val = M
        · simp only [hsecond, show ¬M = 1 by omega, ite_false, ite_true, sub_zero]
          calc
            _ = (((1 / 2 : ℝ) : ℂ) * U (x.1, α)) *
              ((↑(staggeredEta x.1 α) : ℂ) * (↑(staggeredEta x.1 α) : ℂ)) := by ring
            _ = _ := by rw [hs, mul_one]; ring
        · simp [hfirst, hsecond]
    · simp [hxy]
  · intro μ _ hμ
    simp [hμ]
  · simp

omit [∀ μ, NeZero (L μ)] in
/-- Away from the mass diagonal the actual staggered matrix is skew
Hermitian for any complex link values, not merely unit phases. -/
private theorem staggeredLink_offDiagonal_skew (m : ℝ) (U : Link4D L → ℂ)
    {x y : Site4D L} (hxy : x ≠ y) :
    staggeredLinkMatrix m U y x = -star (staggeredLinkMatrix m U x y) := by
  unfold staggeredLinkMatrix
  simp only [hxy, Ne.symm hxy, ite_false, zero_add, star_mul, star_sum]
  rw [show star (((1 / 2 : ℝ) : ℂ)) = _ from Complex.conj_ofReal _, mul_comm,
    ← neg_mul, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hF :
      star (if y = shiftSite x μ then U (x, μ) else 0) =
        if y = shiftSite x μ then star (U (x, μ)) else 0 := by split_ifs <;> simp
  have hB :
      star (if x = shiftSite y μ then star (U (y, μ)) else 0) =
        if x = shiftSite y μ then U (y, μ) else 0 := by split_ifs <;> simp
  rw [star_sub, hF, hB,
    show star (↑(staggeredEta x μ) : ℂ) = _ from Complex.conj_ofReal _]
  have h₁ : (↑(staggeredEta x μ) : ℂ) *
      (if y = shiftSite x μ then star (U (x, μ)) else 0) =
      (↑(staggeredEta y μ) : ℂ) *
      (if y = shiftSite x μ then star (U (x, μ)) else 0) := by
    by_cases h : y = shiftSite x μ <;> simp [h, staggeredEta_shift]
  have h₂ : (↑(staggeredEta x μ) : ℂ) *
      (if x = shiftSite y μ then U (y, μ) else 0) =
      (↑(staggeredEta y μ) : ℂ) *
      (if x = shiftSite y μ then U (y, μ) else 0) := by
    by_cases h : x = shiftSite y μ <;> simp [h, staggeredEta_shift]
  calc
    _ = (↑(staggeredEta y μ) : ℂ) * (if x = shiftSite y μ then U (y, μ) else 0) -
      (↑(staggeredEta y μ) : ℂ) * (if y = shiftSite x μ then star (U (x, μ)) else 0) := by ring
    _ = _ := by rw [← h₁, ← h₂]; ring

private theorem staggered_lowerCross (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M)
    (m : ℝ) (U : Link4D L → ℂ) (x y : PosAxisSite (L := L) α M) :
    (↑(staggeredEta x.1 α) : ℂ) * staggeredLinkMatrix m U (axisReflectSite α x.1) y.1 =
      Matrix.diagonal (fun z ↦ star (staggeredCrossCoefficient α M U z)) x y := by
  have hneq : y.1 ≠ axisReflectSite α x.1 := fun h ↦
    ((axisReflectSite_pos_iff α M hL hM x.1).mp (h ▸ y.property)) x.property
  rw [staggeredLink_offDiagonal_skew m U hneq]
  have h := congrArg star (staggered_upperCross α M hL hM m U y x)
  simp only [star_mul, star_neg, Matrix.diagonal_apply] at h
  rw [show star (↑(staggeredEta x.1 α) : ℂ) = _ from Complex.conj_ofReal _] at h
  rw [mul_neg, h, neg_neg]
  by_cases he : x = y
  · subst y; simp
  · simp [he, Ne.symm he]

private def staggeredHalfPhase (α : Fin 4) (M : ℕ) :
    PosAxisSite (L := L) α M ⊕ PosAxisSite (L := L) α M → ℂ :=
  Sum.elim (fun _ ↦ 1) (fun x ↦ staggeredEta x.1 α)

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredHalfPhase_real (α : Fin 4) (M : ℕ)
    (p : PosAxisSite (L := L) α M ⊕ PosAxisSite (L := L) α M) :
    star (staggeredHalfPhase α M p) = staggeredHalfPhase α M p := by
  cases p <;> simp [staggeredHalfPhase]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredHalfPhase_unit (α : Fin 4) (M : ℕ)
    (p : PosAxisSite (L := L) α M ⊕ PosAxisSite (L := L) α M) :
    star (staggeredHalfPhase α M p) * staggeredHalfPhase α M p = 1 := by
  rw [staggeredHalfPhase_real]
  cases p with
  | inl x => simp [staggeredHalfPhase]
  | inr x =>
    change (↑(staggeredEta x.1 α) : ℂ) * ↑(staggeredEta x.1 α) = 1
    exact_mod_cast staggeredEta_sq x.1 α

/-- Actual staggered matrix determinant as the two diagonal half
blocks and the two opposite signed crossing blocks. -/
theorem staggeredLinkMatrix_twoCut (hEven : ∀ μ, 2 ∣ L μ)
    (α : Fin 4) (M : ℕ) (hL : L α = 2 * M) (hM : 2 ≤ M) (m : ℝ) (U : Link4D L → ℂ) :
    (staggeredLinkMatrix m U).det =
      (Matrix.fromBlocks (staggeredPositiveBlock α M m U)
        (-Matrix.diagonal (staggeredCrossCoefficient α M U))
        (Matrix.diagonal (fun x ↦ star (staggeredCrossCoefficient α M U x)))
        (staggeredPositiveBlock α M m (axisReflectLinks α U))ᴴ).det := by
  let D := (staggeredLinkMatrix m U).submatrix (halfSiteEquiv α M hL hM) (halfSiteEquiv α M hL hM)
  let u := staggeredHalfPhase (L := L) α M
  let B := Matrix.fromBlocks (staggeredPositiveBlock α M m U)
    (-Matrix.diagonal (staggeredCrossCoefficient α M U))
    (Matrix.diagonal (fun x ↦ star (staggeredCrossCoefficient α M U x)))
    (staggeredPositiveBlock α M m (axisReflectLinks α U))ᴴ
  have hB (p q) : B p q = star (u p) * D p q * u q := by
    cases p with
    | inl x =>
      cases q with
      | inl y => simp [B, D, u, staggeredPositiveBlock, staggeredHalfPhase, halfSiteEquiv_inl]
      | inr y =>
        by_cases he : x = y
        · subst y
          simpa [B, D, u, staggeredHalfPhase, halfSiteEquiv_inl, halfSiteEquiv_inr] using
            (staggered_upperCross α M hL hM m U x x).symm
        · simpa [B, D, u, staggeredHalfPhase, halfSiteEquiv_inl, halfSiteEquiv_inr,
            Matrix.diagonal_apply, he] using (staggered_upperCross α M hL hM m U x y).symm
    | inr x =>
      cases q with
      | inl y =>
        simpa [B, D, u, staggeredHalfPhase, halfSiteEquiv_inl, halfSiteEquiv_inr] using
          (staggered_lowerCross α M hL hM m U x y).symm
      | inr y =>
        simpa [B, D, u, staggeredPositiveBlock, staggeredHalfPhase, halfSiteEquiv_inr,
          Matrix.conjTranspose_apply] using (staggeredLinkMatrix_reflect_entry hEven α m U x.1 y.1).symm
  have hdet := det_phase_conjugate D B u (staggeredHalfPhase_unit α M) hB
  change (staggeredLinkMatrix m U).det = B.det
  rw [hdet]
  exact (Matrix.det_submatrix_equiv_self (halfSiteEquiv α M hL hM) _).symm

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
