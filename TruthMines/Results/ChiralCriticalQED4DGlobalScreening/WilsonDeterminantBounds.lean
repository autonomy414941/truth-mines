/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonHoppingNorm
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Singular-value determinant bounds for the actual Wilson matrix

The upper bound is the product of the true nonnegative eigenvalues
of the Gram matrix. For the lower bound in the subcritical range,
the convergent noncommutative geometric series bounds the inverse;
the same Gram determinant estimate applies to this actual inverse.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open TruthMines.Core.MeasureTheory.GaugeTheory

section MatrixBounds

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- The determinant is bounded by the product of the operator
norms on a complete orthonormal basis, via its true Gram spectrum. -/
theorem det_norm_le_operatorNorm_pow (A : Matrix n n ℂ) :
    ‖A.det‖ ≤ ‖A‖ ^ Fintype.card n := by
  let G := Aᴴ*A
  let hG : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let ev := hG.isHermitian.eigenvalues
  have hev (i : n) : 0 ≤ ev i := hG.eigenvalues_nonneg i
  have hevb (i : n) : ev i ≤ ‖A‖*‖A‖ := by
    have h := spectrum.norm_le_norm_of_mem (hG.isHermitian.eigenvalues_mem_spectrum_real i)
    change ‖ev i‖ ≤ ‖Aᴴ*A‖ at h
    rw [Real.norm_eq_abs,abs_of_nonneg (hev i),Matrix.l2_opNorm_conjTranspose_mul_self] at h
    exact h
  have hsq : ‖A.det‖^2 ≤ (‖A‖ ^ Fintype.card n)^2 := by
    calc
      _ = ‖G.det‖ := by
        simp [G,Matrix.det_mul,Matrix.det_conjTranspose,pow_two]
      _ = ∏ i, ev i := by
        rw [hG.isHermitian.det_eq_prod_eigenvalues,norm_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change ‖(ev i : ℂ)‖=ev i
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hev i)]
      _ ≤ ∏ _i : n, (‖A‖*‖A‖) :=
        Finset.prod_le_prod₀ (fun i _ ↦ hev i) (fun i _ ↦ hevb i)
      _ = _ := by simp [mul_pow,pow_two]
  exact (sq_le_sq₀ (norm_nonneg A.det) (pow_nonneg (norm_nonneg A) _)).mp hsq

/-- Lower determinant bound for a contraction perturbation of the
identity. This uses the actual inverse and not a spectral assumption
on a nonnormal matrix. -/
theorem one_sub_det_norm_lower (A : Matrix n n ℂ) (hA : ‖A‖ < 1) :
    (1-‖A‖) ^ Fintype.card n ≤ ‖(1-A).det‖ := by
  let B : Matrix n n ℂ := Ring.inverse (1-A)
  have hB : ‖B‖ ≤ (1-‖A‖)⁻¹ := by
    have h := tsum_geometric_le_of_norm_lt_one A hA
    rw [geom_series_eq_inverse A hA,norm_one,sub_self,zero_add] at h
    exact h
  have hunit : IsUnit (1-A) := isUnit_one_sub_of_norm_lt_one hA
  have hAB : (1-A)*B=1 := Ring.mul_inverse_cancel _ hunit
  have hdet := congrArg Matrix.det hAB
  rw [Matrix.det_mul,Matrix.det_one] at hdet
  have hn : ‖(1-A).det‖*‖B.det‖=1 := by
    simpa only [norm_mul,norm_one] using congrArg norm hdet
  have hBd : ‖B.det‖ ≤ ((1-‖A‖)^Fintype.card n)⁻¹ := by
    rw [← inv_pow]
    exact (det_norm_le_operatorNorm_pow B).trans
      (pow_le_pow_left₀ (norm_nonneg _) hB _)
  have hd : 1 ≤ ‖(1-A).det‖ * ((1-‖A‖)^Fintype.card n)⁻¹ := by
    calc
      1 = ‖(1-A).det‖*‖B.det‖ := hn.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hBd (norm_nonneg _)
  have hp : 0 < (1-‖A‖)^Fintype.card n := pow_pos (sub_pos.mpr hA) _
  rwa [← div_eq_mul_inv,le_div_iff₀ hp,one_mul] at hd

end MatrixBounds

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The all-parameter upper bound of the frozen Wilson matrix for
genuine unitary links. -/
theorem wilsonLinkMatrix_det_norm_upper (κ : ℝ) (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p)*U p=1) :
    ‖(wilsonLinkMatrix κ U).det‖ ≤ (1+8*|κ|)^(4*Fintype.card (Site4D L)) := by
  have h := (det_norm_le_operatorNorm_pow (wilsonLinkMatrix κ U)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (wilsonLinkMatrix_norm_le κ U hU) _)
  simpa [Fintype.card_prod,mul_comm] using h

/-- The sharp subcritical determinant lower bound on each actual
unit-link configuration. -/
theorem wilsonLinkMatrix_det_norm_lower (κ : ℝ) (U : Link4D L → ℂ)
    (hU : ∀ p, star (U p)*U p=1) (hκ : |κ|<1/8) :
    (1-8*|κ|)^(4*Fintype.card (Site4D L)) ≤ ‖(wilsonLinkMatrix κ U).det‖ := by
  let A := (κ : ℂ) • wilsonHopping U
  have hA : ‖A‖ ≤ 8*|κ| := by
    dsimp [A]
    rw [norm_smul,Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (wilsonHopping_norm_le U hU) (abs_nonneg κ)]
  have hAl : ‖A‖<1 := by linarith
  have h := one_sub_det_norm_lower A hAl
  have hd : (1-8*|κ|)^Fintype.card (Site4D L × Fin 4) ≤ (1-‖A‖)^Fintype.card (Site4D L × Fin 4) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hh := hd.trans h
  rw [wilsonLinkMatrix_eq_hopping]
  simpa [A,Fintype.card_prod,mul_comm] using hh

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
