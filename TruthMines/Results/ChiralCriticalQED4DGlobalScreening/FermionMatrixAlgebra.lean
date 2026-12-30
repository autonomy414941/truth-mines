/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.Statement
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Exact finite fermion matrix identities

The spin matrices, link phases and diagonal phase conjugations in the
frozen Wilson and staggered determinants are handled directly.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ}

theorem euclideanGamma_conjTranspose (μ : Fin 4) :
    (euclideanGamma μ)ᴴ = euclideanGamma μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.conjTranspose_apply]

theorem euclideanGamma_square (μ : Fin 4) :
    euclideanGamma μ * euclideanGamma μ = 1 := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

private theorem gamma_anticommute_01 :
    euclideanGamma 0 * euclideanGamma 1 + euclideanGamma 1 * euclideanGamma 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma_anticommute_02 :
    euclideanGamma 0 * euclideanGamma 2 + euclideanGamma 2 * euclideanGamma 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma_anticommute_03 :
    euclideanGamma 0 * euclideanGamma 3 + euclideanGamma 3 * euclideanGamma 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma_anticommute_12 :
    euclideanGamma 1 * euclideanGamma 2 + euclideanGamma 2 * euclideanGamma 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma_anticommute_13 :
    euclideanGamma 1 * euclideanGamma 3 + euclideanGamma 3 * euclideanGamma 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

private theorem gamma_anticommute_23 :
    euclideanGamma 2 * euclideanGamma 3 + euclideanGamma 3 * euclideanGamma 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

theorem euclideanGamma_anticommute (μ ν : Fin 4) (h : μ ≠ ν) :
    euclideanGamma μ * euclideanGamma ν + euclideanGamma ν * euclideanGamma μ = 0 := by
  fin_cases μ <;> fin_cases ν <;> try contradiction
  all_goals first | exact gamma_anticommute_01 | exact gamma_anticommute_02 |
    exact gamma_anticommute_03 | exact gamma_anticommute_12 | exact gamma_anticommute_13 |
    exact gamma_anticommute_23 |
    rw [add_comm]; first | exact gamma_anticommute_01 | exact gamma_anticommute_02 |
      exact gamma_anticommute_03 | exact gamma_anticommute_12 | exact gamma_anticommute_13 |
      exact gamma_anticommute_23

/-- Chiral involution in the actual spin representation of the
specification. It is the product of the four Euclidean gamma matrices. -/
def chiralSpin : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, Complex.I, 0;
     0, 0, 0, Complex.I;
     -Complex.I, 0, 0, 0;
     0, -Complex.I, 0, 0]

theorem chiralSpin_sq : chiralSpin * chiralSpin = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chiralSpin, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem chiralSpin_hermitian : chiralSpinᴴ = chiralSpin := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chiralSpin, Matrix.conjTranspose_apply]

theorem chiralSpin_conjugates_gamma (μ : Fin 4) :
    chiralSpin * euclideanGamma μ * chiralSpin = -euclideanGamma μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [chiralSpin, euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

theorem chiralSpin_eq_gamma_prod :
    chiralSpin = euclideanGamma 0 * euclideanGamma 1 * euclideanGamma 2 * euclideanGamma 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chiralSpin, euclideanGamma, Matrix.mul_apply, Fin.sum_univ_four]

theorem antiperiodicSign_star (x : Site4D L) (μ : Fin 4) :
    star (antiperiodicSign x μ) = antiperiodicSign x μ := by
  unfold antiperiodicSign
  split <;> simp

theorem antiperiodicSign_sq (x : Site4D L) (μ : Fin 4) :
    (antiperiodicSign x μ) ^ 2 = 1 := by
  unfold antiperiodicSign
  split <;> norm_num

theorem linkU1_norm (e₀ : ℝ) (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) :
    ‖linkU1 e₀ A x μ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem linkU1_star_mul (e₀ : ℝ) (A : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) :
    star (linkU1 e₀ A x μ) * linkU1 e₀ A x μ = 1 := by
  change (starRingEnd ℂ) (linkU1 e₀ A x μ) * linkU1 e₀ A x μ = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, linkU1_norm, one_pow]
  norm_num

theorem linkU1_add (e₀ : ℝ) (A B : NoncompactGaugeConfig L) (x : Site4D L) (μ : Fin 4) :
    linkU1 e₀ (A + B) x μ = linkU1 e₀ A x μ * linkU1 e₀ B x μ := by
  unfold linkU1
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Complex.ofReal_add, add_mul]

theorem linkU1_continuous (e₀ : ℝ) (x : Site4D L) (μ : Fin 4) :
    Continuous (fun A : NoncompactGaugeConfig L ↦ linkU1 e₀ A x μ) := by
  unfold linkU1
  fun_prop

/-- Actual site gauge phase in the same convention as the specified
forward link exponential. -/
def siteGaugePhase (e₀ : ℝ) (χ : Site4D L → ℝ) (x : Site4D L) : ℂ :=
  Complex.exp (((e₀ * χ x : ℝ) : ℂ) * Complex.I)

theorem siteGaugePhase_star_mul (e₀ : ℝ) (χ : Site4D L → ℝ) (x : Site4D L) :
    star (siteGaugePhase e₀ χ x) * siteGaugePhase e₀ χ x = 1 := by
  have hn : ‖siteGaugePhase e₀ χ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  change (starRingEnd ℂ) (siteGaugePhase e₀ χ x) * siteGaugePhase e₀ χ x = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn, one_pow]
  norm_num

/-- The phase of a shifted link is related by the two endpoint gauge
phases, with the forward difference from the frozen model. -/
theorem linkU1_add_gradient (e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ)
    (x : Site4D L) (μ : Fin 4) :
    linkU1 e₀ (fun p ↦ A p + fwdDiff p.2 χ p.1) x μ =
      star (siteGaugePhase e₀ χ x) * linkU1 e₀ A x μ * siteGaugePhase e₀ χ (shiftSite x μ) := by
  unfold linkU1 siteGaugePhase fwdDiff
  change _ = (starRingEnd ℂ) (Complex.exp (((e₀ * χ x : ℝ) : ℂ) * Complex.I)) * _ * _
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

theorem linkU1_add_gradient_star (e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ)
    (x : Site4D L) (μ : Fin 4) :
    star (linkU1 e₀ (fun p ↦ A p + fwdDiff p.2 χ p.1) x μ) =
      star (siteGaugePhase e₀ χ (shiftSite x μ)) * star (linkU1 e₀ A x μ) *
        siteGaugePhase e₀ χ x := by
  rw [linkU1_add_gradient, star_mul, star_mul, star_star, mul_assoc]

private theorem forwardGaugeTerm (e₀ : ℝ) (A : NoncompactGaugeConfig L)
    (χ : Site4D L → ℝ) (x y : Site4D L) (μ : Fin 4) (c : ℂ) :
    (if y = shiftSite x μ then antiperiodicSign x μ *
        linkU1 e₀ (fun p ↦ A p + fwdDiff p.2 χ p.1) x μ * c else 0) =
      star (siteGaugePhase e₀ χ x) *
        (if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ * c else 0) *
          siteGaugePhase e₀ χ y := by
  by_cases h : y = shiftSite x μ
  · subst y
    simp only [ite_true, linkU1_add_gradient]
    ring
  · simp [h]

private theorem backwardGaugeTerm (e₀ : ℝ) (A : NoncompactGaugeConfig L)
    (χ : Site4D L → ℝ) (x y : Site4D L) (μ : Fin 4) (c : ℂ) :
    (if x = shiftSite y μ then antiperiodicSign y μ *
        star (linkU1 e₀ (fun p ↦ A p + fwdDiff p.2 χ p.1) y μ) * c else 0) =
      star (siteGaugePhase e₀ χ x) *
        (if x = shiftSite y μ then antiperiodicSign y μ * star (linkU1 e₀ A y μ) * c else 0) *
          siteGaugePhase e₀ χ y := by
  by_cases h : x = shiftSite y μ
  · subst x
    simp only [ite_true, linkU1_add_gradient_star]
    ring
  · simp [h]

private theorem forwardGaugeTerm_plain (e₀ : ℝ) (A : NoncompactGaugeConfig L)
    (χ : Site4D L → ℝ) (x y : Site4D L) (μ : Fin 4) :
    (if y = shiftSite x μ then antiperiodicSign x μ *
        linkU1 e₀ (fun p ↦ A p + fwdDiff p.2 χ p.1) x μ else 0) =
      star (siteGaugePhase e₀ χ x) *
        (if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ else 0) *
          siteGaugePhase e₀ χ y := by
  simpa only [mul_one] using forwardGaugeTerm e₀ A χ x y μ 1

private theorem backwardGaugeTerm_plain (e₀ : ℝ) (A : NoncompactGaugeConfig L)
    (χ : Site4D L → ℝ) (x y : Site4D L) (μ : Fin 4) :
    (if x = shiftSite y μ then antiperiodicSign y μ *
        star (linkU1 e₀ (fun p ↦ A p + fwdDiff p.2 χ p.1) y μ) else 0) =
      star (siteGaugePhase e₀ χ x) *
        (if x = shiftSite y μ then antiperiodicSign y μ * star (linkU1 e₀ A y μ) else 0) *
          siteGaugePhase e₀ χ y := by
  simpa only [mul_one] using backwardGaugeTerm e₀ A χ x y μ 1

/-- Actual site-spin entry covariance of the Wilson matrix under a
periodic real gauge gradient. -/
theorem wilsonDiracMatrix_gauge_entry [∀ μ, NeZero (L μ)]
    (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ)
    (p q : Site4D L × Fin 4) :
    wilsonDiracMatrix L κ e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1) p q =
      star (siteGaugePhase e₀ χ p.1) * wilsonDiracMatrix L κ e₀ A p q *
        siteGaugePhase e₀ χ q.1 := by
  unfold wilsonDiracMatrix
  have hdiag : (if p = q then (1 : ℂ) else 0) =
      star (siteGaugePhase e₀ χ p.1) * (if p = q then (1 : ℂ) else 0) *
        siteGaugePhase e₀ χ q.1 := by
    by_cases h : p = q
    · subst q
      simp only [ite_true, mul_one]
      exact (siteGaugePhase_star_mul e₀ χ p.1).symm
    · simp [h]
  have hsum :
      (∑ μ : Fin 4,
        ((if q.1 = shiftSite p.1 μ then
          antiperiodicSign p.1 μ * linkU1 e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1) p.1 μ *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) p.2 q.2 else 0) +
         (if p.1 = shiftSite q.1 μ then antiperiodicSign q.1 μ *
          star (linkU1 e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1) q.1 μ) *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) p.2 q.2 else 0))) =
      star (siteGaugePhase e₀ χ p.1) * (∑ μ : Fin 4,
        ((if q.1 = shiftSite p.1 μ then
          antiperiodicSign p.1 μ * linkU1 e₀ A p.1 μ *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) p.2 q.2 else 0) +
         (if p.1 = shiftSite q.1 μ then antiperiodicSign q.1 μ *
          star (linkU1 e₀ A q.1 μ) *
            ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) p.2 q.2 else 0))) *
      siteGaugePhase e₀ χ q.1 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [forwardGaugeTerm, backwardGaugeTerm]
    ring
  conv_lhs => rw [hsum, hdiag]
  ring

/-- Actual staggered matrix covariance under periodic real gauge gradients. -/
theorem staggeredDiracMatrix_gauge_entry [∀ μ, NeZero (L μ)]
    (m₀ e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ)
    (x y : Site4D L) :
    staggeredDiracMatrix L m₀ e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1) x y =
      star (siteGaugePhase e₀ χ x) * staggeredDiracMatrix L m₀ e₀ A x y *
        siteGaugePhase e₀ χ y := by
  unfold staggeredDiracMatrix
  have hdiag : (if x = y then (m₀ : ℂ) else 0) =
      star (siteGaugePhase e₀ χ x) * (if x = y then (m₀ : ℂ) else 0) *
        siteGaugePhase e₀ χ y := by
    by_cases h : x = y
    · subst y
      simp only [ite_true]
      rw [show star (siteGaugePhase e₀ χ x) * (m₀ : ℂ) * siteGaugePhase e₀ χ x =
          (m₀ : ℂ) * (star (siteGaugePhase e₀ χ x) * siteGaugePhase e₀ χ x) by ring,
        siteGaugePhase_star_mul, mul_one]
    · simp [h]
  have hsum :
      (∑ μ : Fin 4, (↑(staggeredEta x μ) : ℂ) *
        ((if y = shiftSite x μ then antiperiodicSign x μ *
          linkU1 e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1) x μ else 0) -
         (if x = shiftSite y μ then antiperiodicSign y μ *
          star (linkU1 e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1) y μ) else 0))) =
      star (siteGaugePhase e₀ χ x) *
        (∑ μ : Fin 4, (↑(staggeredEta x μ) : ℂ) *
          ((if y = shiftSite x μ then antiperiodicSign x μ * linkU1 e₀ A x μ else 0) -
           (if x = shiftSite y μ then antiperiodicSign y μ *
             star (linkU1 e₀ A y μ) else 0))) * siteGaugePhase e₀ χ y := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [forwardGaugeTerm_plain, backwardGaugeTerm_plain]
    ring
  conv_lhs => rw [hsum, hdiag]
  ring

/-- Determinants are unchanged by the diagonal gauge conjugation. -/
private theorem det_phase_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (u : ι → ℂ) (hu : ∀ i, star (u i) * u i = 1)
    (hB : ∀ i j, B i j = star (u i) * A i j * u j) : B.det = A.det := by
  have heq : B = Matrix.diagonal (fun i ↦ star (u i)) * A * Matrix.diagonal u := by
    ext i j
    rw [hB, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  calc
    (∏ i, star (u i)) * A.det * (∏ i, u i) =
        A.det * ((∏ i, star (u i)) * (∏ i, u i)) := by ring
    _ = A.det := by
      rw [← Finset.prod_mul_distrib]
      have hp : (∏ i, star (u i) * u i) = 1 := by
        calc
          _ = ∏ _ : ι, (1 : ℂ) := Finset.prod_congr rfl (fun i _ ↦ hu i)
          _ = 1 := by simp
      rw [hp, mul_one]

theorem wilsonDiracMatrix_det_gauge [∀ μ, NeZero (L μ)]
    (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    (wilsonDiracMatrix L κ e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1)).det =
      (wilsonDiracMatrix L κ e₀ A).det :=
  det_phase_conjugate _ _ (fun p ↦ siteGaugePhase e₀ χ p.1)
    (fun p ↦ siteGaugePhase_star_mul e₀ χ p.1) (wilsonDiracMatrix_gauge_entry κ e₀ A χ)

theorem staggeredDiracMatrix_det_gauge [∀ μ, NeZero (L μ)]
    (m₀ e₀ : ℝ) (A : NoncompactGaugeConfig L) (χ : Site4D L → ℝ) :
    (staggeredDiracMatrix L m₀ e₀ (fun e ↦ A e + fwdDiff e.2 χ e.1)).det =
      (staggeredDiracMatrix L m₀ e₀ A).det :=
  det_phase_conjugate _ _ (siteGaugePhase e₀ χ)
    (siteGaugePhase_star_mul e₀ χ) (staggeredDiracMatrix_gauge_entry m₀ e₀ A χ)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
