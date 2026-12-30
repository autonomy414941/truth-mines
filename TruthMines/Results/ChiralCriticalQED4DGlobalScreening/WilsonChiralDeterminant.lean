/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FermionMatrixAlgebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Wilson chiral Hermiticity and a nonnegative even-flavor weight

The monomial chiral matrix acts on the four actual spin indices, without
choosing an alternative Euclidean Clifford representation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ}

private def flipSpinFun : Fin 4 → Fin 4 := ![2, 3, 0, 1]

private def flipSpin : Fin 4 ≃ Fin 4 where
  toFun := flipSpinFun
  invFun := flipSpinFun
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def spinPhase : Fin 4 → ℂ := ![-Complex.I, -Complex.I, Complex.I, Complex.I]

private theorem spinPhase_unit (i : Fin 4) : star (spinPhase i) * spinPhase i = 1 := by
  fin_cases i <;> norm_num [spinPhase]

private theorem spin_flip_one (i j : Fin 4) :
    star (spinPhase i) * (1 : Matrix (Fin 4) (Fin 4) ℂ) (flipSpin i) (flipSpin j) *
      spinPhase j = (1 : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  fin_cases i <;> fin_cases j <;> norm_num [flipSpin, flipSpinFun, spinPhase, Matrix.one_apply]

private theorem spin_flip_gamma (μ i j : Fin 4) :
    star (spinPhase i) * euclideanGamma μ (flipSpin i) (flipSpin j) *
      spinPhase j = -euclideanGamma μ i j := by
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [flipSpin, flipSpinFun, spinPhase, euclideanGamma]

private theorem spin_flip_plus (μ i j : Fin 4) :
    star (spinPhase i) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ)
        (flipSpin i) (flipSpin j) * spinPhase j =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) i j := by
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_add, add_mul, spin_flip_one, spin_flip_gamma]
  ring

private theorem spin_flip_minus (μ i j : Fin 4) :
    star (spinPhase i) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ)
        (flipSpin i) (flipSpin j) * spinPhase j =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) i j := by
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_sub, sub_mul, spin_flip_one, spin_flip_gamma]
  ring

private theorem star_spin_plus (μ i j : Fin 4) :
    star (((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) j i) =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) i j := by
  have h : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ)ᴴ =
        (1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, euclideanGamma_conjTranspose]
  exact congrFun (congrFun h i) j

private theorem star_spin_minus (μ i j : Fin 4) :
    star (((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) j i) =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) i j := by
  have h : ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ)ᴴ =
        (1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, euclideanGamma_conjTranspose]
  exact congrFun (congrFun h i) j

private def spinSiteFlip (L : Fin 4 → ℕ) : Site4D L × Fin 4 ≃ Site4D L × Fin 4 :=
  Equiv.prodCongr (Equiv.refl _) flipSpin

/-- Chiral Hermiticity is an actual monomial unitary similarity on the
specified site-spin matrix. -/
private theorem wilsonDiracMatrix_chiralDetEntry [∀ μ, NeZero (L μ)]
    (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) (p q : Site4D L × Fin 4) :
    (wilsonDiracMatrix L κ e₀ A)ᴴ p q =
      star (spinPhase p.2) * wilsonDiracMatrix L κ e₀ A
        (spinSiteFlip L p) (spinSiteFlip L q) * spinPhase q.2 := by
  have hdiag :
      star (if q = p then (1 : ℂ) else 0) =
        star (spinPhase p.2) * (if spinSiteFlip L p = spinSiteFlip L q then (1 : ℂ) else 0) *
          spinPhase q.2 := by
    by_cases h : p = q
    · subst q
      simp only [ite_true, star_one, mul_one]
      exact (spinPhase_unit p.2).symm
    · simp [h, Ne.symm h]
  change star (wilsonDiracMatrix L κ e₀ A q p) = _
  unfold wilsonDiracMatrix
  -- The sum is treated entrywise, leaving the scalar mass term separate.
  have hsum :
      star (∑ μ : Fin 4,
        ((if p.1 = shiftSite q.1 μ then antiperiodicSign q.1 μ *
          linkU1 e₀ A q.1 μ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) q.2 p.2
          else 0) +
         (if q.1 = shiftSite p.1 μ then antiperiodicSign p.1 μ *
          star (linkU1 e₀ A p.1 μ) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) q.2 p.2
          else 0))) =
      star (spinPhase p.2) * (∑ μ : Fin 4,
        ((if q.1 = shiftSite p.1 μ then antiperiodicSign p.1 μ *
          linkU1 e₀ A p.1 μ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ)
            (flipSpin p.2) (flipSpin q.2) else 0) +
         (if p.1 = shiftSite q.1 μ then antiperiodicSign q.1 μ *
          star (linkU1 e₀ A q.1 μ) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ)
            (flipSpin p.2) (flipSpin q.2) else 0))) * spinPhase q.2 := by
    rw [star_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hpos :
        star (if q.1 = shiftSite p.1 μ then antiperiodicSign p.1 μ *
          star (linkU1 e₀ A p.1 μ) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) q.2 p.2
          else 0) =
        star (spinPhase p.2) * (if q.1 = shiftSite p.1 μ then
          antiperiodicSign p.1 μ * linkU1 e₀ A p.1 μ *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) (flipSpin p.2) (flipSpin q.2)
          else 0) * spinPhase q.2 := by
      by_cases h : q.1 = shiftSite p.1 μ
      · simp only [ite_eq_left h, star_mul, star_star, star_spin_minus, antiperiodicSign_star]
        conv_lhs => rw [← spin_flip_plus μ p.2 q.2]
        ring
      · simp [h]
    have hneg :
        star (if p.1 = shiftSite q.1 μ then antiperiodicSign q.1 μ *
          linkU1 e₀ A q.1 μ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) + euclideanGamma μ) q.2 p.2
          else 0) =
        star (spinPhase p.2) * (if p.1 = shiftSite q.1 μ then
          antiperiodicSign q.1 μ * star (linkU1 e₀ A q.1 μ) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) - euclideanGamma μ) (flipSpin p.2) (flipSpin q.2)
          else 0) * spinPhase q.2 := by
      by_cases h : p.1 = shiftSite q.1 μ
      · simp only [ite_eq_left h, star_mul, star_spin_plus, antiperiodicSign_star]
        conv_lhs => rw [← spin_flip_minus μ p.2 q.2]
        ring
      · simp [h]
    rw [star_add, hpos, hneg]
    ring
  -- Keep the two sums as atoms: no expansion in the number of sites.
  have hk : star (κ : ℂ) = κ := Complex.conj_ofReal _
  rw [star_sub, star_mul, hk, hsum, hdiag]
  have hf (r : Site4D L × Fin 4) : (spinSiteFlip L r).1 = r.1 := rfl
  have hg (r : Site4D L × Fin 4) : (spinSiteFlip L r).2 = flipSpin r.2 := rfl
  simp only [hf, hg]
  ring

/-- The determinant of the actual Wilson matrix is real at every
real gauge field and hopping parameter. -/
theorem wilsonDiracMatrix_det_star [∀ μ, NeZero (L μ)]
    (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    star (wilsonDiracMatrix L κ e₀ A).det = (wilsonDiracMatrix L κ e₀ A).det := by
  let D := wilsonDiracMatrix L κ e₀ A
  let u (p : Site4D L × Fin 4) := spinPhase p.2
  have hD : Dᴴ = Matrix.diagonal (fun p ↦ star (u p)) *
      D.submatrix (spinSiteFlip L) (spinSiteFlip L) * Matrix.diagonal u := by
    ext p q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact wilsonDiracMatrix_chiralDetEntry κ e₀ A p q
  change star D.det = D.det
  rw [← Matrix.det_conjTranspose, hD, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, Matrix.det_submatrix_equiv_self]
  calc
    (∏ p, star (u p)) * D.det * (∏ p, u p) =
      D.det * ∏ p, (star (u p) * u p) := by
        rw [Finset.prod_mul_distrib]; ring
    _ = D.det := by
      have hp : (∏ p, star (u p) * u p) = 1 := by
        calc
          _ = ∏ _ : Site4D L × Fin 4, (1 : ℂ) :=
            Finset.prod_congr rfl fun p _ ↦ spinPhase_unit p.2
          _ = 1 := by simp
      rw [hp, mul_one]

theorem wilsonDiracMatrix_det_real [∀ μ, NeZero (L μ)]
    (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    ((wilsonDiracMatrix L κ e₀ A).det.re : ℂ) = (wilsonDiracMatrix L κ e₀ A).det :=
  Complex.conj_eq_iff_re.mp (wilsonDiracMatrix_det_star κ e₀ A)

theorem wilson_det_even_nonneg [∀ μ, NeZero (L μ)]
    (Nf : ℕ) (κ e₀ : ℝ) (A : NoncompactGaugeConfig L) :
    0 ≤ ((wilsonDiracMatrix L κ e₀ A).det ^ (2 * Nf)).re := by
  rw [← wilsonDiracMatrix_det_real κ e₀ A, ← Complex.ofReal_pow, Complex.ofReal_re, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem wilsonBoltzmannWeight_nonneg [∀ μ, NeZero (L μ)]
    (Nf : ℕ) (κ e₀ ξ₀ : ℝ) (A : NoncompactGaugeConfig L) :
    0 ≤ wilsonBoltzmannWeight L (2 * Nf) κ e₀ ξ₀ A :=
  mul_nonneg (Real.exp_pos _).le (wilson_det_even_nonneg Nf κ e₀ A)

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
