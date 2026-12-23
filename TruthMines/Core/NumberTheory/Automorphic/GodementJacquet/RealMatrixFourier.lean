/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealGaussian
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RealGLHaarSymmetry

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import TruthMines.Core.NumberTheory.Arith.Thesis.Psi

/-! # The additive real matrix Gaussian and trace Fourier transform

Use the genuine entrywise self-dual measure and the standard arithmetic
additive character. The singular locus is null, and the matrix Gaussian
has integral one and is fixed by the trace Fourier transform.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Transcendence.Wave
open TruthMines.Core.NumberTheory.Arith.Thesis
open scoped ENNReal Matrix.Norms.Operator FourierTransform

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

local notation "RMat[" n "]" => Matrix (Fin n) (Fin n) ℝ

set_option maxHeartbeats 600000 in
/-- The ordinary entry volume of the singular locus is zero. Translation
along the identity reduces every line section to the roots of a monic
characteristic polynomial. -/
theorem realMatrixMeasure_singular (n : ℕ) :
    realMatrixMeasure n {A | A.det = 0} = 0 := by
  let S : Set (RMat[n]) := {A | A.det = 0}
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  let μ : Measure (RMat[n]) := realMatrixMeasure n
  let : SFinite μ := inferInstanceAs (SFinite (volume : Measure (Fin n → Fin n → ℝ)))
  let : IsAddRightInvariant μ :=
    inferInstanceAs (IsAddRightInvariant (volume : Measure (Fin n → Fin n → ℝ)))
  let F : RMat[n] × ℝ → ℝ≥0∞ := fun z => S.indicator (fun _ => 1) (z.1 + z.2 • 1)
  have hDet : Continuous (fun A : RMat[n] => A.det) := continuous_id.matrix_det
  have hS : MeasurableSet S := (isClosed_singleton.preimage hDet).measurableSet
  have hMap : Continuous (fun z : RMat[n] × ℝ => z.1 + z.2 • (1 : RMat[n])) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hF : Measurable F := by
    change Measurable ((S.indicator (fun _ => (1 : ℝ≥0∞))) ∘
      (fun z : RMat[n] × ℝ => z.1 + z.2 • (1 : RMat[n])))
    exact (measurable_const.indicator hS).comp hMap.measurable
  have hnull (A : RMat[n]) : ∫⁻ t, F (A,t) ∂ν = 0 := by
    let s : Set ℝ := (fun t : ℝ => A + t • (1 : RMat[n])) ⁻¹' S
    have hs : s = {t | (-A).charpoly.IsRoot t} := by
      ext t
      change (A + t • (1 : RMat[n])).det = 0 ↔ (-A).charpoly.eval t = 0
      rw [Matrix.eval_charpoly, sub_neg_eq_add, Matrix.scalar_apply,
        Matrix.smul_one_eq_diagonal, add_comm]
    have hfin : s.Finite := by
      rw [hs]
      exact Polynomial.finite_setOfPred_isRoot (Matrix.charpoly_monic (-A)).ne_zero
    have he : (fun t => F (A,t)) = s.indicator (fun _ => 1) := by
      funext t
      by_cases ht : t ∈ s
      · have ht' : A + t • (1 : RMat[n]) ∈ S := ht
        simp [F, ht, ht']
      · have ht' : A + t • (1 : RMat[n]) ∉ S := ht
        simp [F, ht, ht']
    rw [he, lintegral_indicator hfin.measurableSet, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hfin.measure_zero ν]
  have htrans (t : ℝ) : ∫⁻ A, F (A,t) ∂μ = μ S := by
    change (∫⁻ A, S.indicator (fun _ => (1 : ℝ≥0∞)) (A + t • (1 : RMat[n])) ∂μ) = μ S
    rw [lintegral_add_right_eq_self, lintegral_indicator hS, lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hν : ν univ = 1 := by
    change (volume.restrict (Icc (0 : ℝ) 1)) univ = 1
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    simp
  change μ S = 0
  calc
    μ S = ∫⁻ t, ∫⁻ A, F (A,t) ∂μ ∂ν := by simp [htrans, hν]
    _ = ∫⁻ A, ∫⁻ t, F (A,t) ∂ν ∂μ :=
      (lintegral_lintegral_swap hF.aemeasurable).symm
    _ = 0 := by simp [hnull]

private theorem matrixGaussian_entries {n : ℕ} (A : RMat[n]) :
    matrixGaussian A = ∏ i : Fin n, ∏ j : Fin n, realGaussian (A i j) := by
  rw [matrixGaussian, matrixEnergy, Finset.sum_comm]
  simp only [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, realGaussian, gaussian]

theorem matrixGaussian_integral (n : ℕ) :
    (∫ A : RMat[n], matrixGaussian A ∂realMatrixMeasure n) = 1 := by
  change (∫ A : Fin n → Fin n → ℝ, matrixGaussian (Matrix.of A)) = 1
  simp only [matrixGaussian_entries, Matrix.of_apply]
  rw [integral_fintype_prod_volume_eq_pow (ι := Fin n)
    (fun u : Fin n → ℝ => ∏ j, realGaussian (u j)),
    integral_fintype_prod_volume_eq_pow (ι := Fin n) realGaussian, realGaussian_integral]
  simp

private def scalarGaussianKernel (t x : ℝ) : ℂ := phase (-(x*t)) * realGaussian x

private theorem scalarGaussianKernel_integrable (t : ℝ) : Integrable (scalarGaussianKernel t) volume := by
  have hg : Continuous realGaussian := by unfold realGaussian gaussian; fun_prop
  have harg : Continuous fun x : ℝ => -(x*t) := by fun_prop
  refine realGaussian_integrable.mono ((continuous_phase.comp harg).mul hg).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by simp [scalarGaussianKernel]

private theorem scalarGaussianKernel_integral (t : ℝ) :
    (∫ x : ℝ, scalarGaussianKernel t x) = realGaussian t := by
  have h (x : ℝ) :
      Complex.exp (-(Real.pi : ℂ) * (x : ℂ)^2) = realGaussian x := by
    simp only [realGaussian, gaussian, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_pow]
  have hg : (fun x : ℝ => Complex.exp (-(Real.pi : ℂ) * (1:ℂ) * (x : ℂ)^2)) =
        realGaussian := by funext x; simpa only [mul_one] using h x
  have ht := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by norm_num)) t
  rw [hg, Real.fourier_real_eq_integral_exp_smul] at ht
  have hp (x : ℝ) :
      Complex.exp ((↑(-2 * Real.pi * x * t) : ℂ) * Complex.I) = phase (-(x*t)) := by
    rw [phase_def]
    congr 2
    push_cast
    ring
  simpa only [scalarGaussianKernel, smul_eq_mul, hp, Complex.one_cpow, div_one, one_mul, h] using ht

def matrixGaussianTraceKernel {n : ℕ} (Y X : RMat[n]) : ℂ :=
  phase (-(Matrix.trace (X * Y))) * matrixGaussian X

private theorem matrixGaussianTraceKernel_entries {n : ℕ} (Y X : RMat[n]) :
    matrixGaussianTraceKernel Y X =
      ∏ i : Fin n, ∏ j : Fin n, scalarGaussianKernel (Y j i) (X i j) := by
  have hp :
      phase (-(Matrix.trace (X * Y))) =
        ∏ i : Fin n, ∏ j : Fin n, phase (-(X i j * Y j i)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      ← Finset.sum_neg_distrib, phase_sum]
  rw [matrixGaussianTraceKernel, hp, matrixGaussian_entries, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_distrib).symm

theorem matrixGaussian_traceFourier {n : ℕ} (Y : RMat[n]) :
    Integrable (matrixGaussianTraceKernel Y) (realMatrixMeasure n) ∧
      (∫ X : RMat[n], matrixGaussianTraceKernel Y X ∂realMatrixMeasure n) = matrixGaussian Y := by
  let G (i : Fin n) (u : Fin n → ℝ) := ∏ j : Fin n, scalarGaussianKernel (Y j i) (u j)
  have h (X : Fin n → Fin n → ℝ) :
      matrixGaussianTraceKernel Y (Matrix.of X) = ∏ i, G i (X i) :=
    matrixGaussianTraceKernel_entries Y (Matrix.of X)
  change Integrable (fun X : Fin n → Fin n → ℝ => matrixGaussianTraceKernel Y (Matrix.of X)) volume ∧ _
  simp only [h]
  constructor
  · exact Integrable.fintype_prod_dep (fun i : Fin n =>
      Integrable.fintype_prod (fun j : Fin n => scalarGaussianKernel_integrable (Y j i)))
  · change (∫ X : Fin n → Fin n → ℝ, matrixGaussianTraceKernel Y (Matrix.of X)) = matrixGaussian Y
    simp only [h]
    rw [integral_fintype_prod_volume_eq_prod G]
    have hG (i : Fin n) : (∫ u, G i u) = ∏ j, realGaussian (Y j i) := by
      unfold G
      rw [integral_fintype_prod_volume_eq_prod (fun j => scalarGaussianKernel (Y j i))]
      simp only [scalarGaussianKernel_integral]
    simp only [hG, matrixGaussian_entries]
    exact Finset.prod_comm

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
