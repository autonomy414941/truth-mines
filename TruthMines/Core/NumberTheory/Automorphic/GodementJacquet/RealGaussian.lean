/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.PositiveBorelHaar
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Wave

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The real matrix Gaussian and its upper-entry Mellin product

The actual Frobenius Gaussian is a Schwartz function by an explicit linear
equivalence with Euclidean matrix entries and the existing inner-product
Gaussian. Its bi-orthogonal invariance and upper-entry factorization are
native matrix identities. Entry Lebesgue gives ordinary Gaussians off the
diagonal and the existing real Tate Gaussian integral on the diagonal.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Matrix Set Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Transcendence.Wave
open scoped ENNReal Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

local notation "Mat[" n "]" => Matrix (Fin n) (Fin n) ℝ

/-- Squared Frobenius norm of a rectangular real matrix, in column order. -/
def rectangularEnergy {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ j, ∑ i, (A i j) ^ 2

def matrixEnergy {n : ℕ} (A : Mat[n]) : ℝ := rectangularEnergy A

/-- Complex powers distribute over finite products of nonnegative real factors. -/
theorem finite_real_prod_cpow {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (z : ℂ) :
    (((∏ i, f i) : ℝ) : ℂ)^z = ∏ i, (f i : ℂ)^z := by
  classical
  have h (s : Finset ι) : (((∏ i ∈ s, f i) : ℝ) : ℂ)^z =
      ∏ i ∈ s, (f i : ℂ)^z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi hs =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul]
      rw [Complex.mul_cpow_ofReal_nonneg (hf i) (Finset.prod_nonneg fun j _ => hf j), hs]
  exact h Finset.univ

theorem matrixEnergy_eq_sum_sq {n : ℕ} (A : Mat[n]) :
    matrixEnergy A = ∑ j : Fin n, ∑ i : Fin n, (A i j) ^ 2 := rfl

/-- Left orthogonal invariance uses the column Gram matrix for any number
of columns, including the matrices in rectangular Godement sections. -/
theorem rectangularEnergy_mul_left {n : ℕ} {κ : Type*} [Fintype κ]
    (K : Mat[n]) (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) κ ℝ) :
    rectangularEnergy (K * A) = rectangularEnergy A := by
  have eq : (K * A)ᵀ * (K * A) = Aᵀ * A := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ K A,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hK, Matrix.one_mul]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using
    congrArg (fun B : Matrix κ κ ℝ => B j j) eq

def rectangularGaussian {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℂ :=
  (Real.exp (-Real.pi * rectangularEnergy A) : ℂ)

theorem rectangularGaussian_rows {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    rectangularGaussian A = (Real.exp (-Real.pi * (∑ i, ∑ j, (A i j)^2)) : ℂ) := by
  unfold rectangularGaussian rectangularEnergy
  rw [Finset.sum_comm]

theorem rectangularGaussian_mul_left {n : ℕ} {κ : Type*} [Fintype κ]
    (K : Mat[n]) (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) κ ℝ) :
    rectangularGaussian (K * A) = rectangularGaussian A := by
  unfold rectangularGaussian
  rw [rectangularEnergy_mul_left K hK A]

theorem matrixEnergy_eq_row {n : ℕ} (A : Mat[n]) :
    matrixEnergy A = ∑ i : Fin n, (A * Aᵀ) i i := by
  simp only [matrixEnergy_eq_sum_sq]
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]

theorem matrixEnergy_transpose {n : ℕ} (A : Mat[n]) :
    matrixEnergy Aᵀ = matrixEnergy A := by
  simp only [matrixEnergy_eq_sum_sq]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem matrixEnergy_mul_right_orthogonal {n : ℕ} (A K : Mat[n])
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixEnergy (A * K) = matrixEnergy A := by
  have eq : (A*K) * (A*K)ᵀ = A*Aᵀ := by
    rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc A K Kᵀ,
      (Matrix.mem_orthogonalGroup_iff _ _).1 hK, mul_one]
  simp only [matrixEnergy_eq_row, eq]

theorem matrixEnergy_mul_left_orthogonal {n : ℕ} (K A : Mat[n])
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixEnergy (K * A) = matrixEnergy A := by
  exact rectangularEnergy_mul_left K hK A

def matrixGaussian {n : ℕ} (A : Mat[n]) : ℂ :=
  (Real.exp (-Real.pi * matrixEnergy A) : ℂ)

theorem matrixGaussian_eq_rectangular {n : ℕ} (A : Mat[n]) :
    matrixGaussian A = rectangularGaussian A := rfl

theorem matrixGaussian_continuous (n : ℕ) : Continuous (matrixGaussian (n := n)) := by
  unfold matrixGaussian
  simp only [matrixEnergy_eq_sum_sq]
  have hm (i j : Fin n) : Continuous (fun A : Mat[n] => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact Complex.continuous_ofReal.comp <| Real.continuous_exp.comp <|
    continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun i _ => (hm i j).pow _)

theorem matrixGaussian_mul_right {n : ℕ} (A K : Mat[n])
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixGaussian (A*K) = matrixGaussian A := by
  rw [matrixGaussian, matrixEnergy_mul_right_orthogonal A K hK]
  rfl

theorem matrixGaussian_mul_left {n : ℕ} (K A : Mat[n])
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    matrixGaussian (K*A) = matrixGaussian A := by
  rw [matrixGaussian_eq_rectangular, matrixGaussian_eq_rectangular]
  exact rectangularGaussian_mul_left K hK A

theorem abs_det_of_realOrthogonal {n : ℕ} {K : Mat[n]}
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) : |K.det| = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 hK)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h' := congrArg abs h
  rw [abs_mul, abs_one] at h'
  nlinarith [abs_nonneg K.det]

theorem abs_det_mul_left_realOrthogonal {n : ℕ} (K A : Mat[n])
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    |(K * A).det| = |A.det| := by
  rw [Matrix.det_mul, abs_mul, abs_det_of_realOrthogonal hK, one_mul]

theorem abs_det_mul_right_realOrthogonal {n : ℕ} (A K : Mat[n])
    (hK : K ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    |(A * K).det| = |A.det| := by
  rw [Matrix.det_mul, abs_mul, abs_det_of_realOrthogonal hK, mul_one]

theorem matrixEnergy_upper {n : ℕ} (b : positiveBorel n) :
    matrixEnergy b.val.val =
      ∑ j : Fin n, ∑ i : Fin (j.val + 1), ((upperEntries b).val j i) ^ 2 := by
  classical
  have ht := ((mem_positiveBorel_iff n b.val).1 b.property).1
  simp only [matrixEnergy_eq_sum_sq]
  apply Finset.sum_congr rfl
  intro j _
  let e := columnIndexEmbedding j
  let f : Fin n → ℝ := fun i => (b.val.val i j) ^ 2
  change (∑ i : Fin n, f i) = ∑ i : Fin (j.val + 1), f (e i)
  rw [← Finset.sum_map (f := f), columnIndexEmbedding_map_univ j]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hij : j < i := not_le.mp (fun h => hi (Finset.mem_Iic.mpr h))
  simp [f, ht hij]

theorem matrixGaussian_upper {n : ℕ} (b : positiveBorel n) :
    matrixGaussian b.val.val =
      ∏ j : Fin n, ∏ i : Fin (j.val + 1),
        (Real.exp (-Real.pi * ((upperEntries b).val j i) ^ 2) : ℂ) := by
  unfold matrixGaussian
  rw [matrixEnergy_upper]
  simp_rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]

theorem abs_det_upper {n : ℕ} (b : positiveBorel n) :
    |b.val.val.det| = ∏ j : Fin n, (upperEntries b).val j (Fin.last j.val) := by
  have hb := (mem_positiveBorel_iff n b.val).1 b.property
  rw [Matrix.det_of_isUpperTriangular hb.1, abs_of_pos (Finset.prod_pos fun i _ => hb.2 i)]
  rfl

def realGaussian (x : ℝ) : ℂ := (gaussian x : ℂ)

def realTateGaussian (z : ℂ) (x : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun r => (r : ℂ) ^ (z - 1) * realGaussian r) x

theorem realGaussian_integral : (∫ r : ℝ, realGaussian r) = 1 := by
  rw [show (fun r => realGaussian r) =
    (fun r => (Real.exp (-Real.pi * r ^ 2) : ℂ)) from rfl, integral_complex_ofReal,
    integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one, Complex.ofReal_one]

theorem realGaussian_integrable : Integrable realGaussian volume := by
  by_contra h
  exact one_ne_zero (by simpa [integral_undef h] using realGaussian_integral.symm : (1 : ℂ) = 0)

theorem realTateGaussian_integral {z : ℂ} (hz : 0 < z.re) :
    (∫ r : ℝ, realTateGaussian z r) = Complex.Gammaℝ z / 2 := by
  unfold realTateGaussian
  rw [integral_indicator measurableSet_Ioi, eq_div_iff (by norm_num), mul_comm,
    Complex.Gammaℝ_def, neg_div]
  exact radial_gaussian_mellin Real.pi_pos hz

theorem realTateGaussian_integrable {z : ℂ} (hz : 0 < z.re) :
    Integrable (realTateGaussian z) volume := by
  by_contra h
  have hI := realTateGaussian_integral hz
  rw [integral_undef h] at hI
  exact (div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hz) (by norm_num)) hI.symm

def columnFactor (z : ℂ) {m : ℕ} (i : Fin (m + 1)) : ℝ → ℂ :=
  Fin.lastCases (realTateGaussian z) (fun _ => realGaussian) i

def columnZeta (m : ℕ) (z : ℂ) (x : Fin (m + 1) → ℝ) : ℂ :=
  ∏ i : Fin (m + 1), columnFactor z i (x i)

theorem columnZeta_integrable (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (columnZeta m z) volume := by
  apply Integrable.fintype_prod
  intro i
  induction i using Fin.lastCases with
  | last => simpa [columnFactor] using realTateGaussian_integrable hz
  | cast i => simpa [columnFactor] using realGaussian_integrable

theorem columnZeta_integral (m : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ x : Fin (m + 1) → ℝ, columnZeta m z x) = Complex.Gammaℝ z / 2 := by
  unfold columnZeta
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_castSucc]
  simp [columnFactor, realTateGaussian_integral hz, realGaussian_integral]

/-- The true independent real Gaussian upper-entry product with its
diagonal Mellin weights and positive-diagonal cutoff. -/
def upperCoordinateZeta {n : ℕ} (z : Fin n → ℂ) (U : Columns n) : ℂ :=
  ∏ j : Fin n, columnZeta j.val (z j) (U j)

theorem upperCoordinateZeta_integrable {n : ℕ} {z : Fin n → ℂ} (hz : ∀ j, 0 < (z j).re) :
    Integrable (upperCoordinateZeta z) volume :=
  Integrable.fintype_prod_dep (fun j : Fin n => columnZeta_integrable j.val (hz j))

theorem upperCoordinateZeta_integral {n : ℕ} {z : Fin n → ℂ} (hz : ∀ j, 0 < (z j).re) :
    (∫ U : Columns n, upperCoordinateZeta z U) = ∏ j : Fin n, Complex.Gammaℝ (z j) / 2 := by
  unfold upperCoordinateZeta
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun j _ => columnZeta_integral j.val (hz j)

theorem upperCoordinateZeta_integral_normalized {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ j, 0 < (z j).re) :
    (∫ U : Columns n, upperCoordinateZeta z U
      ∂((2 : ℝ≥0∞) ^ n • (volume : Measure (Columns n)))) =
        ∏ j : Fin n, Complex.Gammaℝ (z j) := by
  rw [integral_smul_measure, upperCoordinateZeta_integral hz, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [← mul_div_assoc, mul_comm ((2 : ℂ) ^ n)]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))

open InnerProductSpace
open scoped SchwartzMap Matrix.Norms.Operator

/-- Identify the real matrix entries linearly with the usual Euclidean
coordinates used by the existing multidimensional Schwartz Gaussian. -/
def realMatrixFrobeniusEquiv (n : ℕ) :
    Mat[n] ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin n × Fin n => A p.1 p.2)
  invFun x := Matrix.of (fun i j => x (i,j))
  left_inv A := by ext i j; rfl
  right_inv x := by ext p; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem realMatrixFrobenius_norm_sq {n : ℕ} (A : Mat[n]) :
    ‖realMatrixFrobeniusEquiv n A‖ ^ 2 = matrixEnergy A := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply]
  change (∑ p : Fin n × Fin n, A p.1 p.2 * A p.1 p.2) = _
  rw [Fintype.sum_prod_type, matrixEnergy_eq_sum_sq, Finset.sum_comm]
  simp only [pow_two]

/-- The matrix Gaussian as a Schwartz function for the operator norm on
real matrices. For Fourier analysis use the equivalent Euclidean coordinates
via the continuous version of the Frobenius linear equivalence above. -/
def realMatrixSchwartzGaussian (n : ℕ) : 𝓢(Mat[n], ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv (𝕜 := ℂ) (F := ℂ)
    (realMatrixFrobeniusEquiv n).toContinuousLinearEquiv
    (TruthMines.Core.NumberTheory.Transcendence.Wave.schwartz
      (EuclideanSpace ℝ (Fin n × Fin n)) Real.pi_pos)

theorem realMatrixSchwartzGaussian_apply {n : ℕ} (A : Mat[n]) :
    realMatrixSchwartzGaussian n A = matrixGaussian A := by
  change (Real.exp (-Real.pi * ‖realMatrixFrobeniusEquiv n A‖ ^ 2) : ℂ) = _
  rw [realMatrixFrobenius_norm_sq]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
