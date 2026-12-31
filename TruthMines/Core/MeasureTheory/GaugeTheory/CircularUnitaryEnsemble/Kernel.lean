/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Unitary
public import Mathlib.MeasureTheory.Integral.Pi
public import TruthMines.Core.Probability.PointProcess.ProjectionLaw
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The projection kernel and all finite CUE determinant marginals

Rank-one Haar monomial orthogonality yields the genuine Fourier projection
kernel. Its Gram determinant is the squared Weyl denominator at full
rank, nonnegative at every rank, and zero beyond the rank. Deleting one
vertex of each permutation cycle proves the exact marginal recursion
without inverses or noncollision assumptions.

Dyson CUE correlation identity: Forrester–Shen, *Finite size corrections
in the bulk for circular beta ensembles*, Forum of Mathematics, Sigma
(2026) 14:e105, §1.1, equations (1.1)–(1.4).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators Topology ComplexOrder
open Matrix Finset MeasureTheory Filter
open TruthMines.Core
open TruthMines.Core.LinearAlgebra
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open UnitaryWeylIntegration

attribute [local fun_prop] continuous_un1Entry

variable {N k : ℕ}

def kernel (N : ℕ) (z w : UN 1) : ℂ :=
  ∑ m : Fin N, un1Entry z ^ (m:ℕ) * star (un1Entry w ^ (m:ℕ))

theorem continuous_kernel : Continuous (fun p : UN 1 × UN 1 => kernel N p.1 p.2) := by
  unfold kernel
  fun_prop

theorem kernel_self (z : UN 1) : kernel N z z = N := by
  unfold kernel
  simp_rw [complex_mul_star_eq_norm_sq,norm_pow,un1Entry_norm,one_pow]
  simp

def cueFeature (N : ℕ) (i : Fin N) (x : UN 1) : ℂ :=
  un1Entry x ^ i.val

theorem cueFeature_measurable (i : Fin N) : Measurable (cueFeature N i) := by
  apply Continuous.measurable
  unfold cueFeature
  fun_prop

private theorem cueFeature_integrable (i j : Fin N) :
    Integrable (fun x=>cueFeature N i x*star (cueFeature N j x)) (unHaar 1) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold cueFeature
  fun_prop

private theorem cueFeature_orthonormal (i j : Fin N) :
    (∫ x,cueFeature N i x*star (cueFeature N j x) ∂unHaar 1)=if i=j then 1 else 0 := by
  simpa only [cueFeature,star_pow,Fin.ext_iff] using integral_un1Entry_mixed i.val j.val

theorem kernel_reproduce (z w : UN 1) :
    (∫ x, kernel N z x * kernel N x w ∂unHaar 1) = kernel N z w :=
  TruthMines.Core.Probability.ProjectionKernel.featureKernel_reproduce (cueFeature N)
    cueFeature_integrable cueFeature_orthonormal z w

def correlationDeterminant (N : ℕ) (z : FullTorus k) : ℂ := (Matrix.of fun i j => kernel N (z i) (z j)).det

theorem correlationDeterminant_full (z : FullTorus N) : correlationDeterminant N z = fullWeylWeight N z := by
  let V := Matrix.vandermonde fun i => un1Entry (z i)
  have he : (Matrix.of fun i j => kernel N (z i) (z j)) = V * Vᴴ := by
    ext i j
    simp [V,Matrix.mul_apply,Matrix.vandermonde,kernel]
  rw [correlationDeterminant,he,det_mul,det_conjTranspose]
  exact mul_comm _ _

/-- The actual Fourier feature matrix, including rectangular ranks k by N. -/
def features (N : ℕ) (z : FullTorus k) : Matrix (Fin k) (Fin N) ℂ :=
  Matrix.of fun i m => un1Entry (z i) ^ (m:ℕ)

theorem kernel_matrix_eq_gram (z : FullTorus k) :
    (Matrix.of fun i j => kernel N (z i) (z j)) = features N z * (features N z)ᴴ := by
  ext i j
  simp [features,kernel,Matrix.mul_apply]

/-- The determinantal density is real nonnegative in every rank. -/
theorem correlationDeterminant_nonneg (z : FullTorus k) : 0 ≤ correlationDeterminant N z := by
  rw [correlationDeterminant,kernel_matrix_eq_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).det_nonneg

/-- Higher factorial correlations vanish beyond the number of points. -/
theorem correlationDeterminant_zero_of_rank_lt (h : N < k) (z : FullTorus k) : correlationDeterminant N z = 0 := by
  rw [correlationDeterminant,kernel_matrix_eq_gram]
  by_contra hdet
  have hr := Matrix.rank_of_det_ne_zero hdet
  have hb := (Matrix.rank_mul_le_left (features N z) (features N z)ᴴ).trans
      (Matrix.rank_le_card_width (features N z))
  rw [hr,Fintype.card_fin,Fintype.card_fin] at hb
  omega

attribute [local fun_prop] continuous_kernel

open TruthMines.Core.Probability.ProjectionKernel in
theorem correlationDeterminant_integral_step (z : FullTorus k) :
    (∫ x, correlationDeterminant N (Fin.cons (α := fun _ => UN 1) x z) ∂unHaar 1) = ((N:ℂ)-(k:ℂ)) * correlationDeterminant N z := by
  exact integral_step (N:ℂ) (featureKernel_diag_integrable (cueFeature N) cueFeature_integrable)
    (featureKernel_trace (cueFeature N) cueFeature_integrable cueFeature_orthonormal)
    (featureKernel_pair_integrable (cueFeature N) cueFeature_integrable)
    (featureKernel_reproduce (cueFeature N) cueFeature_integrable cueFeature_orthonormal) z

theorem continuous_correlationDeterminant : Continuous (correlationDeterminant N (k:=k)) := by
  unfold correlationDeterminant
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun z : FullTorus k => kernel N (z i) (z j))
  have hi : Continuous (fun z : FullTorus k => z i) := continuous_apply i
  have hj : Continuous (fun z : FullTorus k => z j) := continuous_apply j
  exact (continuous_kernel (N:=N)).comp (hi.prodMk hj)

theorem correlationDeterminant_reindex {l : ℕ} (e : Fin k ≃ Fin l) (z : FullTorus l) :
    correlationDeterminant N (z ∘ e) = correlationDeterminant N z := by
  change (Matrix.submatrix (Matrix.of fun i j => kernel N (z i) (z j)) e e).det =
    (Matrix.of fun i j => kernel N (z i) (z j)).det
  exact Matrix.det_submatrix_equiv_self e _

theorem correlationDeterminant_marginal (m : ℕ) (h : m+k ≤ N) (z : FullTorus k) :
    (∫ x : FullTorus m, correlationDeterminant N (Fin.append x z) ∂fullHaar m) =
      ((N-k).descFactorial m:ℂ) * correlationDeterminant N z :=
  TruthMines.Core.Probability.ProjectionKernel.featureDet_marginal (cueFeature N)
    cueFeature_integrable cueFeature_orthonormal m h z

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
