/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Basis
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Componentwise smoothness of determinants and inverse entries

The field of matrix coefficients may differ from the field of differentiation.
The determinant
uses Mathlib's permutation expansion; for inversion we use the native
smooth inverse of the complete matrix algebra with its operator norm.
-/

@[expose] public section
noncomputable section

open scoped ContDiff Matrix.Norms.Operator

namespace TruthMines.Core.Analysis.MatrixSmoothness

variable {𝕜 𝕂 E ι : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕂]
  [NormedAlgebra 𝕜 𝕂]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [DecidableEq ι]
  {n : ℕ∞ω} {M : E → Matrix ι ι 𝕂} {x : E}

/-- The determinant is smooth wherever all the component functions are. -/
theorem contDiffAt_det (hM : ∀ i j, ContDiffAt 𝕜 n (fun y => M y i j) x) :
    ContDiffAt 𝕜 n (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => hM (σ i) i)

theorem contDiff_det (hM : ∀ i j, ContDiff 𝕜 n (fun y => M y i j)) :
    ContDiff 𝕜 n (fun y => (M y).det) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_det (fun i j => (hM i j).contDiffAt)

private theorem contDiffAt_matrix (hM : ∀ i j, ContDiffAt 𝕜 n (fun y => M y i j) x) :
    ContDiffAt 𝕜 n M x := by
  have he : M = fun y => ∑ i, ∑ j, Matrix.single i j (M y i j) := by
    funext y
    exact Matrix.matrix_eq_sum_single (M y)
  rw [he]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
    (hM i j).smul_const (Matrix.single i j (1 : 𝕂))

variable [CompleteSpace 𝕂]

/-- Smoothness of an actual inverse entry at a point with nonzero determinant.
The only local input is Mathlib's smooth Banach-algebra inversion. -/
theorem contDiffAt_inv_entry (hM : ∀ i j, ContDiffAt 𝕜 n (fun y => M y i j) x)
    (hdet : (M x).det ≠ 0) (i j : ι) :
    ContDiffAt 𝕜 n (fun y => (M y)⁻¹ i j) x := by
  let _ : CompleteSpace (Matrix ι ι 𝕂) := FiniteDimensional.complete 𝕂 (Matrix ι ι 𝕂)
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hInv : ContDiffAt 𝕜 n Ring.inverse (M x) := hu ▸ contDiffAt_ringInverse 𝕜 u
  have hInvM : ContDiffAt 𝕜 n (fun y => (M y)⁻¹) x := by
    simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using
      hInv.comp x (contDiffAt_matrix hM)
  let e : Matrix ι ι 𝕂 →L[𝕜] 𝕂 :=
    ⟨Matrix.entryLinearMap 𝕜 𝕂 i j, (continuous_apply j).comp (continuous_apply i)⟩
  exact e.contDiff.contDiffAt.comp x hInvM

theorem contDiff_inv_entry (hM : ∀ i j, ContDiff 𝕜 n (fun y => M y i j))
    (hdet : ∀ y, (M y).det ≠ 0) (i j : ι) :
    ContDiff 𝕜 n (fun y => (M y)⁻¹ i j) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    contDiffAt_inv_entry (fun a b => (hM a b).contDiffAt) (hdet y) i j

end TruthMines.Core.Analysis.MatrixSmoothness
end
