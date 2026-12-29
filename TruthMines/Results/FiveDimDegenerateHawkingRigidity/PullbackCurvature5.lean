/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-dimensional frame reconstruction and Gaussian-null matrix inverse

The finite-coordinate Riemann and Ricci pullback and dense-chart Ricci-flatness
proofs now live in the shared CoordinateCurvaturePullback module. This file
retains only the specific five-dimensional basis and Gaussian-null block
matrix identities.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped ContDiff Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Five-dimensional frame reconstruction -/

lemma vec5_eq_sum_proj_basis (u : Vec5) :
    u = ∑ μ : Fin 5, proj5CLM μ u • basisVec5 μ := by
  ext ν
  simp [proj5CLM, basisVec5, EuclideanSpace.single, Fin.sum_univ_five]
  fin_cases ν <;> simp

/-! ### 2. Closed-Form `5 × 5` Gaussian-Null Block Matrix Inverse -/

/-- Spatial index inclusion `Fin 3 → Fin 5` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 4`). -/
def spatialIdx5 (a : Fin 3) : Fin 5 :=
  ⟨a.1 + 2, by omega⟩

/-- General `5 × 5` Gaussian-null matrix with `g_{00} = F`, `g_{01} = g_{10} = 1`, `g_{11} = 0`,
`g_{0, a+2} = g_{a+2, 0} = b a`, `g_{1, a+2} = g_{a+2, 1} = 0`, and spatial `3 × 3` block `γ`. -/
def gncBlockMat5 (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ := fun μ ν =>
  match μ, ν with
  | ⟨0, _⟩, ⟨0, _⟩ => F
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨k + 2, hk⟩ => b ⟨k, by omega⟩
  | ⟨k + 2, hk⟩, ⟨0, _⟩ => b ⟨k, by omega⟩
  | ⟨1, _⟩, ⟨_ + 2, _⟩ => 0
  | ⟨_ + 2, _⟩, ⟨1, _⟩ => 0
  | ⟨j + 2, hj⟩, ⟨k + 2, hk⟩ => γ ⟨j, by omega⟩ ⟨k, by omega⟩

/-- Exact closed-form inverse of `gncBlockMat5 F b γ` given `γinv = γ⁻¹`:
`g^{00} = 0`, `g^{01} = g^{10} = 1`, `g^{0, a+2} = 0`, `g^{1, a+2} = -(γ⁻¹ b)_a`,
`g^{11} = -F + bᵀ γ⁻¹ b`, and spatial block `γinv`. -/
def gncBlockInvMat5 (F : ℝ) (b : Fin 3 → ℝ) (γinv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let w : Fin 3 → ℝ := fun a => ∑ c : Fin 3, γinv a c * b c
  let g11 : ℝ := -F + ∑ a : Fin 3, b a * w a
  fun μ ν =>
    match μ, ν with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => g11
    | ⟨0, _⟩, ⟨_ + 2, _⟩ => 0
    | ⟨_ + 2, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨k + 2, hk⟩ => -(∑ c : Fin 3, b c * γinv c ⟨k, by omega⟩)
    | ⟨j + 2, hj⟩, ⟨1, _⟩ => -w ⟨j, by omega⟩
    | ⟨j + 2, hj⟩, ⟨k + 2, hk⟩ => γinv ⟨j, by omega⟩ ⟨k, by omega⟩

theorem gncBlockMat5_mul_inv (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : γ.IsSymm) (hdet : γ.det ≠ 0) :
    gncBlockMat5 F b γ * gncBlockInvMat5 F b γ⁻¹ = 1 := by
  have hmul : γ * γ⁻¹ = 1 := Matrix.mul_nonsing_inv γ (isUnit_iff_ne_zero.mpr hdet)
  have hinvSymm : (γ⁻¹).IsSymm := hSymm.inv
  have hγs : ∀ i j : Fin 3, γ i j = γ j i := fun i j =>
    congr_fun (congr_fun hSymm j) i
  have his : ∀ i j : Fin 3, γ⁻¹ i j = γ⁻¹ j i := fun i j =>
    congr_fun (congr_fun hinvSymm j) i
  have hEntry : ∀ i j : Fin 3,
      γ i 0 * γ⁻¹ 0 j + γ i 1 * γ⁻¹ 1 j + γ i 2 * γ⁻¹ 2 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    have h := congr_fun (congr_fun hmul i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using h
  have h00 : γ 0 0 * γ⁻¹ 0 0 + γ 0 1 * γ⁻¹ 0 1 + γ 0 2 * γ⁻¹ 0 2 = 1 := by
    simpa [his 1 0, his 2 0] using hEntry 0 0
  have h01 : γ 0 0 * γ⁻¹ 0 1 + γ 0 1 * γ⁻¹ 1 1 + γ 0 2 * γ⁻¹ 1 2 = 0 := by
    simpa [his 2 1] using hEntry 0 1
  have h02 : γ 0 0 * γ⁻¹ 0 2 + γ 0 1 * γ⁻¹ 1 2 + γ 0 2 * γ⁻¹ 2 2 = 0 := by
    simpa using hEntry 0 2
  have h10 : γ 0 1 * γ⁻¹ 0 0 + γ 1 1 * γ⁻¹ 0 1 + γ 1 2 * γ⁻¹ 0 2 = 0 := by
    simpa [hγs 1 0, his 1 0, his 2 0] using hEntry 1 0
  have h11 : γ 0 1 * γ⁻¹ 0 1 + γ 1 1 * γ⁻¹ 1 1 + γ 1 2 * γ⁻¹ 1 2 = 1 := by
    simpa [hγs 1 0, his 2 1] using hEntry 1 1
  have h12 : γ 0 1 * γ⁻¹ 0 2 + γ 1 1 * γ⁻¹ 1 2 + γ 1 2 * γ⁻¹ 2 2 = 0 := by
    simpa [hγs 1 0] using hEntry 1 2
  have h20 : γ 0 2 * γ⁻¹ 0 0 + γ 1 2 * γ⁻¹ 0 1 + γ 2 2 * γ⁻¹ 0 2 = 0 := by
    simpa [hγs 2 0, hγs 2 1, his 1 0, his 2 0] using hEntry 2 0
  have h21 : γ 0 2 * γ⁻¹ 0 1 + γ 1 2 * γ⁻¹ 1 1 + γ 2 2 * γ⁻¹ 1 2 = 0 := by
    simpa [hγs 2 0, hγs 2 1, his 2 1] using hEntry 2 1
  have h22 : γ 0 2 * γ⁻¹ 0 2 + γ 1 2 * γ⁻¹ 1 2 + γ 2 2 * γ⁻¹ 2 2 = 1 := by
    simpa [hγs 2 0, hγs 2 1] using hEntry 2 2
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases μ <;> fin_cases ν <;>
    simp only [gncBlockMat5, gncBlockInvMat5, Fin.sum_univ_three, Matrix.one_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ite_true, ite_false, his 1 0, his 2 0, his 2 1, hγs 1 0, hγs 2 0, hγs 2 1]
  all_goals
    first
    | linear_combination -(b 0) * h00 - (b 1) * h01 - (b 2) * h02
    | linear_combination -(b 0) * h10 - (b 1) * h11 - (b 2) * h12
    | linear_combination -(b 0) * h20 - (b 1) * h21 - (b 2) * h22
    | linear_combination h00
    | linear_combination h01
    | linear_combination h02
    | linear_combination h10
    | linear_combination h11
    | linear_combination h12
    | linear_combination h20
    | linear_combination h21
    | linear_combination h22
    | ring

theorem gncBlockMat5_det (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ) :
    (gncBlockMat5 F b γ).det = -γ.det := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_five, gncBlockMat5, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  rw [Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 0) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 1) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 2) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 3) Fin.succ),
      Matrix.det_succ_row_zero (A := (gncBlockMat5 F b γ).submatrix (Fin.succAbove 4) Fin.succ)]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, gncBlockMat5,
    Fin.succAbove, Fin.lt_def, Fin.isValue]
  norm_num

theorem gncBlockMat5_inv_eq (F : ℝ) (b : Fin 3 → ℝ) (γ : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : γ.IsSymm) (hdet : γ.det ≠ 0) :
    (gncBlockMat5 F b γ)⁻¹ = gncBlockInvMat5 F b γ⁻¹ :=
  Matrix.inv_eq_right_inv (gncBlockMat5_mul_inv F b γ hSymm hdet)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
