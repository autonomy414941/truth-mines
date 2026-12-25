module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 3D Landau–Coulomb collision matrix and differential identities

For a potential exponent `γ : ℝ` (with physical range `γ ∈ [-3, 1]`, including true Coulomb
interactions `γ = -3`, very soft potentials `γ ∈ (-3, -2)`, moderately soft potentials
`γ ∈ [-2, 0)`, Maxwell molecules `γ = 0`, and hard potentials `γ ∈ (0, 1]`), the 3D Landau
collision matrix is

`a_{ij}(z) = ‖z‖^γ (‖z‖² δ_{ij} - z_i z_j)`.

At `z = 0`, Lean's convention `0^γ = 0` (`γ ≠ 0`) and `0² δ_{ij} - 0 = 0` yields `a(0) = 0`.

## Main results

* `landauMatrix_isSymm`, `landauMatrix_posSemidef`: symmetry and positive semi-definiteness.
* `landauQuadForm_eq_norm`, `landauQuadForm_eq_sum_lt`, `landauQuadForm_eq_half_sum`:
  exact quadratic-form and Lagrange/cross-product identities in `ℝ³`.
* `mem_ker_landauMatrix_iff`, `landauQuadForm_eq_zero_iff`: for `z ≠ 0`, exact kernel `ℝ ∙ z`.
* `landauMatrix_trace`, `landauMatrix_mulVec_eq_proj`, `landauMatrix_smul`,
  `landauQuadForm_linearIsometryEquiv`: trace, orthogonal projection, homogeneity, and `O(3)`
  invariance.
* `hasFDerivAt_landauMatrix_entry`, `sum_partial_landauMatrix`: exact partial derivatives and the
  3D divergence identity `∑_j ∂_j a_{ij}(z) = -2 ‖z‖^γ z_i` for `z ≠ 0`.
* `hasFDerivAt_landauDrift_coord`, `sum_partial_landauDrift`: `∑_i ∂_i b_i(z) = -2 (γ + 3) ‖z‖^γ`
  for `z ≠ 0`, vanishing for Coulomb `γ = -3`.
* `contDiff_landauMatrix_entry_of_nonneg`, `contDiff_landauDrift_coord_of_nonneg`: global `C¹`
  regularity for `γ ∈ [0, 1]`.
* `integrableOn_norm_rpow_ball`: local integrability of `‖z‖^s` on balls in `ℝ³` for `s > -3`,
  yielding local integrability of `a_{ij}` and `b_i` for all `γ ∈ [-3, 1]`.

## References

* L. D. Landau, *Die kinetische Gleichung für den Fall Coulombscher Wechselwirkung*,
  Phys. Z. Sowjetunion 10 (1936), 154–164.
* L. Desvillettes and C. Villani, *On the spatially homogeneous Landau equation for hard
  potentials, Part I*, Comm. Partial Differential Equations 25 (2000), 179–259.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace Matrix ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb

/-- Three-dimensional velocity space with Euclidean inner product and Lebesgue measure. -/
abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The physical interaction-exponent range `γ ∈ [-3, 1]` for the 3D Landau–Coulomb operator. -/
def IsLandauExponent (γ : ℝ) : Prop := γ ∈ Icc (-3 : ℝ) 1

theorem isLandauExponent_coulomb : IsLandauExponent (-3) := by
  simp only [IsLandauExponent, mem_Icc]; norm_num

theorem isLandauExponent_maxwell : IsLandauExponent 0 := by
  simp only [IsLandauExponent, mem_Icc]; norm_num

theorem isLandauExponent_hardOne : IsLandauExponent 1 := by
  simp only [IsLandauExponent, mem_Icc]; norm_num

/-- The 3D Landau collision matrix `a_{ij}(z) = ‖z‖^γ (‖z‖² δ_{ij} - z_i z_j)`. -/
def landauMatrix (γ : ℝ) (z : V3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ‖z‖ ^ γ * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j)

/-- The quadratic form `ξ ↦ ∑_{i, j} a_{ij}(z) ξ_i ξ_j`. -/
def landauQuadForm (γ : ℝ) (z ξ : V3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, landauMatrix γ z i j * ξ i * ξ j

/-- The vector action `ξ ↦ a(z) ξ` in `V3`. -/
def landauMatrixVec (γ : ℝ) (z ξ : V3) : V3 :=
  WithLp.toLp 2 (landauMatrix γ z *ᵥ ξ.ofLp)

/-- The Landau drift vector `b(z) = div a(z) = -2 ‖z‖^γ z`. -/
def landauDrift (γ : ℝ) (z : V3) : V3 :=
  (-2 * ‖z‖ ^ γ) • z

/-! ### Algebraic identities -/

theorem norm_sq_eq_sum (z : V3) : ‖z‖ ^ 2 = ∑ i : Fin 3, z i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq_sum (z ξ : V3) : ⟪z, ξ⟫ = ∑ i : Fin 3, z i * ξ i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem landauMatrix_apply (γ : ℝ) (z : V3) (i j : Fin 3) :
    landauMatrix γ z i j = ‖z‖ ^ γ * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j) := rfl

@[simp]
theorem landauMatrix_zero (γ : ℝ) : landauMatrix γ 0 = 0 := by
  ext i j
  simp [landauMatrix]

@[simp]
theorem landauMatrix_neg (γ : ℝ) (z : V3) : landauMatrix γ (-z) = landauMatrix γ z := by
  ext i j
  simp [landauMatrix]

theorem landauMatrix_isSymm (γ : ℝ) (z : V3) : (landauMatrix γ z).IsSymm := by
  ext i j
  simp [landauMatrix, Matrix.transpose_apply, eq_comm, mul_comm]

theorem landauMatrix_isHermitian (γ : ℝ) (z : V3) : (landauMatrix γ z).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact landauMatrix_isSymm γ z

theorem landauMatrixVec_eq (γ : ℝ) (z ξ : V3) :
    landauMatrixVec γ z ξ = ‖z‖ ^ γ • (‖z‖ ^ 2 • ξ - ⟪z, ξ⟫ • z) := by
  ext i
  change ∑ j : Fin 3, landauMatrix γ z i j * ξ j =
    ‖z‖ ^ γ * (‖z‖ ^ 2 * ξ i - ⟪z, ξ⟫ * z i)
  simp only [landauMatrix_apply, inner_eq_sum, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

theorem landauMatrixVec_zero (γ : ℝ) (ξ : V3) : landauMatrixVec γ 0 ξ = 0 := by
  simp [landauMatrixVec]

theorem landauMatrixVec_self (γ : ℝ) (z : V3) : landauMatrixVec γ z z = 0 := by
  rw [landauMatrixVec_eq, real_inner_self_eq_norm_sq, sub_self, smul_zero]

theorem landauMatrix_mulVec_eq_proj {γ : ℝ} {z : V3} (hz : z ≠ 0) (ξ : V3) :
    landauMatrixVec γ z ξ =
      ‖z‖ ^ (γ + 2) • (ξ - (⟪z, ξ⟫ / ‖z‖ ^ 2) • z) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [landauMatrixVec_eq, Real.rpow_add hzn, Real.rpow_two]
  ext i
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hne : ‖z‖ ^ 2 ≠ 0 := by positivity
  field_simp

theorem landauQuadForm_eq_inner (γ : ℝ) (z ξ : V3) :
    landauQuadForm γ z ξ = ⟪ξ, landauMatrixVec γ z ξ⟫ := by
  rw [landauQuadForm, inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ j : Fin 3, landauMatrix γ z i j * ξ i * ξ j =
    ξ i * ∑ j : Fin 3, landauMatrix γ z i j * ξ j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem landauQuadForm_eq_norm (γ : ℝ) (z ξ : V3) :
    landauQuadForm γ z ξ = ‖z‖ ^ γ * (‖z‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2) := by
  rw [landauQuadForm_eq_inner, landauMatrixVec_eq, real_inner_smul_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm ξ z]
  ring

/-- The antisymmetric cross-product component `z_i ξ_j - z_j ξ_i`. -/
def crossComp (z ξ : V3) (i j : Fin 3) : ℝ := z i * ξ j - z j * ξ i

theorem norm_sq_mul_sub_inner_sq_eq_sum_lt (z ξ : V3) :
    ‖z‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2 =
      crossComp z ξ 0 1 ^ 2 + crossComp z ξ 0 2 ^ 2 + crossComp z ξ 1 2 ^ 2 := by
  simp only [norm_sq_eq_sum, inner_eq_sum, crossComp, Fin.sum_univ_three]
  ring

theorem norm_sq_mul_sub_inner_sq_eq_half_sum (z ξ : V3) :
    ‖z‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2 =
      2⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, crossComp z ξ i j ^ 2 := by
  rw [norm_sq_mul_sub_inner_sq_eq_sum_lt]
  simp only [crossComp, Fin.sum_univ_three]
  ring

theorem landauQuadForm_eq_half_sum (γ : ℝ) (z ξ : V3) :
    landauQuadForm γ z ξ =
      2⁻¹ * ‖z‖ ^ γ * ∑ i : Fin 3, ∑ j : Fin 3, crossComp z ξ i j ^ 2 := by
  rw [landauQuadForm_eq_norm, norm_sq_mul_sub_inner_sq_eq_half_sum]
  ring

theorem landauQuadForm_eq_sum_lt (γ : ℝ) (z ξ : V3) :
    landauQuadForm γ z ξ =
      ‖z‖ ^ γ * (crossComp z ξ 0 1 ^ 2 + crossComp z ξ 0 2 ^ 2 + crossComp z ξ 1 2 ^ 2) := by
  rw [landauQuadForm_eq_norm, norm_sq_mul_sub_inner_sq_eq_sum_lt]

@[simp]
theorem landauQuadForm_zero_left (γ : ℝ) (ξ : V3) : landauQuadForm γ 0 ξ = 0 := by
  simp [landauQuadForm]

@[simp]
theorem landauQuadForm_zero_right (γ : ℝ) (z : V3) : landauQuadForm γ z 0 = 0 := by
  simp [landauQuadForm]

@[simp]
theorem landauQuadForm_neg_left (γ : ℝ) (z ξ : V3) :
    landauQuadForm γ (-z) ξ = landauQuadForm γ z ξ := by
  simp [landauQuadForm]

@[simp]
theorem landauQuadForm_neg_right (γ : ℝ) (z ξ : V3) :
    landauQuadForm γ z (-ξ) = landauQuadForm γ z ξ := by
  simp [landauQuadForm_eq_norm]

theorem norm_sq_mul_sub_inner_sq_nonneg (z ξ : V3) :
    0 ≤ ‖z‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2 := by
  have hcs := abs_real_inner_le_norm z ξ
  have hsq : ⟪z, ξ⟫ ^ 2 ≤ (‖z‖ * ‖ξ‖) ^ 2 := by
    rw [← sq_abs ⟪z, ξ⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  linarith [mul_pow ‖z‖ ‖ξ‖ 2]

theorem landauQuadForm_nonneg (γ : ℝ) (z ξ : V3) : 0 ≤ landauQuadForm γ z ξ := by
  rw [landauQuadForm_eq_norm]
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) γ) (norm_sq_mul_sub_inner_sq_nonneg z ξ)

theorem landauMatrix_posSemidef (γ : ℝ) (z : V3) : (landauMatrix γ z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨landauMatrix_isHermitian γ z, fun x => ?_⟩
  have h : star x ⬝ᵥ (landauMatrix γ z *ᵥ x) = landauQuadForm γ z (WithLp.toLp 2 x) := by
    rw [landauQuadForm]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact landauQuadForm_nonneg γ z _

theorem landauMatrix_trace (γ : ℝ) (z : V3) :
    (landauMatrix γ z).trace = 2 * ‖z‖ ^ γ * ‖z‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, landauMatrix_apply, norm_sq_eq_sum, Fin.sum_univ_three]
  simp only [↓reduceIte, mul_one]
  ring

theorem landauMatrix_trace_of_ne_zero {γ : ℝ} {z : V3} (hz : z ≠ 0) :
    (landauMatrix γ z).trace = 2 * ‖z‖ ^ (γ + 2) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [landauMatrix_trace, mul_assoc, ← Real.rpow_two, ← Real.rpow_add hzn]

theorem landauMatrix_smul {γ t : ℝ} (ht : 0 < t) (z : V3) :
    landauMatrix γ (t • z) = t ^ (γ + 2) • landauMatrix γ z := by
  ext i j
  simp only [landauMatrix_apply, Matrix.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg ht.le, PiLp.smul_apply]
  rw [Real.mul_rpow ht.le (norm_nonneg z), mul_pow, Real.rpow_add ht, Real.rpow_two]
  ring

theorem landauQuadForm_linearIsometryEquiv (γ : ℝ) (O : V3 ≃ₗᵢ[ℝ] V3) (z ξ : V3) :
    landauQuadForm γ (O z) (O ξ) = landauQuadForm γ z ξ := by
  simp only [landauQuadForm_eq_norm, O.norm_map, O.inner_map_map]

theorem norm_sq_mul_sub_inner_sq_eq_zero_iff {z : V3} (hz : z ≠ 0) (ξ : V3) :
    ‖z‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪z, ξ⟫ ^ 2 = 0 ↔ ∃ c : ℝ, ξ = c • z := by
  constructor
  · intro h
    refine ⟨⟪z, ξ⟫ / ‖z‖ ^ 2, ?_⟩
    set w : V3 := ξ - (⟪z, ξ⟫ / ‖z‖ ^ 2) • z with hw
    have hwn : ‖w‖ ^ 2 = 0 := by
      rw [hw, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        real_inner_comm ξ z, mul_pow, sq_abs]
      have hne : ‖z‖ ^ 2 ≠ 0 := by positivity
      field_simp
      rw [real_inner_comm ξ z] at *
      linarith
    have hw0 : w = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hwn)
    exact sub_eq_zero.1 hw0
  · rintro ⟨c, rfl⟩
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq,
      mul_pow, sq_abs]
    ring

theorem landauQuadForm_eq_zero_iff {γ : ℝ} {z : V3} (hz : z ≠ 0) (ξ : V3) :
    landauQuadForm γ z ξ = 0 ↔ ∃ c : ℝ, ξ = c • z := by
  rw [landauQuadForm_eq_norm, mul_eq_zero,
    or_iff_right (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) γ).ne',
    norm_sq_mul_sub_inner_sq_eq_zero_iff hz]

theorem landauMatrixVec_eq_zero_iff {γ : ℝ} {z : V3} (hz : z ≠ 0) (ξ : V3) :
    landauMatrixVec γ z ξ = 0 ↔ ∃ c : ℝ, ξ = c • z := by
  constructor
  · intro h
    refine (landauQuadForm_eq_zero_iff (γ := γ) hz ξ).1 ?_
    rw [landauQuadForm_eq_inner, h, inner_zero_right]
  · rintro ⟨c, rfl⟩
    rw [landauMatrixVec_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      smul_smul, mul_comm c, ← smul_smul, sub_self, smul_zero]

theorem mem_ker_landauMatrix_iff {γ : ℝ} {z : V3} (hz : z ≠ 0) (x : Fin 3 → ℝ) :
    x ∈ LinearMap.ker (landauMatrix γ z).mulVecLin ↔
      WithLp.toLp 2 x ∈ Submodule.span ℝ {z} := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h' : landauMatrixVec γ z (WithLp.toLp 2 x) = 0 := by
      ext i
      exact congrFun h i
    obtain ⟨c, hc⟩ := (landauMatrixVec_eq_zero_iff hz _).1 h'
    exact ⟨c, hc.symm⟩
  · rintro ⟨c, hc⟩
    have h' : landauMatrixVec γ z (WithLp.toLp 2 x) = 0 :=
      (landauMatrixVec_eq_zero_iff hz _).2 ⟨c, hc.symm⟩
    ext i
    exact congrArg (fun v : V3 => v i) h'

theorem landauQuadForm_le (γ : ℝ) (z ξ : V3) :
    landauQuadForm γ z ξ ≤ ‖z‖ ^ (γ + 2) * ‖ξ‖ ^ 2 := by
  by_cases hz : z = 0
  · subst hz
    rw [landauQuadForm_zero_left]
    positivity
  · have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [landauQuadForm_eq_norm, Real.rpow_add hzn, Real.rpow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ⟪z, ξ⟫])
      (Real.rpow_nonneg hzn.le γ)

theorem abs_landauMatrix_le {γ : ℝ} {z : V3} (hz : z ≠ 0) (i j : Fin 3) :
    |landauMatrix γ z i j| ≤ 2 * ‖z‖ ^ (γ + 2) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [landauMatrix_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le γ),
    Real.rpow_add hzn, Real.rpow_two]
  have h1 : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have h2 : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have h3 : |z i * z j| ≤ ‖z‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul h1 h2 (abs_nonneg _) hzn.le
  have h4 : |‖z‖ ^ 2 * (if i = j then (1 : ℝ) else 0) - z i * z j| ≤ 2 * ‖z‖ ^ 2 := by
    refine (abs_sub _ _).trans ?_
    split_ifs <;> simp only [mul_one, mul_zero, abs_zero, zero_add,
      abs_of_nonneg (sq_nonneg ‖z‖)] <;> nlinarith [sq_nonneg ‖z‖]
  calc ‖z‖ ^ γ * |‖z‖ ^ 2 * (if i = j then (1 : ℝ) else 0) - z i * z j|
      ≤ ‖z‖ ^ γ * (2 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hzn.le γ)
    _ = 2 * (‖z‖ ^ γ * ‖z‖ ^ 2) := by ring

theorem abs_landauMatrix_le_all (γ : ℝ) (z : V3) (i j : Fin 3) :
    |landauMatrix γ z i j| ≤ 2 * ‖z‖ ^ (γ + 2) := by
  by_cases hz : z = 0
  · subst hz
    rw [landauMatrix_zero, Matrix.zero_apply, abs_zero]
    positivity
  · exact abs_landauMatrix_le hz i j

theorem norm_landauDrift_of_ne_zero {γ : ℝ} {z : V3} (hz : z ≠ 0) :
    ‖landauDrift γ z‖ = 2 * ‖z‖ ^ (γ + 1) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [landauDrift, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (Real.rpow_nonneg hzn.le γ),
    mul_assoc, Real.rpow_add hzn, Real.rpow_one]

theorem abs_landauDrift_coord_le (γ : ℝ) (z : V3) (i : Fin 3) :
    |landauDrift γ z i| ≤ 2 * ‖z‖ ^ (γ + 1) := by
  by_cases hz : z = 0
  · subst hz
    simp only [landauDrift, smul_zero, PiLp.zero_apply, abs_zero]
    positivity
  · calc |landauDrift γ z i|
        ≤ ‖landauDrift γ z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (landauDrift γ z) i
      _ = 2 * ‖z‖ ^ (γ + 1) := norm_landauDrift_of_ne_zero hz

/-! ### Differential identities and divergence -/

theorem hasFDerivAt_coord (i : Fin 3) (z : V3) :
    HasFDerivAt (fun w : V3 => w i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

theorem hasFDerivAt_norm_sq (z : V3) :
    HasFDerivAt (fun w : V3 => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
  have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
  have heq : (fun t : V3 => ⟪id t, id t⟫) = fun w : V3 => ‖w‖ ^ 2 := by
    ext w; exact real_inner_self_eq_norm_sq w
  rw [heq] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq]
  rw [real_inner_comm v z]
  ring

theorem hasFDerivAt_norm_rpow {γ : ℝ} {z : V3} (hz : z ≠ 0) :
    HasFDerivAt (fun w : V3 => ‖w‖ ^ γ) ((γ * ‖z‖ ^ (γ - 2)) • innerSL ℝ z) z := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : HasFDerivAt (fun w : V3 => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
    hasFDerivAt_norm_sq z
  have h2 : HasDerivAt (fun t : ℝ => t ^ (γ / 2)) ((γ / 2) * (‖z‖ ^ 2) ^ (γ / 2 - 1)) (‖z‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  have hcomp := h2.comp_hasFDerivAt z h1
  convert hcomp using 1
  · ext w
    change ‖w‖ ^ γ = (‖w‖ ^ 2) ^ (γ / 2)
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg w)]
    ring_nf
  · rw [smul_smul, ← Real.rpow_two, ← Real.rpow_mul hzn.le]
    congr 1
    have e : 2 * (γ / 2 - 1) = γ - 2 := by ring
    rw [e]
    ring

/-- Exact Fréchet derivative of the matrix entry `a_{ij}` at `z ≠ 0`. -/
theorem hasFDerivAt_landauMatrix_entry {γ : ℝ} {z : V3} (hz : z ≠ 0) (i j : Fin 3) :
    HasFDerivAt (fun w : V3 => landauMatrix γ w i j)
      (((γ * ‖z‖ ^ (γ - 2)) * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j) +
          ‖z‖ ^ γ * (2 * (if i = j then 1 else 0))) • innerSL ℝ z -
        (‖z‖ ^ γ * z j) • EuclideanSpace.proj (𝕜 := ℝ) i -
        (‖z‖ ^ γ * z i) • EuclideanSpace.proj (𝕜 := ℝ) j) z := by
  have h1 := hasFDerivAt_norm_rpow (γ := γ) hz
  have h2 := ((hasFDerivAt_norm_sq z).mul_const (if i = j then (1 : ℝ) else 0)).sub
    ((hasFDerivAt_coord i z).mul (hasFDerivAt_coord j z))
  have hprod := h1.mul h2
  refine hprod.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply,
    PiLp.proj_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply]
  ring

/-- Partial derivative `∂_k a_{ij}(z)` at `z ≠ 0`. -/
theorem partial_landauMatrix {γ : ℝ} {z : V3} (hz : z ≠ 0) (i j k : Fin 3) :
    fderiv ℝ (fun w : V3 => landauMatrix γ w i j) z (EuclideanSpace.single k 1) =
      γ * ‖z‖ ^ (γ - 2) * z k * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j) +
        ‖z‖ ^ γ * (2 * z k * (if i = j then 1 else 0) -
          (if i = k then 1 else 0) * z j - z i * (if j = k then 1 else 0)) := by
  rw [(hasFDerivAt_landauMatrix_entry hz i j).fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply,
    smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    PiLp.single_apply]
  ring

/-- **Divergence identity** in dimension 3: `∑_j ∂_j a_{ij}(z) = -2 ‖z‖^γ z_i` for `z ≠ 0`. -/
theorem sum_partial_landauMatrix {γ : ℝ} {z : V3} (hz : z ≠ 0) (i : Fin 3) :
    ∑ j : Fin 3, fderiv ℝ (fun w : V3 => landauMatrix γ w i j) z (EuclideanSpace.single j 1) =
      landauDrift γ z i := by
  simp_rw [partial_landauMatrix hz]
  change _ = (-2 * ‖z‖ ^ γ) * z i
  simp only [norm_sq_eq_sum, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- Exact Fréchet derivative of the `i`-th coordinate of the drift `b(z) = -2 ‖z‖^γ z` at `z ≠ 0`. -/
theorem hasFDerivAt_landauDrift_coord {γ : ℝ} {z : V3} (hz : z ≠ 0) (i : Fin 3) :
    HasFDerivAt (fun w : V3 => landauDrift γ w i)
      ((-2 * γ * ‖z‖ ^ (γ - 2) * z i) • innerSL ℝ z +
        (-2 * ‖z‖ ^ γ) • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have h1 := (hasFDerivAt_norm_rpow (γ := γ) hz).const_mul (-2)
  have h2 := hasFDerivAt_coord i z
  have hprod := h1.mul h2
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul]
  ring

theorem partial_landauDrift {γ : ℝ} {z : V3} (hz : z ≠ 0) (i j : Fin 3) :
    fderiv ℝ (fun w : V3 => landauDrift γ w i) z (EuclideanSpace.single j 1) =
      -2 * γ * ‖z‖ ^ (γ - 2) * z i * z j - 2 * ‖z‖ ^ γ * (if i = j then 1 else 0) := by
  rw [(hasFDerivAt_landauDrift_coord hz i).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.single_apply]
  ring

/-- Divergence of the drift in `d = 3`: `∑_i ∂_i b_i(z) = -2 (γ + 3) ‖z‖^γ` for `z ≠ 0`. -/
theorem sum_partial_landauDrift {γ : ℝ} {z : V3} (hz : z ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun w : V3 => landauDrift γ w i) z (EuclideanSpace.single i 1) =
      -2 * (γ + 3) * ‖z‖ ^ γ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  simp_rw [partial_landauDrift hz]
  have hsq : ∑ i : Fin 3, z i * z i = ‖z‖ ^ 2 := by
    rw [norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => (sq (z i)).symm
  simp only [↓reduceIte, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : ∑ i : Fin 3, -2 * γ * ‖z‖ ^ (γ - 2) * z i * z i =
      -2 * γ * ‖z‖ ^ (γ - 2) * ‖z‖ ^ 2 := by
    rw [← hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, mul_assoc (-2 * γ), ← Real.rpow_two, ← Real.rpow_add hzn]
  have e : γ - 2 + 2 = γ := by ring
  rw [e]
  ring

/-- For Coulomb interactions `γ = -3`, the drift `b(z) = -2 ‖z‖⁻³ z` is divergence-free away from
the origin (in the distributional sense, `div b = -8π δ₀`). -/
theorem sum_partial_landauDrift_coulomb {z : V3} (hz : z ≠ 0) :
    ∑ i : Fin 3, fderiv ℝ (fun w : V3 => landauDrift (-3) w i) z (EuclideanSpace.single i 1) = 0 := by
  rw [sum_partial_landauDrift hz]
  ring

/-! ### Global `C¹` regularity for hard potentials `γ ≥ 0` -/

theorem hasFDerivAt_landauMatrix_entry_zero {γ : ℝ} (hγ : 0 ≤ γ) (i j : Fin 3) :
    HasFDerivAt (fun w : V3 => landauMatrix γ w i j) (0 : V3 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, landauMatrix_zero, Matrix.zero_apply, sub_zero, zero_apply]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hpos : 0 < γ + 1 := by linarith
  have ht : Filter.Tendsto (fun w : V3 => 2 * ‖w‖ ^ (γ + 1)) (nhds 0) (nhds 0) := by
    have h0 : Filter.Tendsto (fun w : V3 => ‖w‖) (nhds 0) (nhds 0) :=
      continuous_norm.tendsto' 0 0 norm_zero
    have h1 : Filter.Tendsto (fun t : ℝ => 2 * t ^ (γ + 1)) (nhds 0) (nhds 0) := by
      have := (Real.continuous_rpow_const hpos.le).tendsto' 0 0 (Real.zero_rpow hpos.ne')
      simpa using this.const_mul 2
    exact h1.comp h0
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with w hw
  rw [Real.norm_eq_abs]
  by_cases hw0 : w = 0
  · subst hw0
    simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    calc |landauMatrix γ w i j|
        ≤ 2 * ‖w‖ ^ (γ + 2) := abs_landauMatrix_le hw0 i j
      _ = (2 * ‖w‖ ^ (γ + 1)) * ‖w‖ := by
          rw [show γ + 2 = γ + 1 + 1 by ring, Real.rpow_add hwn, Real.rpow_one]
          ring
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hw.le hwn.le

theorem opNorm_fderiv_landauMatrix_entry_le {γ : ℝ} {z : V3} (hz : z ≠ 0) (i j : Fin 3) :
    ‖fderiv ℝ (fun u : V3 => landauMatrix γ u i j) z‖ ≤ (2 * |γ| + 4) * ‖z‖ ^ (γ + 1) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [(hasFDerivAt_landauMatrix_entry hz i j).fderiv]
  simp only [sub_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply,
    smul_eq_mul, Real.norm_eq_abs]
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hzj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
  have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  have hzv : |⟪z, v⟫| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
  have hΔ : |‖z‖ ^ 2 * (if i = j then (1 : ℝ) else 0) - z i * z j| ≤ 2 * ‖z‖ ^ 2 := by
    refine (abs_sub _ _).trans ?_
    have hij : |z i * z j| ≤ ‖z‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hzi hzj (abs_nonneg _) hzn.le
    split_ifs <;> simp only [mul_one, mul_zero, abs_zero, zero_add,
      abs_of_nonneg (sq_nonneg ‖z‖)] <;> nlinarith [sq_nonneg ‖z‖]
  have hpow1 : ‖z‖ ^ (γ - 2) * ‖z‖ ^ 2 = ‖z‖ ^ γ := by
    rw [← Real.rpow_two, ← Real.rpow_add hzn]; ring_nf
  have hpow2 : ‖z‖ ^ γ * ‖z‖ = ‖z‖ ^ (γ + 1) := by
    rw [Real.rpow_add hzn, Real.rpow_one]
  have t1 : |(γ * ‖z‖ ^ (γ - 2) * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j) +
      ‖z‖ ^ γ * (2 * (if i = j then 1 else 0))) * ⟪z, v⟫| ≤
      (2 * |γ| + 2) * ‖z‖ ^ (γ + 1) * ‖v‖ := by
    rw [abs_mul]
    have ha : |γ * ‖z‖ ^ (γ - 2) * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j) +
        ‖z‖ ^ γ * (2 * (if i = j then 1 else 0))| ≤ (2 * |γ| + 2) * ‖z‖ ^ γ := by
      refine (abs_add_le _ _).trans ?_
      have h1a : |γ * ‖z‖ ^ (γ - 2) * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j)| ≤
          2 * |γ| * ‖z‖ ^ γ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
        calc |γ| * ‖z‖ ^ (γ - 2) * |‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j|
            ≤ |γ| * ‖z‖ ^ (γ - 2) * (2 * ‖z‖ ^ 2) := by gcongr
          _ = 2 * |γ| * (‖z‖ ^ (γ - 2) * ‖z‖ ^ 2) := by ring
          _ = 2 * |γ| * ‖z‖ ^ γ := by rw [hpow1]
      have h1b : |‖z‖ ^ γ * (2 * (if i = j then 1 else 0))| ≤ 2 * ‖z‖ ^ γ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hδ : |if i = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        calc ‖z‖ ^ γ * (2 * |if i = j then (1 : ℝ) else 0|)
            ≤ ‖z‖ ^ γ * (2 * 1) := by gcongr
          _ = 2 * ‖z‖ ^ γ := by ring
      linarith
    calc _ ≤ (2 * |γ| + 2) * ‖z‖ ^ γ * (‖z‖ * ‖v‖) := by gcongr
      _ = (2 * |γ| + 2) * (‖z‖ ^ γ * ‖z‖) * ‖v‖ := by ring
      _ = (2 * |γ| + 2) * ‖z‖ ^ (γ + 1) * ‖v‖ := by rw [hpow2]
  have t2 : |‖z‖ ^ γ * z j * v i| ≤ ‖z‖ ^ (γ + 1) * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
    calc ‖z‖ ^ γ * |z j| * |v i| ≤ ‖z‖ ^ γ * ‖z‖ * ‖v‖ := by gcongr
      _ = ‖z‖ ^ (γ + 1) * ‖v‖ := by rw [hpow2]
  have t3 : |‖z‖ ^ γ * z i * v j| ≤ ‖z‖ ^ (γ + 1) * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
    calc ‖z‖ ^ γ * |z i| * |v j| ≤ ‖z‖ ^ γ * ‖z‖ * ‖v‖ := by gcongr
      _ = ‖z‖ ^ (γ + 1) * ‖v‖ := by rw [hpow2]
  calc _ ≤ |((γ * ‖z‖ ^ (γ - 2) * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j) +
        ‖z‖ ^ γ * (2 * (if i = j then 1 else 0))) * ⟪z, v⟫) - ‖z‖ ^ γ * z j * v i| +
        |‖z‖ ^ γ * z i * v j| := abs_sub _ _
    _ ≤ ((2 * |γ| + 2) * ‖z‖ ^ (γ + 1) * ‖v‖ + ‖z‖ ^ (γ + 1) * ‖v‖) +
        ‖z‖ ^ (γ + 1) * ‖v‖ := by gcongr; exact (abs_sub _ _).trans (by gcongr)
    _ = (2 * |γ| + 4) * ‖z‖ ^ (γ + 1) * ‖v‖ := by ring

theorem contDiff_landauMatrix_entry_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (i j : Fin 3) :
    ContDiff ℝ 1 (fun w : V3 => landauMatrix γ w i j) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w => ?_, ?_⟩
  · by_cases hw : w = 0
    · subst hw; exact (hasFDerivAt_landauMatrix_entry_zero hγ i j).differentiableAt
    · exact (hasFDerivAt_landauMatrix_entry hw i j).differentiableAt
  · refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw
      rw [ContinuousAt, (hasFDerivAt_landauMatrix_entry_zero hγ i j).fderiv]
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have hpos : 0 < γ + 1 := by linarith
      have ht : Filter.Tendsto (fun z : V3 => (2 * |γ| + 4) * ‖z‖ ^ (γ + 1)) (nhds 0) (nhds 0) := by
        have h0 : Filter.Tendsto (fun z : V3 => ‖z‖) (nhds 0) (nhds 0) :=
          continuous_norm.tendsto' 0 0 norm_zero
        have h1 : Filter.Tendsto (fun t : ℝ => (2 * |γ| + 4) * t ^ (γ + 1)) (nhds 0) (nhds 0) := by
          have := (Real.continuous_rpow_const hpos.le).tendsto' 0 0 (Real.zero_rpow hpos.ne')
          simpa using this.const_mul (2 * |γ| + 4)
        exact h1.comp h0
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with z hz
      rw [dist_zero_right]
      by_cases hz0 : z = 0
      · subst hz0
        rw [(hasFDerivAt_landauMatrix_entry_zero hγ i j).fderiv, norm_zero]
        exact hε
      · exact (opNorm_fderiv_landauMatrix_entry_le hz0 i j).trans_lt hz
    · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      have h1 : ContinuousAt (fun z : V3 => ‖z‖ ^ (γ - 2)) w :=
        (continuousAt_id.rpow_const (Or.inl hwn)).comp continuous_norm.continuousAt
      have h2 : ContinuousAt (fun z : V3 => ‖z‖ ^ γ) w :=
        (continuousAt_id.rpow_const (Or.inl hwn)).comp continuous_norm.continuousAt
      have h3 : ContinuousAt (fun z : V3 => innerSL ℝ z) w :=
        (innerSL ℝ (E := V3)).continuous.continuousAt
      have h4 : ContinuousAt (fun z : V3 => z i) w := (EuclideanSpace.proj i).continuous.continuousAt
      have h5 : ContinuousAt (fun z : V3 => z j) w := (EuclideanSpace.proj j).continuous.continuousAt
      have hcont : ContinuousAt (fun z : V3 =>
          ((γ * ‖z‖ ^ (γ - 2)) * (‖z‖ ^ 2 * (if i = j then 1 else 0) - z i * z j) +
            ‖z‖ ^ γ * (2 * (if i = j then 1 else 0))) • innerSL ℝ z -
          (‖z‖ ^ γ * z j) • EuclideanSpace.proj i -
          (‖z‖ ^ γ * z i) • EuclideanSpace.proj j) w :=
        (((((continuousAt_const.mul h1).mul
            ((continuous_norm.continuousAt.pow 2).mul continuousAt_const |>.sub (h4.mul h5))).add
          (h2.mul continuousAt_const)).smul h3).sub
          ((h2.mul h5).smul continuousAt_const)).sub
          ((h2.mul h4).smul continuousAt_const)
      refine hcont.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hw] with z hz
      exact (hasFDerivAt_landauMatrix_entry hz i j).fderiv.symm

theorem hasFDerivAt_landauDrift_coord_zero {γ : ℝ} (hγ : 0 < γ) (i : Fin 3) :
    HasFDerivAt (fun w : V3 => landauDrift γ w i) (0 : V3 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, landauDrift, smul_zero, PiLp.zero_apply, sub_zero, zero_apply]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have ht : Filter.Tendsto (fun w : V3 => 2 * ‖w‖ ^ γ) (nhds 0) (nhds 0) := by
    have h0 : Filter.Tendsto (fun w : V3 => ‖w‖) (nhds 0) (nhds 0) :=
      continuous_norm.tendsto' 0 0 norm_zero
    have h1 : Filter.Tendsto (fun t : ℝ => 2 * t ^ γ) (nhds 0) (nhds 0) := by
      have := (Real.continuous_rpow_const hγ.le).tendsto' 0 0 (Real.zero_rpow hγ.ne')
      simpa using this.const_mul 2
    exact h1.comp h0
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with w hw
  rw [Real.norm_eq_abs]
  by_cases hw0 : w = 0
  · subst hw0
    simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    calc |landauDrift γ w i|
        ≤ 2 * ‖w‖ ^ (γ + 1) := abs_landauDrift_coord_le γ w i
      _ = (2 * ‖w‖ ^ γ) * ‖w‖ := by
          rw [Real.rpow_add hwn, Real.rpow_one]; ring
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hw.le hwn.le

theorem opNorm_fderiv_landauDrift_coord_le {γ : ℝ} {z : V3} (hz : z ≠ 0) (i : Fin 3) :
    ‖fderiv ℝ (fun u : V3 => landauDrift γ u i) z‖ ≤ (2 * |γ| + 2) * ‖z‖ ^ γ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [(hasFDerivAt_landauDrift_coord hz i).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply,
    smul_eq_mul, Real.norm_eq_abs]
  have hzi : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hzv : |⟪z, v⟫| ≤ ‖z‖ * ‖v‖ := abs_real_inner_le_norm z v
  have hpow : ‖z‖ ^ (γ - 2) * ‖z‖ * ‖z‖ = ‖z‖ ^ γ := by
    rw [mul_assoc, ← sq, ← Real.rpow_two, ← Real.rpow_add hzn]; ring_nf
  have t1 : |(-2 * γ * ‖z‖ ^ (γ - 2) * z i) * ⟪z, v⟫| ≤ 2 * |γ| * ‖z‖ ^ γ * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
    calc 2 * |γ| * ‖z‖ ^ (γ - 2) * |z i| * |⟪z, v⟫|
        ≤ 2 * |γ| * ‖z‖ ^ (γ - 2) * ‖z‖ * (‖z‖ * ‖v‖) := by gcongr
      _ = 2 * |γ| * (‖z‖ ^ (γ - 2) * ‖z‖ * ‖z‖) * ‖v‖ := by ring
      _ = 2 * |γ| * ‖z‖ ^ γ * ‖v‖ := by rw [hpow]
  have t2 : |-2 * ‖z‖ ^ γ * v i| ≤ 2 * ‖z‖ ^ γ * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
    gcongr
  calc _ ≤ |(-2 * γ * ‖z‖ ^ (γ - 2) * z i) * ⟪z, v⟫| + |-2 * ‖z‖ ^ γ * v i| := abs_add_le _ _
    _ ≤ 2 * |γ| * ‖z‖ ^ γ * ‖v‖ + 2 * ‖z‖ ^ γ * ‖v‖ := add_le_add t1 t2
    _ = (2 * |γ| + 2) * ‖z‖ ^ γ * ‖v‖ := by ring

theorem contDiff_landauDrift_coord_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (i : Fin 3) :
    ContDiff ℝ 1 (fun w : V3 => landauDrift γ w i) := by
  rcases eq_or_lt_of_le hγ with rfl | hpos
  · have heq : (fun w : V3 => landauDrift 0 w i) = fun w : V3 => (-2 : ℝ) * w i := by
      ext w; simp [landauDrift]
    rw [heq]
    exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hw : w = 0
      · subst hw; exact (hasFDerivAt_landauDrift_coord_zero hpos i).differentiableAt
      · exact (hasFDerivAt_landauDrift_coord hw i).differentiableAt
    · refine continuous_iff_continuousAt.2 fun w => ?_
      by_cases hw : w = 0
      · subst hw
        rw [ContinuousAt, (hasFDerivAt_landauDrift_coord_zero hpos i).fderiv]
        refine Metric.tendsto_nhds.2 fun ε hε => ?_
        have ht : Filter.Tendsto (fun z : V3 => (2 * |γ| + 2) * ‖z‖ ^ γ) (nhds 0) (nhds 0) := by
          have h0 : Filter.Tendsto (fun z : V3 => ‖z‖) (nhds 0) (nhds 0) :=
            continuous_norm.tendsto' 0 0 norm_zero
          have h1 : Filter.Tendsto (fun t : ℝ => (2 * |γ| + 2) * t ^ γ) (nhds 0) (nhds 0) := by
            have := (Real.continuous_rpow_const hpos.le).tendsto' 0 0 (Real.zero_rpow hpos.ne')
            simpa using this.const_mul (2 * |γ| + 2)
          exact h1.comp h0
        filter_upwards [ht.eventually (gt_mem_nhds hε)] with z hz
        rw [dist_zero_right]
        by_cases hz0 : z = 0
        · subst hz0
          rw [(hasFDerivAt_landauDrift_coord_zero hpos i).fderiv, norm_zero]
          exact hε
        · exact (opNorm_fderiv_landauDrift_coord_le hz0 i).trans_lt hz
      · have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
        have h1 : ContinuousAt (fun z : V3 => ‖z‖ ^ (γ - 2)) w :=
          (continuousAt_id.rpow_const (Or.inl hwn)).comp continuous_norm.continuousAt
        have h2 : ContinuousAt (fun z : V3 => ‖z‖ ^ γ) w :=
          (continuousAt_id.rpow_const (Or.inl hwn)).comp continuous_norm.continuousAt
        have h3 : ContinuousAt (fun z : V3 => innerSL ℝ z) w :=
          (innerSL ℝ (E := V3)).continuous.continuousAt
        have h4 : ContinuousAt (fun z : V3 => z i) w :=
          (EuclideanSpace.proj i).continuous.continuousAt
        have hcont : ContinuousAt (fun z : V3 =>
            (-2 * γ * ‖z‖ ^ (γ - 2) * z i) • innerSL ℝ z +
              (-2 * ‖z‖ ^ γ) • EuclideanSpace.proj i) w :=
          (((continuousAt_const.mul h1).mul h4).smul h3).add
            ((continuousAt_const.mul h2).smul continuousAt_const)
        refine hcont.congr ?_
        filter_upwards [isOpen_ne.mem_nhds hw] with z hz
        exact (hasFDerivAt_landauDrift_coord hz i).fderiv.symm

/-! ### Local integrability in `ℝ³` -/

/-- `‖z‖^s` is integrable on every ball in `ℝ³` whenever `s > -3`. -/
theorem integrableOn_norm_rpow_ball {s : ℝ} (hs : -3 < s) (R : ℝ) :
    IntegrableOn (fun z : V3 => ‖z‖ ^ s) (ball (0 : V3) R) volume := by
  by_cases hR : R ≤ 0
  · rw [ball_eq_empty.2 hR]
    exact integrableOn_empty
  push Not at hR
  have hmeas : AEStronglyMeasurable (fun z : V3 => ‖z‖ ^ s) (volume.restrict (ball 0 R)) :=
    (by fun_prop : Measurable fun z : V3 => ‖z‖ ^ s).aestronglyMeasurable
  by_cases hs0 : 0 ≤ s
  · refine IntegrableOn.of_bound (measure_ball_lt_top) hmeas (R ^ s) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) s)]
    exact Real.rpow_le_rpow (norm_nonneg z) hz.le hs0
  push Not at hs0
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg z) s)]
  let S : ℕ → Set V3 := fun k => ball (0 : V3) (R / 2 ^ k) \ ball (0 : V3) (R / 2 ^ (k + 1))
  have hcover : ball (0 : V3) R \ {(0 : V3)} ⊆ ⋃ k : ℕ, S k := by
    intro z ⟨hzR, hz0⟩
    rw [mem_ball_zero_iff] at hzR
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 (by simpa using hz0)
    have hlim : Filter.Tendsto (fun k : ℕ => R / 2 ^ k) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hex : ∃ k : ℕ, R / 2 ^ (k + 1) ≤ ‖z‖ := by
      obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hzn)).exists
      exact ⟨k, by
        have hle : R / 2 ^ (k + 1) ≤ R / 2 ^ k :=
          div_le_div_of_nonneg_left hR.le (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
        exact hle.trans hk.le⟩
    classical
    let k := Nat.find hex
    refine mem_iUnion.2 ⟨k, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      cases hk0 : k with
      | zero => simpa using hzR
      | succ m =>
        have hnot := Nat.find_min hex (show m < k by omega)
        push Not at hnot
        exact hnot
    · rw [mem_ball_zero_iff, not_lt]
      exact Nat.find_spec hex
  have hzero_null : (volume : Measure V3) {(0 : V3)} = 0 := by simp
  have hle_sum : ∫⁻ z in ball (0 : V3) R, ENNReal.ofReal (‖z‖ ^ s) ≤
      ∑' k : ℕ, ∫⁻ z in S k, ENNReal.ofReal (‖z‖ ^ s) := by
    have heq : ∫⁻ z in ball (0 : V3) R, ENNReal.ofReal (‖z‖ ^ s) =
        ∫⁻ z in ball (0 : V3) R \ {(0 : V3)}, ENNReal.ofReal (‖z‖ ^ s) := by
      refine setLIntegral_congr ?_
      exact (sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right hzero_null)).symm
    rw [heq]
    exact (lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)
  let r : ℝ := (2 : ℝ) ^ (-(s + 3))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let cV : ℝ≥0∞ := volume (ball (0 : V3) 1)
  have hcV_lt : cV ≠ ∞ := measure_ball_lt_top.ne
  let C : ℝ≥0∞ := ENNReal.ofReal (R ^ (s + 3) * (2 : ℝ) ^ (-s)) * cV
  have hshell : ∀ k : ℕ, ∫⁻ z in S k, ENNReal.ofReal (‖z‖ ^ s) ≤ C * ENNReal.ofReal (r ^ k) := by
    intro k
    have hvol : volume (S k) ≤ ENNReal.ofReal ((R / 2 ^ k) ^ 3) * cV := by
      refine (measure_mono sdiff_subset).trans_eq ?_
      rw [Measure.addHaar_ball_of_pos volume (0 : V3) (by positivity : 0 < R / 2 ^ k)]
      simp [cV]
    have hpt : ∀ z ∈ S k,
        ENNReal.ofReal (‖z‖ ^ s) ≤ ENNReal.ofReal ((R / 2 ^ (k + 1)) ^ s) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hzlb : R / 2 ^ (k + 1) ≤ ‖z‖ := by
        simpa [mem_ball_zero_iff] using hz.2
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hzlb hs0.le
    calc ∫⁻ z in S k, ENNReal.ofReal (‖z‖ ^ s)
        ≤ ∫⁻ _ in S k, ENNReal.ofReal ((R / 2 ^ (k + 1)) ^ s) := setLIntegral_mono'
            (measurableSet_ball.diff measurableSet_ball) hpt
      _ = ENNReal.ofReal ((R / 2 ^ (k + 1)) ^ s) * volume (S k) := by simp
      _ ≤ ENNReal.ofReal ((R / 2 ^ (k + 1)) ^ s) * (ENNReal.ofReal ((R / 2 ^ k) ^ 3) * cV) := by
          gcongr
      _ = ENNReal.ofReal ((R / 2 ^ (k + 1)) ^ s * (R / 2 ^ k) ^ 3) * cV := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = C * ENNReal.ofReal (r ^ k) := by
          simp only [C, r]
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have h2pos : (0 : ℝ) < 2 := by norm_num
          rw [Real.div_rpow hR.le (by positivity), div_pow,
            ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul h2pos.le,
            ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_natCast ((2 : ℝ) ^ (k : ℝ)) 3, ← Real.rpow_mul h2pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(s + 3))) k, ← Real.rpow_mul h2pos.le]
          have hRpow : R ^ s * R ^ (3 : ℕ) = R ^ (s + 3) := by
            rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR]; norm_num
          have h2pow : ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s))⁻¹ *
              ((2 : ℝ) ^ ((k : ℝ) * (3 : ℕ)))⁻¹ =
              (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (-(s + 3) * (k : ℝ)) := by
            rw [← Real.rpow_neg h2pos.le, ← Real.rpow_neg h2pos.le,
              ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
            congr 1
            push_cast
            ring
          calc R ^ s / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s) *
                (R ^ (3 : ℕ) / (2 : ℝ) ^ ((k : ℝ) * (3 : ℕ)))
              = (R ^ s * R ^ (3 : ℕ)) *
                (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s))⁻¹ *
                  ((2 : ℝ) ^ ((k : ℝ) * (3 : ℕ)))⁻¹) := by ring
            _ = R ^ (s + 3) * (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (-(s + 3) * (k : ℝ)) := by
                rw [hRpow, h2pow]; ring
  have hsum_fin : ∑' k : ℕ, ENNReal.ofReal (r ^ k) ≠ ∞ := by
    have hsg : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr_pos.le hr_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsg]
    exact ENNReal.ofReal_ne_top
  refine lt_top_iff_ne_top.2 (ne_top_of_le_ne_top ?_ (hle_sum.trans (ENNReal.tsum_le_tsum hshell)))
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcV_lt) hsum_fin

theorem integrableOn_landauMatrix_entry_ball {γ : ℝ} (hγ : IsLandauExponent γ)
    (R : ℝ) (i j : Fin 3) :
    IntegrableOn (fun z : V3 => landauMatrix γ z i j) (ball (0 : V3) R) volume := by
  have hs : -3 < γ + 2 := by linarith [hγ.1]
  refine ((integrableOn_norm_rpow_ball hs R).const_mul 2).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (by unfold landauMatrix; fun_prop : Measurable fun z : V3 => landauMatrix γ z i j)
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_landauMatrix_le_all γ z i j

theorem integrableOn_landauDrift_coord_ball {γ : ℝ} (hγ : IsLandauExponent γ)
    (R : ℝ) (i : Fin 3) :
    IntegrableOn (fun z : V3 => landauDrift γ z i) (ball (0 : V3) R) volume := by
  have hs : -3 < γ + 1 := by linarith [hγ.1]
  refine ((integrableOn_norm_rpow_ball hs R).const_mul 2).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (by unfold landauDrift; fun_prop : Measurable fun z : V3 => landauDrift γ z i)
      |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact abs_landauDrift_coord_le γ z i

end TruthMines.Core.Analysis.FluidKinetic.LandauCoulomb
