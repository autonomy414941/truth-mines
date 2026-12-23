module

public import TruthMines.ThermalPressure.Ensemble
public import TruthMines.Core.InformationTheory.Quantum.Holevo

/-!
# The conditional reference states of a thermal purification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate Matrix ComplexOrder
open TruthMines.Core TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Quantum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

/-- Matrix elements on the selected spectral columns. -/
def matrix (A : H →L[ℂ] H) : Matrix I I ℂ :=
  Matrix.of fun i j => ⟪R.e i, A (R.e j)⟫_ℂ

theorem matrix_apply (A : H →L[ℂ] H) (i j : I) :
    R.matrix A i j = ⟪R.e i, A (R.e j)⟫_ℂ := rfl

theorem matrix_sum (A : X → H →L[ℂ] H) : R.matrix (∑ x, A x) = ∑ x, R.matrix (A x) := by
  ext i j
  simp only [Matrix.sum_apply, matrix_apply, _root_.sum_apply, inner_sum]

theorem matrix_complete [DecidableEq I] : ∑ x, R.matrix (E.op x) = 1 := by
  rw [← R.matrix_sum, E.total]
  ext i j
  rw [matrix_apply, one_apply_eq_self, orthonormal_iff_ite.mp R.ortho,
    Matrix.one_apply]

theorem matrix_pos {A : H →L[ℂ] H} (ha : 0 ≤ A) : (R.matrix A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, matrix_apply, matrix_apply, ← starRingEnd_apply,
      inner_conj_symm, (ContinuousLinearMap.nonneg_iff_isPositive.mp ha).inner_left_eq_inner_right]
  · have h := (ContinuousLinearMap.nonneg_iff_isPositive.mp ha).inner_nonneg_right
      (∑ i, x i • R.e i)
    rw [sum_inner] at h
    simp only [inner_smul_left, map_sum, map_smul, inner_sum, inner_smul_right] at h
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, matrix_apply, starRingEnd_apply,
      mul_comm (x _), Finset.mul_sum, ← mul_assoc] using h

variable [DecidableEq I]

def povm : FinitePOVM X I where
  effect x := R.matrix (E.op x)
  positive x := R.matrix_pos (E.pos x)
  complete := R.matrix_complete E

/-- The subnormalized state on the reference side after an outcome.
The transpose can equivalently be put into the reference measurement. -/
def block (x : X) : Matrix I I ℂ :=
  let D := Matrix.diagonal (fun i => (R.u i : ℂ))
  Dᴴ * R.matrix (E.op x) * D

theorem block_pos (x : X) : (R.block E x).PosSemidef :=
  (R.matrix_pos (E.pos x)).conjTranspose_mul_mul_same _

theorem block_apply (x : X) (i j : I) :
    R.block E x i j = R.u i * R.matrix (E.op x) i j * R.u j := by
  simp [block, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_conjTranspose]

theorem block_trace (x : X) : (R.block E x).trace = ((R.marginal E).w x : ℂ) := by
  rw [R.marginal_cast]
  simp only [Matrix.trace, Matrix.diag_apply, block_apply, average, matrix_apply,
    Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem block_sum : ∑ x, R.block E x = (lawDensity R.law).mat := by
  simp only [block, ← Finset.sum_mul, ← Finset.mul_sum, matrix_complete, mul_one,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, lawDensity, law]
  ext i j
  by_cases h : i = j
  · subst j
    simp [sq]
  · simp [Matrix.diagonal_apply_ne _ h]

/-- Posterior for an impossible outcome can be the original state. -/
def posterior (x : X) : DensityMatrix I := by
  classical
  by_cases hp : (R.marginal E).w x = 0
  · exact lawDensity R.law
  · refine ⟨((R.marginal E).w x)⁻¹ • R.block E x,
      (R.block_pos E x).smul (inv_nonneg.mpr ((R.marginal E).nonneg x)), ?_⟩
    rw [Matrix.trace_smul, R.block_trace, Complex.real_smul, Complex.ofReal_inv]
    exact inv_mul_cancel₀ (by exact_mod_cast hp)

theorem posterior_smul (x : X) :
    (R.marginal E).w x • (R.posterior E x).mat = R.block E x := by
  classical
  unfold posterior
  by_cases hp : (R.marginal E).w x = 0
  · rw [dite_eq_left hp, hp, zero_smul]
    exact ((R.block_pos E x).trace_eq_zero_iff.mp (by rw [R.block_trace, hp, Complex.ofReal_zero])).symm
  · simp [hp, smul_smul]

theorem posterior_mean :
    meanState (R.marginal E) (R.posterior E) = lawDensity R.law := by
  apply DensityMatrix.ext
  simp only [meanState, posterior_smul, block_sum]

end Ensemble

end TruthMines.ThermalPressure
