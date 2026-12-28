module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import TruthMines.Core.InformationTheory.FiniteEntropy
public import TruthMines.Core.InformationTheory.Quantum.Holevo

/-!
# Sequential measurements on a thermal purification

For commuting cells, a sequence of measurements has a joint effect obtained
by multiplying the individual effects. The second copy of a purification
can be used to predict this sequence. This file sets up the finite spectral
ensemble and the conditioning needed for the information bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Joint measurements for commuting cells
-/

section

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A finite measurement on a single copy of the physical Hilbert space.
Unlike a matrix `FinitePOVM` it acts on the original, possibly infinite
space. We form the joint effects before taking finite spectral sections. -/
structure Measurement (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Type) [Fintype X] where
  op : X → H →L[ℂ] H
  pos : ∀ x, 0 ≤ op x
  total : ∑ x, op x = 1

namespace Measurement

variable (E : Measurement H X) (F : Measurement H Y)

/-- The operator corresponding to a classical readout. -/
def readout (g : X → ℂ) : H →L[ℂ] H := ∑ x, g x • E.op x

theorem readout_apply (g : X → ℂ) (v : H) :
    E.readout g v = ∑ x, g x • E.op x v := by
  simp [readout]

theorem positive (x : X) : (E.op x).IsPositive :=
  nonneg_iff_isPositive.mp (E.pos x)

theorem sum_on (v : H) : ∑ x, E.op x v = v := by
  rw [← _root_.sum_apply, E.total]
  rfl

variable [CompleteSpace H]

/-- Joint measurement in commuting subalgebras. No tensor decomposition
of the physical space is assumed. -/
def joint (hc : ∀ x y, Commute (E.op x) (F.op y)) : Measurement H (X × Y) where
  op xy := E.op xy.1 * F.op xy.2
  pos xy := Commute.mul_nonneg (E.pos _) (F.pos _) (hc _ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, F.total, mul_one, E.total]

theorem joint_sum (hc : ∀ x y, Commute (E.op x) (F.op y)) (x : X) :
    ∑ y, (E.joint F hc).op (x,y) = E.op x := by
  simp only [joint, ← Finset.mul_sum, F.total, mul_one]

theorem joint_readout (hc : ∀ x y, Commute (E.op x) (F.op y))
    (f : X → ℂ) (g : Y → ℂ) :
    (E.joint F hc).readout (fun xy => g xy.2 - f xy.1) =
      F.readout g - E.readout f := by
  simp only [readout, Fintype.sum_prod_type, sub_smul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [joint, ← Finset.smul_sum, ← Finset.sum_mul, E.total, one_mul]
  · simp only [← Finset.smul_sum, E.joint_sum F hc]

end Measurement

end

/-!
## Spectral ensembles and measured marginals
-/

section

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

/-- A finite thermal ensemble. Its eigenvectors live in the full Hilbert
space, so taking a finite set of columns never changes commutation of operators. -/
structure Ensemble (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (I : Type) [Fintype I] where
  e : I → H
  ortho : Orthonormal ℂ e
  u : I → ℝ
  nonneg : ∀ i, 0 ≤ u i
  total : ∑ i, u i ^ 2 = 1

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

/-- Distribution of the spectral labels. -/
def law : Law I where
  w i := R.u i ^ 2
  nonneg _ := sq_nonneg _
  total := R.total

/-- Mean squared column norm on the thermal state. -/
def mass (A : H →L[ℂ] H) : ℝ := ∑ i, R.u i ^ 2 * ‖A (R.e i)‖ ^ 2

/-- Thermal expectation before taking a real part. -/
def average (A : H →L[ℂ] H) : ℂ :=
  ∑ i, (R.u i ^ 2 : ℝ) * ⟪R.e i, A (R.e i)⟫_ℂ

theorem average_sum (A : X → H →L[ℂ] H) :
    R.average (∑ x, A x) = ∑ x, R.average (A x) := by
  simp only [average, _root_.sum_apply, inner_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem average_smul (z : ℂ) (A : H →L[ℂ] H) :
    R.average (z • A) = z * R.average A := by
  simp only [average, smul_apply, inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_one : R.average 1 = 1 := by
  unfold average
  simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    R.ortho.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one, ← Complex.ofReal_sum,
    R.total, Complex.ofReal_one]

open scoped ComplexOrder in
theorem average_real (x : X) : ((R.average (E.op x)).re : ℂ) = R.average (E.op x) := by
  apply Complex.ext
  · exact Complex.ofReal_re _
  simp only [Complex.ofReal_im, average, Complex.im_sum, Complex.mul_im, zero_mul, add_zero]
  have he (i : I) := (Complex.nonneg_iff.mp ((E.positive x).inner_nonneg_right (R.e i))).2
  simp only [← he, mul_zero, Finset.sum_const_zero]

/-- The one-sided distribution of the measurement. -/
def marginal : Law X where
  w x := (R.average (E.op x)).re
  nonneg x := by
    simp only [average, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      ((E.positive x).re_inner_nonneg_right (R.e i))
  total := by
    rw [← Complex.re_sum, ← R.average_sum, E.total, R.average_one, Complex.one_re]

theorem marginal_cast (x : X) : ((R.marginal E).w x : ℂ) = R.average (E.op x) :=
  R.average_real E x

theorem marginal_joint (F : Measurement H Y) [CompleteSpace H]
    (hc : ∀ x y, Commute (E.op x) (F.op y)) (x : X) :
    ∑ y, (R.marginal (E.joint F hc)).w (x,y) = (R.marginal E).w x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [R.marginal_cast, ← R.average_sum, E.joint_sum F hc]

end Ensemble

end

/-!
## The conditional reference states of a thermal purification
-/

section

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

end

end TruthMines.ThermalPressure
