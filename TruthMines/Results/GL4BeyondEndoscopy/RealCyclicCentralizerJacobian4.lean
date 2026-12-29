-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RealCyclicCentralizer4
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Jacobian of the centralizer product chart

After applying left multiplication by P⁻¹ and right multiplication by A⁻¹,
variation of P occupies its three free columns and variation of A is in
the polynomial commutant, identified by its first column. A cyclic column
rotation makes the remaining transformation a shear with determinant one.
This proves the multiplicative Haar density directly on the native chart.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Module MeasureTheory Set
open scoped Classical BigOperators Matrix Matrix.Norms.Operator

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V4" => Fin 4 → ℝ

/-- Rotation of the matrix columns into rows, with the first column last. -/
def cyclicColumnEquiv4 : M4 ≃ₗ[ℝ] M4 where
  toFun A j i := A i (j+1)
  invFun A i j := A (j-1) i
  left_inv A := by ext i j; fin_cases j <;> rfl
  right_inv A := by ext i j; fin_cases i <;> rfl
  map_add' A B := by ext i j; rfl
  map_smul' r A := by ext i j; rfl

@[simp] theorem cyclicColumnEquiv4_apply (A : M4) (i j : Fin 4) :
    cyclicColumnEquiv4 A i j = A j (i+1) := rfl

private theorem abs_det_cyclicColumnEquiv4 : |cyclicColumnEquiv4.toLinearMap.det| = 1 := by
  let T := cyclicColumnEquiv4.toLinearMap
  have ht : T ^ 8 = (1 : Module.End ℝ M4) := by
    ext1 A
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd : T.det ^ 8 = 1 := by simpa only [map_pow, map_one] using congrArg LinearMap.det ht
  have ha : |T.det| ^ 8 = 1 := by rw [← abs_pow, hd, abs_one]
  exact (pow_left_inj₀ (abs_nonneg _) zero_le_one (by decide : 8 ≠ 0)).mp
    (ha.trans (one_pow 8).symm)

def lastRowLinear4 : M4 →ₗ[ℝ] V4 := LinearMap.proj 3

private def lastRowInsert4 : V4 →ₗ[ℝ] M4 where
  toFun a i j := if i = 3 then a j else 0
  map_add' a b := by
    ext i j
    change (if i = 3 then a j + b j else 0) =
      (if i = 3 then a j else 0) + (if i = 3 then b j else 0)
    by_cases hi : i = 3 <;> simp [hi]
  map_smul' r a := by
    ext i j
    change (if i = 3 then r * a j else 0) = r * (if i = 3 then a j else 0)
    by_cases hi : i = 3 <;> simp [hi]

private theorem lastRowLinear4_insert (a : V4) : lastRowLinear4 (lastRowInsert4 a) = a := by
  funext i
  rfl

def centralizerTail4 (d : V4) : M4 →ₗ[ℝ] M4 :=
  (companionCentralizerLinear4 d).comp lastRowLinear4

def centralizerShear4 (d : V4) : M4 →ₗ[ℝ] M4 :=
  frameLinear4 + centralizerTail4 d

private def shearOffset4 (d : V4) : V4 →ₗ[ℝ] M4 :=
  cyclicColumnEquiv4.toLinearMap.comp (companionCentralizerLinear4 d) - lastRowInsert4

private theorem lastRowLinear4_shearOffset4 (d : V4) :
    lastRowLinear4.comp (shearOffset4 d) = 0 := by
  apply LinearMap.ext
  intro a
  funext i
  change companionCentralizerLinear4 d a i 0 - a i = 0
  rw [companionCentralizerLinear4_col, sub_self]

private theorem centralizerShear4_rotate (d : V4) :
    cyclicColumnEquiv4.toLinearMap.comp (centralizerShear4 d) =
      LinearMap.id + (shearOffset4 d).comp lastRowLinear4 := by
  ext1 x
  ext i j
  change frameLinear4 x j (i+1) + companionCentralizerLinear4 d (x 3) j (i+1) =
    x i j + (companionCentralizerLinear4 d (x 3) j (i+1) - (if i = 3 then x 3 j else 0))
  fin_cases i <;> simp

private theorem det_centralizerShear4_rotate (d : V4) :
    (cyclicColumnEquiv4.toLinearMap.comp (centralizerShear4 d)).det = 1 := by
  let b := Matrix.stdBasis ℝ (Fin 4) (Fin 4)
  let c := Pi.basisFun ℝ (Fin 4)
  let H := LinearMap.toMatrix c b (shearOffset4 d)
  let L := LinearMap.toMatrix b c lastRowLinear4
  have hprod : L * H = 0 := by
    dsimp only [L,H]
    rw [← LinearMap.toMatrix_comp c b c lastRowLinear4 (shearOffset4 d),
      lastRowLinear4_shearOffset4, map_zero]
  rw [centralizerShear4_rotate, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b (shearOffset4 d) lastRowLinear4]
  change (1 + H * L).det = 1
  rw [Matrix.det_one_add_mul_comm, hprod, add_zero, Matrix.det_one]

private theorem abs_det_centralizerShear4 (d : V4) : |(centralizerShear4 d).det| = 1 := by
  have h := congrArg abs (det_centralizerShear4_rotate d)
  rw [LinearMap.det_comp, abs_mul, abs_det_cyclicColumnEquiv4, one_mul, abs_one] at h
  exact h

/-- The coefficient-column map for right multiplication by an element of the
commutant: the first column of the product is the multiplication matrix
acting on the original coefficient vector. -/
private theorem polynomial_mul_right4 (d a : V4) (A : M4)
    (hA : Commute A (companionMatrix4 d)) :
    companionCentralizerLinear4 d a * A = companionCentralizerLinear4 d (A *ᵥ a) := by
  have hc : Commute A (companionCentralizerLinear4 d a) := by
    change A * (∑ j : Fin 4, a j • companionMatrix4 d ^ j.val) =
      (∑ j : Fin 4, a j • companionMatrix4 d ^ j.val) * A
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_smul, Matrix.smul_mul, (hA.pow_right j.val).eq]
  apply companionCentralizer_eq_of_col4 d _ _
    ((companionCentralizerLinear4_commutes d a).mul_left hA) (companionCentralizerLinear4_commutes d _)
  intro i
  rw [← hc.eq, Matrix.mul_apply, companionCentralizerLinear4_col]
  simp only [Matrix.mulVec, dotProduct, companionCentralizerLinear4_col]

def tailRowMap4 (A : M4) : M4 →ₗ[ℝ] M4 :=
  LinearMap.pi fun j : Fin 4 => (if j = 3 then Matrix.toLin' A else LinearMap.id).comp (LinearMap.proj j)

private theorem tailRowMap4_apply (A x : M4) (i : Fin 4) :
    tailRowMap4 A x i = if i = 3 then A *ᵥ x i else x i := by
  change (if i = 3 then Matrix.toLin' A else LinearMap.id) (x i) = _
  by_cases h : i = 3 <;> simp [h]

private theorem tailRowMap4_det (A : M4) : (tailRowMap4 A).det = A.det := by
  let T : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) :=
    LinearMap.pi fun j : Fin 4 => (if j = 3 then Matrix.toLin' A else LinearMap.id).comp (LinearMap.proj j)
  change T.det = _
  dsimp only [T]
  rw [LinearMap.det_pi, Fin.prod_univ_four]
  simp [LinearMap.det_toLin']

private theorem frameLinear4_tailRowMap4 (A x : M4) :
    frameLinear4 (tailRowMap4 A x) = frameLinear4 x := by
  ext i j
  by_cases h : j = 0
  · simp [h]
  · have hj : j-1 ≠ (3 : Fin 4) := by fin_cases j <;> simp_all
    simp [h, tailRowMap4_apply, hj]

/-- The actual derivative of the centralizer product, written in the
normalized free-frame and last coefficient coordinates. -/
def centralizerProductDiff4 (d : V4) (x : M4) : M4 →L[ℝ] M4 :=
  let P := chartFrame4 x
  let A := companionCentralizerLinear4 d (x 3)
  ((LinearMap.mulRight ℝ A).comp ((LinearMap.mulLeft ℝ P).comp
    ((centralizerShear4 d).comp ((tailRowMap4 A⁻¹).comp (rowMap4 P⁻¹))))).toContinuousLinearMap

private theorem det_matrixMulLeft4 (P : M4) : (LinearMap.mulLeft ℝ P : M4 →ₗ[ℝ] M4).det = P.det ^ 4 := by
  let e := Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ
  have h : (LinearMap.mulLeft ℝ P : M4 →ₗ[ℝ] M4) = e.toLinearMap.comp
      ((LinearMap.mulRight ℝ Pᵀ).comp e.symm.toLinearMap) := by
    ext1 x
    change P*x = (xᵀ * Pᵀ)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [h, LinearMap.det_conj, det_matrixMulRight4, Matrix.det_transpose]

/-- The centralizer chart has Jacobian |det P| |det A|³ on its full
invertible open domain. -/
theorem centralizerProduct_abs_det4 (d : V4) (x : M4) (hx : x ∈ centralizerProductDomain4 d) :
    |(centralizerProductDiff4 d x).det| = |(chartFrame4 x).det| *
      |(companionCentralizerLinear4 d (x 3)).det| ^ 3 := by
  let P := chartFrame4 x
  let A := companionCentralizerLinear4 d (x 3)
  change |((LinearMap.mulRight ℝ A).comp ((LinearMap.mulLeft ℝ P).comp
    ((centralizerShear4 d).comp ((tailRowMap4 A⁻¹).comp (rowMap4 P⁻¹))))).det| = _
  simp only [LinearMap.det_comp, det_matrixMulRight4, det_matrixMulLeft4, tailRowMap4_det,
    rowMap4_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_mul, abs_pow, abs_inv,
    abs_det_centralizerShear4, one_mul]
  have hp : |P.det| ≠ 0 := abs_ne_zero.mpr hx.1
  have ha : |A.det| ≠ 0 := abs_ne_zero.mpr hx.2
  change |A.det| ^ 4 * (|P.det| ^ 4 * (|A.det|⁻¹ * |P.det|⁻¹ ^ 3)) =
    |P.det| * |A.det| ^ 3
  field_simp [hp,ha]

/-- Native Frechet derivative, with the actual chart formula rather than a
postulated Jacobian. -/
theorem centralizerProduct_hasFDerivAt4 (d : V4) (x : M4) (hx : x ∈ centralizerProductDomain4 d) :
    HasFDerivAt (centralizerProductChart4 d) (centralizerProductDiff4 d x) x := by
  let P := chartFrame4 x
  let A := companionCentralizerLinear4 d (x 3)
  let L := frameLinear4.toContinuousLinearMap
  let K := (centralizerTail4 d).toContinuousLinearMap
  have hP : HasFDerivAt chartFrame4 L x := L.hasFDerivAt.add_const _
  have hA : HasFDerivAt (fun y : M4 => companionCentralizerLinear4 d (y 3)) K x := K.hasFDerivAt
  have H := hP.mul' hA
  change HasFDerivAt (fun y : M4 => chartFrame4 y * companionCentralizerLinear4 d (y 3)) _ x
  apply H.congr_fderiv
  symm
  ext1 u
  change P * (frameLinear4 (tailRowMap4 A⁻¹ (rowMap4 P⁻¹ u)) +
    companionCentralizerLinear4 d ((tailRowMap4 A⁻¹ (rowMap4 P⁻¹ u)) 3)) * A =
    P * companionCentralizerLinear4 d (u 3) + frameLinear4 u * A
  rw [frameLinear4_tailRowMap4, frameLinear4_rowMap4, tailRowMap4_apply A⁻¹ _ 3]
  simp only [eq_self, ite_true, rowMap4_apply]
  have hAinv := companionCentralizer_inv_commutes d (x 3) hx.2
  rw [← polynomial_mul_right4 d (u 3) A⁻¹ hAinv]
  have hp := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hx.1)
  have ha := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hx.2)
  calc
    _ = (P * P⁻¹) * frameLinear4 u * A + P * companionCentralizerLinear4 d (u 3) * (A⁻¹ * A) := by noncomm_ring
    _ = _ := by rw [hp,ha,one_mul,mul_one,add_comm]

end TruthMines.Results.GL4BeyondEndoscopy
