-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticSignature4
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.PolynomialNullLocus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Algebra.Group.Matrix
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RealGLHaarSymmetry

/-!
# Cyclic-vector coordinates for the real quartic Weyl formula

The complement of the chart defined by the cyclicity of the first coordinate
vector is an actual polynomial null locus. The chart separates the three
free columns of its Krylov basis from the four coefficients of its companion
matrix. It works without choosing orders of characteristic roots.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Polynomial Filter Module
open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
local notation "μ₄" => realMatrixMeasure 4

private instance : LocallyCompactSpace M4 :=
  inferInstanceAs (LocallyCompactSpace (Fin 4 → Fin 4 → ℝ))

private instance : IsAddHaarMeasure μ₄ := by
  let : IsAddHaarMeasure (volume : Measure (Fin 4 → ℝ)) := isAddHaarMeasure_volume_pi (Fin 4)
  change IsAddHaarMeasure (Measure.pi (fun _ : Fin 4 => (volume : Measure (Fin 4 → ℝ))))
  infer_instance

/-- The columns (e_0,Ae_0,A^2e_0,A^3e_0), over any coefficient ring. -/
def krylovFrame4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  fun i j => (A ^ j.val) i 0

theorem krylovFrame4_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin 4) (Fin 4) R) :
    (krylovFrame4 A).map f = krylovFrame4 (A.map f) := by
  ext i j
  change f ((A ^ j.val) i 0) = ((A.map f) ^ j.val) i 0
  have h := congrArg (fun B : Matrix (Fin 4) (Fin 4) S => B i 0)
    ((f.mapMatrix).map_pow A j.val)
  exact h

/-- The native companion matrix with last column equal to the negatives of
the coefficients (constant first). -/
def companionMatrix4 {R : Type*} [CommRing R] (d : Fin 4 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, d 0;
     1, 0, 0, d 1;
     0, 1, 0, d 2;
     0, 0, 1, d 3]

@[simp] theorem companionMatrix4_col_zero {R : Type*} [CommRing R]
    (d : Fin 4 → R) (i : Fin 4) :
    companionMatrix4 d i 0 = if i = 1 then 1 else 0 := by
  fin_cases i <;> rfl

theorem companionMatrix4_col_succ {R : Type*} [CommRing R]
    (d : Fin 4 → R) (i : Fin 4) (j : Fin 3) :
    companionMatrix4 d i j.castSucc = if i = j.succ then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> rfl

@[simp] theorem companionMatrix4_col_last {R : Type*} [CommRing R]
    (d : Fin 4 → R) (i : Fin 4) :
    companionMatrix4 d i 3 = d i := by
  fin_cases i <;> rfl

@[simp] theorem krylovFrame4_companion {R : Type*} [CommRing R]
    (d : Fin 4 → R) : krylovFrame4 (companionMatrix4 d) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [krylovFrame4, companionMatrix4, pow_succ, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply]

theorem companionMatrix4_det {R : Type*} [CommRing R] (d : Fin 4 → R) :
    (companionMatrix4 d).det = -d 0 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [companionMatrix4, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

theorem companionMatrix4_charpoly {R : Type*} [CommRing R] (d : Fin 4 → R) :
    (companionMatrix4 d).charpoly =
      X ^ 4 - C (d 3) * X ^ 3 - C (d 2) * X ^ 2 - C (d 1) * X - C (d 0) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  norm_num [Matrix.charmatrix, companionMatrix4, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix, Matrix.one_apply, Matrix.scalar, Matrix.diagonal, Matrix.sub_apply, Fin.succAbove]
  ring

/-- The representation of a free-frame/coefficients pair in the same
sixteen-dimensional real coordinate space. Rows (0,1,2) contain the
three free columns of the frame; row 3 contains the companion coefficients. -/
def frameLinear4 : M4 →ₗ[ℝ] M4 where
  toFun x i j := if hj : j = 0 then 0 else x (j - 1) i
  map_add' x y := by
    ext i j
    change (if j = 0 then 0 else (x + y) (j - 1) i) =
      (if j = 0 then 0 else x (j - 1) i) + (if j = 0 then 0 else y (j - 1) i)
    by_cases hj : j = 0 <;> simp [hj]
  map_smul' r x := by
    ext i j
    change (if j = 0 then 0 else (r • x) (j - 1) i) =
      r * (if j = 0 then 0 else x (j - 1) i)
    by_cases hj : j = 0 <;> simp [hj]

@[simp] theorem frameLinear4_apply (x : M4) (i j : Fin 4) :
    frameLinear4 x i j = if j = 0 then 0 else x (j - 1) i := rfl

def companionLinear4 : M4 →ₗ[ℝ] M4 where
  toFun x i j := if j = 3 then x 3 i else 0
  map_add' x y := by
    ext i j
    change (if j = 3 then (x + y) 3 i else 0) =
      (if j = 3 then x 3 i else 0) + (if j = 3 then y 3 i else 0)
    by_cases hj : j = 3 <;> simp [hj]
  map_smul' r x := by
    ext i j
    change (if j = 3 then (r • x) 3 i else 0) = r * (if j = 3 then x 3 i else 0)
    by_cases hj : j = 3 <;> simp [hj]

@[simp] theorem companionLinear4_apply (x : M4) (i j : Fin 4) :
    companionLinear4 x i j = if j = 3 then x 3 i else 0 := rfl

def chartFrame4 (x : M4) : M4 :=
  frameLinear4 x + Matrix.single 0 0 1

def chartCompanion4 (x : M4) : M4 := companionMatrix4 (x 3)

theorem chartCompanion4_eq_add (x : M4) :
    chartCompanion4 x = companionLinear4 x + companionMatrix4 (fun _ => 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chartCompanion4, companionMatrix4]

@[simp] theorem chartFrame4_col_zero (x : M4) (i : Fin 4) :
    chartFrame4 x i 0 = if i = 0 then 1 else 0 := by
  simp [chartFrame4, Matrix.single, Matrix.of_apply, eq_comm]

@[simp] theorem chartFrame4_col_succ (x : M4) (i : Fin 4) (j : Fin 3) :
    chartFrame4 x i j.succ = x j.castSucc i := by
  fin_cases j <;> simp [chartFrame4, Matrix.single, Matrix.of_apply, eq_comm]

/-- Actual change of coordinates from free frame/companion parameters to the
matrix represented by them. -/
def quarticMatrixChart4 (x : M4) : M4 :=
  chartFrame4 x * chartCompanion4 x * (chartFrame4 x)⁻¹

def quarticMatrixChartDomain4 : Set M4 :=
  {x | (chartFrame4 x).det ≠ 0 ∧ x 3 0 ≠ 0}

def quarticMatrixChartRange4 : Set M4 :=
  {A | A.det ≠ 0 ∧ (krylovFrame4 A).det ≠ 0}

/-- Recovery of the chart data from the actual matrix and its Krylov frame. -/
def quarticMatrixChartInv4 (A : M4) : M4 :=
  fun j i => if j = 3 then ((krylovFrame4 A)⁻¹ * A * krylovFrame4 A) i 3
    else krylovFrame4 A i (j + 1)

private theorem chartFrame4_inv_eq (A : M4) :
    chartFrame4 (quarticMatrixChartInv4 A) = krylovFrame4 A := by
  ext i j
  fin_cases j <;>
    simp [chartFrame4, quarticMatrixChartInv4, krylovFrame4,
      Matrix.single, Matrix.of_apply, Matrix.one_apply, eq_comm]

private theorem mul_krylovFrame_col (A : M4) (i : Fin 4) (j : Fin 3) :
    (A * krylovFrame4 A) i j.castSucc = krylovFrame4 A i j.succ := by
  change (∑ k : Fin 4, A i k * (A ^ j.val) k 0) = (A ^ (j.val + 1)) i 0
  rw [pow_succ', Matrix.mul_apply]

private theorem chartCompanion4_inv_eq (A : M4) (hA : (krylovFrame4 A).det ≠ 0) :
    chartCompanion4 (quarticMatrixChartInv4 A) =
      (krylovFrame4 A)⁻¹ * A * krylovFrame4 A := by
  let P := krylovFrame4 A
  have hp : IsUnit P.det := isUnit_iff_ne_zero.mpr hA
  have hPi : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hp
  have hcol (i : Fin 4) (j : Fin 3) :
      ((P⁻¹ * A) * P) i j.castSucc = if i = j.succ then 1 else 0 := by
    rw [mul_assoc, Matrix.mul_apply]
    simp_rw [show ∀ u : Fin 4, (A * P) u j.castSucc = P u j.succ from
      fun u => mul_krylovFrame_col A u j]
    rw [← Matrix.mul_apply, hPi, Matrix.one_apply]
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [chartCompanion4, quarticMatrixChartInv4]
  · rw [chartCompanion4, companionMatrix4_col_succ]
    exact (hcol i j).symm

theorem quarticMatrixChart_right_inv (A : M4) (hA : (krylovFrame4 A).det ≠ 0) :
    quarticMatrixChart4 (quarticMatrixChartInv4 A) = A := by
  rw [quarticMatrixChart4, chartFrame4_inv_eq, chartCompanion4_inv_eq A hA]
  have h := Matrix.mul_nonsing_inv (krylovFrame4 A) (isUnit_iff_ne_zero.mpr hA)
  calc
    krylovFrame4 A * ((krylovFrame4 A)⁻¹ * A * krylovFrame4 A) * (krylovFrame4 A)⁻¹
      = (krylovFrame4 A * (krylovFrame4 A)⁻¹) * A *
        (krylovFrame4 A * (krylovFrame4 A)⁻¹) := by noncomm_ring
    _ = A := by rw [h]; simp

private theorem chart_mul_frame (x : M4) (hx : (chartFrame4 x).det ≠ 0) :
    quarticMatrixChart4 x * chartFrame4 x = chartFrame4 x * chartCompanion4 x := by
  rw [quarticMatrixChart4, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hx), mul_one]

theorem krylovFrame4_chart_eq (x : M4) (hx : (chartFrame4 x).det ≠ 0) :
    krylovFrame4 (quarticMatrixChart4 x) = chartFrame4 x := by
  let A := quarticMatrixChart4 x
  let P := chartFrame4 x
  let C := chartCompanion4 x
  have hp : A * P = P * C := chart_mul_frame x hx
  have hpow (n : ℕ) : A ^ n * P = P * C ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, hp, mul_assoc, ← pow_succ']
  ext i j
  have h := congrArg (fun B : M4 => B i 0) (hpow j.val)
  have hL : (A ^ j.val * P) i 0 = (A ^ j.val) i 0 := by
    simp [Matrix.mul_apply, P, chartFrame4_col_zero]
  have hR : (P * C ^ j.val) i 0 = P i j := by
    have hC (l : Fin 4) : (C ^ j.val) l 0 = if l = j then 1 else 0 := by
      have hc := congrArg (fun B : M4 => B l j)
        (krylovFrame4_companion (x 3))
      simpa [krylovFrame4, Matrix.one_apply, C, chartCompanion4] using hc
    simp [Matrix.mul_apply, hC]
  simpa [hL, hR, krylovFrame4, A, P] using h

theorem quarticMatrixChart_left_inv (x : M4) (hx : (chartFrame4 x).det ≠ 0) :
    quarticMatrixChartInv4 (quarticMatrixChart4 x) = x := by
  have hp := krylovFrame4_chart_eq x hx
  have hpost : (chartFrame4 x)⁻¹ * quarticMatrixChart4 x * chartFrame4 x =
      chartCompanion4 x := by
    rw [quarticMatrixChart4]
    have h₁ := Matrix.nonsing_inv_mul (chartFrame4 x) (isUnit_iff_ne_zero.mpr hx)
    calc
      (chartFrame4 x)⁻¹ * (chartFrame4 x * chartCompanion4 x * (chartFrame4 x)⁻¹) *
          chartFrame4 x =
        ((chartFrame4 x)⁻¹ * chartFrame4 x) * chartCompanion4 x *
          ((chartFrame4 x)⁻¹ * chartFrame4 x) := by noncomm_ring
      _ = _ := by rw [h₁]; simp
  ext j i
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [quarticMatrixChartInv4, hp, hpost, chartCompanion4]
  · fin_cases j <;> simp [quarticMatrixChartInv4, hp, chartFrame4, Matrix.single]

theorem quarticMatrixChart_det (x : M4) (hx : (chartFrame4 x).det ≠ 0) :
    (quarticMatrixChart4 x).det = -x 3 0 := by
  rw [quarticMatrixChart4, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    chartCompanion4, companionMatrix4_det, Ring.inverse_eq_inv]
  field_simp

theorem quarticMatrixChart_injOn : InjOn quarticMatrixChart4 quarticMatrixChartDomain4 := by
  intro x hx y hy h
  have h' := congrArg quarticMatrixChartInv4 h
  rwa [quarticMatrixChart_left_inv x hx.1, quarticMatrixChart_left_inv y hy.1] at h'

theorem quarticMatrixChart_image :
    quarticMatrixChart4 '' quarticMatrixChartDomain4 = quarticMatrixChartRange4 := by
  ext A
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨by rw [quarticMatrixChart_det x hx.1]; exact neg_ne_zero.mpr hx.2,
      by rw [krylovFrame4_chart_eq x hx.1]; exact hx.1⟩
  · intro hA
    refine ⟨quarticMatrixChartInv4 A, ⟨?_,?_⟩, quarticMatrixChart_right_inv A hA.2⟩
    · rw [chartFrame4_inv_eq]; exact hA.2
    · have hh := quarticMatrixChart_det (quarticMatrixChartInv4 A)
        (by rw [chartFrame4_inv_eq]; exact hA.2)
      rw [quarticMatrixChart_right_inv A hA.2] at hh
      exact neg_ne_zero.mp (hh ▸ hA.1)

theorem isOpen_quarticMatrixChartDomain4 : IsOpen quarticMatrixChartDomain4 := by
  apply IsOpen.inter
  · exact isOpen_ne_fun (by
      exact (frameLinear4.toContinuousLinearMap.continuous.add continuous_const).matrix_det) continuous_const
  · exact isOpen_ne_fun ((continuous_apply 0).comp (continuous_apply 3)) continuous_const

theorem isOpen_quarticMatrixChartRange4 : IsOpen quarticMatrixChartRange4 := by
  apply IsOpen.inter
  · exact isOpen_ne_fun (continuous_id.matrix_det : Continuous (Matrix.det : M4 → ℝ)) continuous_const
  · apply isOpen_ne_fun _ continuous_const
    have hc : Continuous (krylovFrame4 : M4 → M4) := by
      exact continuous_matrix fun i j => (continuous_id.pow j.val).matrix_elem i 0
    exact hc.matrix_det

/-- The nonvanishing locus of a nonzero entry polynomial has full
entrywise Lebesgue measure. -/
theorem ae_matrixPolynomial_ne_zero4
    (p : MvPolynomial (Fin (Fintype.card (Fin 4 × Fin 4))) ℝ) (hp : p ≠ 0) :
    ∀ᵐ A : M4 ∂μ₄,
      MvPolynomial.eval (fun q => A ((Fintype.equivFin (Fin 4 × Fin 4)).symm q).1
        ((Fintype.equivFin (Fin 4 × Fin 4)).symm q).2) p ≠ 0 := by
  classical
  let e := Fintype.equivFin (Fin 4 × Fin 4)
  let m := Fintype.card (Fin 4 × Fin 4)
  let E : M4 ≃ₗ[ℝ] (Fin m → ℝ) := {
    toFun := fun A q => A (e.symm q).1 (e.symm q).2
    invFun := fun a i j => a (e (i,j))
    left_inv := by intro A; ext i j; simp
    right_inv := by intro a; funext q; simp
    map_add' := by intro A B; rfl
    map_smul' := by intro r A; rfl }
  let Ec := E.toContinuousLinearEquiv
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ => (volume : Measure ℝ))
  let Ze : Set (Fin m → ℝ) := {z | MvPolynomial.eval z p = 0}
  have hMeas : MeasurableSet Ze :=
    (isClosed_singleton.preimage (MvPolynomial.continuous_eval p)).measurableSet
  have hzero : ν Ze = 0 := by
    simpa [ν, Ze] using
      TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.measure_zero_mvPolynomial_base
        (F := ℝ) (E := ℝ) volume (continuous_algebraMap ℝ ℝ) m p hp
  let : IsAddHaarMeasure ((μ₄).map Ec) := Ec.isAddHaarMeasure_map _
  have hν : ((μ₄).map Ec) ≪ ν := absolutelyContinuous_isAddHaarMeasure _ _
  have hpre : μ₄ (Ec ⁻¹' Ze) = 0 := by
    rw [← Measure.map_apply Ec.continuous.measurable hMeas]
    exact hν hzero
  rw [ae_iff]
  simp only [not_ne_iff]
  exact hpre

/-- The first coordinate vector is cyclic for almost every real matrix. -/
theorem ae_krylovFrame4_det_ne_zero :
    ∀ᵐ A : M4 ∂μ₄, (krylovFrame4 A).det ≠ 0 := by
  classical
  let e := Fintype.equivFin (Fin 4 × Fin 4)
  let m := Fintype.card (Fin 4 × Fin 4)
  let B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin m) ℝ) :=
    fun i j => MvPolynomial.X (e (i,j))
  let p := (krylovFrame4 B).det
  have heval (A : M4) : MvPolynomial.eval (fun q => A (e.symm q).1 (e.symm q).2) p =
      (krylovFrame4 A).det := by
    have hB : B.map (MvPolynomial.eval (fun q => A (e.symm q).1 (e.symm q).2)) = A := by
      ext i j
      change MvPolynomial.eval (fun q => A (e.symm q).1 (e.symm q).2) (MvPolynomial.X (e (i,j))) = A i j
      simp
    dsimp only [p]
    rw [RingHom.map_det]
    change ((krylovFrame4 B).map (MvPolynomial.eval (fun q => A (e.symm q).1 (e.symm q).2))).det = _
    rw [krylovFrame4_map, hB]
  have hp : p ≠ 0 := by
    intro h
    have hc := heval (companionMatrix4 (fun _ => 0))
    rw [h, map_zero, krylovFrame4_companion, Matrix.det_one] at hc
    exact zero_ne_one hc
  filter_upwards [ae_matrixPolynomial_ne_zero4 p hp] with A hA
  exact (heval A) ▸ hA

/-! ## The Jacobian (block-triangular in cyclic-vector coordinates) -/

def rowMap4 (P : M4) : M4 →ₗ[ℝ] M4 :=
  LinearMap.pi fun j : Fin 4 => ((if j = 3 then LinearMap.id else Matrix.toLin' P).comp
    (LinearMap.proj j))

theorem rowMap4_apply (P x : M4) (j : Fin 4) :
    rowMap4 P x j = if j = 3 then x j else P *ᵥ x j := by
  change (if j = 3 then (LinearMap.id : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) else Matrix.toLin' P) (x j) = _
  by_cases h : j = 3 <;> simp [h]

theorem rowMap4_det (P : M4) : (rowMap4 P).det = P.det ^ 3 := by
  let L : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) :=
    LinearMap.pi fun j : Fin 4 => ((if j = 3 then LinearMap.id else Matrix.toLin' P).comp (LinearMap.proj j))
  change L.det = _
  dsimp only [L]
  rw [LinearMap.det_pi, Fin.prod_univ_four]
  simp [LinearMap.det_toLin', pow_succ, mul_assoc]

theorem frameLinear4_rowMap4 (P x : M4) :
    frameLinear4 (rowMap4 P x) = P * frameLinear4 x := by
  ext i j
  by_cases h : j = 0
  · subst j
    simp [Matrix.mul_apply]
  · have hj : j - 1 ≠ (3 : Fin 4) := by
      fin_cases j <;> simp_all
    have hrow := congrFun (rowMap4_apply P x (j - 1)) i
    simp [hj] at hrow
    simpa [h, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hrow

private theorem companionLinear4_rowMap4 (P x : M4) :
    companionLinear4 (rowMap4 P x) = companionLinear4 x := by
  ext i j
  by_cases h : j = 3
  · simpa [h] using congrFun (rowMap4_apply P x 3) i
  · simp [h]

/-- In the coefficient/column coordinates, the linearized chart before
conjugacy has the identity on the diagonal of its four blocks. -/
def triangularChartDiff4 (d : Fin 4 → ℝ) : M4 →ₗ[ℝ] M4 where
  toFun x :=
    (companionLinear4 x + frameLinear4 x * companionMatrix4 d -
      companionMatrix4 d * frameLinear4 x)ᵀ
  map_add' x y := by
    simp only [map_add, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Matrix.transpose_sub]
    abel
  map_smul' a x := by
    simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← smul_sub, Matrix.transpose_smul, RingHom.id_apply]

private theorem triangularChartDiff4_first (d : Fin 4 → ℝ) (x : M4) (i : Fin 4) :
    triangularChartDiff4 d x 0 i = x 0 i := by
  change (companionLinear4 x + frameLinear4 x * companionMatrix4 d -
    companionMatrix4 d * frameLinear4 x) i 0 = _
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_four, companionMatrix4, Matrix.vecMul, dotProduct]

private theorem triangularChartDiff4_middle (d : Fin 4 → ℝ) (x : M4)
    (j : Fin 2) (i : Fin 4) :
    triangularChartDiff4 d x (Fin.castLE (by decide : 2 ≤ 4) j + 1) i =
      x (Fin.castLE (by decide : 2 ≤ 4) j + 1) i -
        (companionMatrix4 d *ᵥ x (Fin.castLE (by decide : 2 ≤ 4) j)) i := by
  change (companionLinear4 x + frameLinear4 x * companionMatrix4 d -
    companionMatrix4 d * frameLinear4 x) i (Fin.castLE (by decide : 2 ≤ 4) j + 1) = _
  fin_cases j <;> fin_cases i <;>
    norm_num [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four, companionMatrix4, Fin.castLE]

private theorem triangularChartDiff4_last (d : Fin 4 → ℝ) (x : M4) (i : Fin 4) :
    triangularChartDiff4 d x 3 i = x 3 i +
      (x 0 i * d 1 + x 1 i * d 2 + x 2 i * d 3) -
      (companionMatrix4 d *ᵥ x 2) i := by
  change (companionLinear4 x + frameLinear4 x * companionMatrix4 d -
    companionMatrix4 d * frameLinear4 x) i 3 = _
  fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul,
    dotProduct, Fin.sum_univ_four, companionMatrix4]

private theorem stdBasis_repr4 (A : M4) (i j : Fin 4) :
    (Matrix.stdBasis ℝ (Fin 4) (Fin 4)).repr A (i,j) = A i j := by
  simp [Matrix.stdBasis, Basis.map, Pi.basis_repr,
    Pi.basisFun_repr]

private theorem triangularChartDiff4_det (d : Fin 4 → ℝ) :
    (triangularChartDiff4 d).det = 1 := by
  classical
  let b : Basis (Fin 4 × Fin 4) ℝ M4 := Matrix.stdBasis ℝ (Fin 4) (Fin 4)
  let B := LinearMap.toMatrix b b (triangularChartDiff4 d)
  have hB (i j k l : Fin 4) : B (i,j) (k,l) =
      triangularChartDiff4 d (Matrix.single k l 1) i j := by
    dsimp only [B]
    rw [LinearMap.toMatrix_apply, show b (k,l) = Matrix.single k l 1 from
      Matrix.stdBasis_eq_single ℝ k l]
    exact stdBasis_repr4 _ i j
  have hrow1 (x : M4) (j : Fin 4) : triangularChartDiff4 d x 1 j =
      x 1 j - (companionMatrix4 d *ᵥ x 0) j :=
    triangularChartDiff4_middle d x (0 : Fin 2) j
  have hrow2 (x : M4) (j : Fin 4) : triangularChartDiff4 d x 2 j =
      x 2 j - (companionMatrix4 d *ᵥ x 1) j :=
    triangularChartDiff4_middle d x (1 : Fin 2) j
  have hlow (i j k l : Fin 4) (hik : i < k) : B (i,j) (k,l) = 0 := by
    rw [hB]
    fin_cases i
    · change triangularChartDiff4 d (Matrix.single k l (1 : ℝ)) 0 j = 0
      have hk : k ≠ 0 := by change (0 : Fin 4) < k at hik; omega
      rw [triangularChartDiff4_first]
      simp [Matrix.single, hk]
    · change triangularChartDiff4 d (Matrix.single k l (1 : ℝ)) 1 j = 0
      change (1 : Fin 4) < k at hik
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      rw [hrow1]
      simp [Matrix.single, h0, h1, Matrix.mulVec, dotProduct]
    · change triangularChartDiff4 d (Matrix.single k l (1 : ℝ)) 2 j = 0
      change (2 : Fin 4) < k at hik
      have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      rw [hrow2]
      simp [Matrix.single, h1, h2, Matrix.mulVec, dotProduct]
    · change (3 : Fin 4) < k at hik
      omega
  have hdiag (i j l : Fin 4) : B (i,j) (i,l) = if j = l then 1 else 0 := by
    rw [hB]
    fin_cases i
    · change triangularChartDiff4 d (Matrix.single 0 l (1 : ℝ)) 0 j = _
      rw [triangularChartDiff4_first]; simp [Matrix.single, eq_comm]
    · change triangularChartDiff4 d (Matrix.single 1 l (1 : ℝ)) 1 j = _
      rw [hrow1]; simp [Matrix.single, Matrix.mulVec, dotProduct, eq_comm]
    · change triangularChartDiff4 d (Matrix.single 2 l (1 : ℝ)) 2 j = _
      rw [hrow2]; simp [Matrix.single, Matrix.mulVec, dotProduct, eq_comm]
    · change triangularChartDiff4 d (Matrix.single 3 l (1 : ℝ)) 3 j = _
      rw [triangularChartDiff4_last]; simp [Matrix.single, Matrix.mulVec, dotProduct, eq_comm]
  let grade : Fin 4 × Fin 4 → (Fin 4)ᵒᵈ := fun x => OrderDual.toDual x.1
  have hBT : B.BlockTriangular grade := by
    intro i j hij
    exact hlow i.1 i.2 j.1 j.2 hij
  have hblock (k : (Fin 4)ᵒᵈ) : (B.toSquareBlock grade k).det = 1 := by
    have hEq : B.toSquareBlock grade k = 1 := by
      ext ⟨⟨i,j⟩,hi⟩ ⟨⟨i',j'⟩,hi'⟩
      have hh : i = i' := OrderDual.toDual.injective (hi.trans hi'.symm)
      subst i'
      change B (i,j) (i,j') = (1 : Matrix {x // grade x = k} {x // grade x = k} ℝ) ⟨(i,j),hi⟩ ⟨(i,j'),hi'⟩
      rw [hdiag, Matrix.one_apply]
      congr 1
      exact propext (by
        constructor
        · intro h; subst j'; rfl
        · intro h; exact congrArg (fun v : {x // grade x = k} => v.1.2) h)
    rw [hEq, Matrix.det_one]
  rw [← LinearMap.det_toMatrix b, show LinearMap.toMatrix b b (triangularChartDiff4 d) = B by rfl,
    hBT.det_fintype]
  simp_rw [hblock, Finset.prod_const_one]

/-- Conjugation by a native real matrix unit. -/
def matrixConjLinear4 (P : M4) : M4 →ₗ[ℝ] M4 :=
  (LinearMap.mulRight ℝ P⁻¹).comp (LinearMap.mulLeft ℝ P)

theorem det_matrixMulRight4 (A : M4) :
    (LinearMap.mulRight ℝ A : M4 →ₗ[ℝ] M4).det = A.det ^ 4 := by
  have h : (LinearMap.mulRight ℝ A : M4 →ₗ[ℝ] M4) =
      LinearMap.pi (fun i : Fin 4 => (Matrix.toLin' Aᵀ).comp (LinearMap.proj i)) := by
    ext1 x
    funext i j
    change (x * A) i j = Matrix.toLin' Aᵀ (x i) j
    simp [Matrix.mul_apply, Matrix.toLin'_apply', Matrix.vecMul_apply_eq_sum]
  let L : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ) :=
    LinearMap.pi fun i : Fin 4 => (Matrix.toLin' Aᵀ).comp (LinearMap.proj i)
  have he : L.det = A.det ^ 4 := by
    unfold L
    rw [LinearMap.det_pi]
    simp [LinearMap.det_toLin', Matrix.det_transpose]
  exact (congrArg LinearMap.det h).trans he

private theorem det_matrixConjLinear4 (P : M4) (hP : P.det ≠ 0) :
    (matrixConjLinear4 P).det = 1 := by
  let e := Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ
  have h : (LinearMap.mulLeft ℝ P : M4 →ₗ[ℝ] M4) = e.toLinearMap.comp
      ((LinearMap.mulRight ℝ Pᵀ).comp e.symm.toLinearMap) := by
    ext A i j
    change (P * A) i j = (Aᵀ * Pᵀ)ᵀ i j
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [matrixConjLinear4, LinearMap.det_comp, h, LinearMap.det_conj,
    det_matrixMulRight4, det_matrixMulRight4, Matrix.det_transpose, Matrix.det_nonsing_inv]
  rw [Ring.inverse_eq_inv]
  simp [pow_ne_zero 4 hP]

private theorem abs_det_transposeLinear4 :
    |(Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap.det| = 1 := by
  let T := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap
  have h : T.comp T = LinearMap.id := by
    ext x i j
    rfl
  have hsq : (T.det) ^ 2 = 1 := by
    simpa [LinearMap.det_comp, pow_two] using congrArg LinearMap.det h
  have hn := sq_abs T.det
  nlinarith [abs_nonneg T.det]

def quarticMatrixChartDiff4 (x : M4) : M4 →L[ℝ] M4 :=
  ((matrixConjLinear4 (chartFrame4 x)).comp
    ((Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap.comp
      ((triangularChartDiff4 (x 3)).comp (rowMap4 (chartFrame4 x)⁻¹)))).toContinuousLinearMap

theorem quarticMatrixChart_hasFDerivAt4 (x : M4) (hx : (chartFrame4 x).det ≠ 0) :
    HasFDerivAt quarticMatrixChart4 (quarticMatrixChartDiff4 x) x := by
  let P := chartFrame4 x
  let C := chartCompanion4 x
  let L := frameLinear4.toContinuousLinearMap
  let K := companionLinear4.toContinuousLinearMap
  have hP : HasFDerivAt chartFrame4 L x := by
    exact L.hasFDerivAt.add_const _
  have hC : HasFDerivAt chartCompanion4 K x := by
    rw [show chartCompanion4 = fun y => companionLinear4 y + companionMatrix4 (fun _ => 0) from
      funext chartCompanion4_eq_add]
    exact K.hasFDerivAt.add_const _
  obtain ⟨g,hg⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hx)
  have hgi : (↑g⁻¹ : M4) = P⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hg, Ring.inverse_unit]
  have hi : HasFDerivAt (fun y : M4 => (chartFrame4 y)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ M4 P⁻¹ P⁻¹).comp L) x := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) g
    rw [hg, hgi] at h
    have hi := h.comp x hP
    rw [show Ring.inverse ∘ chartFrame4 = fun y => (chartFrame4 y)⁻¹ from
      funext fun y => (Matrix.nonsing_inv_eq_ringInverse _).symm] at hi
    exact hi
  have H := (hP.mul' hC).mul' hi
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hx)
  change HasFDerivAt (fun y => (chartFrame4 y * chartCompanion4 y) * (chartFrame4 y)⁻¹) _ x at H
  change HasFDerivAt (fun y => (chartFrame4 y * chartCompanion4 y) * (chartFrame4 y)⁻¹) _ x
  apply H.congr_fderiv
  symm
  ext1 u
  change P * ((companionLinear4 (rowMap4 P⁻¹ u) +
      frameLinear4 (rowMap4 P⁻¹ u) * C -
      C * frameLinear4 (rowMap4 P⁻¹ u))) * P⁻¹ = _
  simp only [frameLinear4_rowMap4, companionLinear4_rowMap4]
  change P * (companionLinear4 u + (P⁻¹ * frameLinear4 u) * C -
      C * (P⁻¹ * frameLinear4 u)) * P⁻¹ =
    (P * C) * (-(P⁻¹ * frameLinear4 u * P⁻¹)) +
      (P * companionLinear4 u + frameLinear4 u * C) * P⁻¹
  simp only [mul_add, mul_sub, add_mul, sub_mul]
  have hleft : P * (P⁻¹ * frameLinear4 u * C) = frameLinear4 u * C := by
    rw [← mul_assoc, ← mul_assoc, hPP, one_mul]
  rw [hleft]
  noncomm_ring

theorem quarticMatrixChart_abs_det4 (x : M4) (hx : (chartFrame4 x).det ≠ 0) :
    |(quarticMatrixChartDiff4 x).det| = |(chartFrame4 x).det|⁻¹ ^ 3 := by
  change |((matrixConjLinear4 (chartFrame4 x)).comp
    ((Matrix.transposeLinearEquiv (Fin 4) (Fin 4) ℝ ℝ).toLinearMap.comp
      ((triangularChartDiff4 (x 3)).comp (rowMap4 (chartFrame4 x)⁻¹)))).det| = _
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp,
    det_matrixConjLinear4 _ hx, triangularChartDiff4_det, rowMap4_det,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, abs_mul, abs_mul, abs_mul, abs_one, one_mul,
    abs_det_transposeLinear4, one_mul, abs_pow, abs_inv, one_mul]

/-- Entrywise Lebesgue change of variables, prior to dividing out the
centralizer. The same chart covers all three real signatures. -/
theorem quarticMatrixChart_integral4 (F : M4 → ℂ) :
    (∫ A in quarticMatrixChartRange4, F A ∂μ₄) =
      ∫ x in quarticMatrixChartDomain4,
        (|(chartFrame4 x).det|⁻¹ ^ 3 : ℝ) • F (quarticMatrixChart4 x) ∂μ₄ := by
  rw [← quarticMatrixChart_image]
  let H : NormedAddCommGroup M4 := Matrix.linftyOpNormedAddCommGroup
  let : @BorelSpace M4 H.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    inferInstanceAs (BorelSpace (Fin 4 → Fin 4 → ℝ))
  let : IsAddHaarMeasure (volume : Measure (Fin 4 → ℝ)) := isAddHaarMeasure_volume_pi (Fin 4)
  let : @IsAddHaarMeasure M4 H.toAddCommGroup.toAddGroup
      H.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ μ₄ := by
    change IsAddHaarMeasure (Measure.pi (fun _ : Fin 4 => (volume : Measure (Fin 4 → ℝ))))
    infer_instance
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ₄
    isOpen_quarticMatrixChartDomain4.measurableSet
    (fun x hx => (quarticMatrixChart_hasFDerivAt4 x hx.1).hasFDerivWithinAt)
    quarticMatrixChart_injOn F
  refine h.trans ?_
  apply setIntegral_congr_fun isOpen_quarticMatrixChartDomain4.measurableSet
  intro x hx
  change |(quarticMatrixChartDiff4 x).det| • F (quarticMatrixChart4 x) = _
  rw [quarticMatrixChart_abs_det4 x hx.1]

end TruthMines.Results.GL4BeyondEndoscopy
