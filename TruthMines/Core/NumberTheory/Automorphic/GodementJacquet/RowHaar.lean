/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RowVolume
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IntegralMatrix
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.MeasureTheory.Group.LIntegral

/-! The Haar multiplier of a linear automorphism of a finite-place row. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set NumberField TopologicalSpace
open scoped ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v

/-- Actual right multiplication of a row by a local general-linear element. -/
def rowRightEquiv (g : Gv) : (Fin n → Fv) ≃ₗ[Fv] Fin n → Fv where
  toLinearMap := g.val.vecMulLinear
  invFun := g⁻¹.val.vecMulLinear
  left_inv r := by
    change (r ᵥ* g.val) ᵥ* g⁻¹.val = r
    rw [Matrix.vecMul_vecMul]
    change r ᵥ* (g * g⁻¹).val = r
    rw [mul_inv_cancel, show (1 : Gv).val = 1 from rfl, Matrix.vecMul_one]
  right_inv r := by
    change (r ᵥ* g⁻¹.val) ᵥ* g.val = r
    rw [Matrix.vecMul_vecMul]
    change r ᵥ* (g⁻¹ * g).val = r
    rw [inv_mul_cancel, show (1 : Gv).val = 1 from rfl, Matrix.vecMul_one]

@[simp] theorem rowRightEquiv_apply (g : Gv) (r : Fin n → Fv) :
    rowRightEquiv v g r = r ᵥ* g.val := rfl

theorem rowRightEquiv_apply_mul (g h : Gv) (r : Fin n → Fv) :
    rowRightEquiv v (g * h) r = rowRightEquiv v h (rowRightEquiv v g r) := by
  simp only [rowRightEquiv_apply, Units.val_mul, Matrix.vecMul_vecMul]

instance rowMeasure_sigmaFinite (n : ℕ) : SigmaFinite (rowMeasure v n) := by
  unfold rowMeasure
  infer_instance

instance rowMeasure_isAddHaar (n : ℕ) : IsAddHaarMeasure (rowMeasure v n) := by
  unfold rowMeasure
  infer_instance

theorem rowBall_zero_mem_iff (r : Fin n → Fv) :
    r ∈ rowBall v n 0 ↔ ∀ i, r i ∈ (Place.subring (Place.fin v) : Set Fv) := by
  simp [rowBall, coordinateBall]

theorem rowRight_preserves_integer (g : Gv)
    (hg : g ∈ finitePlaceIntegralSubgroup n v) {r : Fin n → Fv}
    (hr : r ∈ rowBall v n 0) :
    rowRightEquiv v g r ∈ rowBall v n 0 := by
  apply (rowBall_zero_mem_iff v _).2
  intro j
  have h := Minuscule.hasIntegralEntries_of_integralGroup v ⟨g,hg⟩
  change (∑ i, r i * g.val i j) ∈ (Place.subring (Place.fin v) : Set Fv)
  exact (Place.subring (Place.fin v)).sum_mem
    (fun i _ => (Place.subring (Place.fin v)).mul_mem ((rowBall_zero_mem_iff v r).1 hr i) (h i j))

/-- Inverse Tate module of the determinant, read as a nonnegative measure scalar. -/
def determinantInverseModule (A : Matrix (Fin n) (Fin n) Fv) : ℝ≥0∞ :=
  ENNReal.ofReal (((Place.fin v).moduleCharacter A.det)⁻¹)

theorem determinantInverseModule_mul (A B : Matrix (Fin n) (Fin n) Fv) :
    determinantInverseModule v (A * B) =
      determinantInverseModule v A * determinantInverseModule v B := by
  unfold determinantInverseModule
  rw [Matrix.det_mul, map_mul, mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.mpr ((Place.fin v).moduleCharacter_nonneg _))]

private theorem map_rowMeasure_column_diagonal (D : Fin n → Fv)
    (hD : (Matrix.diagonal D).det ≠ 0) :
    (rowMeasure v n).map (Matrix.toLin' (Matrix.diagonal D)) =
      determinantInverseModule v (Matrix.diagonal D) • rowMeasure v n := by
  let m := (Place.fin v).moduleCharacter
  have hne (i : Fin n) : D i ≠ 0 :=
    Finset.prod_ne_zero_iff.1 (by simpa [Matrix.det_diagonal] using hD) i (Finset.mem_univ i)
  let a (i : Fin n) : Fvˣ := Units.mk0 (D i) (hne i)
  have hpos : 0 < m (Matrix.diagonal D).det :=
    (Place.fin v).moduleCharacter_pos (Units.mk0 _ hD)
  have hnormal :
      ENNReal.ofReal (m (Matrix.diagonal D).det) •
        (rowMeasure v n).map (Matrix.toLin' (Matrix.diagonal D)) = rowMeasure v n := by
    unfold rowMeasure
    refine (Measure.pi_eq fun S hS ↦ ?_).symm
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply
      (Matrix.toLin' (Matrix.diagonal D)).continuous_of_finiteDimensional.measurable
      (MeasurableSet.univ_pi hS)]
    have hpre : (Matrix.toLin' (Matrix.diagonal D)) ⁻¹' Set.univ.pi S =
        Set.univ.pi (fun i : Fin n => (D i * ·) ⁻¹' S i) := by
      ext x
      simp [Matrix.diagonal_toLin']
    rw [hpre, Measure.pi_pi, Matrix.det_diagonal, map_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Place.fin v).moduleCharacter_nonneg (D i)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hm := congrArg (fun μ : Measure Fv => μ (S i)) (unitAdditiveHaar_map_mul v (a i))
    change (Measure.map (D i * ·) (unitAdditiveHaar v)) (S i) =
      (ENNReal.ofReal ((m (D i))⁻¹) • unitAdditiveHaar v) (S i) at hm
    rw [Measure.map_apply (by fun_prop) (hS i), Measure.smul_apply, smul_eq_mul] at hm
    have hunit : m (D i) ≠ 0 := ((Place.fin v).moduleCharacter_pos (a i)).ne'
    rw [hm, ← mul_assoc, ← ENNReal.ofReal_mul ((Place.fin v).moduleCharacter_nonneg (D i))]
    change ENNReal.ofReal (m (D i) * (m (D i))⁻¹) * _ = _
    simp [hunit]
  have hcancel :
      determinantInverseModule v (Matrix.diagonal D) *
        ENNReal.ofReal (m (Matrix.diagonal D).det) = 1 := by
    rw [determinantInverseModule, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc
    _ = determinantInverseModule v (Matrix.diagonal D) •
        (ENNReal.ofReal (m (Matrix.diagonal D).det) •
          (rowMeasure v n).map (Matrix.toLin' (Matrix.diagonal D))) := by
      rw [smul_smul, hcancel, one_smul]
    _ = _ := congrArg (determinantInverseModule v (Matrix.diagonal D) • ·) hnormal

/-- A shear acts in only one coordinate and is a translation in that fibre.
This uses the marginal argument underlying Mathlib's real change of variables,
with the true local additive Haar measure in place of real Lebesgue measure. -/
private theorem map_rowMeasure_column_transvection (t : Matrix.TransvectionStruct (Fin n) Fv) :
    (rowMeasure v n).map (Matrix.toLin' t.toMatrix) = rowMeasure v n := by
  have ht : Measurable (Matrix.toLin' t.toMatrix) :=
    (Matrix.toLin' t.toMatrix).continuous_of_finiteDimensional.measurable
  refine Measure.ext (fun S hS => ?_)
  calc
    _ = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) (Matrix.toLin' t.toMatrix x)
        ∂rowMeasure v n := by
      exact (lintegral_indicator_one hS).symm.trans
        (lintegral_map (measurable_one.indicator hS) ht)
    _ = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂rowMeasure v n := by
      unfold rowMeasure
      let f := S.indicator (fun _ => (1 : ℝ≥0∞))
      have hf : Measurable f := measurable_one.indicator hS
      change ∫⁻ x, (f ∘ Matrix.toLin' t.toMatrix) x ∂Measure.pi (fun _ => unitAdditiveHaar v) = _
      refine lintegral_eq_of_lmarginal_eq {t.i} (hf.comp ht) hf ?_
      simp only [lmarginal_singleton, Function.comp_apply]
      funext x
      rcases t with ⟨i, j, hij, a⟩
      simp [Matrix.transvection, Matrix.single_mulVec, hij.symm, ← Function.update_add,
        lintegral_add_right_eq_self (fun z => f (Function.update x i z))]
      rfl
    _ = _ := lintegral_indicator_one hS

private theorem map_rowMeasure_column (A : Matrix (Fin n) (Fin n) Fv) (hA : A.det ≠ 0) :
    (rowMeasure v n).map (Matrix.toLin' A) =
      determinantInverseModule v A • rowMeasure v n := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ A hA
  · exact map_rowMeasure_column_diagonal v
  · intro t
    simpa [determinantInverseModule] using map_rowMeasure_column_transvection v t
  · intro B C _ _ hB hC
    have hBm := (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
    have hCm := (Matrix.toLin' C).continuous_of_finiteDimensional.measurable
    rw [Matrix.toLin'_mul, LinearMap.coe_comp, ← Measure.map_map hBm hCm, hC,
      Measure.map_smul _ hBm.aemeasurable, hB, smul_smul, determinantInverseModule_mul,
      mul_comm]

/-- The actual finite-place row change of variables, with the normalized
Tate module (rather than the underlying norm on the completion). -/
theorem map_rowMeasure_right (g : Gv) :
    (rowMeasure v n).map (rowRightEquiv v g) =
      determinantInverseModule v g.val • rowMeasure v n := by
  have h := map_rowMeasure_column v g.valᵀ (by simpa using g.det_ne_zero)
  rw [determinantInverseModule, Matrix.det_transpose] at h
  have he : (Matrix.toLin' g.valᵀ : (Fin n → Fv) → (Fin n → Fv)) =
      (rowRightEquiv v g : (Fin n → Fv) → (Fin n → Fv)) := by
    funext x
    rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, rowRightEquiv_apply]
    exact Matrix.mulVec_transpose _ _
  rw [he] at h
  exact h

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
