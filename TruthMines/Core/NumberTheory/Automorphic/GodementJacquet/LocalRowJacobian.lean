/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.RestrictedProduct
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Determinant Jacobian of an invertible vector map at any place

An elementary-matrix calculation for self-dual product measure gives the
formula for every additive Haar normalization by uniqueness. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory MeasureTheory.Measure Set NumberField
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal NNReal Classical
namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
private theorem map_localVectorMeasure_diagonal {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (D : Fin n → v.Completion) (hD : (Matrix.diagonal D).det ≠ 0) :
    (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D)) =
      ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) •
        localVectorMeasure (Fin n) K v := by
  have hne (i : Fin n) : D i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by simpa [Matrix.det_diagonal] using hD) i (Finset.mem_univ i)
  let a (i : Fin n) : v.Completionˣ := Units.mk0 (D i) (hne i)
  have hpos : 0 < v.moduleCharacter (Matrix.diagonal D).det :=
    v.moduleCharacter_pos (Units.mk0 _ hD)
  have hnormal :
      ENNReal.ofReal (v.moduleCharacter (Matrix.diagonal D).det) •
        (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D)) =
      localVectorMeasure (Fin n) K v := by
    unfold localVectorMeasure
    refine (Measure.pi_eq fun S hS => ?_).symm
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (Matrix.toLin' (Matrix.diagonal D)).continuous_of_finiteDimensional.measurable
        (MeasurableSet.univ_pi hS)]
    have hpre : (Matrix.toLin' (Matrix.diagonal D)) ⁻¹' Set.univ.pi S =
        Set.univ.pi fun i : Fin n => (D i * ·) ⁻¹' S i := by
      ext x
      simp [Matrix.diagonal_toLin']
    rw [hpre, Measure.pi_pi, Matrix.det_diagonal, map_prod,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => v.moduleCharacter_nonneg (D i)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hm := congrArg (fun μ : Measure v.Completion => μ (S i)) (v.map_mul_dx (a i))
    change (Measure.map (D i * ·) v.dx) (S i) =
      (ENNReal.ofReal ((v.moduleCharacter (D i))⁻¹) • v.dx) (S i) at hm
    rw [Measure.map_apply (by fun_prop) (hS i), Measure.smul_apply, smul_eq_mul] at hm
    have hunit : v.moduleCharacter (D i) ≠ 0 := (v.moduleCharacter_pos (a i)).ne'
    rw [hm, ← mul_assoc, ← ENNReal.ofReal_mul (v.moduleCharacter_nonneg (D i)),
      mul_inv_cancel₀ hunit, ENNReal.ofReal_one, one_mul]
  have hcancel :
      ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) *
        ENNReal.ofReal (v.moduleCharacter (Matrix.diagonal D).det) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D))
      = ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) •
          (ENNReal.ofReal (v.moduleCharacter (Matrix.diagonal D).det) •
            (localVectorMeasure (Fin n) K v).map (Matrix.toLin' (Matrix.diagonal D))) := by
        rw [smul_smul, hcancel, one_smul]
    _ = _ := congrArg (ENNReal.ofReal ((v.moduleCharacter (Matrix.diagonal D).det)⁻¹) • ·) hnormal

private theorem map_localVectorMeasure_transvection {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (tr : Matrix.TransvectionStruct (Fin n) v.Completion) :
    (localVectorMeasure (Fin n) K v).map (Matrix.toLin' tr.toMatrix) =
      localVectorMeasure (Fin n) K v := by
  have htr : Measurable (Matrix.toLin' tr.toMatrix) :=
    (Matrix.toLin' tr.toMatrix).continuous_of_finiteDimensional.measurable
  refine Measure.ext fun S hS => ?_
  calc ((localVectorMeasure (Fin n) K v).map (Matrix.toLin' tr.toMatrix)) S
      = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) (Matrix.toLin' tr.toMatrix x)
          ∂localVectorMeasure (Fin n) K v :=
        (lintegral_indicator_one hS).symm.trans (lintegral_map (measurable_one.indicator hS) htr)
    _ = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x ∂localVectorMeasure (Fin n) K v := by
        unfold localVectorMeasure
        let f := S.indicator fun _ => (1 : ℝ≥0∞)
        have hf : Measurable f := measurable_one.indicator hS
        change (∫⁻ x, (f ∘ Matrix.toLin' tr.toMatrix) x ∂Measure.pi (fun _ : Fin n => v.dx)) = _
        refine lintegral_eq_of_lmarginal_eq {tr.i} (hf.comp htr) hf ?_
        simp only [lmarginal_singleton, Function.comp_apply]
        funext x
        rcases tr with ⟨i, j, hij, c⟩
        simp [Matrix.transvection, Matrix.single_mulVec, hij.symm, ← Function.update_add,
          lintegral_add_right_eq_self (fun z => f (Function.update x i z))]
        rfl
    _ = (localVectorMeasure (Fin n) K v) S := lintegral_indicator_one hS

private theorem map_localVectorMeasure_toLin {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (M : Matrix (Fin n) (Fin n) v.Completion) (hM : M.det ≠ 0) :
    (localVectorMeasure (Fin n) K v).map (Matrix.toLin' M) =
      ENNReal.ofReal ((v.moduleCharacter M.det)⁻¹) • localVectorMeasure (Fin n) K v := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun A => (localVectorMeasure (Fin n) K v).map (Matrix.toLin' A) =
      ENNReal.ofReal ((v.moduleCharacter A.det)⁻¹) • localVectorMeasure (Fin n) K v) M hM
    (map_localVectorMeasure_diagonal v) ?_ ?_
  · intro tr
    rw [Matrix.TransvectionStruct.det, map_one, inv_one, ENNReal.ofReal_one, one_smul]
    exact map_localVectorMeasure_transvection v tr
  · intro A B _ _ hA hB
    have hAm := (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
    have hBm := (Matrix.toLin' B).continuous_of_finiteDimensional.measurable
    rw [Matrix.toLin'_mul, LinearMap.coe_comp, ← Measure.map_map hAm hBm, hB,
      Measure.map_smul _ hAm.aemeasurable, hA, smul_smul, Matrix.det_mul, map_mul, mul_inv,
      mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (v.moduleCharacter_nonneg A.det))]

/-- The module of an invertible linear map is independent of the chosen
additive Haar measure. This includes both self-dual and unit-lattice volume. -/
theorem map_vectorHaar_toLin {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (v : Place K) (A : Matrix (Fin n) (Fin n) v.Completion) (hA : A.det ≠ 0)
    (μ : Measure (Fin n → v.Completion)) [μ.IsAddHaarMeasure] :
    μ.map (Matrix.toLin' A) = ENNReal.ofReal ((v.moduleCharacter A.det)⁻¹) • μ := by
  let ν := localVectorMeasure (Fin n) K v
  have he := isAddLeftInvariant_eq_smul μ ν
  conv_lhs => rw [he]
  rw [Measure.map_smul _ (Matrix.toLin' A).continuous_of_finiteDimensional.measurable.aemeasurable]
  change _ • (localVectorMeasure (Fin n) K v).map (Matrix.toLin' A) = _
  rw [map_localVectorMeasure_toLin v A hA, smul_comm]
  exact congrArg (fun m => ENNReal.ofReal ((v.moduleCharacter A.det)⁻¹) • m) he.symm
end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
