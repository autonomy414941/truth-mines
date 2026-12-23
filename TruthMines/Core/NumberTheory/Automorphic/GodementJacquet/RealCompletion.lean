/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealPlaceHaar
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct

import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar

/-! # Transport to a real completion

The native completion and adelic local factor use the existing arithmetic
equivalence with the real field. The transported measures are compatible
with the arithmetic additive Haar and determinant module character.
-/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open scoped ENNReal Matrix.Norms.Operator SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

variable {K : Type*} [Field K] [NumberField K]
variable {w : InfinitePlace K}

/-- The completion isomorphism applied to each matrix entry. -/
def realPlaceMatrixEquiv (n : ℕ) (hw : w.IsReal) :
    Matrix (Fin n) (Fin n) (Place.inf w).Completion ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Place.Infinity.equivReal hw).mapMatrix

@[simp] theorem realPlaceMatrixEquiv_apply (n : ℕ) (hw : w.IsReal)
    (A : Matrix (Fin n) (Fin n) (Place.inf w).Completion) (i j : Fin n) :
    realPlaceMatrixEquiv n hw A i j = Place.Infinity.equivReal hw (A i j) := by
  simp [realPlaceMatrixEquiv]

/-- The induced continuous multiplicative equivalence on the native local
factor of the adelic general linear group. -/
def realPlaceGL (n : ℕ) (hw : w.IsReal) :
    PlaceGL n (Place.inf w) ≃ₜ* Gn n ℝ where
  toMulEquiv := {
    toFun := GeneralLinearGroup.map (Place.Infinity.equivReal hw).toRingEquiv.toRingHom
    invFun := GeneralLinearGroup.map (Place.Infinity.equivReal hw).symm.toRingEquiv.toRingHom
    left_inv := fun g => Units.ext (by
      ext i j
      exact (Place.Infinity.equivReal hw).symm_apply_apply (g.val i j))
    right_inv := fun g => Units.ext (by
      ext i j
      exact (Place.Infinity.equivReal hw).apply_symm_apply (g.val i j))
    map_mul' := (GeneralLinearGroup.map
      (Place.Infinity.equivReal hw).toRingEquiv.toRingHom).map_mul }
  continuous_toFun := by
    apply Continuous.generalLinearGroup_map
    exact (Place.Infinity.equivReal hw).toLinearEquiv.toContinuousLinearEquiv.continuous
  continuous_invFun := by
    apply Continuous.generalLinearGroup_map
    exact (Place.Infinity.equivReal hw).symm.toLinearEquiv.toContinuousLinearEquiv.continuous

@[simp] theorem realPlaceGL_val (n : ℕ) (hw : w.IsReal)
    (g : PlaceGL n (Place.inf w)) :
    (realPlaceGL n hw g).val = realPlaceMatrixEquiv n hw g.val := by
  ext i j
  rw [realPlaceMatrixEquiv_apply]
  rfl

/-- The local matrix-entry measure from the same scalar measure used by
arithmetic Fourier analysis. -/
def infinitePlaceMatrixMeasure (n : ℕ) (w : InfinitePlace K) :
    Measure (Matrix (Fin n) (Fin n) (Place.inf w).Completion) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => (Place.inf w).dx

theorem realPlaceMatrix_measurePreserving (n : ℕ) (hw : w.IsReal) :
    MeasurePreserving (realPlaceMatrixEquiv n hw) (infinitePlaceMatrixMeasure n w)
      (realMatrixMeasure n) := by
  let e := (Place.Infinity.equivReal hw).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e.symm (volume : Measure ℝ) (Place.inf w).dx :=
    ⟨e.symm.measurable, (Place.dx_real hw).symm⟩
  have he' : MeasurePreserving e (Place.inf w).dx (volume : Measure ℝ) := he.symm
  exact measurePreserving_pi _ _ (fun i : Fin n => measurePreserving_pi _ _ (fun j : Fin n => he'))

/-- The compact-normalized multiplicative measure on the genuine real local
factor of the adelic group. -/
def realPlaceHaar (n : ℕ) (hw : w.IsReal) : Measure (PlaceGL n (Place.inf w)) :=
  (realGLHaar n).map (realPlaceGL n hw).symm

theorem realPlaceHaar_isHaar (n : ℕ) (hw : w.IsReal) :
    IsHaarMeasure (realPlaceHaar n hw) := by
  let : IsHaarMeasure (realGLHaar n) := realGLHaar_isHaar n
  exact (realPlaceGL n hw).symm.isHaarMeasure_map (realGLHaar n)

theorem realPlaceGL_measurePreserving (n : ℕ) (hw : w.IsReal) :
    MeasurePreserving (realPlaceGL n hw) (realPlaceHaar n hw) (realGLHaar n) := by
  let e := (realPlaceGL n hw).toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving e.symm (realGLHaar n) (realPlaceHaar n hw) :=
    ⟨e.symm.measurable, rfl⟩
  exact h.symm

theorem realPlace_determinant_module (n : ℕ) (hw : w.IsReal)
    (g : PlaceGL n (Place.inf w)) :
    (Place.inf w).moduleCharacter g.val.det = |((realPlaceGL n hw) g).val.det| := by
  rw [Place.Infinity.moduleReal hw, realPlaceGL_val]
  congr 1
  exact RingHom.map_det (Place.Infinity.equivReal hw).toRingEquiv.toRingHom g.val

/-- The genuine Schwartz Gaussian on matrices over the real completion. -/
def realPlaceSchwartzGaussian (n : ℕ) (hw : w.IsReal) :
    𝓢(Matrix (Fin n) (Fin n) (Place.inf w).Completion, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv (𝕜 := ℂ) (F := ℂ)
    (realPlaceMatrixEquiv n hw).toLinearEquiv.toContinuousLinearEquiv
    (realMatrixSchwartzGaussian n)

theorem realPlaceSchwartzGaussian_apply (n : ℕ) (hw : w.IsReal)
    (A : Matrix (Fin n) (Fin n) (Place.inf w).Completion) :
    realPlaceSchwartzGaussian n hw A = matrixGaussian (realPlaceMatrixEquiv n hw A) :=
  realMatrixSchwartzGaussian_apply _

/-- The same Schwartz test is fixed by the actual arithmetic character
paired with the matrix trace, at every real place. -/
theorem realPlaceSchwartzGaussian_traceFourier (n : ℕ) (hw : w.IsReal)
    (Y : Matrix (Fin n) (Fin n) (Place.inf w).Completion) :
    let F := fun X : Matrix (Fin n) (Fin n) (Place.inf w).Completion =>
      (Place.inf w).psi (-Matrix.trace (X * Y)) * realPlaceSchwartzGaussian n hw X
    Integrable F (infinitePlaceMatrixMeasure n w) ∧
      (∫ X, F X ∂infinitePlaceMatrixMeasure n w) = realPlaceSchwartzGaussian n hw Y := by
  let e := (realPlaceMatrixEquiv n hw).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hTr (X : Matrix (Fin n) (Fin n) (Place.inf w).Completion) :
      Place.Infinity.equivReal hw (Matrix.trace (X * Y)) =
        Matrix.trace (realPlaceMatrixEquiv n hw X * realPlaceMatrixEquiv n hw Y) := by
    rw [← map_mul]
    simp only [Matrix.trace, Matrix.diag_apply, _root_.map_sum, realPlaceMatrixEquiv_apply]
  have hF (X : Matrix (Fin n) (Fin n) (Place.inf w).Completion) :
      (Place.inf w).psi (-Matrix.trace (X * Y)) * realPlaceSchwartzGaussian n hw X =
        matrixGaussianTraceKernel (realPlaceMatrixEquiv n hw Y) (e X) := by
    rw [Place.psi_inf_real hw, map_neg, hTr, realPlaceSchwartzGaussian_apply]
    rfl
  have hm : MeasurePreserving e (infinitePlaceMatrixMeasure n w) (realMatrixMeasure n) :=
    realPlaceMatrix_measurePreserving n hw
  have hg := matrixGaussian_traceFourier (realPlaceMatrixEquiv n hw Y)
  dsimp only
  rw [funext hF, realPlaceSchwartzGaussian_apply]
  exact ⟨hm.integrable_comp_of_integrable hg.1,
    (hm.integral_comp e.measurableEmbedding _).trans hg.2⟩

/-- The standard real gamma factor is the genuine spherical zeta
integral on the completion, with the arithmetic module character as
determinant weight. -/
theorem realPlaceSphericalGodementJacquet (n : ℕ) (hw : w.IsReal)
    (a : Fin n → ℂ) (s : ℂ) (hs : ∀ j, 0 < (s + a j).re) :
    let F := fun g : PlaceGL n (Place.inf w) =>
      realSphericalCoefficient a (realPlaceGL n hw g) *
        (realPlaceSchwartzGaussian n hw g.val *
          ((Place.inf w).moduleCharacter g.val.det : ℂ) ^ (s + ((n : ℂ) - 1) / 2))
    Integrable F (realPlaceHaar n hw) ∧ (∫ g, F g ∂realPlaceHaar n hw) =
      ∏ j : Fin n, Complex.Gammaℝ (s + a j) := by
  have hF (g : PlaceGL n (Place.inf w)) :
      realSphericalCoefficient a (realPlaceGL n hw g) *
        (realPlaceSchwartzGaussian n hw g.val *
          ((Place.inf w).moduleCharacter g.val.det : ℂ) ^ (s + ((n : ℂ) - 1) / 2)) =
      realSphericalZetaIntegrand a s (realPlaceGL n hw g) := by
    rw [realPlace_determinant_module n hw, realSphericalZetaIntegrand, localGaussianWeight,
      realPlaceSchwartzGaussian_apply, realPlaceGL_val]
  simp only [hF]
  let e := ((realPlaceGL n hw).toHomeomorph.toMeasurableEquiv)
  have hm : MeasurePreserving e (realPlaceHaar n hw) (realGLHaar n) :=
    realPlaceGL_measurePreserving n hw
  have hi := realSphericalZeta_group_integral a s hs
  exact ⟨hm.integrable_comp_of_integrable hi.1,
    (hm.integral_comp e.measurableEmbedding _).trans hi.2⟩

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
