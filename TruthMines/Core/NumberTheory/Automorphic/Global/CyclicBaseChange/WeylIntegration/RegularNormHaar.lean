/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.RegularNormLocus
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnitTransfer
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.GLMeasureBridge
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Conull regular norm locus for the native local group

The coordinate-polynomial result is transported through a genuine
base-field linear coordinate equivalence and the existing determinant
density between additive matrix Haar and multiplicative group Haar.
-/

@[expose] public section
noncomputable section

open MeasureTheory MeasureTheory.Measure Set Matrix Module NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open scoped Matrix.Norms.Operator

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (v : FinPlace K) (w : FinPlace L) (hw : w.place.comap (algebraMap K L) = v.place)
variable (n : ℕ)

local notation "F" => v.place.Completion
local notation "E" => w.place.Completion
local notation "M" => Matrix (Fin n) (Fin n) E
local notation "G" => FinitePlaceGL n w

/-- Almost every element for any Haar measure of the actual finite-place
general linear group has separable cyclic norm characteristic polynomial.
There is no unramifiedness restriction. -/
theorem ae_cyclicNorm_regular (μ : Measure G) [IsHaarMeasure μ] :
    letI := Place.mapAlgebra (algebraMap K L) hw
    ∀ σ : Gal(E/F), ∀ᵐ g ∂μ, (cyclicNorm σ n g).val.charpoly.Separable := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let := Place.mapAlgebra_finite (algebraMap K L) hw
  intro σ
  let b := Module.finBasis F M
  let e := b.equivFun.toContinuousLinearEquiv
  let m := Module.finrank F M
  let ν : Measure (Fin m → F) := Measure.pi (fun _ => v.place.dx)
  obtain ⟨p,hp,hp'⟩ := cyclicNorm_exceptional_polynomial b σ
  let Z : Set (Fin m → F) := {x | MvPolynomial.eval (fun l => algebraMap F E (x l)) p = 0}
  have hZv : ν Z = 0 := measure_zero_mvPolynomial_base v.place.dx
    (continuous_algebraMap F E) m p hp
  have hZ : MeasurableSet Z := (isClosed_singleton.preimage
    ((MvPolynomial.continuous_eval p).comp (continuous_pi fun i =>
      (continuous_algebraMap F E).comp (continuous_apply i)))).measurableSet
  let : IsAddHaarMeasure ((matrixMeasure w n).map e) :=
    e.isAddHaarMeasure_map _
  have hν : (matrixMeasure w n).map e ≪ ν :=
    absolutelyContinuous_isAddHaarMeasure _ _
  have hpre : matrixMeasure w n (e ⁻¹' Z) = 0 := by
    rw [← Measure.map_apply e.continuous.measurable hZ]
    exact hν hZv
  let S : Set G := {g | ¬ (cyclicNorm σ n g).val.charpoly.Separable}
  have hS : S = (fun g : G => g.val) ⁻¹' (e ⁻¹' Z) := by
    ext g
    exact (hp' g).symm
  have hm : MeasurableSet S := by
    rw [hS]
    exact (hZ.preimage e.continuous.measurable).preimage
      (matrixVal_isOpenEmbedding w n).continuous.measurable
  have hS₀ : invertibleMatrixMeasure w n S = 0 := by
    rw [invertibleMatrixMeasure,Measure.comap_apply _ (matrixVal_isOpenEmbedding w n).injective
      (fun _ hs => (matrixVal_isOpenEmbedding w n).measurableEmbedding.measurableSet_image.mpr hs)
      _ hm]
    apply measure_mono_null _ hpre
    rw [hS]
    exact image_preimage_subset _ _
  have hS₁ : determinantWeightedMatrixMeasure w n S = 0 :=
    withDensity_absolutelyContinuous _ _ hS₀
  have : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → E))
  let : LocallyCompactSpace G := (matrixVal_isOpenEmbedding w n).locallyCompactSpace
  let : SecondCountableTopology G := generalLinearGroup_secondCountable n
  have hμ := absolutelyContinuous_isHaarMeasure μ (determinantWeightedMatrixMeasure w n)
  rw [ae_iff]
  exact hμ hS₁

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
