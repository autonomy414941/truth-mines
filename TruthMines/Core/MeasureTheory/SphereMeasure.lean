module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Euclidean sphere surface measure and its orthogonal action

Shared orthogonal sphere action originally used in the Boltzmann collision
symmetry, together with normalized surface probability.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace Pointwise ENNReal

namespace TruthMines.Core.MeasureTheory.SphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action of a linear isometry on the unit sphere. -/
def sphereMap (R : E ≃ₗᵢ[ℝ] E) (ω : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨R ω, by simp⟩

@[simp] theorem coe_sphereMap (R : E ≃ₗᵢ[ℝ] E) (ω : sphere (0 : E) 1) :
    (sphereMap R ω : E) = R ω := rfl

theorem continuous_sphereMap (R : E ≃ₗᵢ[ℝ] E) : Continuous (sphereMap R) :=
  (R.continuous.comp continuous_subtype_val).subtype_mk _

variable [MeasurableSpace E] [BorelSpace E]

/-- The action of a linear isometry on the unit sphere, as a measurable equivalence. -/
def sphereEquiv (R : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toFun := sphereMap R
  invFun := sphereMap R.symm
  left_inv ω := Subtype.ext (R.symm_apply_apply ω)
  right_inv ω := Subtype.ext (R.apply_symm_apply ω)
  measurable_toFun := (continuous_sphereMap R).measurable
  measurable_invFun := (continuous_sphereMap R.symm).measurable

variable [FiniteDimensional ℝ E]

/-- Linear isometries preserve the surface measure of the unit sphere. -/
theorem measurePreserving_sphereEquiv (R : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereEquiv R) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  refine ⟨(sphereEquiv R).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (sphereEquiv R).measurable hs,
    Measure.toSphere_apply' _ ((sphereEquiv R).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (sphereEquiv R ⁻¹' s) : Set E) =
      R ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨sphereMap R ω, hω, rfl⟩, (R.map_smul r (ω : E)).symm⟩
    · rintro ⟨r, hr, _, ⟨η, hη, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨sphereMap R.symm η, ?_, rfl⟩, ?_⟩
      · change sphereEquiv R ((sphereEquiv R).symm η) ∈ s
        rwa [MeasurableEquiv.apply_symm_apply]
      · apply R.injective
        change R (r • R.symm (η : E)) = R x
        rw [R.map_smul, R.apply_symm_apply]
        exact hx
  rw [hset]
  exact R.measurePreserving.measure_preimage_emb R.toHomeomorph.measurableEmbedding _

variable (E) in
/-- Normalized Euclidean surface measure. It is probability in every
nonzero finite-dimensional real inner product space. -/
def uniformSphere : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance [Nontrivial E] : IsProbabilityMeasure (uniformSphere E) := by
  constructor
  have hn : (volume : Measure E).toSphere univ ≠ 0 :=
    fun h => (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

/-- An orthogonal isometry preserves normalized surface measure. -/
@[simp] theorem map_uniformSphere (R : E ≃ₗᵢ[ℝ] E) :
    (uniformSphere E).map (sphereMap R) = uniformSphere E := by
  have h := (measurePreserving_sphereEquiv R).map_eq
  change ((volume : Measure E).toSphere).map (sphereMap R) = _ at h
  rw [uniformSphere, Measure.map_smul _ (continuous_sphereMap R).measurable.aemeasurable, h]

end TruthMines.Core.MeasureTheory.SphereMeasure
