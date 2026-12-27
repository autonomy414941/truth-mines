module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Uniform Euclidean sphere probability

Normalize Mathlib's actual surface measure and prove invariance under every
ambient real linear isometry. This is the reference measure for the classical
directional-statistics family and for quaternionic compact group models.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace BigOperators Topology

noncomputable section

variable (n : ℕ) [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => Metric.sphere (0 : E) 1

/-- Uniform probability on the actual Euclidean unit sphere. -/
def uniformSphere : Measure S :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance : IsProbabilityMeasure (uniformSphere n) := by
  constructor
  have hn : (volume : Measure E).toSphere univ ≠ 0 :=
    fun h => (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

omit [NeZero n] in
theorem sphere_norm (x : S) : ‖(x : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.2

/-- The action on the sphere induced by a Euclidean linear isometry. -/
def sphereMap (U : E ≃ₗᵢ[ℝ] E) (x : S) : S :=
  ⟨U x.1, by simpa only [Metric.mem_sphere, dist_zero_right, U.norm_map] using sphere_norm n x⟩

omit [NeZero n] in
theorem continuous_sphereMap (U : E ≃ₗᵢ[ℝ] E) : Continuous (sphereMap n U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem map_uniformSphere (U : E ≃ₗᵢ[ℝ] E) :
    (uniformSphere n).map (sphereMap n U) = uniformSphere n := by
  have hm : Measurable (sphereMap n U) := (continuous_sphereMap n U).measurable
  have ha : ((volume : Measure E).toSphere).map (sphereMap n U) =
      (volume : Measure E).toSphere := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
      Measure.toSphere_apply' _ hs]
    have heq : Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap n U ⁻¹' s)) =
        U ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
      ext q
      constructor
      · rintro ⟨r, hr, y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r, hr, U x.1, ⟨sphereMap n U x, hx, rfl⟩, (U.map_smul r x.1).symm⟩
      · rintro ⟨r, hr, y, ⟨x, hx, rfl⟩, hq⟩
        let z := sphereMap n U.symm x
        have hz : sphereMap n U z = x := by
          apply Subtype.ext
          exact U.apply_symm_apply x.1
        refine ⟨r, hr, z.1, ⟨z, ?_, rfl⟩, ?_⟩
        · simpa [hz] using hx
        · apply U.injective
          rw [U.map_smul]
          change r • U (U.symm x.1) = U q
          rw [U.apply_symm_apply]
          exact hq
    rw [heq]
    congr 1
    change (volume : Measure E) (U.toHomeomorph ⁻¹' _) = _
    rw [← U.toHomeomorph.measurableEmbedding.map_apply]
    change (volume : Measure E).map U _ = _
    rw [U.measurePreserving.map_eq]
  rw [uniformSphere, Measure.map_smul _ hm.aemeasurable, ha]

/-- A unit reference axis in the Euclidean space. -/
def axis : E := EuclideanSpace.single 0 1

@[simp] theorem norm_axis : ‖axis n‖ = 1 := by
  simp [axis]

/-- Linear statistic in an arbitrary Euclidean direction. -/
def projection (a : E) (x : S) : ℝ := inner ℝ a x.1

omit [NeZero n] in
theorem continuous_projection (a : E) : Continuous (projection n a) :=
  continuous_const.inner continuous_subtype_val

omit [NeZero n] in
theorem abs_projection_le_norm (a : E) (x : S) : |projection n a x| ≤ ‖a‖ := by
  simpa [projection, sphere_norm n x] using abs_real_inner_le_norm a x.1

end
end TruthMines.Core.Probability.VonMisesFisher
