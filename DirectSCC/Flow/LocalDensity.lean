module

public import DirectSCC.Flow.Volume
public import DirectSCC.Flow.Density

/-! # Volume change under the coordinate exponential, including critical points -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open MeasureTheory ManifoldDivergence
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
local notation "X" => EuclideanSpace ℝ (Fin 4)
local notation "I₀" => 𝓘(ℝ,X)
namespace Geometry
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace X M] [IsManifold I₀ ∞ M]
  [MeasurableSpace M] [BorelSpace M] (g : Geometry X M)
variable {c d : OpenPartialHomeomorph M X} {s : Set M} {ν : Measure M}


abbrev basis4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
lemma gram_mat (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {y : X} (hy : y ∈ c.target) :
    chartGram g.G.toPseudoRiemannianMetric c y =
      LinearMap.BilinForm.toMatrix basis4 (g.mat c y).toBilinForm := by
  have hr : range (I₀ : X → X) = univ := range_id
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  simp only [chartGram,hr,mfderivWithin_univ]
  let e : Fin 4 → X := fun i => EuclideanSpace.single i 1
  change g.G.form (c.symm y) (mfderiv I₀ I₀ c.symm y (e i)) (mfderiv I₀ I₀ c.symm y (e j)) =
    g.G.form (c.symm y) (AtlasChart.field c (basis4 i) (c.symm y))
      (AtlasChart.field c (basis4 j) (c.symm y))
  rw [AtlasChart.field_eq_inverse_derivative c hc hy,AtlasChart.field_eq_inverse_derivative c hc hy]
  simp [basis4,EuclideanSpace.basisFun_apply,e]

omit [MeasurableSpace M] [BorelSpace M] in
lemma density_coord (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {p : M} {v : X} (hv : v ∈ g.domain p) (hp : g.exp p v ∈ c.source) :
    g.density basis4 p v =
      |(fderiv ℝ (g.coords c p) v).det| *
        chartVolumeDensity g.G.toPseudoRiemannianMetric c (g.coords c p v) := by
  let B := (g.mat c (g.coords c p v)).toBilinForm
  let A := (fderiv ℝ (g.coords c p) v).toLinearMap
  have h : g.volumeMatrix basis4 p v = LinearMap.BilinForm.toMatrix basis4 (B.comp A A) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change g.volumeMatrix basis4 p v i j =
      g.mat c (c (g.exp p v)) (fderiv ℝ (g.coords c p) v (basis4 i))
        (fderiv ℝ (g.coords c p) v (basis4 j))
    rw [g.coord_deriv hc hv hp,g.coord_deriv hc hv hp,g.metric_coord hc hp]
    rfl
  unfold density chartVolumeDensity
  rw [h, LinearMap.BilinForm.toMatrix_comp basis4 basis4 B A A,
    sqrt_abs_det_congruence, LinearMap.det_toMatrix,g.gram_mat hc (c.map_source hp)]

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
