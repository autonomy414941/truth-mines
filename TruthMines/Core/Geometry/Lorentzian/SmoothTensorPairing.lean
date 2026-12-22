module

public import TruthMines.Core.Geometry.Lorentzian.ChartFrame

/-!
# Smooth evaluations of genuine covariant two-tensors in a manifold chart

These facts apply to an arbitrary smooth bilinear tensor, not merely a metric.
In particular they work for both prescribed forms of a hypersurface.
-/
@[expose] public section
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.AtlasChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

theorem smooth_bilinear_frame {K : (p : M) → TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ}
    (sK : ContMDiff I₀ ((I₀).prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x →L[ℝ] ℝ) q (K q)))
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (v w : E) {p : M} (hp : p ∈ c.source) :
    ContMDiffAt I₀ 𝓘(ℝ,ℝ) ∞ (fun q : M => (K q (field c v q) (field c w q) : ℝ)) p := by
  have hf : ContMDiffAt I₀ ((I₀).prod 𝓘(ℝ,ℝ)) ∞ (fun q =>
      TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q (K q (field c v q) (field c w q))) p :=
    (sK p).clm_bundle_apply₂ (field_smooth c hc v hp) (field_smooth c hc w hp)
  exact (Bundle.contMDiffAt_section p).mp hf

theorem smooth_bilinear_coordinates {K : (p : M) → TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ}
    (sK : ContMDiff I₀ ((I₀).prod 𝓘(ℝ,E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M => TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x →L[ℝ] ℝ) q (K q)))
    (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (v w : E) {z : E} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (fun y : E => (K (c.symm y) (field c v (c.symm y)) (field c w (c.symm y)) : ℝ)) z :=
  ((smooth_bilinear_frame sK c hc v w (c.map_target hz)).comp z
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz)).contDiffAt

end TruthMines.Core.Geometry.Lorentzian.AtlasChart
