module

public import DirectSCC.Flow.Leg
public import DirectSCC.Flow.Terminal
public import DirectSCC.Flow.Stop

/-! # No singularity in the open segment of a timelike maximizer -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Flow

open GeodesicFlow GeodesicExponential Jacobi
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,E × E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

namespace Geometry
variable (g : Geometry E M) {p : M} {v w : E} {s t r : ℝ}

variable {ξ : TangentBundle 𝓘(ℝ,E) M} {c : OpenPartialHomeomorph M E}

lemma leg_chart (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (ht : t ∈ g.times ξ) (hp : g.geo ξ t ∈ c.source) (w : E) :
    chartField c (g.geo ξ) (g.leg ξ w) t =
      t • (fderiv ℝ (g.coords c ξ.1) (t • (ξ.2 : E)) w) := by
  let X : M → E →L[ℝ] E := fun p => mfderiv I₀ I₀ c p
  change X (g.geo ξ t) (g.leg ξ w t : E) = _
  have he := (g.line ht).2
  have hp' := he.symm ▸ hp
  rw [g.leg_eq ht,← he,← map_smul]
  exact (g.coord_deriv hc (g.line ht).1 hp' (t • w)).symm

lemma leg_stop (h : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hk : mfderiv I₀ I₀ (g.exp ξ.1) (t • (ξ.2 : E)) w = 0) :
    g.leg ξ w t = 0 ∧ alongRate g.D (g.geo ξ) (g.leg ξ w) t = 0 := by
  obtain ⟨c,hc,hp,hd⟩ := g.optimal_kernel h ht hk
  have hu := g.opt_times h (Ioo_subset_Icc_self ht)
  have hn := (geodesicTimeDomain_open g.D g.reg ξ).mem_nhds hu
  let F := g.coords c ξ.1
  let v : E := ξ.2
  have hS : g.exp ξ.1 (t • v) ∈ c.source := (g.line hu).2.symm ▸ hp
  have hsm : ContDiffAt ℝ ∞ F (t • v) := g.coord_smooth hc (g.line hu).1 hS
  have he : chartField c (g.geo ξ) (g.leg ξ w) =ᶠ[𝓝 t]
      fun s => s • (fderiv ℝ F (s • v) w) := by
    filter_upwards [hn,(g.geo_cont hu).eventually (c.open_source.eventually_mem hp)] with s hs hs'
    exact g.leg_chart hc hs hs' w
  have h0 : fderiv ℝ F (t • v) w = 0 := by
    unfold F
    rw [g.coord_deriv hc (g.line hu).1 hS,hk,map_zero]
  have h1 : chartField c (g.geo ξ) (g.leg ξ w) t = 0 := by
    rw [he.eq_of_nhds,h0,smul_zero]
  have h2 : deriv (chartField c (g.geo ξ) (g.leg ξ w)) t = 0 := by
    rw [he.deriv_eq]
    exact model_stop hsm h0 hd
  have ha := alongRate_chart g.D c hc hp
    ((maximalGeodesic_spec g.D g.reg ξ).1.1.contMDiffAt hn)
    ((g.leg_spec ξ w).1.1.contMDiffAt hn)
  rw [h1,h2,map_zero,zero_apply,add_zero] at ha
  have hi := (AtlasChart.deriv_invertible c hc hp).injective
  exact ⟨hi (h1.trans (map_zero _).symm),hi (ha.trans (map_zero _).symm)⟩

/-- The true maximal exponential has nonsingular differential strictly
inside each globally maximizing timelike segment. -/
theorem regular_inside (h : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Injective (mfderiv I₀ I₀ (g.exp ξ.1) (t • (ξ.2 : E))) := by
  apply (injective_iff_map_eq_zero _).2
  intro w hk
  have hu := g.opt_times h (Ioo_subset_Icc_self ht)
  have hj := (maximalGeodesic_spec g.D g.reg ξ).1
  have op := geodesicTimeDomain_open g.D g.reg ξ
  have hz := zero_isJacobi g.D g.reg g.tor op hj.1
  obtain ⟨hl,_,hd⟩ := g.leg_spec ξ w
  have hi := g.leg_stop h ht hk
  have he := jacobi_unique g.D g.reg g.tor op (geodesicTimeDomain_interval g.D g.reg ξ)
    hj hl hz hu ⟨hi.1,by rw [alongRate_zero]; exact hi.2⟩ 0 (g.time0 ξ)
  have h0 := he.2
  rw [alongRate_zero] at h0
  exact hd.symm.trans h0

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
