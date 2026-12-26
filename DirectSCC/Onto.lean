module

public import DirectSCC.Compare
public import TruthMines.Results.AsymptoticallyKasnerInextendibility.Statement
import TruthMines.Results.AsymptoticallyKasnerInextendibility.BoundaryBoxChart

/-! # Every comparison out of a core maximal development is surjective -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {a : VacuumInitialData Vec3 S}
variable {D H : Dev a} {e : D.M → H.M}

abbrev Comparison.top (h : Comparison D H e) : Topology.IsOpenEmbedding e :=
  .of_continuous_injective_isOpenMap h.smooth.continuous h.inj h.op

abbrev Comparison.part (h : Comparison D H e) := h.top.toOpenPartialHomeomorph e

abbrev cmetric (D : Dev a) : AsymptoticallyKasnerInextendibility.ContinuousLorentzianMetric4 D.M :=
  ⟨D.metric.form, D.metric.smooth_form.continuous, D.metric.symmetric,
    D.metric.nondegenerate, D.metric.index_one⟩

open AsymptoticallyKasnerInextendibility in
lemma Comparison.localIso (h : Comparison D H e) (hne : range e ≠ univ) :
    D.metric.IsLocalIsometry H.metric h.part := by
  have hp : IsProperC0Extension4 D.metric (cmetric H) e :=
    ⟨h.smooth,h.inj,h.op,hne,h.iso⟩
  refine ⟨h.smooth.contMDiffOn, ?_, fun x _ => h.iso x⟩
  intro y hy
  let x := h.part.symm y
  let c := chartAt Vec4 y
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ H.M := IsManifold.chart_mem_maximalAtlas y
  let d := pullbackChart4 hp c hc x
  have hs : y ∈ c.source := mem_chart_source Vec4 y
  have he : e x = y := h.part.right_inv hy
  have ht : c y ∈ d.target := by
    rw [← he]
    exact d.map_source (show e x ∈ c.source from he.symm ▸ hs)
  have hd : ContMDiffAt I₄ I₄ ∞ (d.symm ∘ c) y :=
    (contMDiffAt_symm_of_mem_maximalAtlas (pullbackChart4_mem_maximalAtlas hp c hc x) ht).comp
      y (contMDiffAt_of_mem_maximalAtlas hc hs)
  apply ContMDiffAt.contMDiffWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.part.open_target.mem_nhds hy, c.open_source.mem_nhds hs] with z hz hz'
  have hz₀ : e (h.part.symm z) = z := h.part.right_inv hz
  have hz₁ : h.part.symm z ∈ d.source := show e _ ∈ c.source from hz₀.symm ▸ hz'
  change h.part.symm z = d.symm (c z)
  exact (d.left_inv hz₁).symm.trans (congrArg (fun w => d.symm (c w)) hz₀)

lemma Comparison.onto (h : Comparison D H e) (hm : IsMaximalDevelopment.{0,0,0,0,0} D) :
    Surjective e := by
  by_contra hne
  have hr : range e ≠ univ := fun he => hne (range_eq_univ.mp he)
  exact hne (hm H e ⟨h.top, h.localIso hr, fun x _ => h.time x, h.marking, h.normal⟩)

end Direct
end TruthMines.Results.StrongCosmicCensorship
