module

public import DirectSCC.Flow.Geometry

/-! # Geodesic segments in a later normal chart -/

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


lemma geo_cont {u : TM} (hs : s ∈ g.times u) : ContinuousAt (g.geo u) s :=
  ((maximalGeodesic_spec g.D g.reg u).1.1.continuousOn.continuousAt
    ((geodesicTimeDomain_open g.D g.reg u).mem_nhds hs))

/-- The logarithm unwraps a whole geodesic segment in the chart.
Only the target, not a prearranged bound on the initial speed, is needed. -/
lemma backwards {u : TM} (hr : r ∈ g.times u)
    (N : NormalChartAt g.G (g.geo u r)) (hd : N.connection = g.D)
    {J : Set ℝ} (hj : IsPreconnected J) (hrj : r ∈ J)
    (hdom : J ⊆ g.times u) (hin : MapsTo (g.geo u) J N.exp.target)
    {s : ℝ} (hs : s ∈ J) :
    N.exp.symm (g.geo u s) = (s-r) • ((g.phase r u).2 : E) := by
  let L := fun x : ℝ => (x-r) • ((g.phase r u).2 : E)
  let F := fun x => N.exp.symm (g.geo u x)
  let U := L ⁻¹' N.exp.source
  have hl : Continuous L := (continuous_id.sub continuous_const).smul continuous_const
  have ho : IsOpen U := N.exp.open_source.preimage hl
  have hi : r ∈ U := by
    change (r-r) • _ ∈ N.exp.source
    simpa using N.zero_source
  have eq {x : ℝ} (hx : x ∈ U) (ht : x ∈ g.times u) : F x = L x := by
    have he : N.exp (L x) = g.geo u x := (g.normal_eq N hd hx).symm.trans (g.from_later hr ht)
    change N.exp.symm (g.geo u x) = L x
    rw [← he, N.exp.left_inv hx]
  apply eq _ (hdom hs)
  refine hj.subset_of_closure_inter_subset ho ⟨r,hrj,hi⟩ ?_ hs
  rintro x ⟨hx,hxj⟩
  have hc : ContinuousAt F x := (N.exp.continuousAt_symm (hin hxj)).comp (g.geo_cont (hdom hxj))
  have he : F x = L x := by
    by_contra hne
    have hn := (hc.ne_iff_eventually_ne hl.continuousAt).mp hne
    obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
      (hn.and ((geodesicTimeDomain_open g.D g.reg u).mem_nhds (hdom hxj)))).exists
    exact hy'.1 (eq hy hy'.2)
  change L x ∈ N.exp.source
  rw [← he]
  exact N.exp.map_target (hin hxj)

lemma later_chart {u : TM} (ht : t ∈ g.times u) (ht1 : t < 1) :
    ∃ r ∈ Ioo t 1, r ∈ g.times u ∧ ∃ N : NormalChartAt g.G (g.geo u r),
      N.connection = g.D ∧ g.geo u t ∈ N.exp.target ∧
        ∀ᶠ s in 𝓝 t, N.exp.symm (g.geo u s) = (s-r) • ((g.phase r u).2 : E) := by
  obtain ⟨chart,δ,atlas,_,_,sub,_,hW,_,⟨F⟩⟩ :=
    whitehead_convex_normal_neighborhood g.D g.reg (g.geo u t) isOpen_univ (mem_univ _)
  let R : ConvexNormalRegion g.D :=
    ⟨chart,Metric.ball (chart (g.geo u t)) δ,atlas,Metric.isOpen_ball,sub,F⟩
  have hn : g.times u ∩ (g.geo u ⁻¹' R.region) ∈ 𝓝 t :=
    inter_mem ((geodesicTimeDomain_open g.D g.reg u).mem_nhds ht)
      ((g.geo_cont ht).preimage_mem_nhds (R.isOpen_region.mem_nhds hW))
  obtain ⟨a,b,ht',hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨r,htr,hr⟩ := exists_between (lt_min ht'.2 ht1)
  have hr' := lt_min_iff.mp hr
  have hrj : r ∈ Ioo a b := ⟨ht'.1.trans htr,hr'.1⟩
  have hrU := (hi hrj).1
  let x : R.region := ⟨g.geo u r,(hi hrj).2⟩
  obtain ⟨N,hd,he,_⟩ := R.normalChart_vector g.met g.tor x
  have hin : MapsTo (g.geo u) (Ioo a b) N.exp.target :=
    fun _ hs => he.symm ▸ (hi hs).2
  refine ⟨r,⟨htr,hr'.2⟩,hrU,N,hd,hin ht',?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs
  exact g.backwards hrU N hd isPreconnected_Ioo hrj (fun _ hy => (hi hy).1) hin hs

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
