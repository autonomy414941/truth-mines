module

public import DirectSCC.Flow.Backwards
public import DirectSCC.Flow.Coordinate
public import DirectSCC.Flow.Pieces

/-! # A future comparison path returning from a later point -/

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

variable {ξ : TangentBundle 𝓘(ℝ,E) M}

lemma normal_mem (N : NormalChartAt g.G p) (hd : N.connection = g.D)
    (hv : v ∈ N.exp.source) : v ∈ g.domain p := by
  obtain ⟨a,b,ha,hb,γ,hγ,h0,hd0,_⟩ := N.radial_geodesic v hv
  rw [hd] at hγ
  exact (exponentialDomain_iff g.D g.reg (TotalSpace.mk' E p v)).mpr
    ⟨Ioo a b,γ,isOpen_Ioo,ordConnected_Ioo,
      fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩,hγ,TotalSpace.ext h0 (heq_of_eq hd0)⟩

lemma return_path (N : NormalChartAt g.G p) (hd : N.connection = g.D)
    {q : M} (hq : q ∈ N.exp.target)
    (ht : g.T.FutureTimelikeAt p (-(N.exp.symm q : E))) :
    ∃ P : g.T.CausalChainWithin univ q p,
      P.length = speed (E := E) (g.G.form p) (N.exp.symm q) := by
  have hv := N.exp.map_target hq
  have h := g.backward (g.normal_mem N hd hv) ht
  rwa [g.normal_eq N hd hv,N.exp.right_inv hq] at h

lemma broken_bound (h : g.Optimal ξ) (hr : r ∈ Ioo (0:ℝ) 1)
    (N : NormalChartAt g.G (g.geo ξ r)) (hd : N.connection = g.D)
    (hv : v ∈ g.domain ξ.1) (hp : g.exp ξ.1 v ∈ N.exp.target)
    (hf : g.T.FutureTimelikeAt ξ.1 v)
    (hb : g.T.FutureTimelikeAt (g.geo ξ r) (-(g.coords N.exp.symm ξ.1 v : E))) :
    speed (E := E) (g.G.form ξ.1) v +
    speed (E := E) (g.G.form (g.geo ξ r)) (g.coords N.exp.symm ξ.1 v) ≤ r * g.len ξ := by
  obtain ⟨P,hP⟩ := g.forward hv hf
  obtain ⟨Q,hQ⟩ := g.return_path N hd hp hb
  have hm := g.prefix_bound h hr (P.append Q)
  rw [TimeOrientation.CausalChainWithin.length_append,hP,hQ] at hm
  exact hm


lemma optimal_kernel (h : g.Optimal ξ) (ht : t ∈ Ioo (0:ℝ) 1)
    (hk : mfderiv I₀ I₀ (g.exp ξ.1) (t • (ξ.2 : E)) w = 0) :
    ∃ c : OpenPartialHomeomorph M E, c ∈ IsManifold.maximalAtlas I₀ ∞ M ∧
      g.geo ξ t ∈ c.source ∧
      fderiv ℝ (fderiv ℝ (g.coords c ξ.1)) (t • (ξ.2 : E)) ξ.2 w = 0 := by
  have hu := g.opt_times h (Ioo_subset_Icc_self ht)
  obtain ⟨r,hr,hrU,N,hd,hp,hs⟩ := g.later_chart hu ht.2
  let c := N.exp.symm
  let x := t • (ξ.2 : E)
  let F := g.coords c ξ.1
  let q := g.geo ξ r
  have hxp : g.exp ξ.1 x ∈ c.source := (g.line hu).2.symm ▸ hp
  have hx := (g.line hu).1
  have hfx : g.T.FutureTimelikeAt ξ.1 x := h.future.smul_pos ht.1
  have hF : ContDiffAt ℝ ∞ F x := g.coord_smooth N.atlas hx hxp
  have hline : ∀ᶠ s in 𝓝 t,
      F (s • (ξ.2 : E)) = (s-r) • ((g.phase r ξ).2 : E) := by
    filter_upwards [g.along hu,hs] with s he he'
    exact (congrArg c he).trans he'
  have hbx : g.T.FutureTimelikeAt q (-(F x)) := by
    change g.T.FutureTimelikeAt q (-(F (t • (ξ.2 : E))))
    have hb : -(F (t • (ξ.2 : E))) = (r-t) • ((g.phase r ξ).2 : E) := by
      rw [hline.self_of_nhds,← neg_smul,neg_sub]
    rw [hb]
    exact (g.future h.future hrU).smul_pos (sub_pos.mpr hr.1)
  have he : ∀ᶠ z in 𝓝 x, z ∈ g.domain ξ.1 ∧ g.exp ξ.1 z ∈ c.source :=
    ((g.domain_open _).eventually_mem hx).and
      ((fiberExponential_smoothAt g.D g.reg ξ.1 hx).continuousAt.eventually
        (c.open_source.eventually_mem hxp))
  have hf : ∀ᶠ z in 𝓝 x, g.T.FutureTimelikeAt ξ.1 z :=
    (g.T.isOpen_futureTimelikeAt ξ.1).eventually_mem hfx
  have hb : ∀ᶠ z in 𝓝 x, g.T.FutureTimelikeAt q (-(F z)) :=
    hF.continuousAt.neg.eventually ((g.T.isOpen_futureTimelikeAt q).eventually_mem hbx)
  have hc : F x ∈ c.target := c.map_source hxp
  obtain ⟨hk',pos⟩ := g.coord_kernel N.atlas hx hxp hfx.1 hk
  refine ⟨c,N.atlas,hp,test_nofocal (A := (g.G.form ξ.1 : Form E))
    (R := (g.G.form q : Form E)) (F := F) (B := g.mat c)
    (u := ((g.phase r ξ).2 : E)) ht.1 hr.1
    (g.G.symmetric ξ.1) (g.G.symmetric q) h.future.1 (g.energy hrU)
    ?_ hF hline ?_ ?_ ?_ pos hk'⟩
  · exact (AtlasChart.metricInChart_smooth _ _ N.atlas).contDiffAt (c.open_target.mem_nhds hc)
  · filter_upwards [c.open_target.mem_nhds hc] with z hz
    exact g.metric_normal N hz
  · filter_upwards [he] with z hz
    exact g.coord_gauss N.atlas hz.1 hz.2
  · filter_upwards [he,hf,hb] with z hz hz' hz''
    exact ⟨hz'.1,g.broken_bound h ⟨ht.1.trans hr.1,hr.2⟩ N hd hz.1 hz.2 hz' hz''⟩

end Geometry

end TruthMines.Results.StrongCosmicCensorship.Direct.Flow
