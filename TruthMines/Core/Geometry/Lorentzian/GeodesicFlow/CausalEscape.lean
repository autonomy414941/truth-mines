module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalCharacter

/-! # Finite-affine incompleteness and causal non-imprisonment

For a strongly causal spacetime, an accumulation point of a
monotonically causal curve at a missing finite parameter is a
true limit event: any pair of visits to a small causally captured
neighborhood bounds the entire intermediate part of the curve.
An actual maximal causal affine geodesic cannot have such an
event, by the continuous-extension criterion. Thus an incomplete
finite affine end eventually leaves every compact subset of the
original spacetime, not just its tangent bundle.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable {G : LorentzianMetric 𝓘(ℝ,E) M} (T : TimeOrientation G)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Strong causal capture turns a cluster point at a finite missing
end of an ordered causal interval into its actual limit event.
This is the finite within-neighborhood analogue of the native
at-top and at-bottom cluster endpoint theorems. -/
theorem causal_finite_cluster_limit (strong : T.StronglyCausal)
    {J : Set ℝ} (ord : J.OrdConnected) (hz : 0 ∈ J) {b : ℝ} (hb : b ∉ J)
    {γ : ℝ → M}
    (mono : ∀ {s t : ℝ}, s ∈ J → t ∈ J → s ≤ t → T.Causal (γ s) (γ t))
    {q : M} (cluster : MapClusterPt q (𝓝[J] b) γ) :
    Tendsto γ (𝓝[J] b) (𝓝 q) := by
  have bn : b ≠ 0 := fun eq => hb (eq.symm ▸ hz)
  apply tendsto_def.2
  intro U hU
  obtain ⟨O,sub,oO,hq⟩ := mem_nhds_iff.mp hU
  obtain ⟨V,oV,qV,_,capture⟩ := strong q O oO hq
  have freq := (mapClusterPt_iff_frequently.mp cluster V (oV.mem_nhds qV)).and_eventually
    (show ∀ᶠ t in 𝓝[J] b, t ∈ J from self_mem_nhdsWithin)
  rcases lt_or_gt_of_ne bn with neg | pos
  · have side (t : ℝ) (ht : t ∈ J) : b < t := by
      by_contra! le
      exact hb (ord.out ht hz ⟨le,neg.le⟩)
    obtain ⟨s,hsV,hsJ⟩ := freq.exists
    have early : ∀ᶠ t in 𝓝[J] b, t < s :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (side s hsJ))
    filter_upwards [early,self_mem_nhdsWithin] with t ts ht
    have earlier : ∀ᶠ v in 𝓝[J] b, v < t :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (side t ht))
    obtain ⟨v,⟨hvV,hvJ⟩,vt⟩ := (freq.and_eventually earlier).exists
    exact sub (captured_between capture hvV hsV (mono hvJ ht vt.le) (mono ht hsJ ts.le))
  · have side (t : ℝ) (ht : t ∈ J) : t < b := by
      by_contra! le
      exact hb (ord.out hz ht ⟨pos.le,le⟩)
    obtain ⟨s,hsV,hsJ⟩ := freq.exists
    have late : ∀ᶠ t in 𝓝[J] b, s < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (side s hsJ))
    filter_upwards [late,self_mem_nhdsWithin] with t st ht
    have later : ∀ᶠ v in 𝓝[J] b, t < v :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (side t ht))
    obtain ⟨v,⟨hvV,hvJ⟩,tv⟩ := (freq.and_eventually later).exists
    exact sub (captured_between capture hsV hvV (mono hsJ ht st.le) (mono ht hvJ tv.le))

variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _))
variable (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
variable (met : G.toPseudoRiemannianMetric.Compatible D)

include met

/-- The actual incomplete finite affine end of any nonzero future
causal maximal geodesic in a strongly causal spacetime escapes
every compact set of the spacetime itself. In particular no
compact imprisonment is possible at either finite end, even when
the base curve's velocity could a priori become unbounded. -/
theorem geodesic_causal_base_escape (strong : T.StronglyCausal) (u : TM)
    (hu : G.FutureCausalAt (T.field u.1) u.2) (nz : u.2 ≠ 0)
    {b : ℝ} (hcl : b ∈ closure (geodesicTimeDomain D hreg u))
    (hb : b ∉ geodesicTimeDomain D hreg u) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[geodesicTimeDomain D hreg u] b, maximalGeodesic D hreg u t ∉ K := by
  by_contra! freq
  obtain ⟨q,_,cluster⟩ := hK.exists_mapClusterPt_of_frequently freq
  have lim := causal_finite_cluster_limit T strong (geodesicTimeDomain_interval D hreg u)
    (geodesicTimeDomain_zero D hreg u) hb
    (fun hs ht st => geodesic_causal_between D hreg T met u hu nz hs ht st) cluster
  exact hb (geodesic_endpoint_mem D hreg u hcl lim)

end TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
