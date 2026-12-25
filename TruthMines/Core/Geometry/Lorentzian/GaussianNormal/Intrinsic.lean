module

public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.NormalFlow
public import TruthMines.Core.Geometry.Lorentzian.GaussianNormal.MetricBlock
import Mathlib.Tactic.Linarith

/-! # Existence of Gaussian normal coordinates

Starting with any genuine spacelike embedding with its chosen smooth
unit normal, construct the metric-compatible torsion-free connection,
its smooth normal geodesic collar and the Gaussian metric formula
throughout a product neighborhood. Neither the smooth connection nor
an adapted Gaussian chart is assumed.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian
open GeodesicExponential
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Conn" => CovariantDerivative Iₘ V (TangentSpace Iₘ : M → Type _)

/-- The classical local Gaussian normal coordinate theorem, relative to
a chosen spatial chart of a genuine spacelike hypersurface. The metric
has unit lapse, zero shift and positive spatial part, and the time lines
are the actual affine geodesics of the chosen compatible, torsion-free connection.
All initial derivatives agree with the original marking and unit normal. -/
theorem SpacelikeMarking.gaussianCoordinatesOn_of_compatible_torsionFree (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (u : OpenPartialHomeomorph S X) (hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S) {p : S} (pu : p ∈ u.source)
    (D : Conn) (hmet : G.toPseudoRiemannianMetric.Compatible D) (htor : D.torsion = 0) :
    ∃ (e : OpenPartialHomeomorph M (ℝ × X)) (δ : ℝ) (W : Set X),
      0 < δ ∧ u p ∈ W ∧ e.target = Ioo (-δ) δ ×ˢ W ∧ m.NormalCoordinatesOn u e W ∧
      (∀ y ∈ W, IsGeodesicOn D (fun t => e.symm (t,y)) (Ioo (-δ) δ)) ∧ G.GaussianMetricForm e := by
  let g := G.toPseudoRiemannianMetric
  have hreg := g.compatible_torsionFree_smooth D hmet htor
  let c := chartAt V (m.map p)
  have hc : c ∈ IsManifold.maximalAtlas Iₘ ∞ M := IsManifold.chart_mem_maximalAtlas _
  have pc : m.map p ∈ c.source := mem_chart_source V _
  obtain ⟨k,δ,W,hδ,oW,qp,ks,kt,sk,si,jet,hgeo⟩ :=
    m.exists_normalGeodesicCollar dim u c hu hc pu pc D hreg
  let e := c.trans k.symm
  have et : e.target = Ioo (-δ) δ ×ˢ W := by
    rw [←ks]
    ext z
    constructor
    · exact fun hz => hz.1
    · exact fun hz => ⟨hz,kt (k.map_source hz)⟩
  have H : m.NormalCoordinatesOn u e W := by
    apply m.normalCoordinatesOn_of_chartJet u c k hu hc oW sk si
    intro y hy
    obtain ⟨uy,mc,hk,hj⟩ := jet y hy
    have hyk : ((0:ℝ),y) ∈ k.source := ks ▸ ⟨⟨by linarith,hδ⟩,hy⟩
    exact ⟨uy,mc,hyk,hk,hj⟩
  have hg : ∀ y ∈ W, IsGeodesicOn D (fun t => e.symm (t,y)) (Ioo (-δ) δ) := hgeo
  exact ⟨e,δ,W,hδ,qp,et,H,hg,m.gaussianMetric_of_normalGeodesics dim H hδ et D hmet htor hg⟩

/-- The classical local Gaussian normal coordinate theorem, with the
Levi-Civita connection constructed from the Lorentzian metric. -/
theorem SpacelikeMarking.exists_gaussianCoordinatesOn (m : SpacelikeMarking G X S)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (u : OpenPartialHomeomorph S X) (hu : u ∈ IsManifold.maximalAtlas Iₛ ∞ S) {p : S} (pu : p ∈ u.source) :
    ∃ (D : Conn) (e : OpenPartialHomeomorph M (ℝ × X)) (δ : ℝ) (W : Set X),
      G.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
      (∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U) ∧
      0 < δ ∧ u p ∈ W ∧ e.target = Ioo (-δ) δ ×ˢ W ∧ m.NormalCoordinatesOn u e W ∧
      (∀ y ∈ W, IsGeodesicOn D (fun t => e.symm (t,y)) (Ioo (-δ) δ)) ∧ G.GaussianMetricForm e := by
  let g := G.toPseudoRiemannianMetric
  obtain ⟨D,hmet,htor⟩ := AtlasConnection.existsCompatibleTorsionFree g
  obtain ⟨e,δ,W,hδ,qp,et,H,hgeo,hG⟩ :=
    m.gaussianCoordinatesOn_of_compatible_torsionFree dim u hu pu D hmet htor
  exact ⟨D,e,δ,W,hmet,htor,g.compatible_torsionFree_smooth D hmet htor,
    hδ,qp,et,H,hgeo,hG⟩

end TruthMines.Core.Geometry.Lorentzian
