module

public import TruthMines.Results.BlackHoleUniqueness.IntrinsicSignature
public import TruthMines.Results.BlackHoleUniqueness.ChartVacuumCriterion
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Signed coordinate realization of the four-dimensional Einstein vacuum equation
The goal concerns genuine smooth Lorentzian metrics, their Levi-Civita connection,
and its Ricci tensor on every tangent fibre of the open coordinate manifold.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldConnection
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuum
open ManifoldCurvature TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- For arbitrary smooth signed metric coefficients, the original coordinate vacuum
equation holds if and only if the Lorentzian metric they construct is intrinsically vacuum. -/
theorem coordinateVacuum_iff_intrinsicVacuum (U : TopologicalSpace.Opens Vec4) (h : Sym2Field4)
    (hs : ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => h z i j) U)
    (hL : IsLorentzianMetric4 h U) :
    SatisfiesEinsteinVacuum4 h U ↔ (lorentzianOfComponents U h hs hL).IsVacuum := by
  let g := lorentzianOfComponents U h hs hL
  have hrep (x : U) (z : Vec4) (hz : z ∈ U) : metricInChart4 g.toPseudoRiemannianMetric (chartAt Vec4 x) z = h z :=
    TruthMines.BlackHoleUniqueness.ManifoldConnection.metricOfComponents_chart4 U h hs (fun z hz => (hL z hz).isSymm)
      (fun z hz => ne_of_lt (hL z hz).det_neg) x hz
  have criterion (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : U → Type _))
      (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (p : U) :
      ricciTensor D (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht p = 0 ↔
        ∀ i j, ricci4 h p.val i j = 0 :=
    ricci_zero_iff_coordinate_germ g.toPseudoRiemannianMetric D hg ht (chartAt Vec4 p)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p)
      (Filter.mem_of_superset (U.isOpen.mem_nhds p.prop) (hrep p))
  constructor
  · intro hv
    obtain ⟨D,_,hg,ht,_⟩ := intrinsicChartLeviCivita4_holds g.toPseudoRiemannianMetric
    exact ⟨D,hg,ht,leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht,fun p => (criterion D hg ht p).2 (hv.ricci_zero p p.prop)⟩
  · rintro ⟨D,hg,ht,_,hv⟩
    exact ⟨U.isOpen,hs,hL,fun z hz => (criterion D hg ht ⟨z,hz⟩).1 (hv ⟨z,hz⟩)⟩


/-- Local coordinate vacuum data and geometric Lorentzian vacuum metrics are equivalent.
No regularity, signature, Ricci vanishing, or representation of the supplied field is
assumed on either side; the representation is part of the geometric conclusion. -/
def SignedVacuumRealization4 : Prop :=
  ∀ (U : TopologicalSpace.Opens Vec4) (h : Sym2Field4),
    SatisfiesEinsteinVacuum4 h U ↔
    ∃ g : LorentzianMetric I₄ U,
      (∀ x : U, ∀ z ∈ U, metricInChart4 g.toPseudoRiemannianMetric (chartAt Vec4 x) z = h z) ∧
      g.IsVacuum

/-- Every genuine Lorentzian metric has the complete native matrix signature in
every chart of the maximal smooth atlas, not just in an adapted frame. -/
theorem chart_has_lorentzian_signature (g : LorentzianMetric I₄ M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ c.source) : IsLorentzianMatrix4 (metricInChart4 g.toPseudoRiemannianMetric c (c p)) := by
  obtain ⟨b,hb,_⟩ := exists_chartBasis4 c hc hp
  rw [metricInChart4_eq_gram g.toPseudoRiemannianMetric c hp b hb]
  exact matrix4_of_index_one g (by simp [Vec4]) p b

/-- The local chart realization theorem for vacuum: no independent smoothness,
signature, curvature-vanishing, or chart-realizability hypotheses. -/
theorem signedVacuumRealization4_holds : SignedVacuumRealization4 := by
  intro U h
  constructor
  · intro hv
    let g := lorentzianOfComponents U h hv.smooth hv.lorentzian
    refine ⟨g, ?_, (coordinateVacuum_iff_intrinsicVacuum U h hv.smooth hv.lorentzian).1 hv⟩
    exact TruthMines.BlackHoleUniqueness.ManifoldConnection.metricOfComponents_chart4 U h hv.smooth
      (fun z hz => (hv.lorentzian z hz).isSymm) (fun z hz => ne_of_lt (hv.lorentzian z hz).det_neg)
  · rintro ⟨g,rep,D,hg,ht,_,hv⟩
    refine ⟨U.isOpen,?_,?_,?_⟩
    · intro i j z hz
      let p : U := ⟨z,hz⟩
      let c := chartAt Vec4 p
      have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas p
      have htarg : z ∈ c.target := c.map_source (mem_chart_source Vec4 p)
      have hh : (fun y => h y i j) =ᶠ[𝓝 z] (fun y => metricInChart4 g.toPseudoRiemannianMetric c y i j) :=
        Filter.mem_of_superset (U.isOpen.mem_nhds hz) fun y hy => congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) (rep p y hy).symm
      exact ((metricInChart4_contDiffAt g.toPseudoRiemannianMetric c hc i j htarg).congr_of_eventuallyEq hh).contDiffWithinAt
    · intro z hz
      let p : U := ⟨z,hz⟩
      rw [← rep p z hz]
      exact chart_has_lorentzian_signature g (chartAt Vec4 p) (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p)
    · intro z hz
      let p : U := ⟨z,hz⟩
      exact (ricci_zero_iff_coordinate_germ g.toPseudoRiemannianMetric D hg ht (chartAt Vec4 p)
        (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p)
        (Filter.mem_of_superset (U.isOpen.mem_nhds p.prop) (rep p))).1 (hv p)

end TruthMines.BlackHoleUniqueness.ManifoldVacuum
