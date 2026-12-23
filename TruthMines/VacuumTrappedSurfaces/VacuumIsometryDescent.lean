module

public import TruthMines.VacuumTrappedSurfaces.IsometryGermRigidity
public import TruthMines.BlackHoleUniqueness.ChartVacuumCriterion
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Descent of vacuum by native local spacetime isometries

A smooth Lorentzian four-manifold covered by genuine local isometries to
vacuum metrics is vacuum. Target spacetimes may differ from point to point.
The conclusion concerns the Ricci tensor of the source's own smooth
Levi-Civita connection; curvature vanishing is not an input on the source.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
namespace TruthMines.VacuumTrappedSurfaces.IsometryGerm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]

theorem isVacuum_iff_chartAt_ricci (G : LorentzianMetric I₄ M) :
    G.IsVacuum ↔ ∀ (p : M) (i j : Fin 4),
      ricci4 (metricInChart4 G.toPseudoRiemannianMetric (chartAt Vec4 p)) ((chartAt Vec4 p) p) i j = 0 := by
  have criterion (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
      (hg : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (p : M) :=
    ricci_zero_iff_coordinate_germ G.toPseudoRiemannianMetric D hg ht (chartAt Vec4 p)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p) Filter.EventuallyEq.rfl
  constructor
  · rintro ⟨D,hg,ht,hs,h⟩ p
    exact (criterion D hg ht p).1 (h p)
  · intro h
    obtain ⟨D,_,hg,ht,_⟩ := intrinsicChartLeviCivita4_holds G.toPseudoRiemannianMetric
    exact ⟨D,hg,ht,leviCivita_contMDiffOn G.toPseudoRiemannianMetric D hg ht,
      fun p => (criterion D hg ht p).2 (h p)⟩

theorem chartAt_ricci_zero_of_vacuum_isometry (G : LorentzianMetric I₄ M)
    (H : LorentzianMetric I₄ N) (F : OpenPartialHomeomorph M N)
    (iso : G.IsLocalIsometry H F) (vac : H.IsVacuum) {p : M} (pf : p ∈ F.source) (i j : Fin 4) :
    ricci4 (metricInChart4 G.toPseudoRiemannianMetric (chartAt Vec4 p)) ((chartAt Vec4 p) p) i j = 0 := by
  let c := chartAt Vec4 p
  let d := chartAt Vec4 (F p)
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hd : d ∈ IsManifold.maximalAtlas I₄ ∞ N := IsManifold.chart_mem_maximalAtlas (F p)
  have pc : p ∈ c.source := mem_chart_source Vec4 p
  have pd : F p ∈ d.source := mem_chart_source Vec4 (F p)
  let e := (c.symm.trans F).trans d
  obtain ⟨iso4,_⟩ := isometry_in_charts G H c d hc hd F iso
  have pe : c p ∈ e.source := by
    change (c p ∈ c.target ∧ c.symm (c p) ∈ F.source) ∧ F (c.symm (c p)) ∈ d.source
    rw [c.left_inv pc]
    exact ⟨⟨c.map_source pc,pf⟩,pd⟩
  have atp : e (c p) = d (F p) := by
    change d (F (c.symm (c p))) = _
    rw [c.left_inv pc]
  let Hc := metricInChart4 H.toPseudoRiemannianMetric d
  have sm (a b : Fin 4) : ContDiffOn ℝ 2 (fun z => Hc z a b) e.target := by
    intro z hz
    exact ((metricInChart4_contDiffAt H.toPseudoRiemannianMetric d hd a b hz.1).of_le
      (by simp)).contDiffWithinAt
  have sym (z : Vec4) (_ : z ∈ e.target) : (Hc z).IsSymm := by
    ext a b
    exact metricInChart4_symm H.toPseudoRiemannianMetric d z b a
  have det : IsUnit (Hc (e (c p))).det :=
    metricInChart4_isUnit_det H.toPseudoRiemannianMetric d hd (e.map_source pe).1
  have h := ricci4_pullback_on e.open_source e.open_target iso4.mapsTo (iso4.contDiff.of_le (by simp))
    sm sym pe (isUnit_iff_ne_zero.mpr (iso4.jacobian_det_ne_zero _ pe)) det i j
  have zero (a b : Fin 4) : ricci4 Hc (e (c p)) a b = 0 := by
    rw [atp]
    exact (isVacuum_iff_chartAt_ricci H).mp vac (F p) a b
  have rep := ricci4_congr_open e.open_source (fun z hz => (iso4.pullback_metric z hz).symm) pe i j
  refine rep.trans (h.trans ?_)
  change ∑ a : Fin 4, ∑ b : Fin 4, ricci4 Hc (e (c p)) a b * _ * _ = 0
  simp only [zero,zero_mul,Finset.sum_const_zero]

end TruthMines.VacuumTrappedSurfaces.IsometryGerm
