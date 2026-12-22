module

public import TruthMines.VacuumTrappedSurfaces.SpacelikeEmbedding

/-!
# The standard four-dimensional smooth atlas on the product of time and initial data

These charts are the ordinary product charts, followed by the already fixed
continuous linear identification of time plus three-space with four-space.
The topological space is literally the product, so it is Hausdorff without
a glued quotient. The model is literally the model consumed by the
intrinsic vacuum and geometric uniqueness theorems.
-/
@[expose] public section
noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.ProductSpacetime
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]

/-- Product of time with a spatial chart, in the standard four-vector
coordinate convention of the Einstein Cauchy solver. -/
def chart (u : OpenPartialHomeomorph S Vec3) : OpenPartialHomeomorph (ℝ × S) Vec4 :=
  ((OpenPartialHomeomorph.refl ℝ).prod u).trans splitChart.symm.toHomeomorph.toOpenPartialHomeomorph

/-- All maximal smooth spatial coordinates are available without electing a
preferred cover. This atlas is scoped, not a global alternative product instance. -/
scoped instance spaceCharts : ChartedSpace Vec4 (ℝ × S) where
  atlas := chart '' IsManifold.maximalAtlas I₃ ∞ S
  chartAt z := chart (chartAt Vec3 z.2)
  mem_chart_source _ := ⟨⟨mem_univ _,mem_chart_source Vec3 _⟩,mem_univ _⟩
  chart_mem_atlas z := ⟨chartAt Vec3 z.2,IsManifold.chart_mem_maximalAtlas _,rfl⟩

/-- The transition is the conjugate by the linear splitting of the map
`(t,y) ↦ (t, v(u⁻¹(y)))`. No smoothness of the unknown metric is used. -/
scoped instance manifold : IsManifold I₄ ∞ (ℝ × S) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ z hz
  have ut : (splitChart z).2 ∈ u.target := hz.1.1.2.2
  have vs : u.symm (splitChart z).2 ∈ v.source := hz.1.2.1.2
  have d : ContDiffAt ℝ ∞ ((v : S → Vec3) ∘ (u.symm : Vec3 → S)) (splitChart z).2 :=
    ((contMDiffAt_of_mem_maximalAtlas hv vs).comp _
      (contMDiffAt_symm_of_mem_maximalAtlas hu ut)).contDiffAt
  have s : ContDiffAt ℝ ∞ (splitChart : Vec4 → ℝ × Vec3) z := splitChart.contDiff.contDiffAt
  exact (splitChart.symm.contDiff.contDiffAt.comp z
    ((contDiffAt_fst.comp z s).prodMk (d.comp z (contDiffAt_snd.comp z s)))).contDiffWithinAt

theorem chart_mem_maximal {u : OpenPartialHomeomorph S Vec3}
    (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S) :
    chart u ∈ IsManifold.maximalAtlas I₄ ∞ (ℝ × S) :=
  IsManifold.subset_maximalAtlas ⟨u,hu,rfl⟩

/-- The zero section has the full coordinate normal form of a smooth
embedding into every open spacetime neighborhood containing it. -/
theorem zero_section_smooth_embedding (U : TopologicalSpace.Opens (ℝ × S))
    (full : ∀ s : S, ((0:ℝ),s) ∈ U) :
    Manifold.IsSmoothEmbedding I₃ I₄ ∞ (fun s : S => (⟨((0:ℝ),s),full s⟩ : U)) := by
  let f : S → U := fun s => ⟨((0:ℝ),s),full s⟩
  have cf : Continuous f := (continuous_const.prodMk continuous_id).subtype_mk _
  have emb : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (isEmbedding_prodMkRight (0:ℝ))
  let e : (Vec3 × ℝ) ≃L[ℝ] Vec4 := (ContinuousLinearEquiv.prodComm ℝ Vec3 ℝ).trans splitChart.symm
  refine ⟨(show Manifold.IsImmersionOfComplement ℝ I₃ I₄ ∞ f from ?_).isImmersion,emb⟩
  intro p
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt cf.continuousAt e
  intro y hy
  have hy' : y ∈ (chartAt Vec3 p).target := by simpa [mfld_simps] using hy
  change splitChart.symm (0,(chartAt Vec3 p) ((chartAt Vec3 p).symm y)) = splitChart.symm (0,y)
  rw [(chartAt Vec3 p).right_inv hy']

end TruthMines.VacuumTrappedSurfaces.ProductSpacetime
