module

public import TruthMines.Results.VacuumTrappedSurfaces.InitialChartChanges

/-! # The product spacetime with genuine four-dimensional atlas charts

The manifold is the usual topological product with the initial manifold.
Only the fixed linear equivalence between the product coordinate model and
four-dimensional Euclidean space is used to present its charts to the
established intrinsic vacuum API.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S : Type*} [TopologicalSpace S]

/-- Product atlas chart followed by the fixed spacetime-coordinate splitting. -/
def productChart (c : OpenPartialHomeomorph S Vec3) : OpenPartialHomeomorph (ℝ × S) Vec4 :=
  ((OpenPartialHomeomorph.refl ℝ).prod c).trans splitChart.symm.toHomeomorph.toOpenPartialHomeomorph

@[simp] theorem productChart_apply (c : OpenPartialHomeomorph S Vec3) (z : ℝ × S) :
    productChart c z = splitChart.symm (z.1,c z.2) := rfl

@[simp] theorem productChart_source (c : OpenPartialHomeomorph S Vec3) :
    (productChart c).source = {z | z.2∈c.source} := by
  ext z
  change ((z.1∈(Set.univ : Set ℝ) ∧ z.2∈c.source) ∧ (z.1,c z.2)∈(Set.univ : Set (ℝ × Vec3))) ↔ _
  simp

@[simp] theorem productChart_target (c : OpenPartialHomeomorph S Vec3) :
    (productChart c).target = {z | (splitChart z).2∈c.target} := by
  ext z
  change (z∈(Set.univ : Set Vec4) ∧ (splitChart z).1∈(Set.univ : Set ℝ) ∧ (splitChart z).2∈c.target) ↔ _
  simp

variable [ChartedSpace Vec3 S]

/-- Use actual product charts, rather than assuming one spatial chart on the
entire initial manifold. -/
scoped instance productChartedSpace : ChartedSpace Vec4 (ℝ × S) where
  atlas := productChart '' atlas Vec3 S
  chartAt z := productChart (chartAt Vec3 z.2)
  mem_chart_source z := by rw [productChart_source]; exact mem_chart_source Vec3 z.2
  chart_mem_atlas z := ⟨chartAt Vec3 z.2,chart_mem_atlas Vec3 z.2,rfl⟩

@[simp] theorem productChartAt (z : ℝ × S) : chartAt Vec4 z = productChart (chartAt Vec3 z.2) := rfl

omit [ChartedSpace Vec3 S] in
@[simp] theorem productChart_transition (c d : OpenPartialHomeomorph S Vec3) :
    ((productChart c).symm.trans (productChart d) : Vec4 → Vec4) =
      liftSpatial (c.symm.trans d) := rfl

omit [ChartedSpace Vec3 S] in
theorem productChart_transition_source (c d : OpenPartialHomeomorph S Vec3) :
    ((productChart c).symm.trans (productChart d)).source =
      {z | (splitChart z).2∈(c.symm.trans d).source} := by
  ext z
  change z∈(productChart c).target ∧ (productChart c).symm z∈(productChart d).source ↔ _
  rw [productChart_target,productChart_source]
  rfl

variable [IsManifold I₃ ∞ S]

/-- The product four-dimensional atlas is smooth because every transition
is precisely a time-independent lift of the original smooth spatial transition. -/
scoped instance productIsManifold : IsManifold I₄ ∞ (ℝ × S) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
  have s := liftSpatial_smooth (initialTransition_smooth c d
    (IsManifold.subset_maximalAtlas hc) (IsManifold.subset_maximalAtlas hd))
  simpa only [modelWithCornersSelf_coe,Function.id_comp,Function.comp_id,modelWithCornersSelf_coe_symm,Set.range_id,
    Set.preimage_id,Set.inter_univ,productChart_transition,productChart_transition_source] using s

/-- Every original atlas chart induces an actual maximal-atlas spacetime chart. -/
theorem productChart_mem_maximalAtlas (c : OpenPartialHomeomorph S Vec3) (hc : c∈atlas Vec3 S) :
    productChart c ∈ IsManifold.maximalAtlas I₄ ∞ (ℝ × S) :=
  IsManifold.subset_maximalAtlas ⟨c,hc,rfl⟩

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
