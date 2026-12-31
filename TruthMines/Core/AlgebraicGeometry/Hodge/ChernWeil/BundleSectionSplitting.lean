module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothProjectiveImage
public import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothComplexSections
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smooth section modules of genuine complex bundles

For a finite collection of native bundle charts with a subordinate
smooth partition of unity, the existing weighted inclusion and retraction
give actual module maps between the native smooth sections and a finite
free module of smooth functions. These maps split the inclusion and prove
finite projectivity, with the usual pointwise complex scalar multiplication.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

open Bundle Set Filter
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  {V : M → Type*} [TopologicalSpace (TotalSpace (κ → ℂ) V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [FiberBundle (κ → ℂ) V] [VectorBundle ℝ (κ → ℂ) V] [VectorBundle ℂ (κ → ℂ) V]
  [ContMDiffVectorBundle ∞ (κ → ℂ) V 𝓘(ℝ, E)]

namespace WeightedBundleCharts

local notation "S" => SmoothProjectorRep.SmoothScalarRing E M
local notation "Sections" => ContMDiffSection 𝓘(ℝ, E) (κ → ℂ) ∞ V

attribute [local instance] nativeComplexSectionModule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (c : WeightedBundleCharts (E := E) (κ := κ) V ι)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
private theorem contMDiff_inclusion_apply (s : Sections) (i : ι × κ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => c.inclusion x (s x) i) := by
  let w : M → ℝ := c.weight i.1
  let e := c.triv i.1
  let f : M → ℂ := fun y => (e.continuousLinearMapAt ℂ y (s y)) i.2
  have he : ∀ y, c.inclusion y (s y) i = w y • f y := by
    intro y
    rw [c.inclusion_apply, Complex.real_smul]
  simp only [he]
  refine contMDiff_of_tsupport fun x hx => ?_
  have hx' : x ∈ tsupport w := tsupport_smul_subset_left _ _ hx
  have hxe : x ∈ e.baseSet := c.subordinate i.1 hx'
  have hs := (e.contMDiffAt_section_iff hxe).1 (s.contMDiff x)
  apply ((c.weight i.1).contMDiff.contMDiffAt.smul ((contMDiffAt_pi_module_iff.mp hs) i.2)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hxe] with y hy
  rw [show f y = (e.continuousLinearMapAt ℂ y (s y)) i.2 from rfl, e.continuousLinearMapAt_apply_of_mem ℂ hy]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq κ] [DecidableEq ι] in
private theorem contMDiff_retraction_apply (u : (ι × κ) → S) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, κ → ℂ)) ∞
      (fun x => TotalSpace.mk' (κ → ℂ) x (c.retraction x (fun i => u i x))) := by
  let D : M → ℝ := fun y => squareWeightSum (fun i => c.weight i y)
  have hD : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ D := by
    simpa only [D, squareWeightSum_eq_sum] using (partition_square_sum c.weight).1
  have hD₀ (y : M) : D y ≠ 0 := by
    simpa only [D, squareWeightSum_eq_sum] using ((partition_square_sum c.weight).2 y).ne'
  let v (i : ι) (y : M) : V y :=
    ((c.weight i y / D y : ℝ) : ℂ) • (c.triv i).symmL ℂ y (fun j => u (i,j) y)
  simp only [c.retraction_apply]
  change ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, κ → ℂ)) ∞
    (fun y => TotalSpace.mk' (κ → ℂ) y (∑ i, v i y))
  apply ContMDiff.sum_section
  intro i _ x
  let e := c.triv i
  by_cases hx : x ∈ tsupport (fun y => c.weight i y)
  · have hxe : x ∈ e.baseSet := c.subordinate i hx
    apply (e.contMDiffAt_section_iff hxe).2
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    have ha := Complex.ofRealCLM.contMDiff.contMDiffAt.comp x
      (((c.weight i).contMDiff.div₀ hD hD₀) x)
    apply (ha.mul ((u (i,j)).contMDiff x)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hxe] with y hy
    change (e ⟨y,v i y⟩).2 j = ((c.weight i y / D y : ℝ) : ℂ) * u (i,j) y
    rw [← e.continuousLinearMapAt_apply_of_mem ℂ hy]
    unfold v
    rw [map_smul, e.continuousLinearMapAt_symmL hy]
    rfl
  · have h₀ : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, κ → ℂ)) ∞
        (zeroSection (κ → ℂ) V) x := contMDiff_zeroSection ℝ V x
    apply h₀.congr_of_eventuallyEq
    have hN : (tsupport (fun y => c.weight i y))ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport (fun y => c.weight i y)).isOpen_compl.mem_nhds hx
    filter_upwards [hN] with y hy
    have hzero := image_eq_zero_of_notMem_tsupport hy
    simp only [v, hzero, zero_div, Complex.ofReal_zero, zero_smul]
    rfl

/-- The weighted chart inclusion as a linear map to the finite free
module of actual smooth scalar functions. -/
@[no_expose] def sectionInclusion : Sections →ₗ[S] ((ι × κ) → S) where
  toFun s i := ⟨fun x => c.inclusion x (s x) i, contMDiff_inclusion_apply c s i⟩
  map_add' s t := by
    funext i
    ext x
    exact congrFun ((c.inclusion x).map_add (s x) (t x)) i
  map_smul' a s := by
    funext i
    ext x
    exact congrFun ((c.inclusion x).map_smul (a x) (s x)) i

/-- The weighted inverse charts as a linear map to native smooth sections. -/
@[no_expose] def sectionRetraction : ((ι × κ) → S) →ₗ[S] Sections where
  toFun u := ⟨fun x => c.retraction x (fun i => u i x), contMDiff_retraction_apply c u⟩
  map_add' u v := by
    apply ContMDiffSection.ext
    intro x
    exact (c.retraction x).map_add (fun i => u i x) (fun i => v i x)
  map_smul' a u := by
    apply ContMDiffSection.ext
    intro x
    exact (c.retraction x).map_smul (a x) (fun i => u i x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq κ] [DecidableEq ι] in
/-- The maps between genuine smooth modules are split by the original
fiberwise projectors, without replacing sections by arbitrary fields. -/
theorem sectionRetraction_comp_inclusion :
    (c.sectionRetraction).comp (c.sectionInclusion) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  apply ContMDiffSection.ext
  intro x
  change c.retraction x (c.inclusion x (s x)) = s x
  exact congrArg (fun L : V x →ₗ[ℂ] V x => L (s x)) (c.retraction_inclusion x)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [DecidableEq κ] [DecidableEq ι] in
private theorem sectionRetraction_surjective : Function.Surjective c.sectionRetraction := by
  intro s
  exact ⟨c.sectionInclusion s, congrArg (fun L : Sections →ₗ[S] Sections => L s)
    c.sectionRetraction_comp_inclusion⟩

/-- The chart projector in the actual ring of smooth complex functions. -/
def scalarProjectorMatrix : Matrix (ι × κ) (ι × κ) S :=
  smoothZeroMatrixEquiv _ _ c.projector

omit [FiniteDimensional ℝ E] in
private theorem scalarProjectorMatrix_action (u : (ι × κ) → S) (x : M) :
    (fun i => (Matrix.toLin' c.scalarProjectorMatrix u) i x) =
      c.inclusion x (c.retraction x (fun i => u i x)) := by
  let ev : S →+* ℂ := ContMDiffMap.evalRingHom x
  have he : c.scalarProjectorMatrix.map ev =
      LinearMap.toMatrix' ((c.inclusion x).comp (c.retraction x)) := by
    ext i j
    change evalDegreeZero x (c.projector i j) = _
    rw [evalDegreeZero_apply, c.projector_apply_eval]
  funext i
  change ev (Matrix.mulVec c.scalarProjectorMatrix u i) = _
  rw [ev.map_mulVec, he, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

omit [FiniteDimensional ℝ E] in
/-- The composite on the finite free module is the same smooth matrix
projector used to define the actual bundle character. -/
theorem sectionInclusion_comp_retraction :
    c.sectionInclusion.comp c.sectionRetraction = Matrix.toLin' c.scalarProjectorMatrix := by
  apply LinearMap.ext
  intro u
  funext i
  ext x
  change c.inclusion x (c.retraction x (fun j => u j x)) i =
    (Matrix.toLin' c.scalarProjectorMatrix u) i x
  exact (congrFun (scalarProjectorMatrix_action c u x) i).symm

/-- The actual native section module is exactly the image of the weighted
Chern projector acting on the finite free module of smooth functions. -/
@[no_expose] def smoothSectionsEquiv_projectorImage :
    Sections ≃ₗ[S] (LinearMap.range (Matrix.toLin' c.scalarProjectorMatrix)) := by
  have h : Function.LeftInverse (⇑c.sectionRetraction) (⇑c.sectionInclusion) :=
    fun s => congrArg (fun L : Sections →ₗ[S] Sections => L s) c.sectionRetraction_comp_inclusion
  have hI := h.injective
  have hR : LinearMap.range (Matrix.toLin' c.scalarProjectorMatrix) = LinearMap.range c.sectionInclusion := by
    rw [← c.sectionInclusion_comp_retraction, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (sectionRetraction_surjective c), Submodule.map_top]
  exact (LinearEquiv.ofInjective c.sectionInclusion hI).trans (LinearEquiv.ofEq _ _ hR.symm)

omit [DecidableEq κ] in
/-- Sections of an actual finite-rank smooth complex bundle on a compact
Hausdorff smooth manifold form a finite projective module. -/
theorem finite_projective_smoothSections [T2Space M] [CompactSpace M] :
    Module.Finite S Sections ∧ Module.Projective S Sections := by
  classical
  let q := chosenWeightedBundleCharts (E := E) (κ := κ) (V := V)
  let c := q.2
  let _ : Module.Projective S ((↥q.1 × κ) → S) := Module.Projective.of_basis (Pi.basisFun S _)
  exact ⟨Module.Finite.of_surjective _ (sectionRetraction_surjective c),
    Module.Projective.of_split _ _ c.sectionRetraction_comp_inclusion⟩

end WeightedBundleCharts
end
end TruthMines.Core.AlgebraicGeometry.Hodge
