/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.Statement
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.BoundaryGeometry
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # The genuine smooth manifold structure of the horizon boundary

The boundary is the actual subtype of the half-space manifold, with its
subspace topology. Restrict the native charts to the zero normal coordinate
and project by the Fin.succ coordinates. The off-domain inverse value is
irrelevant; on its open target the inverse is literally the ambient
extended chart inverse at normal coordinate zero.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

abbrev StaticBoundaryEuc := EuclideanSpace ℝ (Fin 2)
local notation "Euc2" => StaticBoundaryEuc
abbrev StaticBoundaryModel : ModelWithCorners ℝ Euc2 Euc2 := 𝓘(ℝ,Euc2)
local notation "I2" => StaticBoundaryModel
abbrev StaticBoundary (M : Type*) [TopologicalSpace M] [ChartedSpace HalfSpace3 M] :=
  ↥(I3.boundary M)

omit [IsManifold I3 ∞ M] in
theorem staticBoundary_inverse_mem {e : OpenPartialHomeomorph M HalfSpace3}
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) {y : Euc2} (hy : y ∈ boundaryDom e) :
    (e.extend I3).symm (halfSpaceEmbedding 2 y) ∈ I3.boundary M := by
  have hys : halfSpaceEmbedding 2 y ∈ (e.extend I3).target := hy
  have hp : (e.extend I3).symm (halfSpaceEmbedding 2 y) ∈ e.source :=
    (e.extend_source (I := I3)) ▸ (e.extend I3).map_target hys
  apply (isBoundaryPoint_iff_extend_zero he hp).2
  rw [(e.extend I3).right_inv hys]
  exact halfSpaceEmbedding_zero 2 y

/-- An actual induced boundary chart, using a boundary point only for
the inverse's off-domain value. -/
def staticBoundaryChartOf (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (p : StaticBoundary M) :
    OpenPartialHomeomorph (StaticBoundary M) Euc2 := by
  classical
  let invM : Euc2 → M := fun y => (e.extend I3).symm (halfSpaceEmbedding 2 y)
  let invB : Euc2 → StaticBoundary M :=
    fun y => if hy : y ∈ boundaryDom e then ⟨invM y,staticBoundary_inverse_mem he hy⟩ else p
  have hcoord (q : StaticBoundary M) (hq : q.1 ∈ e.source) :
      halfSpaceEmbedding 2 (halfSpaceProj 2 (e.extend I3 q.1)) = e.extend I3 q.1 :=
    halfSpaceEmbedding_proj_of_zero ((isBoundaryPoint_iff_extend_zero he hq).1 q.2)
  have hmap (q : StaticBoundary M) (hq : q.1 ∈ e.source) :
      halfSpaceProj 2 (e.extend I3 q.1) ∈ boundaryDom e := by
    change halfSpaceEmbedding 2 (halfSpaceProj 2 (e.extend I3 q.1)) ∈ (e.extend I3).target
    rw [hcoord q hq]
    exact (e.extend I3).map_source ((e.extend_source (I := I3)).symm ▸ hq)
  have hinv (y : Euc2) (hy : y ∈ boundaryDom e) : (invB y).1 = invM y := by
    simp only [invB,dite_eq_left_of_eq_true (eq_true hy)]
  refine
    { toFun := fun q => halfSpaceProj 2 (e.extend I3 q.1)
      invFun := invB
      source := Subtype.val ⁻¹' e.source
      target := boundaryDom e
      map_source' := hmap
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := isOpen_boundaryDom e
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro y hy
    change (invB y).1 ∈ e.source
    rw [hinv y hy]
    exact (e.extend_source (I := I3)) ▸ (e.extend I3).map_target hy
  · intro q hq
    change q.1 ∈ e.source at hq
    apply Subtype.ext
    rw [hinv _ (hmap q hq)]
    change (e.extend I3).symm (halfSpaceEmbedding 2 (halfSpaceProj 2 (e.extend I3 q.1))) = q.1
    rw [hcoord q hq]
    exact (e.extend I3).left_inv ((e.extend_source (I := I3)).symm ▸ hq)
  · intro y hy
    rw [hinv y hy]
    change halfSpaceProj 2 (e.extend I3 ((e.extend I3).symm (halfSpaceEmbedding 2 y))) = y
    rw [(e.extend I3).right_inv hy,halfSpaceProj_comp_embedding]
  · have h1 : ContinuousOn (e.extend I3) e.source :=
      (I3.continuous.comp_continuousOn e.continuousOn)
    exact (halfSpaceProj 2).continuous.comp_continuousOn
      (h1.comp continuous_subtype_val.continuousOn (fun _ h => h))
  · have h1 : ContinuousOn invM (boundaryDom e) := by
      intro y hy
      have hm := (mem_extend_target_iff (I := I3) e).mp hy
      exact (((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hm.2)).comp
        I3.continuous_invFun.continuousAt).comp (halfSpaceEmbedding 2).continuous.continuousAt).continuousWithinAt
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous (fun y : ↥(boundaryDom e) => (invB y.1).1) := by
      have heq : (fun y : ↥(boundaryDom e) => (invB y.1).1) = (boundaryDom e).domRestrict invM :=
        funext fun y => hinv _ y.2
      rw [heq]
      exact h1.domRestrict
    exact hval.subtype_mk _

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryChartOf_apply (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (p q : StaticBoundary M) :
    staticBoundaryChartOf e he p q = halfSpaceProj 2 (e.extend I3 q.1) := rfl

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryChartOf_source (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (p : StaticBoundary M) :
    (staticBoundaryChartOf e he p).source = Subtype.val ⁻¹' e.source := rfl

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryChartOf_target (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (p : StaticBoundary M) :
    (staticBoundaryChartOf e he p).target = boundaryDom e := rfl

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryChartOf_symm_val (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e ∈ IsManifold.maximalAtlas I3 ∞ M) (p : StaticBoundary M)
    {y : Euc2} (hy : y ∈ (staticBoundaryChartOf e he p).target) :
    ((staticBoundaryChartOf e he p).symm y).1 = (e.extend I3).symm (halfSpaceEmbedding 2 y) := by
  classical
  change (if hy' : y ∈ boundaryDom e then _ else p).1 = _
  change y ∈ boundaryDom e at hy
  rw [dite_eq_left_of_eq_true (eq_true hy)]

/-- Preferred induced chart on the actual boundary. -/
def staticBoundaryChart (p : StaticBoundary M) :
    OpenPartialHomeomorph (StaticBoundary M) Euc2 :=
  staticBoundaryChartOf (chartAt HalfSpace3 p.1) (IsManifold.chart_mem_maximalAtlas p.1) p

theorem staticBoundaryChart_mem (p : StaticBoundary M) : p ∈ (staticBoundaryChart p).source :=
  mem_chart_source HalfSpace3 p.1

/-- The actual boundary atlas, on the inherited subtype topology. -/
noncomputable instance staticBoundaryChartedSpace : ChartedSpace Euc2 (StaticBoundary M) where
  atlas := range staticBoundaryChart
  chartAt := staticBoundaryChart
  mem_chart_source := staticBoundaryChart_mem
  chart_mem_atlas := mem_range_self

theorem staticBoundaryChartAt_eq (p : StaticBoundary M) :
    chartAt Euc2 p = staticBoundaryChart p := rfl

omit [IsManifold I3 ∞ M] in
private theorem staticBoundary_transition_smooth
    {e₁ e₂ : OpenPartialHomeomorph M HalfSpace3}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I3 ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I3 ∞ M)
    {y : Euc2} (hy : y ∈ boundaryOverlap e₁ e₂) :
    ContDiffAt ℝ ∞ (boundaryTransition e₁ e₂) y := by
  have hA := I3.contDiffWithinAt_extendCoordChange he₁ he₂ hy
  have hB : ContDiffWithinAt ℝ ∞
      (I3.extendCoordChange e₁ e₂ ∘ halfSpaceEmbedding 2) univ y :=
    hA.comp y (halfSpaceEmbedding 2).contDiff.contDiffAt.contDiffWithinAt
      (fun w _ => halfSpaceEmbedding_mem_range 2 w)
  rw [contDiffWithinAt_univ] at hB
  exact (halfSpaceProj 2).contDiff.contDiffAt.comp y hB

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryChartOf_overlap (e₁ e₂ : OpenPartialHomeomorph M HalfSpace3)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I3 ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I3 ∞ M) (p q : StaticBoundary M) :
    ((staticBoundaryChartOf e₁ he₁ p).symm ≫ₕ staticBoundaryChartOf e₂ he₂ q).source =
      boundaryOverlap e₁ e₂ := by
  ext y
  change (y ∈ boundaryDom e₁ ∧ (staticBoundaryChartOf e₁ he₁ p).symm y ∈
    (staticBoundaryChartOf e₂ he₂ q).source) ↔ _
  constructor
  · rintro ⟨hy,hs⟩
    change halfSpaceEmbedding 2 y ∈ (e₁.extend I3).target ∧
      (e₁.extend I3).symm (halfSpaceEmbedding 2 y) ∈ (e₂.extend I3).source
    rw [staticBoundaryChartOf_source] at hs
    change ((staticBoundaryChartOf e₁ he₁ p).symm y).1 ∈ e₂.source at hs
    rw [staticBoundaryChartOf_symm_val e₁ he₁ p hy] at hs
    exact ⟨hy,(e₂.extend_source (I := I3)).symm ▸ hs⟩
  · intro hy
    change halfSpaceEmbedding 2 y ∈ (e₁.extend I3).target ∧
      (e₁.extend I3).symm (halfSpaceEmbedding 2 y) ∈ (e₂.extend I3).source at hy
    refine ⟨hy.1,?_⟩
    rw [staticBoundaryChartOf_source]
    change ((staticBoundaryChartOf e₁ he₁ p).symm y).1 ∈ e₂.source
    rw [staticBoundaryChartOf_symm_val e₁ he₁ p hy.1]
    exact (e₂.extend_source (I := I3)) ▸ hy.2

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryChartOf_transition (e₁ e₂ : OpenPartialHomeomorph M HalfSpace3)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I3 ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I3 ∞ M) (p q : StaticBoundary M) :
    EqOn ((staticBoundaryChartOf e₁ he₁ p).symm ≫ₕ staticBoundaryChartOf e₂ he₂ q)
      (boundaryTransition e₁ e₂) (boundaryOverlap e₁ e₂) := by
  intro y hy
  change halfSpaceProj 2 (e₂.extend I3 (((staticBoundaryChartOf e₁ he₁ p).symm y).1)) = _
  exact congrArg (fun z => halfSpaceProj 2 (e₂.extend I3 z))
    (staticBoundaryChartOf_symm_val e₁ he₁ p hy.1)

/-- The native boundary charts have smooth transitions as genuine maps
between open subsets of two-dimensional Euclidean space. -/
instance staticBoundaryIsManifold : IsManifold I2 ∞ (StaticBoundary M) := by
  refine isManifold_of_contDiffOn I2 ∞ (StaticBoundary M) ?_
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let e₁ := chartAt HalfSpace3 p.1
  let e₂ := chartAt HalfSpace3 q.1
  have he₁ : e₁ ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p.1
  have he₂ : e₂ ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas q.1
  simp only [StaticBoundaryModel,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.comp_id,Function.id_comp,preimage_id,range_id,inter_univ]
  change ContDiffOn ℝ ∞ ((staticBoundaryChartOf e₁ he₁ p).symm ≫ₕ staticBoundaryChartOf e₂ he₂ q)
    ((staticBoundaryChartOf e₁ he₁ p).symm ≫ₕ staticBoundaryChartOf e₂ he₂ q).source
  rw [staticBoundaryChartOf_overlap]
  intro y hy
  have hev := Filter.eventually_of_mem ((isOpen_boundaryOverlap e₁ e₂).mem_nhds hy)
    (staticBoundaryChartOf_transition e₁ e₂ he₁ he₂ p q)
  exact ((staticBoundary_transition_smooth he₁ he₂ hy).congr_of_eventuallyEq hev).contDiffWithinAt

/-- The genuine boundary inclusion is the original subtype projection. -/
def staticBoundaryInclusion : StaticBoundary M → M := Subtype.val

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryInclusion_continuous :
    Continuous (staticBoundaryInclusion : StaticBoundary M → M) := continuous_subtype_val

omit [IsManifold I3 ∞ M] in
theorem staticBoundaryInclusion_injective :
    Function.Injective (staticBoundaryInclusion : StaticBoundary M → M) := Subtype.val_injective

theorem staticBoundaryInclusion_chart_eq (p q : StaticBoundary M)
    (hq : q ∈ (staticBoundaryChart p).source) :
    (chartAt HalfSpace3 p.1).extend I3 (staticBoundaryInclusion q) =
      halfSpaceEmbedding 2 (staticBoundaryChart p q) := by
  let e := chartAt HalfSpace3 p.1
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p.1
  have hs : q.1 ∈ e.source := hq
  change e.extend I3 q.1 = halfSpaceEmbedding 2 (halfSpaceProj 2 (e.extend I3 q.1))
  exact (halfSpaceEmbedding_proj_of_zero ((isBoundaryPoint_iff_extend_zero he hs).1 q.2)).symm

/-- Smooth inclusion with respect to the actual induced atlas. -/
theorem staticBoundaryInclusion_smooth :
    ContMDiff I2 I3 ∞ (staticBoundaryInclusion : StaticBoundary M → M) := by
  intro p
  let e := chartAt HalfSpace3 p.1
  let b := staticBoundaryChart p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p.1
  have hb : b ∈ IsManifold.maximalAtlas I2 ∞ (StaticBoundary M) := IsManifold.chart_mem_maximalAtlas p
  have hp : p.1 ∈ e.source := mem_chart_source HalfSpace3 p.1
  have hpb : p ∈ b.source := staticBoundaryChart_mem p
  rw [contMDiffAt_iff_of_mem_maximalAtlas (f := staticBoundaryInclusion) hb he hpb hp]
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,contDiffWithinAt_univ]
  have hev : (e.extend I3 ∘ staticBoundaryInclusion ∘ (b.extend I2).symm)
      =ᶠ[𝓝 (b p)] (halfSpaceEmbedding 2 : Euc2 → Euc3) := by
    filter_upwards [b.open_target.mem_nhds (b.map_source hpb)] with y hy
    change e.extend I3 ((b.symm y).1) = halfSpaceEmbedding 2 y
    have hyb : y ∈ (staticBoundaryChartOf e he p).target := hy
    change e.extend I3 (((staticBoundaryChartOf e he p).symm y).1) = _
    rw [staticBoundaryChartOf_symm_val e he p hyb]
    exact (e.extend I3).right_inv hy
  exact ((halfSpaceEmbedding 2).contDiff.contDiffAt.congr_of_eventuallyEq hev)

/-- The actual differential of the inclusion on the native tangent
spaces, with the two-dimensional domain atlas just established. -/
def staticBoundaryDifferential (p : StaticBoundary M) :
    TangentSpace I2 p →L[ℝ] TangentSpace I3 p.1 :=
  mfderiv I2 I3 staticBoundaryInclusion p

def staticBoundaryAmbientCoordinates (p : StaticBoundary M) :
    TangentSpace I3 p.1 ≃L[ℝ] Euc3 :=
  chartCoordEquiv (IsManifold.chart_mem_maximalAtlas p.1) (mem_chart_source HalfSpace3 p.1)

def staticBoundarySurfaceCoordinates (p : StaticBoundary M) :
    TangentSpace I2 p ≃L[ℝ] Euc2 :=
  chartCoordEquiv (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Euc2 p)

/-- The actual inclusion differential is literally insertion of a
zero normal coordinate, conjugated by the genuine chart differentials. -/
theorem staticBoundaryDifferential_coords (p : StaticBoundary M) (v : TangentSpace I2 p) :
    staticBoundaryAmbientCoordinates p (staticBoundaryDifferential p v) =
      halfSpaceEmbedding 2 (staticBoundarySurfaceCoordinates p v) := by
  let e := chartAt HalfSpace3 p.1
  let b := staticBoundaryChart p
  have he : e ∈ IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p.1
  have hb : b ∈ IsManifold.maximalAtlas I2 ∞ (StaticBoundary M) := IsManifold.chart_mem_maximalAtlas p
  have hp : p.1 ∈ e.source := mem_chart_source HalfSpace3 p.1
  have hpb : p ∈ b.source := staticBoundaryChart_mem p
  have he1 : e ∈ IsManifold.maximalAtlas I3 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1:ℕ∞ω) ≤ ∞) he
  have hb1 : b ∈ IsManifold.maximalAtlas I2 1 (StaticBoundary M) :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1:ℕ∞ω) ≤ ∞) hb
  have hcod : MDifferentiableAt I3 𝓘(ℝ,Euc3) (e.extend I3) (staticBoundaryInclusion p) :=
    e.mdifferentiableAt_extend he1 hp
  have hdom := b.mdifferentiableAt_extend hb1 hpb
  have hi := (staticBoundaryInclusion_smooth p).mdifferentiableAt (by simp)
  have hEmb : MDifferentiableAt I2 𝓘(ℝ,Euc3) (halfSpaceEmbedding 2 : Euc2 → Euc3)
      (b.extend I2 p) := (halfSpaceEmbedding 2).differentiableAt.mdifferentiableAt
  have hev : (e.extend I3 ∘ staticBoundaryInclusion) =ᶠ[𝓝 p]
      (halfSpaceEmbedding 2) ∘ b.extend I2 := by
    filter_upwards [b.open_source.mem_nhds hpb] with q hq
    exact staticBoundaryInclusion_chart_eq p q hq
  have h := congrArg (fun D : TangentSpace I2 p →L[ℝ] Euc3 => D v) (hev.mfderiv_eq (I := I2) (I' := 𝓘(ℝ,Euc3)))
  change (mfderiv I2 𝓘(ℝ,Euc3) (e.extend I3 ∘ staticBoundaryInclusion) p) v =
    (mfderiv I2 𝓘(ℝ,Euc3) ((halfSpaceEmbedding 2 : Euc2 → Euc3) ∘ b.extend I2) p) v at h
  rw [mfderiv_comp p hcod hi,mfderiv_comp p hEmb hdom] at h
  change mfderiv I3 𝓘(ℝ,Euc3) (e.extend I3) p.1 (staticBoundaryDifferential p v) =
    mfderiv I2 𝓘(ℝ,Euc3) (halfSpaceEmbedding 2 : Euc2 → Euc3) (b.extend I2 p)
      (staticBoundarySurfaceCoordinates p v) at h
  rw [mfderiv_eq_fderiv,(halfSpaceEmbedding 2).hasFDerivAt.fderiv] at h
  exact h

theorem staticBoundaryDifferential_injective (p : StaticBoundary M) :
    Function.Injective (staticBoundaryDifferential p) := by
  intro v w h
  apply (staticBoundarySurfaceCoordinates p).injective
  apply halfSpaceEmbedding_injective 2
  rw [← staticBoundaryDifferential_coords,← staticBoundaryDifferential_coords,h]

/-- Its true image is exactly the tangent plane of the original
boundary, not an abstract imposed plane. -/
theorem staticBoundaryDifferential_range_iff (p : StaticBoundary M) (w : TangentSpace I3 p.1) :
    w ∈ range (staticBoundaryDifferential p) ↔ IsTangentialVector (m := 2) p.1 w := by
  rw [isTangentialVector_iff_chart (IsManifold.chart_mem_maximalAtlas p.1)
    (mem_chart_source HalfSpace3 p.1) p.2]
  change w ∈ range (staticBoundaryDifferential p) ↔ staticBoundaryAmbientCoordinates p w 0 = 0
  constructor
  · rintro ⟨v,rfl⟩
    rw [staticBoundaryDifferential_coords]
    exact halfSpaceEmbedding_zero 2 _
  · intro h
    refine ⟨(staticBoundarySurfaceCoordinates p).symm (halfSpaceProj 2
      (staticBoundaryAmbientCoordinates p w)),?_⟩
    apply (staticBoundaryAmbientCoordinates p).injective
    rw [staticBoundaryDifferential_coords,ContinuousLinearEquiv.apply_symm_apply]
    exact halfSpaceEmbedding_proj_of_zero h

/-- The inherited topology of a compact shell gives a genuinely compact
boundary manifold. -/
instance staticBoundaryCompact [CompactSpace M] : CompactSpace (StaticBoundary M) :=
  isCompact_iff_compactSpace.mp ((I3.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isCompact)

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
