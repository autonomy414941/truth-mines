module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.ChartGeometry
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.LocalDivergence
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Boundary geometry, induced density, and outward unit normal on half-space manifolds

For a smooth manifold `M` modeled on `EuclideanHalfSpace (m + 1)` with model with corners
`𝓡∂ (m + 1)`, this module characterizes boundary points and tangential vectors in arbitrary
maximal-atlas charts, derives the block lower-triangular Jacobian structure and positive normal
derivative of boundary transition maps, proves the transformation law of the induced boundary
density `√|det g∂|`, defines the intrinsic outward unit normal for non-null boundaries (and
automatically for Riemannian metrics), and connects the signed boundary flux density to the chart
boundary flux via `outwardNormalVec_flux_identity`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Matrix
open scoped BigOperators ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "Euc" => EuclideanSpace ℝ (Fin (m + 1))
local notation "EucB" => EuclideanSpace ℝ (Fin m)
local notation "H∂" => EuclideanHalfSpace (m + 1)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (m + 1)

lemma halfSpaceEmbedding_mem_range (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) :
    halfSpaceEmbedding m y' ∈ range (modelWithCornersEuclideanHalfSpace (m + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace (m + 1)]
  simp [halfSpaceEmbedding_zero]

private lemma chartBasis_form_eq_chartGram (g : PseudoRiemannianMetric I∂ M)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {p : M} (hp : p ∈ e.source) {y : Euc} (hrt : e.extend I∂ p = y)
    (i j : Fin (m + 1)) :
    g.form p (chartBasis he hp i) (chartBasis he hp j) = chartGram g e y i j := by
  have hleft : (e.extend I∂).symm y = p := by
    rw [← hrt]
    exact (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hp)
  simp only [chartGram, chartBasis_apply he hp]
  have hcast : ∀ (p₁ p₂ : M) (_ : p₁ = p₂) (z₁ z₂ : Euc) (_ : z₁ = z₂),
      g.form p₁ (mfderiv[range I∂] (e.extend I∂).symm z₁ (EuclideanSpace.single i 1))
        (mfderiv[range I∂] (e.extend I∂).symm z₁ (EuclideanSpace.single j 1)) =
      g.form p₂ (mfderiv[range I∂] (e.extend I∂).symm z₂ (EuclideanSpace.single i 1))
        (mfderiv[range I∂] (e.extend I∂).symm z₂ (EuclideanSpace.single j 1)) := by
    rintro p₁ _ rfl z₁ _ rfl; rfl
  exact hcast _ _ hleft.symm _ _ hrt

private lemma chartPair_eq_dotProduct_mulVec (g : PseudoRiemannianMetric I∂ M)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {p : M} (hp : p ∈ e.source) {y : Euc} (hrt : e.extend I∂ p = y)
    (u v : TangentSpace I∂ p) :
    g.form p u v = (chartCoordEquiv he hp u).ofLp ⬝ᵥ
      ((chartGram g e y).mulVec (chartCoordEquiv he hp v).ofLp) := by
  let bE : Module.Basis (Fin (m + 1)) ℝ Euc := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  let b : Module.Basis (Fin (m + 1)) ℝ (TangentSpace I∂ p) :=
    bE.map (chartCoordEquiv he hp).symm.toLinearEquiv
  let B : LinearMap.BilinForm ℝ (TangentSpace I∂ p) := ContinuousLinearMap.toBilinForm (g.form p)
  have hmat : LinearMap.BilinForm.toMatrix b B = chartGram g e y := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    have hb : ∀ k : Fin (m + 1), b k = chartBasis he hp k := fun k => by
      simp [b, bE, chartBasis, EuclideanSpace.basisFun_apply]
    rw [hb i, hb j]
    exact chartBasis_form_eq_chartGram g he hp hrt i j
  have hrepr : ∀ w : TangentSpace I∂ p, (b.repr w : Fin (m + 1) → ℝ) = (chartCoordEquiv he hp w).ofLp := by
    intro w; ext i
    simp [b, bE, EuclideanSpace.basisFun_repr]
  have h := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b B u v
  rw [hmat, hrepr u, hrepr v] at h
  exact h

/-- The open boundary coordinate domain `y' ∈ ℝ^m` where `(0, y')` lies in `(e.extend I∂).target`. -/
def boundaryDom (e : OpenPartialHomeomorph M H∂) : Set EucB :=
  halfSpaceEmbedding m ⁻¹' (e.extend I∂).target

/-- Overlap domain for the induced boundary transition map between two charts. -/
def boundaryOverlap (e₁ e₂ : OpenPartialHomeomorph M H∂) : Set EucB :=
  halfSpaceEmbedding m ⁻¹' (I∂.extendCoordChange e₁ e₂).source

/-- Induced transition map between boundary coordinate charts in `ℝ^m`. -/
def boundaryTransition (e₁ e₂ : OpenPartialHomeomorph M H∂) : EucB → EucB :=
  halfSpaceProj m ∘ I∂.extendCoordChange e₁ e₂ ∘ halfSpaceEmbedding m

/-- Induced boundary Gram matrix `g∂_{ab}(y') = g_{a+1, b+1}(0, y')`. -/
def boundaryGram (g : PseudoRiemannianMetric I∂ M) (e : OpenPartialHomeomorph M H∂)
    (y' : EucB) : Matrix (Fin m) (Fin m) ℝ :=
  (chartGram g e (halfSpaceEmbedding m y')).submatrix Fin.succ Fin.succ

/-- Induced boundary volume density `√|det g∂|` in chart `e`. -/
def boundaryVolumeDensity (g : PseudoRiemannianMetric I∂ M) (e : OpenPartialHomeomorph M H∂)
    (y' : EucB) : ℝ :=
  Real.sqrt |(boundaryGram g e y').det|

omit [ChartedSpace H∂ M] [IsManifold I∂ ∞ M] in
lemma isOpen_boundaryDom (e : OpenPartialHomeomorph M H∂) : IsOpen (boundaryDom e) := by
  have heq : boundaryDom e = (I∂.symm ∘ halfSpaceEmbedding m) ⁻¹' e.target := by
    ext y'
    simp only [boundaryDom, mem_preimage, mem_extend_target_iff, Function.comp_apply]
    exact ⟨fun h => h.2, fun h => ⟨halfSpaceEmbedding_mem_range m y', h⟩⟩
  rw [heq]
  exact e.open_target.preimage (I∂.continuous_invFun.comp (halfSpaceEmbedding m).continuous)

omit [ChartedSpace H∂ M] [IsManifold I∂ ∞ M] in
lemma isOpen_boundaryOverlap (e₁ e₂ : OpenPartialHomeomorph M H∂) :
    IsOpen (boundaryOverlap e₁ e₂) := by
  have h1 : boundaryOverlap e₁ e₂ =
      boundaryDom e₁ ∩ (fun y' => e₁.symm (I∂.symm (halfSpaceEmbedding m y'))) ⁻¹' e₂.source := by
    ext y'
    simp only [boundaryOverlap, boundaryDom, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha, (e₂.extend_source (I := I∂)) ▸ hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨ha, (e₂.extend_source (I := I∂)).symm ▸ hb⟩
  rw [h1]
  have hcont : ContinuousOn (fun y' => e₁.symm (I∂.symm (halfSpaceEmbedding m y')))
      (boundaryDom e₁) := by
    intro y' hy'
    have hm := (mem_extend_target_iff (I := I∂) e₁).mp hy'
    exact (((e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds hm.2)).comp
      I∂.continuous_invFun.continuousAt).comp (halfSpaceEmbedding m).continuous.continuousAt).continuousWithinAt
  exact hcont.isOpen_inter_preimage (isOpen_boundaryDom e₁) e₂.open_source

omit [IsManifold I∂ ∞ M] in
private lemma isBoundaryPoint_iff_extend_zero_aux {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) {p : M} (hp : p ∈ e.source) :
    I∂.IsBoundaryPoint p ↔ e.extend I∂ p 0 = 0 := by
  let φ : PartialDiffeomorph I∂ I∂ M H∂ ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  have hd : IsLocalDiffeomorphAt I∂ I∂ ∞ e p := PartialDiffeomorph.isLocalDiffeomorphAt I∂ I∂ ∞ φ hp
  rw [hd.isBoundaryPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0), ModelWithCorners.isBoundaryPoint_iff]
  change e.extend I∂ p ∈ frontier (range I∂) ↔ e.extend I∂ p 0 = 0
  rw [frontier_range_modelWithCornersEuclideanHalfSpace (m + 1)]
  exact eq_comm

omit [IsManifold I∂ ∞ M] in
/-- Transition maps preserve the zero-th coordinate vanishing condition on overlaps. -/
theorem transition_zero_iff {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ (I∂.extendCoordChange e₁ e₂).source) :
    I∂.extendCoordChange e₁ e₂ y 0 = 0 ↔ y 0 = 0 := by
  have hp₁ : (e₁.extend I∂).symm y ∈ e₁.source :=
    (e₁.extend_source (I := I∂)) ▸ (e₁.extend I∂).map_target hy.1
  have hp₂ : (e₁.extend I∂).symm y ∈ e₂.source := (e₂.extend_source (I := I∂)) ▸ hy.2
  have h₁ := isBoundaryPoint_iff_extend_zero_aux he₁ hp₁
  have h₂ := isBoundaryPoint_iff_extend_zero_aux he₂ hp₂
  rw [(e₁.extend I∂).right_inv hy.1] at h₁
  exact h₂.symm.trans h₁

omit [IsManifold I∂ ∞ M] in
/-- Any transition map between maximal-atlas charts maps boundary points to boundary points. -/
theorem transition_zero_of_zero {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ (I∂.extendCoordChange e₁ e₂).source) (hy0 : y 0 = 0) :
    I∂.extendCoordChange e₁ e₂ y 0 = 0 :=
  (transition_zero_iff he₁ he₂ hy).mpr hy0

omit [IsManifold I∂ ∞ M] in
/-- Characterization of boundary points in any maximal-atlas chart. -/
theorem isBoundaryPoint_iff_extend_zero {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) {p : M} (hp : p ∈ e.source) :
    I∂.IsBoundaryPoint p ↔ e.extend I∂ p 0 = 0 :=
  isBoundaryPoint_iff_extend_zero_aux he hp

omit [IsManifold I∂ ∞ M] in
/-- At a boundary point, `transitionJac` has vanishing `(0, j+1)` entries. -/
theorem transitionJac_zero_succ {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ (I∂.extendCoordChange e₁ e₂).source) (hy0 : y 0 = 0) (j : Fin m) :
    transitionJac I∂ e₁ e₂ y 0 j.succ = 0 := by
  have hΦ0 : I∂.extendCoordChange e₁ e₂ y 0 = 0 := transition_zero_of_zero he₁ he₂ hy hy0
  have hdiff : HasFDerivWithinAt (fun z => (I∂.extendCoordChange e₁ e₂ z).ofLp 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).comp
        (fderivWithin ℝ (I∂.extendCoordChange e₁ e₂) (range I∂) y))
      (range I∂) y := by
    have hcd := (I∂.contDiffWithinAt_extendCoordChange he₁ he₂ hy).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt.comp_hasFDerivWithinAt y
      (hcd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hmaps : ∀ t : ℝ, y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ range I∂ := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace (m + 1)]
    show 0 ≤ (y + t • EuclideanSpace.single j.succ (1 : ℝ)) 0
    simp [hy0, EuclideanSpace.single, (Fin.succ_ne_zero j).symm]
  have hline : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single j.succ (1 : ℝ))
      (EuclideanSpace.single j.succ 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j.succ (1 : ℝ))).const_add y
  have hdiff0 : HasFDerivWithinAt (fun z => (I∂.extendCoordChange e₁ e₂ z).ofLp 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).comp (fderivWithin ℝ (I∂.extendCoordChange e₁ e₂) (range I∂) y))
      (range I∂) (y + (0 : ℝ) • EuclideanSpace.single j.succ (1 : ℝ)) := by
    simpa using hdiff
  have hcurve_deriv := hdiff0.comp_hasDerivAt 0 hline (Filter.Eventually.of_forall hmaps)
  have hmin : IsLocalMin
      (fun t : ℝ => (I∂.extendCoordChange e₁ e₂ (y + t • EuclideanSpace.single j.succ 1)).ofLp 0) 0 := by
    have hev := extendCoordChange_source_eventuallyEq_range (I := I∂) e₁ e₂ hy
    have hcont : ContinuousAt (fun t : ℝ => y + t • EuclideanSpace.single j.succ (1 : ℝ)) 0 := by
      fun_prop
    have hev0 : (I∂.extendCoordChange e₁ e₂).source =ᶠ[𝓝 (y + (0 : ℝ) • EuclideanSpace.single j.succ (1 : ℝ))] range I∂ := by
      simpa using hev
    filter_upwards [hcont.preimage_mem_nhds hev0] with t ht
    have hmem : y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ (I∂.extendCoordChange e₁ e₂).source :=
      (show (y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ (I∂.extendCoordChange e₁ e₂).source) =
        (y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ range I∂) from ht).symm ▸ hmaps t
    simp only [zero_smul, add_zero, hΦ0]
    exact (range_modelWithCornersEuclideanHalfSpace (m + 1) ▸
      e₂.extend_target_subset_range (by rw [← I∂.extendCoordChange_symm]; exact (I∂.extendCoordChange e₁ e₂).map_source hmem : I∂.extendCoordChange e₁ e₂ _ ∈ (I∂.extendCoordChange e₂ e₁).source).1 :
      I∂.extendCoordChange e₁ e₂ (y + t • EuclideanSpace.single j.succ (1 : ℝ)) ∈ { y | 0 ≤ y.ofLp 0 })
  exact (transitionJac_apply e₁ e₂ y 0 j.succ).trans (hmin.hasDerivAt_eq_zero hcurve_deriv)

omit [IsManifold I∂ ∞ M] in
/-- At a boundary point, the normal-normal Jacobian entry `transitionJac 0 0` is strictly positive. -/
theorem transitionJac_zero_zero_pos {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ (I∂.extendCoordChange e₁ e₂).source) (hy0 : y 0 = 0) :
    0 < transitionJac I∂ e₁ e₂ y 0 0 := by
  have hΦ0 : I∂.extendCoordChange e₁ e₂ y 0 = 0 := transition_zero_of_zero he₁ he₂ hy hy0
  have hnonneg : 0 ≤ transitionJac I∂ e₁ e₂ y 0 0 := by
    have hdiff : HasFDerivWithinAt (fun z => (I∂.extendCoordChange e₁ e₂ z).ofLp 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).comp
          (fderivWithin ℝ (I∂.extendCoordChange e₁ e₂) (range I∂) y))
        (range I∂) y := by
      have hcd := (I∂.contDiffWithinAt_extendCoordChange he₁ he₂ hy).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt.comp_hasFDerivWithinAt y
        (hcd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hline : HasDerivWithinAt
        (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
        (EuclideanSpace.single 0 1) (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).const_add y).hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
        (Ici 0) (range I∂) := by
      intro t ht
      rw [range_modelWithCornersEuclideanHalfSpace (m + 1)]
      show 0 ≤ (y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0
      simpa [EuclideanSpace.single, Pi.single_apply, hy0] using ht
    have hdiff0 : HasFDerivWithinAt (fun z => (I∂.extendCoordChange e₁ e₂ z).ofLp 0)
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).comp (fderivWithin ℝ (I∂.extendCoordChange e₁ e₂) (range I∂) y))
        (range I∂) (y + (0 : ℝ) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) := by
      simpa using hdiff
    have hcurve := hdiff0.comp_hasDerivWithinAt 0 hline hmaps
    have hge : ∀ᶠ t in 𝓝[Ioi 0] 0,
        0 ≤ t⁻¹ * ((I∂.extendCoordChange e₁ e₂ (y + t • EuclideanSpace.single 0 1)).ofLp 0 -
          (I∂.extendCoordChange e₁ e₂ (y + (0 : ℝ) • EuclideanSpace.single 0 1)).ofLp 0) := by
      have hev := extendCoordChange_source_eventuallyEq_range (I := I∂) e₁ e₂ hy
      have hcont : ContinuousAt (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 := by
        fun_prop
      have hev0 : (I∂.extendCoordChange e₁ e₂).source =ᶠ[𝓝 (y + (0 : ℝ) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))] range I∂ := by
        simpa using hev
      filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds hev0),
        self_mem_nhdsWithin] with t ht htpos
      have hmem : y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ (I∂.extendCoordChange e₁ e₂).source :=
        (show (y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ (I∂.extendCoordChange e₁ e₂).source) =
          (y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ range I∂) from ht).symm ▸
          hmaps (le_of_lt htpos)
      have hr : 0 ≤ (I∂.extendCoordChange e₁ e₂ (y + t • EuclideanSpace.single 0 1)).ofLp 0 :=
        (range_modelWithCornersEuclideanHalfSpace (m + 1) ▸
          e₂.extend_target_subset_range (by rw [← I∂.extendCoordChange_symm]; exact (I∂.extendCoordChange e₁ e₂).map_source hmem : I∂.extendCoordChange e₁ e₂ _ ∈ (I∂.extendCoordChange e₂ e₁).source).1 :
          I∂.extendCoordChange e₁ e₂ (y + t • EuclideanSpace.single 0 1) ∈ { y | 0 ≤ y.ofLp 0 })
      simp only [zero_smul, add_zero, hΦ0, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt htpos)) hr
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp (hcurve.mono Ioi_subset_Ici_self)
    have hset : Ioi (0 : ℝ) \ {0} = Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
    rw [hset] at htend
    have htend' : Tendsto (fun t : ℝ =>
        t⁻¹ * ((I∂.extendCoordChange e₁ e₂ (y + t • EuclideanSpace.single 0 1)).ofLp 0 -
          (I∂.extendCoordChange e₁ e₂ (y + (0 : ℝ) • EuclideanSpace.single 0 1)).ofLp 0))
        (𝓝[Ioi 0] 0) (𝓝 (transitionJac I∂ e₁ e₂ y 0 0)) := by
      rw [transitionJac_apply]
      refine htend.congr fun t => ?_
      simp only [slope_def_field, div_eq_inv_mul, sub_zero, zero_smul, add_zero, Function.comp_apply]
    exact ge_of_tendsto htend' hge
  have hne : transitionJac I∂ e₁ e₂ y 0 0 ≠ 0 := by
    intro h0
    have hdet := det_blockLowerTriangular (transitionJac I∂ e₁ e₂ y)
      (transitionJac_zero_succ he₁ he₂ hy hy0)
    rw [h0, zero_mul] at hdet
    exact (transitionJac_isUnit he₁ he₂ hy).ne_zero hdet
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_embed_eq {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    halfSpaceEmbedding m (boundaryTransition e₁ e₂ y') =
      I∂.extendCoordChange e₁ e₂ (halfSpaceEmbedding m y') :=
  halfSpaceEmbedding_proj_of_zero
    (transition_zero_of_zero he₁ he₂ hy' (halfSpaceEmbedding_zero m y'))

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_mapsTo {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    MapsTo (boundaryTransition e₁ e₂) (boundaryOverlap e₁ e₂) (boundaryOverlap e₂ e₁) := by
  intro y' hy'
  show halfSpaceEmbedding m (boundaryTransition e₁ e₂ y') ∈ (I∂.extendCoordChange e₂ e₁).source
  rw [boundaryTransition_embed_eq he₁ he₂ hy']
  exact (by rw [← I∂.extendCoordChange_symm]; exact (I∂.extendCoordChange e₁ e₂).map_source hy' : I∂.extendCoordChange e₁ e₂ (halfSpaceEmbedding m y') ∈ (I∂.extendCoordChange e₂ e₁).source)

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_injOn {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    InjOn (boundaryTransition e₁ e₂) (boundaryOverlap e₁ e₂) := by
  intro a ha b hb heq
  have h1 := congrArg (halfSpaceEmbedding m) heq
  rw [boundaryTransition_embed_eq he₁ he₂ ha, boundaryTransition_embed_eq he₁ he₂ hb] at h1
  exact halfSpaceEmbedding_injective m ((I∂.extendCoordChange e₁ e₂).injOn ha hb h1)

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_image {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    boundaryTransition e₁ e₂ '' boundaryOverlap e₁ e₂ = boundaryOverlap e₂ e₁ := by
  ext z'
  constructor
  · rintro ⟨y', hy', rfl⟩; exact boundaryTransition_mapsTo he₁ he₂ hy'
  · intro hz'
    refine ⟨boundaryTransition e₂ e₁ z', boundaryTransition_mapsTo he₂ he₁ hz', ?_⟩
    apply halfSpaceEmbedding_injective m
    rw [boundaryTransition_embed_eq he₁ he₂ (boundaryTransition_mapsTo he₂ he₁ hz'),
      boundaryTransition_embed_eq he₂ he₁ hz']
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, Function.comp_apply]
    rw [(e₁.extend I∂).left_inv (by simpa using hz'.2), (e₂.extend I∂).right_inv hz'.1]

omit [IsManifold I∂ ∞ M] in
/-- Fréchet derivative of `boundaryTransition` as the composition of linear projection,
ambient transition differential, and linear embedding. -/
theorem boundaryTransition_hasFDerivAt {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    HasFDerivAt (boundaryTransition e₁ e₂)
      ((halfSpaceProj m).comp
        ((fderivWithin ℝ (I∂.extendCoordChange e₁ e₂) (range I∂) (halfSpaceEmbedding m y')).comp
          (halfSpaceEmbedding m))) y' := by
  have hφ_cd := (I∂.contDiffWithinAt_extendCoordChange he₁ he₂ hy').of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hφ_d : HasFDerivWithinAt (I∂.extendCoordChange e₁ e₂)
      (fderivWithin ℝ (I∂.extendCoordChange e₁ e₂) (range I∂) (halfSpaceEmbedding m y'))
      (range I∂) (halfSpaceEmbedding m y') :=
    (hφ_cd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hcomp_w : HasFDerivWithinAt (boundaryTransition e₁ e₂)
      ((halfSpaceProj m).comp
        ((fderivWithin ℝ (I∂.extendCoordChange e₁ e₂) (range I∂) (halfSpaceEmbedding m y')).comp
          (halfSpaceEmbedding m))) univ y' := by
    refine (halfSpaceProj m).hasFDerivAt.comp_hasFDerivWithinAt y' ?_
    exact hφ_d.comp y' (halfSpaceEmbedding m).hasFDerivAt.hasFDerivWithinAt
      (fun w _ => halfSpaceEmbedding_mem_range m w)
  exact hcomp_w.hasFDerivAt Filter.univ_mem

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_jac_eq_submatrix {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (fderiv ℝ (boundaryTransition e₁ e₂) y').toLinearMap =
    (transitionJac I∂ e₁ e₂ (halfSpaceEmbedding m y')).submatrix Fin.succ Fin.succ := by
  have hf := (boundaryTransition_hasFDerivAt he₁ he₂ hy').fderiv
  ext a b
  rw [hf]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    Matrix.submatrix_apply, transitionJac_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply]
  have hemb_single : halfSpaceEmbedding m (EuclideanSpace.single b (1 : ℝ)) =
      EuclideanSpace.single b.succ (1 : ℝ) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [halfSpaceEmbedding_zero, EuclideanSpace.single, (Fin.succ_ne_zero b).symm]
    · intro k
      simp [halfSpaceEmbedding_succ, EuclideanSpace.single]
  rw [hemb_single]
  rfl

/-- Transformation law for the induced boundary Gram matrix. -/
theorem boundaryGram_transform (g : PseudoRiemannianMetric I∂ M)
    {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    boundaryGram g e₁ y' =
      ((transitionJac I∂ e₁ e₂ (halfSpaceEmbedding m y')).submatrix Fin.succ Fin.succ)ᵀ *
        boundaryGram g e₂ (boundaryTransition e₁ e₂ y') *
        ((transitionJac I∂ e₁ e₂ (halfSpaceEmbedding m y')).submatrix Fin.succ Fin.succ) := by
  have htr := chartGram_transform g he₁ he₂ hy'
  have h0j : ∀ j : Fin m, transitionJac I∂ e₁ e₂ (halfSpaceEmbedding m y') 0 j.succ = 0 :=
    transitionJac_zero_succ he₁ he₂ hy' (halfSpaceEmbedding_zero m y')
  have hemb := boundaryTransition_embed_eq he₁ he₂ hy'
  ext a b
  simp only [boundaryGram, Matrix.submatrix_apply, htr, Matrix.mul_apply, Matrix.transpose_apply,
    hemb]
  rw [Fin.sum_univ_succ]
  simp only [Finset.sum_mul, Fin.sum_univ_succ, h0j, zero_mul, mul_zero, zero_add]

/-- Transformation law for the induced boundary volume density `√|det g∂|`. -/
theorem boundaryVolumeDensity_transform (g : PseudoRiemannianMetric I∂ M)
    {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    boundaryVolumeDensity g e₁ y' =
      |(fderiv ℝ (boundaryTransition e₁ e₂) y').det| *
        boundaryVolumeDensity g e₂ (boundaryTransition e₁ e₂ y') := by
  unfold boundaryVolumeDensity
  rw [boundaryGram_transform g he₁ he₂ hy', sqrt_abs_det_congruence]
  have hdet :
      ((transitionJac I∂ e₁ e₂ (halfSpaceEmbedding m y')).submatrix Fin.succ Fin.succ).det =
      (fderiv ℝ (boundaryTransition e₁ e₂) y').det := by
    rw [← boundaryTransition_jac_eq_submatrix he₁ he₂ hy']
    simp
  rw [hdet]

/-- Continuity of `boundaryVolumeDensity` on `boundaryDom e`. -/
theorem boundaryVolumeDensity_continuousOn (g : PseudoRiemannianMetric I∂ M)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    ContinuousOn (boundaryVolumeDensity g e) (boundaryDom e) := by
  have hcont_g : ∀ a b : Fin m, ContinuousOn (fun y' => boundaryGram g e y' a b) (boundaryDom e) :=
    fun a b => (chartGram_contDiffOn g he a.succ b.succ).continuousOn.comp
      (halfSpaceEmbedding m).continuous.continuousOn (fun _ hy' => hy')
  have hdet_cont : ContinuousOn (fun y' => (boundaryGram g e y').det) (boundaryDom e) :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      (continuous_pi fun a => continuous_pi fun b =>
        continuousOn_iff_continuous_domRestrict.mp (hcont_g a b)).matrix_det
  exact Real.continuous_sqrt.comp_continuousOn (continuous_abs.comp_continuousOn hdet_cont)

/-- A tangent vector at a boundary point is tangential if its normal coordinate vanishes in every
maximal-atlas chart. -/
def IsTangentialVector (p : M) (v : TangentSpace I∂ p) : Prop :=
  I∂.IsBoundaryPoint p ∧
    ∀ e ∈ IsManifold.maximalAtlas I∂ ∞ M, p ∈ e.source →
      (mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p v).ofLp 0 = 0

omit [IsManifold I∂ ∞ M] in
lemma isTangentialVector_iff_chart {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) {p : M} (hp : p ∈ e.source)
    (hbd : I∂.IsBoundaryPoint p) (v : TangentSpace I∂ p) :
    IsTangentialVector p v ↔ chartCoordEquiv he hp v 0 = 0 := by
  constructor
  · intro hv; exact hv.2 e he hp
  · intro hv0
    refine ⟨hbd, fun e₂ he₂ hp₂ => ?_⟩
    have hy : e.extend I∂ p ∈ (I∂.extendCoordChange e e₂).source := by
      refine ⟨(e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp), ?_⟩
      show (e.extend I∂).symm (e.extend I∂ p) ∈ (e₂.extend I∂).source
      rw [(e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hp)]
      exact (e₂.extend_source (I := I∂)).symm ▸ hp₂
    have hy0 : e.extend I∂ p 0 = 0 := (isBoundaryPoint_iff_extend_zero he hp).mp hbd
    have htr := mfderivWithin_transition_eq_comp he he₂ hy
    have hlin : mfderiv I∂ 𝓘(ℝ, Euc) (e₂.extend I∂) p v =
        fderivWithin ℝ (I∂.extendCoordChange e e₂) (range I∂) (e.extend I∂ p)
          (chartCoordEquiv he hp v) := by
      have hleft : (e.extend I∂).symm (e.extend I∂ p) = p :=
        (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hp)
      rw [htr]
      change _ = mfderiv I∂ 𝓘(ℝ, Euc) (e₂.extend I∂) ((e.extend I∂).symm (e.extend I∂ p))
        (mfderiv[range I∂] (e.extend I∂).symm (e.extend I∂ p)
          (mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p v))
      have he1 : e ∈ IsManifold.maximalAtlas I∂ 1 M :=
        IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he
      have hid := mfderivWithin_extend_symm_comp_mfderiv_extend' he1 hp
      have harg : mfderiv[range I∂] (e.extend I∂).symm (e.extend I∂ p)
          (mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p v) = v :=
        (congrArg (fun L => L v) hid).trans rfl
      rw [harg, hleft]
    rw [hlin]
    have hexp : chartCoordEquiv he hp v =
        ∑ j : Fin m, chartCoordEquiv he hp v j.succ • EuclideanSpace.single j.succ (1 : ℝ) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [hv0, EuclideanSpace.single, (Fin.succ_ne_zero _).symm]
      · intro k
        simp [EuclideanSpace.single, Pi.single_apply]
    rw [hexp, map_sum]
    have hsum0 : (∑ j : Fin m,
        fderivWithin ℝ (I∂.extendCoordChange e e₂) (range I∂) (e.extend I∂ p)
          (chartCoordEquiv he hp v j.succ • EuclideanSpace.single j.succ (1 : ℝ))) 0 =
        ∑ j : Fin m, chartCoordEquiv he hp v j.succ *
          transitionJac I∂ e e₂ (e.extend I∂ p) 0 j.succ := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, transitionJac_apply]
      rfl
    rw [hsum0]
    exact Finset.sum_eq_zero fun j _ => by
      rw [transitionJac_zero_succ he he₂ hy hy0 j, mul_zero]

/-- Intrinsic condition that the boundary `∂M` is nowhere null for `g` (the induced metric on
every tangent hyperplane `T_p ∂M` is nondegenerate). -/
def HasNonNullBoundary (g : PseudoRiemannianMetric I∂ M) : Prop :=
  ∀ p : M, I∂.IsBoundaryPoint p →
    ∀ v : TangentSpace I∂ p, IsTangentialVector p v →
      (∀ w : TangentSpace I∂ p, IsTangentialVector p w → g.form p v w = 0) → v = 0

/-- `HasNonNullBoundary` is equivalent to nonvanishing of `det (boundaryGram g e y')` on every
boundary chart point. -/
theorem hasNonNullBoundary_iff_det_ne_zero (g : PseudoRiemannianMetric I∂ M) :
    HasNonNullBoundary g ↔
      ∀ e ∈ IsManifold.maximalAtlas I∂ ∞ M, ∀ y' ∈ boundaryDom e,
        (boundaryGram g e y').det ≠ 0 := by
  constructor
  · intro hnn e he y' hy' hdet
    set y : Euc := halfSpaceEmbedding m y'
    set p : M := (e.extend I∂).symm y
    have hp : p ∈ e.source := (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hy'
    have hrt : e.extend I∂ p = y := (e.extend I∂).right_inv hy'
    have hbd : I∂.IsBoundaryPoint p :=
      (isBoundaryPoint_iff_extend_zero he hp).mpr (by rw [hrt]; exact halfSpaceEmbedding_zero m y')
    have hnot : ¬ ∀ c : Fin m → ℝ, (boundaryGram g e y').mulVec c = 0 → c = 0 := by
      intro hinj
      have hex := (Matrix.exists_mulVec_eq_zero_iff (M := boundaryGram g e y')).mpr hdet
      obtain ⟨c, hcne, hmul0⟩ := hex
      exact hcne (hinj c hmul0)
    push Not at hnot
    obtain ⟨c, hmul0, hcne⟩ := hnot
    set v : TangentSpace I∂ p := (chartCoordEquiv he hp).symm (halfSpaceEmbedding m (WithLp.toLp 2 c))
    have hv_tan : IsTangentialVector p v :=
      (isTangentialVector_iff_chart he hp hbd v).mpr (by
        simp [v, halfSpaceEmbedding_zero])
    have hv_orth : ∀ w : TangentSpace I∂ p, IsTangentialVector p w → g.form p v w = 0 := by
      intro w hw
      have hw0 : chartCoordEquiv he hp w 0 = 0 :=
        (isTangentialVector_iff_chart he hp hbd w).mp hw
      rw [chartPair_eq_dotProduct_mulVec g he hp hrt,
        (chartGram_isSymm g e y).dotProduct_mulVec_comm]
      have hv_coord : (chartCoordEquiv he hp v).ofLp = (halfSpaceEmbedding m (WithLp.toLp 2 c)).ofLp := by
        simp [v]
      rw [hv_coord]
      simp only [dotProduct, Matrix.mulVec]
      rw [Fin.sum_univ_succ, hw0, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hb := congrFun hmul0 b
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hb
      have hsum_b : ∑ j : Fin (m + 1),
            chartGram g e y b.succ j * (halfSpaceEmbedding m (WithLp.toLp 2 c)).ofLp j =
          ∑ a : Fin m, boundaryGram g e y' b a * c a := by
        rw [Fin.sum_univ_succ, halfSpaceEmbedding_zero, mul_zero, zero_add]
        rfl
      rw [hsum_b, hb, mul_zero]
    have hv0 := hnn p hbd v hv_tan hv_orth
    have hc0 := (chartCoordEquiv he hp).symm.injective (by simpa [v] using hv0)
    apply hcne
    funext a
    have := congrArg (fun u : Euc => u a.succ) hc0
    simpa [halfSpaceEmbedding_succ] using this
  · intro hdet p hbd v hv_tan hv_orth
    let e := chartAt H∂ p
    have he : e ∈ IsManifold.maximalAtlas I∂ ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hp : p ∈ e.source := mem_chart_source H∂ p
    set y : Euc := e.extend I∂ p
    have hy0 : y 0 = 0 := (isBoundaryPoint_iff_extend_zero he hp).mp hbd
    set y' : EucB := halfSpaceProj m y
    have hy_emb : halfSpaceEmbedding m y' = y := halfSpaceEmbedding_proj_of_zero hy0
    have hy' : y' ∈ boundaryDom e := by
      show halfSpaceEmbedding m y' ∈ (e.extend I∂).target
      rw [hy_emb]
      exact (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp)
    have hH : IsUnit (boundaryGram g e y').det := isUnit_iff_ne_zero.mpr (hdet e he y' hy')
    have hv0 : chartCoordEquiv he hp v 0 = 0 :=
      (isTangentialVector_iff_chart he hp hbd v).mp hv_tan
    let c : Fin m → ℝ := fun a => chartCoordEquiv he hp v a.succ
    have hmul0 : (boundaryGram g e y').mulVec c = 0 := by
      funext b
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hw_tan : IsTangentialVector p (chartBasis he hp b.succ) :=
        (isTangentialVector_iff_chart he hp hbd _).mpr (by
          simp [chartBasis, EuclideanSpace.single, (Fin.succ_ne_zero b).symm])
      have horth := hv_orth (chartBasis he hp b.succ) hw_tan
      have hv_exp : v = ∑ a : Fin m, c a • chartBasis he hp a.succ := by
        apply (chartCoordEquiv he hp).injective
        rw [map_sum]
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hv0, chartBasis, EuclideanSpace.single, (Fin.succ_ne_zero _).symm]
        · intro k
          simp [c, chartBasis, EuclideanSpace.single, Pi.single_apply]
      have hL : g.form p v = ∑ a : Fin m, c a • g.form p (chartBasis he hp a.succ) := by
        rw [hv_exp, map_sum]
        exact Finset.sum_congr rfl fun a _ => map_smul (g.form p) (c a) _
      rw [hL, _root_.sum_apply] at horth
      simp_rw [_root_.smul_apply, smul_eq_mul] at horth
      rw [← horth]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : g.form p (chartBasis he hp a.succ) (chartBasis he hp b.succ) =
          boundaryGram g e y' b a := by
        rw [g.symmetric]
        exact chartBasis_form_eq_chartGram g he hp hy_emb.symm b.succ a.succ
      rw [hsym]; ring
    have hc0 : c = 0 := by
      have hinv := congrArg (fun u => (boundaryGram g e y')⁻¹.mulVec u) hmul0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH] using hinv
    apply (chartCoordEquiv he hp).injective
    ext i
    refine Fin.cases ?_ ?_ i
    · simpa using hv0
    · intro k
      have := congrFun hc0 k
      simpa [c] using this

/-- Intrinsic characterization of the outward unit normal vector at a boundary point. -/
def IsOutwardUnitNormal (g : PseudoRiemannianMetric I∂ M) (p : M) (ν : TangentSpace I∂ p) : Prop :=
  I∂.IsBoundaryPoint p ∧
    (∀ w : TangentSpace I∂ p, IsTangentialVector p w → g.form p ν w = 0) ∧
    |g.form p ν ν| = 1 ∧
    ∀ e ∈ IsManifold.maximalAtlas I∂ ∞ M, p ∈ e.source →
      (mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p ν).ofLp 0 < 0

/-- Equivalence between `IsOutwardUnitNormal` and the explicit algebraic normal `outwardNormalVec`
in any maximal-atlas chart. -/
theorem isOutwardUnitNormal_iff_chart (g : PseudoRiemannianMetric I∂ M)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {p : M} (hp : p ∈ e.source) (hbd : I∂.IsBoundaryPoint p)
    (hdet : (boundaryGram g e (halfSpaceProj m (e.extend I∂ p))).det ≠ 0)
    (ν : TangentSpace I∂ p) :
    IsOutwardUnitNormal g p ν ↔
      chartCoordEquiv he hp ν = WithLp.toLp 2 (outwardNormalVec (chartGram g e (e.extend I∂ p))) := by
  set y : Euc := e.extend I∂ p
  have hy : y ∈ (e.extend I∂).target := (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp)
  have hy0 : y 0 = 0 := (isBoundaryPoint_iff_extend_zero he hp).mp hbd
  have hG_symm : (chartGram g e y).IsSymm := chartGram_isSymm g e y
  have hG_unit : IsUnit (chartGram g e y).det := chartGram_isUnit g he hy
  have hH_det : IsUnit ((chartGram g e y).submatrix Fin.succ Fin.succ).det :=
    isUnit_iff_ne_zero.mpr (by rwa [← halfSpaceEmbedding_proj_of_zero hy0])
  have hleft : (e.extend I∂).symm y = p := (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hp)
  have hpair : ∀ u v : TangentSpace I∂ p,
      g.form p u v = (chartCoordEquiv he hp u).ofLp ⬝ᵥ
        ((chartGram g e y).mulVec (chartCoordEquiv he hp v).ofLp) :=
    chartPair_eq_dotProduct_mulVec g he hp rfl
  have hsym_dot : ∀ a b : Fin (m + 1) → ℝ,
      a ⬝ᵥ ((chartGram g e y).mulVec b) = b ⬝ᵥ ((chartGram g e y).mulVec a) :=
    fun _ _ => hG_symm.dotProduct_mulVec_comm
  constructor
  · intro hν
    have huniq := outwardNormalVec_unique hG_unit hH_det
      (v := (chartCoordEquiv he hp ν).ofLp)
      (fun j => by
        have hw_tan : IsTangentialVector p (chartBasis he hp j.succ) :=
          (isTangentialVector_iff_chart he hp hbd _).mpr (by
            simp [chartBasis, EuclideanSpace.single, (Fin.succ_ne_zero j).symm])
        have h := hν.2.1 (chartBasis he hp j.succ) hw_tan
        rw [hpair, hsym_dot] at h
        have hb : (chartCoordEquiv he hp (chartBasis he hp j.succ)).ofLp = Pi.single j.succ 1 := by
          ext k; simp [chartBasis, EuclideanSpace.single, Pi.single_apply]
        rw [hb] at h
        simpa [dotProduct, Pi.single_apply] using h)
      (by
        have h := hν.2.2.1
        rw [hpair] at h
        exact h)
      (hν.2.2.2 e he hp)
    ext i
    exact congrFun huniq i
  · intro heq
    have hcoord : (chartCoordEquiv he hp ν).ofLp = outwardNormalVec (chartGram g e y) :=
      congrArg WithLp.ofLp heq
    refine ⟨hbd, ?_, ?_, ?_⟩
    · intro w hw
      have hw0 : chartCoordEquiv he hp w 0 = 0 :=
        (isTangentialVector_iff_chart he hp hbd w).mp hw
      rw [hpair, hcoord, hsym_dot]
      simp only [dotProduct, Fin.sum_univ_succ, hw0, zero_mul, zero_add]
      exact Finset.sum_eq_zero fun j _ => by rw [outwardNormalVec_orth hG_unit j, mul_zero]
    · rw [hpair, hcoord, outwardNormalVec_norm hG_unit hH_det]
      rcases outwardSign_eq_one_or_neg_one (chartGram g e y) with h1 | h1 <;> simp [h1]
    · intro e₂ he₂ hp₂
      have h0neg : chartCoordEquiv he hp ν 0 < 0 := by
        rw [heq]; exact outwardNormalVec_zero_neg hG_unit hH_det
      have hy_ov : y ∈ (I∂.extendCoordChange e e₂).source := by
        refine ⟨hy, ?_⟩
        show (e.extend I∂).symm y ∈ (e₂.extend I∂).source
        rw [hleft]
        exact (e₂.extend_source (I := I∂)).symm ▸ hp₂
      have hlin : mfderiv I∂ 𝓘(ℝ, Euc) (e₂.extend I∂) p ν =
          fderivWithin ℝ (I∂.extendCoordChange e e₂) (range I∂) y (chartCoordEquiv he hp ν) := by
        have htr := mfderivWithin_transition_eq_comp he he₂ hy_ov
        rw [htr]
        have he1 : e ∈ IsManifold.maximalAtlas I∂ 1 M :=
          IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ∞) he
        have hid := mfderivWithin_extend_symm_comp_mfderiv_extend' he1 hp
        have harg : mfderiv[range I∂] (e.extend I∂).symm y
            (mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p ν) = ν :=
          (congrArg (fun L => L ν) hid).trans rfl
        change _ = mfderiv I∂ 𝓘(ℝ, Euc) (e₂.extend I∂) ((e.extend I∂).symm y)
          (mfderiv[range I∂] (e.extend I∂).symm y (mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p ν))
        rw [harg, hleft]
      rw [hlin]
      have hexp : chartCoordEquiv he hp ν =
          ∑ i : Fin (m + 1), chartCoordEquiv he hp ν i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [EuclideanSpace.single, Pi.single_apply]
      rw [hexp, map_sum]
      have hval0 : (∑ i : Fin (m + 1),
          fderivWithin ℝ (I∂.extendCoordChange e e₂) (range I∂) y
            (chartCoordEquiv he hp ν i • EuclideanSpace.single i (1 : ℝ))).ofLp 0 =
          chartCoordEquiv he hp ν 0 * transitionJac I∂ e e₂ y 0 0 := by
        rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_succ]
        have hterm : ∀ i : Fin (m + 1),
            (fderivWithin ℝ (I∂.extendCoordChange e e₂) (range I∂) y
              (chartCoordEquiv he hp ν i • EuclideanSpace.single i (1 : ℝ))).ofLp 0 =
            chartCoordEquiv he hp ν i * transitionJac I∂ e e₂ y 0 i := fun i => by
          rw [map_smul, transitionJac_apply]
          rfl
        simp_rw [hterm]
        rw [Finset.sum_eq_zero fun j _ => by rw [transitionJac_zero_succ he he₂ hy_ov hy0 j, mul_zero],
          add_zero]
      rw [hval0]
      exact mul_neg_of_neg_of_pos h0neg (transitionJac_zero_zero_pos he he₂ hy_ov hy0)

/-- Existence and uniqueness of the outward unit normal at every boundary point of a non-null
boundary. -/
theorem existsUnique_outwardUnitNormal (g : PseudoRiemannianMetric I∂ M)
    (hnn : HasNonNullBoundary g) {p : M} (hbd : I∂.IsBoundaryPoint p) :
    ∃! ν : TangentSpace I∂ p, IsOutwardUnitNormal g p ν := by
  let e := chartAt H∂ p
  have he : e ∈ IsManifold.maximalAtlas I∂ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source H∂ p
  have hy0 : e.extend I∂ p 0 = 0 := (isBoundaryPoint_iff_extend_zero he hp).mp hbd
  have hy' : halfSpaceProj m (e.extend I∂ p) ∈ boundaryDom e := by
    show halfSpaceEmbedding m (halfSpaceProj m (e.extend I∂ p)) ∈ (e.extend I∂).target
    rw [halfSpaceEmbedding_proj_of_zero hy0]
    exact (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp)
  have hdet : (boundaryGram g e (halfSpaceProj m (e.extend I∂ p))).det ≠ 0 :=
    (hasNonNullBoundary_iff_det_ne_zero g).mp hnn e he _ hy'
  refine ⟨(chartCoordEquiv he hp).symm (WithLp.toLp 2 (outwardNormalVec (chartGram g e (e.extend I∂ p)))),
    (isOutwardUnitNormal_iff_chart g he hp hbd hdet _).mpr (by simp), ?_⟩
  intro ν hν
  have heq := (isOutwardUnitNormal_iff_chart g he hp hbd hdet ν).mp hν
  exact (chartCoordEquiv he hp).injective (by simpa using heq)

/-- The canonical outward unit normal field (defined on `∂M`, and `0` in the interior). -/
def outwardUnitNormal (g : PseudoRiemannianMetric I∂ M) (p : M) : TangentSpace I∂ p := by
  classical
  exact if h : ∃ ν : TangentSpace I∂ p, IsOutwardUnitNormal g p ν then Classical.choose h else 0

/-- The causal sign `ε(p) = g_p(ν_p, ν_p) ∈ {+1, -1}` of the outward unit normal. -/
def boundarySign (g : PseudoRiemannianMetric I∂ M) (p : M) : ℝ :=
  g.form p (outwardUnitNormal g p) (outwardUnitNormal g p)

lemma outwardUnitNormal_spec (g : PseudoRiemannianMetric I∂ M)
    (hnn : HasNonNullBoundary g) {p : M} (hbd : I∂.IsBoundaryPoint p) :
    IsOutwardUnitNormal g p (outwardUnitNormal g p) := by
  have hex : ∃ ν : TangentSpace I∂ p, IsOutwardUnitNormal g p ν :=
    (existsUnique_outwardUnitNormal g hnn hbd).exists
  simp only [outwardUnitNormal, dite_eq_left hex]
  exact Classical.choose_spec hex

theorem outwardUnitNormal_eq_chart (g : PseudoRiemannianMetric I∂ M)
    (hnn : HasNonNullBoundary g) {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) {p : M} (hp : p ∈ e.source)
    (hbd : I∂.IsBoundaryPoint p) :
    chartCoordEquiv he hp (outwardUnitNormal g p) =
      WithLp.toLp 2 (outwardNormalVec (chartGram g e (e.extend I∂ p))) := by
  have hy0 : e.extend I∂ p 0 = 0 := (isBoundaryPoint_iff_extend_zero he hp).mp hbd
  have hy' : halfSpaceProj m (e.extend I∂ p) ∈ boundaryDom e := by
    show halfSpaceEmbedding m (halfSpaceProj m (e.extend I∂ p)) ∈ (e.extend I∂).target
    rw [halfSpaceEmbedding_proj_of_zero hy0]
    exact (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp)
  have hdet := (hasNonNullBoundary_iff_det_ne_zero g).mp hnn e he _ hy'
  exact (isOutwardUnitNormal_iff_chart g he hp hbd hdet _).mp (outwardUnitNormal_spec g hnn hbd)

theorem boundarySign_eq_outwardSign (g : PseudoRiemannianMetric I∂ M)
    (hnn : HasNonNullBoundary g) {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) {p : M} (hp : p ∈ e.source)
    (hbd : I∂.IsBoundaryPoint p) :
    boundarySign g p = outwardSign (chartGram g e (e.extend I∂ p)) := by
  set y : Euc := e.extend I∂ p
  have hy : y ∈ (e.extend I∂).target := (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp)
  have hy0 : y 0 = 0 := (isBoundaryPoint_iff_extend_zero he hp).mp hbd
  have hy' : halfSpaceProj m y ∈ boundaryDom e := by
    show halfSpaceEmbedding m (halfSpaceProj m y) ∈ (e.extend I∂).target
    rw [halfSpaceEmbedding_proj_of_zero hy0]; exact hy
  have hdet : IsUnit ((chartGram g e y).submatrix Fin.succ Fin.succ).det :=
    isUnit_iff_ne_zero.mpr (by
      have h := (hasNonNullBoundary_iff_det_ne_zero g).mp hnn e he _ hy'
      rwa [← halfSpaceEmbedding_proj_of_zero hy0])
  have hcoord := outwardUnitNormal_eq_chart g hnn he hp hbd
  unfold boundarySign
  rw [chartPair_eq_dotProduct_mulVec g he hp rfl, hcoord]
  exact outwardNormalVec_norm (chartGram_isUnit g he hy) hdet

theorem boundarySign_eq_one_or_neg_one (g : PseudoRiemannianMetric I∂ M)
    (hnn : HasNonNullBoundary g) {p : M} (hbd : I∂.IsBoundaryPoint p) :
    boundarySign g p = 1 ∨ boundarySign g p = -1 := by
  rw [boundarySign_eq_outwardSign g hnn (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source H∂ p) hbd]
  exact outwardSign_eq_one_or_neg_one _

/-- Exact pointwise chart identity equating the signed boundary flux density
`ε g(X, ν) √|det g∂|` to `-X⁰ √|det g|` along the half-space boundary `y 0 = 0`. -/
theorem boundary_flux_chart_identity (g : PseudoRiemannianMetric I∂ M)
    (hnn : HasNonNullBoundary g) {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (X : PseudoRiemannianMetric.TangentField I∂ M)
    {y' : EucB} (hy' : y' ∈ boundaryDom e) :
    boundarySign g ((e.extend I∂).symm (halfSpaceEmbedding m y')) *
        g.form ((e.extend I∂).symm (halfSpaceEmbedding m y'))
          (X ((e.extend I∂).symm (halfSpaceEmbedding m y')))
          (outwardUnitNormal g ((e.extend I∂).symm (halfSpaceEmbedding m y'))) *
        boundaryVolumeDensity g e y' =
      -(chartVecCoord e X (halfSpaceEmbedding m y') 0 *
        chartVolumeDensity g e (halfSpaceEmbedding m y')) := by
  set y : Euc := halfSpaceEmbedding m y'
  set p : M := (e.extend I∂).symm y
  have hy : y ∈ (e.extend I∂).target := hy'
  have hp : p ∈ e.source := (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hy
  have hrt : e.extend I∂ p = y := (e.extend I∂).right_inv hy
  have hbd : I∂.IsBoundaryPoint p :=
    (isBoundaryPoint_iff_extend_zero he hp).mpr (by rw [hrt]; exact halfSpaceEmbedding_zero m y')
  have hH_det : IsUnit ((chartGram g e y).submatrix Fin.succ Fin.succ).det :=
    isUnit_iff_ne_zero.mpr ((hasNonNullBoundary_iff_det_ne_zero g).mp hnn e he y' hy')
  have hsign : boundarySign g p = outwardSign (chartGram g e y) := by
    rw [boundarySign_eq_outwardSign g hnn he hp hbd, hrt]
  have hν_coord : chartCoordEquiv he hp (outwardUnitNormal g p) =
      WithLp.toLp 2 (outwardNormalVec (chartGram g e y)) := by
    rw [outwardUnitNormal_eq_chart g hnn he hp hbd, hrt]
  have hX_coord : chartCoordEquiv he hp (X p) = chartVecCoord e X y := by
    change mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p (X p) = _
    rfl
  have hpair : g.form p (X p) (outwardUnitNormal g p) =
      (chartVecCoord e X y).ofLp ⬝ᵥ
        ((chartGram g e y).mulVec (outwardNormalVec (chartGram g e y))) := by
    rw [chartPair_eq_dotProduct_mulVec g he hp hrt, hX_coord, hν_coord]
  rw [hsign, hpair]
  exact outwardNormalVec_flux_identity (chartGram_isUnit g he hy) hH_det (chartVecCoord e X y).ofLp

/-- Positive-definiteness predicate characterizing Riemannian metrics among `PseudoRiemannianMetric`. -/
def IsRiemannian (g : PseudoRiemannianMetric I∂ M) : Prop :=
  ∀ p : M, ∀ v : TangentSpace I∂ p, v ≠ 0 → 0 < g.form p v v

lemma chartGram_posDef_of_isRiemannian (g : PseudoRiemannianMetric I∂ M) (hR : IsRiemannian g)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ (e.extend I∂).target) :
    (chartGram g e y).PosDef := by
  set p : M := (e.extend I∂).symm y
  have hp : p ∈ e.source := (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hy
  have hrt : e.extend I∂ p = y := (e.extend I∂).right_inv hy
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hHerm : (chartGram g e y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact chartGram_isSymm g e y
  refine ⟨hHerm, fun c hc => ?_⟩
  set v : TangentSpace I∂ p := (chartCoordEquiv he hp).symm (WithLp.toLp 2 c)
  have hvne : v ≠ 0 := by
    intro h0
    have h1 := (chartCoordEquiv he hp).symm.injective (h0.trans (map_zero _).symm)
    exact hc (congrArg WithLp.ofLp h1)
  have hpos := hR p v hvne
  have heq : star c ⬝ᵥ (chartGram g e y).mulVec c = g.form p v v := by
    rw [chartPair_eq_dotProduct_mulVec g he hp hrt]
    simp [v, star_trivial]
  rw [heq]
  exact hpos

theorem hasNonNullBoundary_of_isRiemannian (g : PseudoRiemannianMetric I∂ M)
    (hR : IsRiemannian g) : HasNonNullBoundary g := by
  intro p _ v _ horth
  by_contra hne
  exact (hR p v hne).ne' (horth v ‹_›)

theorem boundarySign_eq_one_of_isRiemannian (g : PseudoRiemannianMetric I∂ M)
    (hR : IsRiemannian g) {p : M} (hbd : I∂.IsBoundaryPoint p) :
    boundarySign g p = 1 := by
  let e := chartAt H∂ p
  have he : e ∈ IsManifold.maximalAtlas I∂ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ e.source := mem_chart_source H∂ p
  have hy : e.extend I∂ p ∈ (e.extend I∂).target :=
    (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp)
  rw [boundarySign_eq_outwardSign g (hasNonNullBoundary_of_isRiemannian g hR) he hp hbd]
  exact outwardSign_eq_one_of_posDef (chartGram_posDef_of_isRiemannian g hR he hy)

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
