module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.ChartGeometry
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.LocalDivergence
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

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

lemma range_modelWithCornersEuclideanHalfSpace (m : ℕ) :
    range (modelWithCornersEuclideanHalfSpace (m + 1)) = halfSpaceSet m := by
  ext y
  simp only [modelWithCornersEuclideanHalfSpace, mem_range, halfSpaceSet, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    exact hv
  · intro hy
    exact ⟨⟨y, hy⟩, rfl⟩

lemma volume_frontier_range_halfSpace (m : ℕ) :
    MeasureTheory.volume (frontier (range (modelWithCornersEuclideanHalfSpace (m + 1)))) = 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact volume_frontier_halfSpaceSet m

lemma halfSpaceEmbedding_mem_range (m : ℕ) (y' : EuclideanSpace ℝ (Fin m)) :
    halfSpaceEmbedding m y' ∈ range (modelWithCornersEuclideanHalfSpace (m + 1)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  simp [halfSpaceSet, halfSpaceEmbedding_zero]

private lemma euc_sum_apply {ι α : Type*} (t : Finset ι) (f : ι → EuclideanSpace ℝ α) (k : α) :
    (∑ i ∈ t, f i).ofLp k = ∑ i ∈ t, (f i).ofLp k := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg ((f x).ofLp k + ·) ih

private lemma bilin_form_sum_smul {k : ℕ} (g : PseudoRiemannianMetric I∂ M) (p : M)
    (a b : Fin k → ℝ) (u v : Fin k → TangentSpace I∂ p) :
    g.form p (∑ i : Fin k, a i • u i) (∑ j : Fin k, b j • v j) =
      ∑ i : Fin k, ∑ j : Fin k, a i * b j * g.form p (u i) (v j) := by
  have hL : g.form p (∑ i : Fin k, a i • u i) = ∑ i : Fin k, a i • g.form p (u i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (g.form p) (a i) (u i)
  have hsum_apply : ∀ (t : Finset (Fin k)) (f : Fin k → TangentSpace I∂ p →L[ℝ] ℝ)
      (w : TangentSpace I∂ p), (∑ i ∈ t, f i) w = ∑ i ∈ t, f i w := by
    intro t f w
    induction t using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, _root_.add_apply, ih]
  rw [hL, hsum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_assoc]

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

private def coord0 (m : ℕ) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => y.ofLp 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The open boundary coordinate domain `y' ∈ ℝ^m` where `(0, y')` lies in `(e.extend I∂).target`. -/
def boundaryDom (e : OpenPartialHomeomorph M H∂) : Set EucB :=
  halfSpaceEmbedding m ⁻¹' (e.extend I∂).target

/-- Overlap domain for the induced boundary transition map between two charts. -/
def boundaryOverlap (e₁ e₂ : OpenPartialHomeomorph M H∂) : Set EucB :=
  halfSpaceEmbedding m ⁻¹' chartOverlap I∂ e₁ e₂

/-- Induced transition map between boundary coordinate charts in `ℝ^m`. -/
def boundaryTransition (e₁ e₂ : OpenPartialHomeomorph M H∂) : EucB → EucB :=
  halfSpaceProj m ∘ chartTransition I∂ e₁ e₂ ∘ halfSpaceEmbedding m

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
    simp only [boundaryOverlap, boundaryDom, chartOverlap, mem_preimage, mem_inter_iff]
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
/-- Any transition map between maximal-atlas charts maps boundary points to boundary points. -/
theorem transition_zero_of_zero {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I∂ e₁ e₂) (hy0 : y 0 = 0) :
    chartTransition I∂ e₁ e₂ y 0 = 0 := by
  by_contra hne
  have hpos : 0 < chartTransition I∂ e₁ e₂ y 0 :=
    lt_of_le_of_ne (by
      have hm := chartTransition_mapsTo e₁ e₂ hy
      have hr : chartTransition I∂ e₁ e₂ y ∈ halfSpaceSet m :=
        range_modelWithCornersEuclideanHalfSpace m ▸ chartOverlap_subset_range e₂ e₁ hm
      exact hr) (Ne.symm hne)
  set z : Euc := chartTransition I∂ e₁ e₂ y
  have hz : z ∈ chartOverlap I∂ e₂ e₁ := chartTransition_mapsTo e₁ e₂ hy
  have hinv_z : chartTransition I∂ e₂ e₁ z = y := by
    simp only [z, chartTransition, Function.comp_apply]
    rw [(e₂.extend I∂).left_inv hy.2, (e₁.extend I∂).right_inv hy.1]
  have hnh : range I∂ ∈ 𝓝 z := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact Filter.mem_of_superset ((isOpen_openHalfSpaceSet m).mem_nhds hpos)
      (fun _ hw => show 0 ≤ _ from le_of_lt hw)
  have hopen_z : ∀ᶠ w in 𝓝 z, w ∈ chartOverlap I∂ e₂ e₁ := by
    filter_upwards [chartOverlap_eventuallyEq_range (I := I∂) e₂ e₁ hz, hnh] with w hw hwr
    exact Eq.mp hw.symm hwr
  have hψ_diff : DifferentiableAt ℝ (chartTransition I∂ e₂ e₁) z := by
    have hcd1 : ContDiffWithinAt ℝ 1 (chartTransition I∂ e₂ e₁) (chartOverlap I∂ e₂ e₁) z :=
      (chartTransition_contDiffOn he₂ he₁ z hz).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    exact (hcd1.contDiffAt hopen_z).differentiableAt one_ne_zero
  have hf_eq : fderivWithin ℝ (chartTransition I∂ e₂ e₁) (range I∂) z =
      fderiv ℝ (chartTransition I∂ e₂ e₁) z := fderivWithin_of_mem_nhds hnh
  have hmin : IsLocalMin (fun w : Euc => chartTransition I∂ e₂ e₁ w 0) z := by
    filter_upwards [hopen_z] with w hw
    show chartTransition I∂ e₂ e₁ z 0 ≤ chartTransition I∂ e₂ e₁ w 0
    rw [hinv_z, hy0]
    have hr : chartTransition I∂ e₂ e₁ w ∈ halfSpaceSet m :=
      range_modelWithCornersEuclideanHalfSpace m ▸
        chartOverlap_subset_range e₁ e₂ (chartTransition_mapsTo e₂ e₁ hw)
    exact hr
  have hzero_deriv : fderiv ℝ (fun w : Euc => chartTransition I∂ e₂ e₁ w 0) z = 0 :=
    hmin.fderiv_eq_zero
  have hcomp : fderiv ℝ (fun w : Euc => chartTransition I∂ e₂ e₁ w 0) z =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).comp (fderiv ℝ (chartTransition I∂ e₂ e₁) z) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt.comp z hψ_diff.hasFDerivAt).fderiv
  have hrow0 : ∀ j : Fin (m + 1), transitionJac I∂ e₂ e₁ z 0 j = 0 := by
    intro j
    rw [transitionJac_apply, hf_eq]
    have := congrArg (fun L : Euc →L[ℝ] ℝ => L (EuclideanSpace.single j 1))
      (hcomp.symm.trans hzero_deriv)
    simpa using this
  have hdet0 : (transitionJac I∂ e₂ e₁ z).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
  exact (transitionJac_isUnit he₂ he₁ hz).ne_zero hdet0

omit [IsManifold I∂ ∞ M] in
/-- Transition maps preserve the zero-th coordinate vanishing condition on overlaps. -/
theorem transition_zero_iff {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I∂ e₁ e₂) :
    chartTransition I∂ e₁ e₂ y 0 = 0 ↔ y 0 = 0 := by
  constructor
  · intro h0
    have hback := transition_zero_of_zero he₂ he₁ (chartTransition_mapsTo e₁ e₂ hy) h0
    have hinv : chartTransition I∂ e₂ e₁ (chartTransition I∂ e₁ e₂ y) = y := by
      simp only [chartTransition, Function.comp_apply]
      rw [(e₂.extend I∂).left_inv hy.2, (e₁.extend I∂).right_inv hy.1]
    rwa [hinv] at hback
  · exact transition_zero_of_zero he₁ he₂ hy

/-- Characterization of boundary points in any maximal-atlas chart. -/
theorem isBoundaryPoint_iff_extend_zero {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) {p : M} (hp : p ∈ e.source) :
    I∂.IsBoundaryPoint p ↔ e.extend I∂ p 0 = 0 := by
  have hstd : I∂.IsBoundaryPoint p ↔ (chartAt H∂ p).extend I∂ p 0 = 0 := by
    rw [ModelWithCorners.isBoundaryPoint_iff]
    change (chartAt H∂ p).extend I∂ p ∈ frontier (range I∂) ↔ _
    rw [range_modelWithCornersEuclideanHalfSpace, frontier_halfSpaceSet]
    rfl
  rw [hstd]
  have hp_src : p ∈ ((chartAt H∂ p).extend I∂).source :=
    ((chartAt H∂ p).extend_source (I := I∂)).symm ▸ mem_chart_source H∂ p
  have hy : (chartAt H∂ p).extend I∂ p ∈ chartOverlap I∂ (chartAt H∂ p) e := by
    refine ⟨((chartAt H∂ p).extend I∂).map_source hp_src, ?_⟩
    show ((chartAt H∂ p).extend I∂).symm ((chartAt H∂ p).extend I∂ p) ∈ (e.extend I∂).source
    rw [((chartAt H∂ p).extend I∂).left_inv hp_src]
    exact (e.extend_source (I := I∂)).symm ▸ hp
  have htr := transition_zero_iff (IsManifold.chart_mem_maximalAtlas p) he hy
  have hval : chartTransition I∂ (chartAt H∂ p) e ((chartAt H∂ p).extend I∂ p) = e.extend I∂ p := by
    simp only [chartTransition, Function.comp_apply, ((chartAt H∂ p).extend I∂).left_inv hp_src]
  rw [hval] at htr
  exact htr.symm

omit [IsManifold I∂ ∞ M] in
/-- At a boundary point, `transitionJac` has vanishing `(0, j+1)` entries. -/
theorem transitionJac_zero_succ {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I∂ e₁ e₂) (hy0 : y 0 = 0) (j : Fin m) :
    transitionJac I∂ e₁ e₂ y 0 j.succ = 0 := by
  have hΦ0 : chartTransition I∂ e₁ e₂ y 0 = 0 := transition_zero_of_zero he₁ he₂ hy hy0
  have hdiff : HasFDerivWithinAt (fun z => (chartTransition I∂ e₁ e₂ z).ofLp 0)
      ((coord0 m).comp (fderivWithin ℝ (chartTransition I∂ e₁ e₂) (range I∂) y))
      (range I∂) y := by
    have hcd := ((chartTransition_contDiffOn he₁ he₂).of_le (by simp : (1 : ℕ∞ω) ≤ ∞) y hy).congr_set
      (chartOverlap_eventuallyEq_range (I := I∂) e₁ e₂ hy)
    exact (coord0 m).hasFDerivAt.comp_hasFDerivWithinAt y
      (hcd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hmaps : ∀ t : ℝ, y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ range I∂ := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show 0 ≤ (y + t • EuclideanSpace.single j.succ (1 : ℝ)) 0
    simp [hy0, EuclideanSpace.single, (Fin.succ_ne_zero j).symm]
  have hline : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single j.succ (1 : ℝ))
      (EuclideanSpace.single j.succ 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j.succ (1 : ℝ))).const_add y
  have hdiff0 : HasFDerivWithinAt (fun z => (chartTransition I∂ e₁ e₂ z).ofLp 0)
      ((coord0 m).comp (fderivWithin ℝ (chartTransition I∂ e₁ e₂) (range I∂) y))
      (range I∂) (y + (0 : ℝ) • EuclideanSpace.single j.succ (1 : ℝ)) := by
    simpa using hdiff
  have hcurve_deriv := hdiff0.comp_hasDerivAt 0 hline (Filter.Eventually.of_forall hmaps)
  have hmin : IsLocalMin
      (fun t : ℝ => (chartTransition I∂ e₁ e₂ (y + t • EuclideanSpace.single j.succ 1)).ofLp 0) 0 := by
    have hev := chartOverlap_eventuallyEq_range (I := I∂) e₁ e₂ hy
    have hcont : ContinuousAt (fun t : ℝ => y + t • EuclideanSpace.single j.succ (1 : ℝ)) 0 := by
      fun_prop
    have hev0 : chartOverlap I∂ e₁ e₂ =ᶠ[𝓝 (y + (0 : ℝ) • EuclideanSpace.single j.succ (1 : ℝ))] range I∂ := by
      simpa using hev
    filter_upwards [hcont.preimage_mem_nhds hev0] with t ht
    have hmem : y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ chartOverlap I∂ e₁ e₂ :=
      (show (y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ chartOverlap I∂ e₁ e₂) =
        (y + t • EuclideanSpace.single j.succ (1 : ℝ) ∈ range I∂) from ht).symm ▸ hmaps t
    simp only [zero_smul, add_zero, hΦ0]
    exact (range_modelWithCornersEuclideanHalfSpace m ▸
      chartOverlap_subset_range e₂ e₁ (chartTransition_mapsTo e₁ e₂ hmem) :
      chartTransition I∂ e₁ e₂ (y + t • EuclideanSpace.single j.succ (1 : ℝ)) ∈ halfSpaceSet m)
  exact (transitionJac_apply e₁ e₂ y 0 j.succ).trans (hmin.hasDerivAt_eq_zero hcurve_deriv)

omit [IsManifold I∂ ∞ M] in
/-- At a boundary point, the normal-normal Jacobian entry `transitionJac 0 0` is strictly positive. -/
theorem transitionJac_zero_zero_pos {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y : Euc} (hy : y ∈ chartOverlap I∂ e₁ e₂) (hy0 : y 0 = 0) :
    0 < transitionJac I∂ e₁ e₂ y 0 0 := by
  have hΦ0 : chartTransition I∂ e₁ e₂ y 0 = 0 := transition_zero_of_zero he₁ he₂ hy hy0
  have hnonneg : 0 ≤ transitionJac I∂ e₁ e₂ y 0 0 := by
    have hdiff : HasFDerivWithinAt (fun z => (chartTransition I∂ e₁ e₂ z).ofLp 0)
        ((coord0 m).comp (fderivWithin ℝ (chartTransition I∂ e₁ e₂) (range I∂) y))
        (range I∂) y := by
      have hcd := ((chartTransition_contDiffOn he₁ he₂).of_le (by simp : (1 : ℕ∞ω) ≤ ∞) y hy).congr_set
        (chartOverlap_eventuallyEq_range (I := I∂) e₁ e₂ hy)
      exact (coord0 m).hasFDerivAt.comp_hasFDerivWithinAt y
        (hcd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hline : HasDerivWithinAt
        (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
        (EuclideanSpace.single 0 1) (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))).const_add y).hasDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
        (Ici 0) (range I∂) := by
      intro t ht
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0
      simpa [EuclideanSpace.single, Pi.single_apply, hy0] using ht
    have hdiff0 : HasFDerivWithinAt (fun z => (chartTransition I∂ e₁ e₂ z).ofLp 0)
        ((coord0 m).comp (fderivWithin ℝ (chartTransition I∂ e₁ e₂) (range I∂) y))
        (range I∂) (y + (0 : ℝ) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) := by
      simpa using hdiff
    have hcurve := hdiff0.comp_hasDerivWithinAt 0 hline hmaps
    have hge : ∀ᶠ t in 𝓝[Ioi 0] 0,
        0 ≤ t⁻¹ * ((chartTransition I∂ e₁ e₂ (y + t • EuclideanSpace.single 0 1)).ofLp 0 -
          (chartTransition I∂ e₁ e₂ (y + (0 : ℝ) • EuclideanSpace.single 0 1)).ofLp 0) := by
      have hev := chartOverlap_eventuallyEq_range (I := I∂) e₁ e₂ hy
      have hcont : ContinuousAt (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 := by
        fun_prop
      have hev0 : chartOverlap I∂ e₁ e₂ =ᶠ[𝓝 (y + (0 : ℝ) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))] range I∂ := by
        simpa using hev
      filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds hev0),
        self_mem_nhdsWithin] with t ht htpos
      have hmem : y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ chartOverlap I∂ e₁ e₂ :=
        (show (y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ chartOverlap I∂ e₁ e₂) =
          (y + t • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) ∈ range I∂) from ht).symm ▸
          hmaps (le_of_lt htpos)
      have hr : 0 ≤ (chartTransition I∂ e₁ e₂ (y + t • EuclideanSpace.single 0 1)).ofLp 0 :=
        (range_modelWithCornersEuclideanHalfSpace m ▸
          chartOverlap_subset_range e₂ e₁ (chartTransition_mapsTo e₁ e₂ hmem) :
          chartTransition I∂ e₁ e₂ (y + t • EuclideanSpace.single 0 1) ∈ halfSpaceSet m)
      simp only [zero_smul, add_zero, hΦ0, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt htpos)) hr
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp (hcurve.mono Ioi_subset_Ici_self)
    have hset : Ioi (0 : ℝ) \ {0} = Ioi 0 := Set.sdiff_singleton_eq_self (by simp)
    rw [hset] at htend
    have htend' : Tendsto (fun t : ℝ =>
        t⁻¹ * ((chartTransition I∂ e₁ e₂ (y + t • EuclideanSpace.single 0 1)).ofLp 0 -
          (chartTransition I∂ e₁ e₂ (y + (0 : ℝ) • EuclideanSpace.single 0 1)).ofLp 0))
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
/-- Smoothness of the induced boundary transition map on the open overlap. -/
theorem boundaryTransition_contDiffOn {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    ContDiffOn ℝ ∞ (boundaryTransition e₁ e₂) (boundaryOverlap e₁ e₂) :=
  (halfSpaceProj m).contDiff.comp_contDiffOn
    ((chartTransition_contDiffOn he₁ he₂).comp (halfSpaceEmbedding m).contDiff.contDiffOn
      (fun _ hy => hy))

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_embed_eq {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    halfSpaceEmbedding m (boundaryTransition e₁ e₂ y') =
      chartTransition I∂ e₁ e₂ (halfSpaceEmbedding m y') :=
  halfSpaceEmbedding_proj_of_zero
    (transition_zero_of_zero he₁ he₂ hy' (halfSpaceEmbedding_zero m y'))

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_mapsTo {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    MapsTo (boundaryTransition e₁ e₂) (boundaryOverlap e₁ e₂) (boundaryOverlap e₂ e₁) := by
  intro y' hy'
  show halfSpaceEmbedding m (boundaryTransition e₁ e₂ y') ∈ chartOverlap I∂ e₂ e₁
  rw [boundaryTransition_embed_eq he₁ he₂ hy']
  exact chartTransition_mapsTo e₁ e₂ hy'

omit [IsManifold I∂ ∞ M] in
lemma boundaryTransition_injOn {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    InjOn (boundaryTransition e₁ e₂) (boundaryOverlap e₁ e₂) := by
  intro a ha b hb heq
  have h1 := congrArg (halfSpaceEmbedding m) heq
  rw [boundaryTransition_embed_eq he₁ he₂ ha, boundaryTransition_embed_eq he₁ he₂ hb] at h1
  exact halfSpaceEmbedding_injective m (chartTransition_injOn e₁ e₂ ha hb h1)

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
    simp only [chartTransition, Function.comp_apply]
    rw [(e₁.extend I∂).left_inv hz'.2, (e₂.extend I∂).right_inv hz'.1]

omit [IsManifold I∂ ∞ M] in
/-- Fréchet derivative of `boundaryTransition` as the composition of linear projection,
ambient transition differential, and linear embedding. -/
theorem boundaryTransition_hasFDerivAt {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    HasFDerivAt (boundaryTransition e₁ e₂)
      ((halfSpaceProj m).comp
        ((fderivWithin ℝ (chartTransition I∂ e₁ e₂) (range I∂) (halfSpaceEmbedding m y')).comp
          (halfSpaceEmbedding m))) y' := by
  have hφ_cd := ((chartTransition_contDiffOn he₁ he₂).of_le (by simp : (1 : ℕ∞ω) ≤ ∞) _ hy').congr_set
    (chartOverlap_eventuallyEq_range (I := I∂) e₁ e₂ hy')
  have hφ_d : HasFDerivWithinAt (chartTransition I∂ e₁ e₂)
      (fderivWithin ℝ (chartTransition I∂ e₁ e₂) (range I∂) (halfSpaceEmbedding m y'))
      (range I∂) (halfSpaceEmbedding m y') :=
    (hφ_cd.differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hcomp_w : HasFDerivWithinAt (boundaryTransition e₁ e₂)
      ((halfSpaceProj m).comp
        ((fderivWithin ℝ (chartTransition I∂ e₁ e₂) (range I∂) (halfSpaceEmbedding m y')).comp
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

/-- Smoothness of `boundaryVolumeDensity` on `boundaryDom e` when `det g∂ ≠ 0`. -/
theorem boundaryVolumeDensity_continuousOn (g : PseudoRiemannianMetric I∂ M)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) :
    ContinuousOn (boundaryVolumeDensity g e) (boundaryDom e) := by
  have hcont_g : ∀ a b : Fin m, ContinuousOn (fun y' => boundaryGram g e y' a b) (boundaryDom e) :=
    fun a b => (chartGram_contDiffOn g he a.succ b.succ).continuousOn.comp
      (halfSpaceEmbedding m).continuous.continuousOn (fun _ hy' => hy')
  have hdet_cont : ContinuousOn (fun y' => (boundaryGram g e y').det) (boundaryDom e) := by
    have heq : (fun y' => (boundaryGram g e y').det) =
        fun y' => ∑ σ : Equiv.Perm (Fin m),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ a : Fin m, boundaryGram g e y' (σ a) a := by
      funext y'; rw [Matrix.det_apply']
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun a _ => hcont_g (σ a) a)
  exact Real.continuous_sqrt.comp_continuousOn (continuous_abs.comp_continuousOn hdet_cont)

/-- A tangent vector at a boundary point is tangential if its normal coordinate vanishes in every
maximal-atlas chart. -/
def IsTangentialVector (p : M) (v : TangentSpace I∂ p) : Prop :=
  I∂.IsBoundaryPoint p ∧
    ∀ e ∈ IsManifold.maximalAtlas I∂ ∞ M, p ∈ e.source →
      (mfderiv I∂ 𝓘(ℝ, Euc) (e.extend I∂) p v).ofLp 0 = 0

lemma isTangentialVector_iff_chart {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M) {p : M} (hp : p ∈ e.source)
    (hbd : I∂.IsBoundaryPoint p) (v : TangentSpace I∂ p) :
    IsTangentialVector p v ↔ chartCoordEquiv he hp v 0 = 0 := by
  constructor
  · intro hv; exact hv.2 e he hp
  · intro hv0
    refine ⟨hbd, fun e₂ he₂ hp₂ => ?_⟩
    have hy : e.extend I∂ p ∈ chartOverlap I∂ e e₂ := by
      refine ⟨(e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp), ?_⟩
      show (e.extend I∂).symm (e.extend I∂ p) ∈ (e₂.extend I∂).source
      rw [(e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hp)]
      exact (e₂.extend_source (I := I∂)).symm ▸ hp₂
    have hy0 : e.extend I∂ p 0 = 0 := (isBoundaryPoint_iff_extend_zero he hp).mp hbd
    have htr := mfderivWithin_transition_eq_comp he he₂ hy
    have hlin : mfderiv I∂ 𝓘(ℝ, Euc) (e₂.extend I∂) p v =
        fderivWithin ℝ (chartTransition I∂ e e₂) (range I∂) (e.extend I∂ p)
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
        fderivWithin ℝ (chartTransition I∂ e e₂) (range I∂) (e.extend I∂ p)
          (chartCoordEquiv he hp v j.succ • EuclideanSpace.single j.succ (1 : ℝ))) 0 =
        ∑ j : Fin m, chartCoordEquiv he hp v j.succ *
          transitionJac I∂ e e₂ (e.extend I∂ p) 0 j.succ := by
      rw [euc_sum_apply]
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
      have hw_exp : w = ∑ b : Fin m, chartCoordEquiv he hp w b.succ • chartBasis he hp b.succ := by
        apply (chartCoordEquiv he hp).injective
        rw [map_sum]
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [hw0, chartBasis, EuclideanSpace.single, (Fin.succ_ne_zero _).symm]
        · intro k
          simp [chartBasis, EuclideanSpace.single, Pi.single_apply]
      have hv_exp : v = ∑ a : Fin m, c a • chartBasis he hp a.succ := by
        apply (chartCoordEquiv he hp).injective
        rw [map_sum]
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [v, halfSpaceEmbedding_zero, chartBasis, EuclideanSpace.single, (Fin.succ_ne_zero _).symm]
        · intro k
          simp [v, halfSpaceEmbedding_succ, chartBasis, EuclideanSpace.single, Pi.single_apply]
      rw [hv_exp, hw_exp, bilin_form_sum_smul g p]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hb := congrFun hmul0 b
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hb
      have hsum_b : ∑ a : Fin m, c a * chartCoordEquiv he hp w b.succ *
          g.form p (chartBasis he hp a.succ) (chartBasis he hp b.succ) =
          chartCoordEquiv he hp w b.succ * ∑ a : Fin m, boundaryGram g e y' b a * c a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hsym : g.form p (chartBasis he hp a.succ) (chartBasis he hp b.succ) =
            boundaryGram g e y' b a := by
          rw [g.symmetric]
          exact chartBasis_form_eq_chartGram g he hp hrt b.succ a.succ
        rw [hsym]; ring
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
      have hleft_eq : (e.extend I∂).symm (halfSpaceEmbedding m y') = p := by
        rw [hy_emb]
        exact (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hp)
      have hL : g.form p v = ∑ a : Fin m, c a • g.form p (chartBasis he hp a.succ) := by
        rw [hv_exp, map_sum]
        exact Finset.sum_congr rfl fun a _ => map_smul (g.form p) (c a) _
      have hsum_apply : ∀ (t : Finset (Fin m)) (f : Fin m → TangentSpace I∂ p →L[ℝ] ℝ)
          (w : TangentSpace I∂ p), (∑ a ∈ t, f a) w = ∑ a ∈ t, f a w := by
        intro t f w
        induction t using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, _root_.add_apply, ih]
      rw [hL, hsum_apply] at horth
      simp_rw [_root_.smul_apply, smul_eq_mul] at horth
      rw [← horth]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : g.form p (chartBasis he hp a.succ) (chartBasis he hp b.succ) =
          boundaryGram g e y' b a := by
        rw [g.symmetric]
        simp only [boundaryGram, Matrix.submatrix_apply, chartGram, chartBasis_apply he hp]
        have hcast : ∀ (p₁ p₂ : M) (h : p₁ = p₂) (z₁ z₂ : Euc) (hz : z₁ = z₂),
            g.form p₁ (mfderiv[range I∂] (e.extend I∂).symm z₁ (EuclideanSpace.single b.succ 1))
              (mfderiv[range I∂] (e.extend I∂).symm z₁ (EuclideanSpace.single a.succ 1)) =
            g.form p₂ (mfderiv[range I∂] (e.extend I∂).symm z₂ (EuclideanSpace.single b.succ 1))
              (mfderiv[range I∂] (e.extend I∂).symm z₂ (EuclideanSpace.single a.succ 1)) := by
          rintro p₁ _ rfl z₁ _ rfl; rfl
        exact hcast _ _ hleft_eq.symm _ _ hy_emb.symm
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
        ((chartGram g e y).mulVec (chartCoordEquiv he hp v).ofLp) := by
    intro u v
    have hexp : ∀ w : TangentSpace I∂ p,
        w = ∑ i : Fin (m + 1), (chartCoordEquiv he hp w).ofLp i • chartBasis he hp i := by
      intro w
      apply (chartCoordEquiv he hp).injective
      rw [map_sum]
      ext k
      simp [chartBasis, EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hexp u, hexp v]
    rw [bilin_form_sum_smul g p]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : g.form p (chartBasis he hp i) (chartBasis he hp j) = chartGram g e y i j :=
      chartBasis_form_eq_chartGram g he hp rfl i j
    rw [hij]; ring
  have hsym_dot : ∀ a b : Fin (m + 1) → ℝ,
      a ⬝ᵥ ((chartGram g e y).mulVec b) = b ⬝ᵥ ((chartGram g e y).mulVec a) := by
    intro a b
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show chartGram g e y i j = chartGram g e y j i from (hG_symm.apply j i)]
    ring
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
      have hy_ov : y ∈ chartOverlap I∂ e e₂ := by
        refine ⟨hy, ?_⟩
        show (e.extend I∂).symm y ∈ (e₂.extend I∂).source
        rw [hleft]
        exact (e₂.extend_source (I := I∂)).symm ▸ hp₂
      have hlin : mfderiv I∂ 𝓘(ℝ, Euc) (e₂.extend I∂) p ν =
          fderivWithin ℝ (chartTransition I∂ e e₂) (range I∂) y (chartCoordEquiv he hp ν) := by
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
          fderivWithin ℝ (chartTransition I∂ e e₂) (range I∂) y
            (chartCoordEquiv he hp ν i • EuclideanSpace.single i (1 : ℝ))).ofLp 0 =
          chartCoordEquiv he hp ν 0 * transitionJac I∂ e e₂ y 0 0 := by
        rw [euc_sum_apply, Fin.sum_univ_succ]
        have hterm : ∀ i : Fin (m + 1),
            (fderivWithin ℝ (chartTransition I∂ e e₂) (range I∂) y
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
  have hleft : (e.extend I∂).symm y = p := (e.extend I∂).left_inv ((e.extend_source (I := I∂)).symm ▸ hp)
  have hcoord := outwardUnitNormal_eq_chart g hnn he hp hbd
  have hν_exp : outwardUnitNormal g p =
      ∑ i : Fin (m + 1), outwardNormalVec (chartGram g e y) i • chartBasis he hp i := by
    apply (chartCoordEquiv he hp).injective
    rw [hcoord, map_sum]
    ext k
    rw [euc_sum_apply]
    simp [chartBasis, EuclideanSpace.single, y]
  unfold boundarySign
  rw [hν_exp, bilin_form_sum_smul g p]
  have hsum :
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        outwardNormalVec (chartGram g e y) i * outwardNormalVec (chartGram g e y) j *
          g.form p (chartBasis he hp i) (chartBasis he hp j) =
      outwardNormalVec (chartGram g e y) ⬝ᵥ
        ((chartGram g e y).mulVec (outwardNormalVec (chartGram g e y))) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : g.form p (chartBasis he hp i) (chartBasis he hp j) = chartGram g e y i j :=
      chartBasis_form_eq_chartGram g he hp rfl i j
    rw [hij]; ring
  rw [hsum]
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
    have hX_exp : X p = ∑ i : Fin (m + 1), (chartVecCoord e X y).ofLp i • chartBasis he hp i := by
      apply (chartCoordEquiv he hp).injective
      rw [hX_coord, map_sum]
      ext k; simp [chartBasis, EuclideanSpace.single, Pi.single_apply]
    have hν_exp : outwardUnitNormal g p =
        ∑ j : Fin (m + 1), outwardNormalVec (chartGram g e y) j • chartBasis he hp j := by
      apply (chartCoordEquiv he hp).injective
      rw [hν_coord, map_sum]
      ext k; simp [chartBasis, EuclideanSpace.single, Pi.single_apply]
    rw [hX_exp, hν_exp, bilin_form_sum_smul g p]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : g.form p (chartBasis he hp i) (chartBasis he hp j) = chartGram g e y i j :=
      chartBasis_form_eq_chartGram g he hp hrt i j
    rw [hij]; ring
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
  have hv_exp : v = ∑ i : Fin (m + 1), c i • chartBasis he hp i := by
    apply (chartCoordEquiv he hp).injective
    rw [map_sum]
    ext k; simp [v, chartBasis, EuclideanSpace.single, Pi.single_apply]
  have heq : star c ⬝ᵥ (chartGram g e y).mulVec c = g.form p v v := by
    rw [hv_exp, bilin_form_sum_smul g p]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : g.form p (chartBasis he hp i) (chartBasis he hp j) = chartGram g e y i j :=
      chartBasis_form_eq_chartGram g he hp hrt i j
    rw [hij]; ring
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
