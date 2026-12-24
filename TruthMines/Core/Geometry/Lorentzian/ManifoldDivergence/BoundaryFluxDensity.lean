module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
import Mathlib.Tactic.Ring

/-! # Directed boundary flux density, including null boundary points

The normal coordinate of an actual tangent field, multiplied by the ambient
metric volume density with the outward sign, is a signed density on the
boundary. Its transformation law uses the positive transverse derivative
of a half-space chart transition, not the determinant of the induced metric.
Thus the construction also applies to null boundaries and to mixed signature.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Bundle Matrix
open scoped BigOperators ContDiff Manifold Topology

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "Euc" => EuclideanSpace ℝ (Fin (m + 1))
local notation "EucB" => EuclideanSpace ℝ (Fin m)
local notation "H∂" => EuclideanHalfSpace (m + 1)
local notation "I∂" => modelWithCornersEuclideanHalfSpace (m + 1)

/-- The directed outward flux density of an actual tangent field in a
half-space boundary chart. The volume density is the full ambient one. -/
def chartBoundaryFluxDensity (g : PseudoRiemannianMetric I∂ M)
    (e : OpenPartialHomeomorph M H∂) (X : PseudoRiemannianMetric.TangentField I∂ M)
    (y' : EucB) : ℝ :=
  -(chartVecCoord e X (halfSpaceEmbedding m y') 0 *
    chartVolumeDensity g e (halfSpaceEmbedding m y'))

/-- The directed surface density transforms by the absolute determinant of
the genuine boundary transition. This includes orientation-reversing
transitions and degenerate induced boundary metrics. -/
theorem chartBoundaryFluxDensity_transform (g : PseudoRiemannianMetric I∂ M)
    {e₁ e₂ : OpenPartialHomeomorph M H∂}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (X : PseudoRiemannianMetric.TangentField I∂ M)
    {y' : EucB} (hy' : y' ∈ boundaryOverlap e₁ e₂) :
    chartBoundaryFluxDensity g e₁ X y' =
      |(fderiv ℝ (boundaryTransition e₁ e₂) y').det| *
        chartBoundaryFluxDensity g e₂ X (boundaryTransition e₁ e₂ y') := by
  let y : Euc := halfSpaceEmbedding m y'
  let z : Euc := halfSpaceEmbedding m (boundaryTransition e₁ e₂ y')
  let p : M := (e₁.extend I∂).symm y
  have hy : y ∈ (I∂.extendCoordChange e₁ e₂).source := hy'
  have hp₁ : p ∈ e₁.source := (e₁.extend_source (I := I∂)) ▸ (e₁.extend I∂).map_target hy.1
  have hp₂ : p ∈ e₂.source := (e₂.extend_source (I := I∂)) ▸ hy.2
  have hrt₁ : e₁.extend I∂ p = y := (e₁.extend I∂).right_inv hy.1
  have hrt₂ : e₂.extend I∂ p = z := (boundaryTransition_embed_eq he₁ he₂ hy').symm
  have hbase : (e₂.extend I∂).symm z = p := by
    rw [← hrt₂, (e₂.extend I∂).left_inv ((e₂.extend_source (I := I∂)).symm ▸ hp₂)]
  have hy0 : y 0 = 0 := halfSpaceEmbedding_zero m y'
  have hbd : I∂.IsBoundaryPoint p :=
    (isBoundaryPoint_iff_extend_zero he₁ hp₁).mpr (by rw [hrt₁]; exact hy0)
  have hn : chartVecCoord e₂ X z 0 =
      transitionJac I∂ e₁ e₂ y 0 0 * chartVecCoord e₁ X y 0 := by
    have h := chartCoordEquiv_normal_transform he₁ he₂ hp₁ hp₂ hbd (X p)
    rw [hrt₁] at h
    unfold chartVecCoord
    rw [hbase]
    exact h
  have hdet := det_blockLowerTriangular (transitionJac I∂ e₁ e₂ y)
    (transitionJac_zero_succ he₁ he₂ hy hy0)
  have hbd_det : ((transitionJac I∂ e₁ e₂ y).submatrix Fin.succ Fin.succ).det =
      (fderiv ℝ (boundaryTransition e₁ e₂) y').det := by
    rw [← boundaryTransition_jac_eq_submatrix he₁ he₂ hy']
    simp
  have ha := transitionJac_zero_zero_pos he₁ he₂ hy hy0
  have hv := chartVolumeDensity_transform g he₁ he₂ hy
  rw [← transitionJac_det, hdet, abs_mul, abs_of_pos ha, hbd_det,
    ← boundaryTransition_embed_eq he₁ he₂ hy'] at hv
  change -(chartVecCoord e₁ X y 0 * chartVolumeDensity g e₁ y) =
    |(fderiv ℝ (boundaryTransition e₁ e₂) y').det| *
      -(chartVecCoord e₂ X z 0 * chartVolumeDensity g e₂ z)
  rw [hn, hv]
  ring

/-- Multiplication of the tangent field by a scalar function multiplies its
boundary density by the scalar at that boundary point. -/
theorem chartBoundaryFluxDensity_smul (g : PseudoRiemannianMetric I∂ M)
    (e : OpenPartialHomeomorph M H∂) (X : PseudoRiemannianMetric.TangentField I∂ M)
    (φ : M → ℝ) (y' : EucB) :
    chartBoundaryFluxDensity g e (fun p => φ p • X p) y' =
      φ ((e.extend I∂).symm (halfSpaceEmbedding m y')) * chartBoundaryFluxDensity g e X y' := by
  let y : Euc := halfSpaceEmbedding m y'
  let p := (e.extend I∂).symm y
  have hcv : chartVecCoord e (fun q => φ q • X q) y = φ p • chartVecCoord e X y := by
    unfold chartVecCoord
    rw [map_smul]
    rfl
  change -(chartVecCoord e (fun q => φ q • X q) y 0 * chartVolumeDensity g e y) =
    φ p * -(chartVecCoord e X y 0 * chartVolumeDensity g e y)
  rw [hcv, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The directed density vanishes exactly on tangent vectors to the boundary,
regardless of the signature of the induced metric. -/
theorem chartBoundaryFluxDensity_eq_zero_iff_tangential (g : PseudoRiemannianMetric I∂ M)
    {e : OpenPartialHomeomorph M H∂} (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (X : PseudoRiemannianMetric.TangentField I∂ M) {y' : EucB} (hy' : y' ∈ boundaryDom e) :
    chartBoundaryFluxDensity g e X y' = 0 ↔
      IsTangentialVector ((e.extend I∂).symm (halfSpaceEmbedding m y'))
        (X ((e.extend I∂).symm (halfSpaceEmbedding m y'))) := by
  let y : Euc := halfSpaceEmbedding m y'
  let p : M := (e.extend I∂).symm y
  have hp : p ∈ e.source := (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hy'
  have hbd : I∂.IsBoundaryPoint p :=
    (isBoundaryPoint_iff_extend_zero he hp).mpr (by
      rw [(e.extend I∂).right_inv hy']; exact halfSpaceEmbedding_zero m y')
  change -(chartCoordEquiv he hp (X p) 0 * chartVolumeDensity g e y) = 0 ↔ IsTangentialVector p (X p)
  rw [neg_eq_zero, mul_eq_zero, isTangentialVector_iff_chart he hp hbd]
  have hρ : chartVolumeDensity g e y ≠ 0 :=
    (chartVolumeDensity_pos g he (show y ∈ (e.extend I∂).target from hy')).ne'
  exact ⟨fun h => h.resolve_right hρ, Or.inl⟩

/-- The directed boundary density is genuinely integrable for a continuously
differentiable field compactly supported in the chart. Compact support is
restricted to the actual boundary before passing to the boundary coordinates. -/
theorem chartBoundaryFluxDensity_integrableOn_of_hasCompactSupport [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) {e : OpenPartialHomeomorph M H∂}
    (he : e ∈ IsManifold.maximalAtlas I∂ ∞ M)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X))
    (hcomp : HasCompactSupport X) (hsupp : tsupport X ⊆ e.source) :
    IntegrableOn (chartBoundaryFluxDensity g e X) (boundaryDom e) volume := by
  set K : Set EucB := halfSpaceProj m '' ((e.extend I∂) '' (tsupport X ∩ I∂.boundary M))
  have hbd_closed : IsClosed (I∂.boundary M) := I∂.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hK_comp : IsCompact K :=
    ((hcomp.isCompact.inter_right hbd_closed).image_of_continuousOn
      ((e.contMDiffOn_extend (I := I∂) he).continuousOn.mono
        (inter_subset_left.trans hsupp))).image ((halfSpaceProj m).continuous)
  have hK_sub : K ⊆ boundaryDom e := by
    rintro _ ⟨_, ⟨p, ⟨hp_ts, hp_bd⟩, rfl⟩, rfl⟩
    have hp_s := hsupp hp_ts
    have h0 := (isBoundaryPoint_iff_extend_zero he hp_s).mp hp_bd
    show halfSpaceEmbedding m (halfSpaceProj m (e.extend I∂ p)) ∈ (e.extend I∂).target
    rw [halfSpaceEmbedding_proj_of_zero h0]
    exact (e.extend I∂).map_source ((e.extend_source (I := I∂)).symm ▸ hp_s)
  have hvc : ContinuousOn (fun y : Euc => chartVecCoord e X y 0) (e.extend I∂).target :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn (chartVecCoord_contDiffOn he hX).continuousOn
  have hd_cont : ContinuousOn (chartBoundaryFluxDensity g e X) (boundaryDom e) :=
    ((hvc.mul (chartVolumeDensity_contDiffOn g he).continuousOn).neg).comp
      (halfSpaceEmbedding m).continuous.continuousOn (fun _ hy' => hy')
  refine ((hd_cont.mono hK_sub).integrableOn_compact hK_comp).of_forall_sdiff_eq_zero
    (isOpen_boundaryDom e).measurableSet fun y' hy => ?_
  obtain ⟨hd, hnot⟩ := hy
  have hnt : (e.extend I∂).symm (halfSpaceEmbedding m y') ∉ tsupport X := fun hts =>
    hnot ⟨e.extend I∂ ((e.extend I∂).symm (halfSpaceEmbedding m y')),
      ⟨(e.extend I∂).symm (halfSpaceEmbedding m y'), ⟨hts, by
        have hps : (e.extend I∂).symm (halfSpaceEmbedding m y') ∈ e.source :=
          (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hd
        change I∂.IsBoundaryPoint ((e.extend I∂).symm (halfSpaceEmbedding m y'))
        rw [isBoundaryPoint_iff_extend_zero he hps, (e.extend I∂).right_inv hd]
        exact halfSpaceEmbedding_zero m y'⟩, rfl⟩,
      by rw [(e.extend I∂).right_inv hd, halfSpaceProj_comp_embedding]⟩
  have hX0 : X ((e.extend I∂).symm (halfSpaceEmbedding m y')) =
      (0 : TangentSpace I∂ ((e.extend I∂).symm (halfSpaceEmbedding m y'))) :=
    image_eq_zero_of_notMem_tsupport hnt
  have hcv : chartVecCoord e X (halfSpaceEmbedding m y') = 0 := by
    unfold chartVecCoord
    rw [hX0, map_zero]
    rfl
  rw [chartBoundaryFluxDensity, hcv, PiLp.zero_apply, zero_mul, neg_zero]

/-- Actual boundary chart integrals of the directed density, combined by a
finite smooth partition of unity. The definition does not use the divergence
or any induced boundary volume. -/
def boundaryFluxIntegralFrom (g : PseudoRiemannianMetric I∂ M)
    (X : PseudoRiemannianMetric.TangentField I∂ M) {ι : Type*}
    (e : ι → OpenPartialHomeomorph M H∂) (ρ : SmoothPartitionOfUnity ι I∂ M univ)
    (s : Finset ι) : ℝ :=
  ∑ i ∈ s, ∫ y' in boundaryDom (e i),
    ρ i (((e i).extend I∂).symm (halfSpaceEmbedding m y')) *
      chartBoundaryFluxDensity g (e i) X y' ∂volume

/-- All summands of the actual finite boundary flux integral are integrable. -/
theorem boundaryFluxIntegralFrom_integrable_summands [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M)
    {X : PseudoRiemannianMetric.TangentField I∂ M}
    (hX : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% X))
    {ι : Type*} {e : ι → OpenPartialHomeomorph M H∂}
    {ρ : SmoothPartitionOfUnity ι I∂ M univ} {s : Finset ι}
    (he : ∀ i ∈ s, e i ∈ IsManifold.maximalAtlas I∂ ∞ M)
    (hsub : ∀ i, tsupport (ρ i) ⊆ (e i).source) :
    ∀ i ∈ s, IntegrableOn (fun y' =>
      ρ i (((e i).extend I∂).symm (halfSpaceEmbedding m y')) *
        chartBoundaryFluxDensity g (e i) X y') (boundaryDom (e i)) volume := by
  intro i hi
  have hX_i : ContMDiff I∂ (𝓡∂ (m + 1)).tangent 1 (T% (fun q => ρ i q • X q)) :=
    ((ρ i).contMDiff.of_le (by simp)).smul_section hX
  have htsupp_X : tsupport (fun q => ρ i q • X q) ⊆ (e i).source :=
    (tsupport_smul_subset_left (f := fun q => ρ i q) (g := fun q => X q)).trans (hsub i)
  exact (chartBoundaryFluxDensity_integrableOn_of_hasCompactSupport g (he i hi) hX_i
    (HasCompactSupport.of_compactSpace _) htsupp_X).congr_fun
      (fun y' _ => chartBoundaryFluxDensity_smul g (e i) X (ρ i) y')
      (isOpen_boundaryDom _).measurableSet

/-- The boundary flux integral from a finite maximal-atlas partition. The
all-boundary divergence theorem establishes independence of this choice for
continuously differentiable tangent fields. -/
def boundaryFluxIntegral [CompactSpace M] [T2Space M] (g : PseudoRiemannianMetric I∂ M)
    (X : PseudoRiemannianMetric.TangentField I∂ M) : ℝ :=
  let h := exists_finite_chart_partition (I := I∂) (M := M)
  boundaryFluxIntegralFrom g X (fun x => chartAt H∂ x) h.choose h.choose_spec.choose

/-- The definition is genuinely a boundary integral: fields that agree on
the entire actual boundary have equal directed flux, even without any
regularity assumption on their values in the interior. -/
theorem boundaryFluxIntegral_congr_on_boundary [CompactSpace M] [T2Space M]
    (g : PseudoRiemannianMetric I∂ M) {X Y : PseudoRiemannianMetric.TangentField I∂ M}
    (hXY : ∀ p : M, I∂.IsBoundaryPoint p → X p = Y p) :
    boundaryFluxIntegral g X = boundaryFluxIntegral g Y := by
  let h := exists_finite_chart_partition (I := I∂) (M := M)
  change boundaryFluxIntegralFrom g X (fun i => chartAt H∂ i) h.choose h.choose_spec.choose =
    boundaryFluxIntegralFrom g Y (fun i => chartAt H∂ i) h.choose h.choose_spec.choose
  unfold boundaryFluxIntegralFrom
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (isOpen_boundaryDom _).measurableSet fun y' hy' => ?_
  let e := chartAt H∂ i
  let p := (e.extend I∂).symm (halfSpaceEmbedding m y')
  have he : e ∈ IsManifold.maximalAtlas I∂ ∞ M := IsManifold.chart_mem_maximalAtlas i
  have hp : p ∈ e.source := (e.extend_source (I := I∂)) ▸ (e.extend I∂).map_target hy'
  have hbd : I∂.IsBoundaryPoint p :=
    (isBoundaryPoint_iff_extend_zero he hp).mpr (by
      rw [(e.extend I∂).right_inv hy']; exact halfSpaceEmbedding_zero m y')
  have hxy : X ((e.extend I∂).symm (halfSpaceEmbedding m y')) =
      Y ((e.extend I∂).symm (halfSpaceEmbedding m y')) := hXY p hbd
  unfold chartBoundaryFluxDensity chartVecCoord
  rw [hxy]

end TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
