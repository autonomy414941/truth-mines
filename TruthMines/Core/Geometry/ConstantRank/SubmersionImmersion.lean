/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Submersion
public import TruthMines.Core.Geometry.ConstantRank.InverseFunction

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
/-!
# Derivative Characterizations of Smooth Submersions and Immersions

This module establishes the equivalence between Mathlib's local normal-form definitions of
`C^n` submersions (`Manifold.IsSubmersionAt`) and immersions (`Manifold.IsImmersionAt`) and
their differential characterizations (split surjective / split injective `mfderiv`), completing
the explicit TODOs in Mathlib's `Submersion.lean`, `Immersion.lean`, `ImmersionDiff.lean`, and
`SmoothEmbedding.lean` (John M. Lee, *Introduction to Smooth Manifolds*, GTM 218, 2nd ed.,
Ch. 4: Theorems 4.25–4.26 and Proposition 4.28).

## Main results

* **Submersions:**
  * `hasRightInverse_mfderiv_of_isSubmersionAt`, `mfderiv_surjective_of_isSubmersionAt`:
    the differential of a `C^n` (`n ≠ 0`) submersion admits a continuous right inverse and is
    surjective.
  * `submersionComplementEquivKer`: any submersion complement is linearly homeomorphic to
    `(mfderiv I J f x).ker`.
  * `isSubmersionAt_of_hasRightInverse_mfderiv`, `isSubmersionAt_iff_hasRightInverse_mfderiv`:
    Banach Local Submersion Theorem over `ℝ` or `ℂ` for all `n ≠ 0` (including `n = ∞`, `n = ω`),
    plus the single-point `ContMDiffAt` version for `n ≠ ∞` and the finite-dimensional
    surjectivity characterization `isSubmersionAt_iff_surjective_mfderiv`.
  * `isSubmersionAt_comp`, `isSubmersionAt_of_isLocalDiffeomorphAt`,
    `isSubmersionAtOfComplement_punit_of_isLocalDiffeomorph`.
  * `exists_localSection_of_isSubmersionAt` (Lee Thm. 4.26),
    `isOpenMap_of_forall_isSubmersionAt`, and `isOpenMap_of_isSubmersion` (Lee Prop. 4.28).
* **Immersions:**
  * `isImmersionAt_of_isDiffImmersionAt`, `isImmersionAt_iff_isDiffImmersionAt`:
    Banach Local Immersion Theorem over `ℝ` or `ℂ` for all `n ≠ 0`, plus the single-point
    version for `n ≠ ∞` and the finite-dimensional injectivity characterization
    `isImmersionAt_iff_injective_mfderiv`.
  * `isImmersionAt_comp`, `isImmersionAt_of_isLocalDiffeomorphAt`,
    `isImmersion_of_isLocalDiffeomorph`, `isSmoothEmbedding_of_diffeomorph`,
    `exists_isEmbedding_nhds_of_isImmersionAt` (Lee Thm. 4.25).
* **Global finite-dimensional characterizations:**
  * `forall_isSubmersionAt_iff_surjective_mfderiv`,
    `forall_isSubmersionAtOfComplement_of_surjective_mfderiv`,
    and `isImmersion_iff_injective_mfderiv`.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TruthMines.Core.Geometry.ConstantRank

/-! ### Forward directions for submersions and immersions -/

section ForwardGeneral

universe u v

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E'' : Type v} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- Pointwise form of `Manifold.IsSubmersionAt.writtenInCharts` on `h.domChart.source`. -/
lemma submersionAt_writtenInCharts_apply {f : M → N} {x y : M}
    (h : Manifold.IsSubmersionAt I J n f x) (hy : y ∈ h.domChart.source) :
    h.codChart.extend J (f y) = (h.equiv (h.domChart.extend I y)).1 := by
  have hy_src : y ∈ (h.domChart.extend I).source := by simpa using hy
  have hy_tgt : h.domChart.extend I y ∈ (h.domChart.extend I).target :=
    (h.domChart.extend I).map_source hy_src
  have hw := h.writtenInCharts hy_tgt
  change h.codChart.extend J (f ((h.domChart.extend I).symm (h.domChart.extend I y))) =
    (h.equiv (h.domChart.extend I y)).1 at hw
  rwa [(h.domChart.extend I).left_inv hy_src] at hw

/-- Pointwise form of `Manifold.IsImmersionAt.writtenInCharts` on `h.domChart.source`. -/
lemma immersionAt_writtenInCharts_apply {f : M → N} {x y : M}
    (h : Manifold.IsImmersionAt I J n f x) (hy : y ∈ h.domChart.source) :
    h.codChart.extend J (f y) = h.equiv (h.domChart.extend I y, 0) := by
  have hy_src : y ∈ (h.domChart.extend I).source := by simpa using hy
  have hy_tgt : h.domChart.extend I y ∈ (h.domChart.extend I).target :=
    (h.domChart.extend I).map_source hy_src
  have hw := h.writtenInCharts hy_tgt
  change h.codChart.extend J (f ((h.domChart.extend I).symm (h.domChart.extend I y))) =
    h.equiv (h.domChart.extend I y, 0) at hw
  rwa [(h.domChart.extend I).left_inv hy_src] at hw

/-- Auxiliary relation expressing `mfderiv% (h.codChart.extend J ∘ f) x` for a `C^n` (`n ≠ 0`)
submersion at `x`. -/
lemma mfderiv_submersion_chart_eq
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} (h : Manifold.IsSubmersionAt I J n f x) :
    (mfderiv I 𝓘(𝕜, E'') (h.codChart.extend J ∘ f) x) =
      ((tangentSpaceCastModel 𝓘(𝕜, E'') ((h.codChart.extend J) (f x))).symm :
          E'' →L[𝕜] TangentSpace 𝓘(𝕜, E'') ((h.codChart.extend J) (f x))) ∘L
        (ContinuousLinearMap.fst 𝕜 E'' h.complement ∘L h.equiv.toContinuousLinearMap) ∘L
        (tangentSpaceCastModel 𝓘(𝕜, E) (h.domChart.extend I x) :
          TangentSpace 𝓘(𝕜, E) (h.domChart.extend I x) →L[𝕜] E) ∘L
        mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) x := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have : IsManifold I 1 M := IsManifold.of_le h1n
  have hdom1 : h.domChart ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1n h.domChart_mem_maximalAtlas
  let Llin : E →L[𝕜] E'' :=
    ContinuousLinearMap.fst 𝕜 E'' h.complement ∘L h.equiv.toContinuousLinearMap
  have hEq : (h.codChart.extend J ∘ f) =ᶠ[𝓝 x] ((Llin : E → E'') ∘ h.domChart.extend I) := by
    refine Filter.eventually_of_mem (h.domChart.open_source.mem_nhds h.mem_domChart_source)
      fun y hy => submersionAt_writtenInCharts_apply h hy
  rw [hEq.mfderiv_eq]
  have hmd_L : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E'') (Llin : E → E'') (h.domChart.extend I x) :=
    mdifferentiableAt_iff_differentiableAt.mpr Llin.differentiableAt
  have hmd_dom : MDifferentiableAt I 𝓘(𝕜, E) (h.domChart.extend I) x :=
    h.domChart.mdifferentiableAt_extend hdom1 h.mem_domChart_source
  rw [mfderiv_comp x hmd_L hmd_dom, mfderiv_eq_fderiv, Llin.hasFDerivAt.fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  change (tangentSpaceCastModel 𝓘(𝕜, E'') (Llin (h.domChart.extend I x))).symm _ =
    (tangentSpaceCastModel 𝓘(𝕜, E'') (h.codChart.extend J (f x))).symm _
  rfl

/-- If `f : M → N` is a `C^n` (`n ≠ 0`) submersion at `x`, then `mfderiv I J f x` admits a
continuous right inverse (completes the TODO in `Mathlib/Geometry/Manifold/Submersion.lean`). -/
theorem hasRightInverse_mfderiv_of_isSubmersionAt
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} (h : Manifold.IsSubmersionAt I J n f x) :
    (mfderiv I J f x).HasRightInverse := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have : IsManifold I 1 M := IsManifold.of_le h1n
  have : IsManifold J 1 N := IsManifold.of_le h1n
  have hdom1 : h.domChart ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1n h.domChart_mem_maximalAtlas
  have hcod1 : h.codChart ∈ IsManifold.maximalAtlas J 1 N :=
    IsManifold.maximalAtlas_subset_of_le h1n h.codChart_mem_maximalAtlas
  have hcomp_lhs :
      mfderiv I 𝓘(𝕜, E'') (h.codChart.extend J ∘ f) x =
        (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f x)) ∘L mfderiv I J f x :=
    mfderiv_comp x (h.codChart.mdifferentiableAt_extend hcod1 h.mem_codChart_source)
      (h.contMDiffAt.mdifferentiableAt hn)
  obtain ⟨eDom, heDom⟩ := isInvertible_mfderiv_extend hdom1 h.mem_domChart_source
  obtain ⟨eCod, heCod⟩ := isInvertible_mfderiv_extend hcod1 h.mem_codChart_source
  have hR_rhs : (mfderiv I 𝓘(𝕜, E'') (h.codChart.extend J ∘ f) x).HasRightInverse := by
    rw [mfderiv_submersion_chart_eq hn h, ← heDom]
    let eLeft : TangentSpace I x ≃L[𝕜] (E'' × h.complement) :=
      eDom.trans ((tangentSpaceCastModel 𝓘(𝕜, E) (h.domChart.extend I x)).trans h.equiv)
    have h1 : (ContinuousLinearMap.fst 𝕜 E'' h.complement ∘L eLeft.toContinuousLinearMap).HasRightInverse :=
      ContinuousLinearMap.HasRightInverse.fst.comp_continuousLinearEquivalence
    have h2 := h1.continuousLinearEquivalence_comp
      (g := (tangentSpaceCastModel 𝓘(𝕜, E'') (h.codChart.extend J (f x))).symm)
    refine h2.congr ?_
    ext v
    rfl
  rw [hcomp_lhs, ← heCod] at hR_rhs
  have hR' :
      ((eCod.symm : TangentSpace 𝓘(𝕜, E'') (h.codChart.extend J (f x)) →L[𝕜] TangentSpace J (f x)) ∘L
        ((eCod : TangentSpace J (f x) →L[𝕜] TangentSpace 𝓘(𝕜, E'') (h.codChart.extend J (f x))) ∘L
          mfderiv I J f x)).HasRightInverse :=
    eCod.symm.hasRightInverse.comp hR_rhs
  refine hR'.congr ?_
  ext v
  exact (eCod.symm_apply_apply (mfderiv I J f x v)).symm

/-- If `f : M → N` is a `C^n` (`n ≠ 0`) submersion at `x`, then `mfderiv I J f x` is
surjective. -/
theorem mfderiv_surjective_of_isSubmersionAt
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} (h : Manifold.IsSubmersionAt I J n f x) :
    Function.Surjective (mfderiv I J f x) :=
  (hasRightInverse_mfderiv_of_isSubmersionAt hn h).surjective

/-- Uniqueness of the complement of a submersion (completes the TODO in
`Mathlib/Geometry/Manifold/Submersion.lean`): any complement `h.complement` is linearly
homeomorphic to `(mfderiv I J f x).ker`. -/
def submersionComplementEquivKer
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} (h : Manifold.IsSubmersionAt I J n f x) :
    h.complement ≃L[𝕜] (mfderiv I J f x).ker := by
  have h1n : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have : IsManifold I 1 M := IsManifold.of_le h1n
  have : IsManifold J 1 N := IsManifold.of_le h1n
  have hdom1 : h.domChart ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1n h.domChart_mem_maximalAtlas
  have hcod1 : h.codChart ∈ IsManifold.maximalAtlas J 1 N :=
    IsManifold.maximalAtlas_subset_of_le h1n h.codChart_mem_maximalAtlas
  have hdom_inv : (mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) x).IsInvertible :=
    isInvertible_mfderiv_extend hdom1 h.mem_domChart_source
  have hcod_inv : (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f x)).IsInvertible :=
    isInvertible_mfderiv_extend hcod1 h.mem_codChart_source
  let eDom : TangentSpace I x ≃L[𝕜] TangentSpace 𝓘(𝕜, E) (h.domChart.extend I x) :=
    Classical.choose hdom_inv
  have heDom : (eDom : TangentSpace I x →L[𝕜] _) = mfderiv I 𝓘(𝕜, E) (h.domChart.extend I) x :=
    Classical.choose_spec hdom_inv
  let eCod : TangentSpace J (f x) ≃L[𝕜] TangentSpace 𝓘(𝕜, E'') (h.codChart.extend J (f x)) :=
    Classical.choose hcod_inv
  have heCod : (eCod : TangentSpace J (f x) →L[𝕜] _) =
      mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f x) :=
    Classical.choose_spec hcod_inv
  let T : TangentSpace I x ≃L[𝕜] (E'' × h.complement) :=
    eDom.trans ((tangentSpaceCastModel 𝓘(𝕜, E) (h.domChart.extend I x)).trans h.equiv)
  have hcomp_lhs :
      mfderiv I 𝓘(𝕜, E'') (h.codChart.extend J ∘ f) x =
        (mfderiv J 𝓘(𝕜, E'') (h.codChart.extend J) (f x)) ∘L mfderiv I J f x :=
    mfderiv_comp x (h.codChart.mdifferentiableAt_extend hcod1 h.mem_codChart_source)
      (h.contMDiffAt.mdifferentiableAt hn)
  have hker_iff : ∀ v : TangentSpace I x, v ∈ (mfderiv I J f x).ker ↔ (T v).1 = 0 := by
    intro v
    have hEq := congrArg (fun A => A v) (hcomp_lhs.symm.trans (mfderiv_submersion_chart_eq hn h))
    rw [← heCod, ← heDom] at hEq
    have hEq' : eCod (mfderiv I J f x v) =
        (tangentSpaceCastModel 𝓘(𝕜, E'') (h.codChart.extend J (f x))).symm (T v).1 := hEq
    simp only [LinearMap.mem_ker]
    constructor
    · intro hv
      have hv' : mfderiv I J f x v = 0 := hv
      rw [hv', map_zero] at hEq'
      have h1 := congrArg (tangentSpaceCastModel 𝓘(𝕜, E'') (h.codChart.extend J (f x))) hEq'.symm
      rwa [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h1
    · intro hv
      change mfderiv I J f x v = 0
      apply eCod.injective
      rw [hEq', hv, map_zero, map_zero]
  exact
    { toFun := fun w => ⟨T.symm (0, w), (hker_iff _).mpr (by simp)⟩
      invFun := fun v => (T v.1).2
      map_add' := fun w₁ w₂ => by
        ext
        change T.symm (0, w₁ + w₂) = T.symm (0, w₁) + T.symm (0, w₂)
        rw [← map_add]
        simp
      map_smul' := fun c w => by
        ext
        change T.symm (0, c • w) = c • T.symm (0, w)
        rw [← map_smul]
        simp
      left_inv := fun w => by simp
      right_inv := fun v => by
        ext
        have hv1 : (T v.1).1 = 0 := (hker_iff v.1).mp v.2
        change T.symm (0, (T v.1).2) = v.1
        rw [← hv1]
        exact T.symm_apply_apply v.1
      continuous_toFun :=
        (T.symm.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      continuous_invFun := continuous_snd.comp (T.continuous.comp continuous_subtype_val) }

/-- **Local sections of a submersion** (Lee, *Introduction to Smooth Manifolds*, Thm. 4.26):
if `f : M → N` is a `C^n` submersion at `x`, there is an open neighborhood `V` of `f x` and a
`C^n` map `σ : N → M` on `V` such that `σ (f x) = x` and `f (σ y) = y` for all `y ∈ V`. -/
theorem exists_localSection_of_isSubmersionAt
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} {x : M} (h : Manifold.IsSubmersionAt I J n f x) :
    ∃ (V : Set N) (σ : N → M),
      IsOpen V ∧ f x ∈ V ∧ ContMDiffOn J I n σ V ∧ σ (f x) = x ∧ ∀ y ∈ V, f (σ y) = y := by
  let eM := chartExtendOpenPartialHomeomorph I h.domChart
  let eN := chartExtendOpenPartialHomeomorph J h.codChart
  let a : E := h.domChart.extend I x
  let v₀ : h.complement := (h.equiv a).2
  let lift : E'' → E := fun u => h.equiv.symm (u, v₀)
  have hlift_cont : Continuous lift :=
    h.equiv.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hlift_cd : ContDiff 𝕜 n lift :=
    h.equiv.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hlift_at : lift (h.codChart.extend J (f x)) = a := by
    have hfx_eq : h.codChart.extend J (f x) = (h.equiv a).1 :=
      submersionAt_writtenInCharts_apply h h.mem_domChart_source
    change h.equiv.symm (h.codChart.extend J (f x), (h.equiv a).2) = a
    rw [hfx_eq]
    exact h.equiv.symm_apply_apply a
  let U_E'' : Set E'' := eN.target ∩ lift ⁻¹' eM.target
  have hU_open : IsOpen U_E'' := eN.open_target.inter (eM.open_target.preimage hlift_cont)
  let V : Set N := eN.source ∩ eN ⁻¹' U_E''
  have hV_open : IsOpen V := eN.isOpen_inter_preimage hU_open
  have hfxV : f x ∈ V := by
    refine ⟨by rw [chartExtendOpenPartialHomeomorph_source]; exact h.mem_codChart_source, ?_, ?_⟩
    · rw [chartExtendOpenPartialHomeomorph_target]
      exact (h.codChart.extend J).map_source (by simpa using h.mem_codChart_source)
    · rw [Set.mem_preimage, chartExtendOpenPartialHomeomorph_apply, hlift_at,
        chartExtendOpenPartialHomeomorph_target]
      exact (h.domChart.extend I).map_source (by simpa using h.mem_domChart_source)
  let σ : N → M := fun y => eM.symm (lift (eN y))
  have hσ_fx : σ (f x) = x := by
    change (h.domChart.extend I).symm (lift (h.codChart.extend J (f x))) = x
    rw [hlift_at]
    exact (h.domChart.extend I).left_inv (by simpa using h.mem_domChart_source)
  have hσ_right : ∀ y ∈ V, f (σ y) = y := by
    intro y hy
    have hσy_src : σ y ∈ h.domChart.source := by
      have h1 : eM.symm (lift (eN y)) ∈ eM.source := eM.map_target hy.2.2
      rwa [chartExtendOpenPartialHomeomorph_source] at h1
    have hfσy_src : f (σ y) ∈ h.codChart.source := h.source_subset_preimage_source hσy_src
    have hy_cod : y ∈ h.codChart.source := by
      have h1 := hy.1
      rwa [chartExtendOpenPartialHomeomorph_source] at h1
    have hcod_eq : h.codChart.extend J (f (σ y)) = h.codChart.extend J y := by
      rw [submersionAt_writtenInCharts_apply h hσy_src]
      have hright : h.domChart.extend I (σ y) = lift (eN y) := eM.right_inv hy.2.2
      rw [hright]
      simp [lift, eN]
    exact (h.codChart.extend J).injOn (by simpa using hfσy_src) (by simpa using hy_cod) hcod_eq
  have hσ_cd : ContMDiffOn J I n σ V := by
    intro y hy
    have hly_tgt : lift (eN y) ∈ eM.target := hy.2.2
    have hσy_src : σ y ∈ h.domChart.source := by
      have h1 : eM.symm (lift (eN y)) ∈ eM.source := eM.map_target hly_tgt
      rwa [chartExtendOpenPartialHomeomorph_source] at h1
    have hy_cod : y ∈ h.codChart.source := by
      have h1 := hy.1
      rwa [chartExtendOpenPartialHomeomorph_source] at h1
    have hcd_at : ContMDiffAt J I n σ y := by
      rw [contMDiffAt_iff_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
        h.domChart_mem_maximalAtlas hy_cod hσy_src]
      refine ⟨?_, ?_⟩
      · have hc1 : ContinuousAt (fun z : N => lift (eN z)) y :=
          ContinuousAt.comp (g := lift) hlift_cont.continuousAt (eN.continuousAt hy.1)
        exact ContinuousAt.comp (g := eM.symm) (eM.symm.continuousAt hly_tgt) hc1
      · rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
        refine hlift_cd.contDiffAt.congr_of_eventuallyEq ?_
        refine Filter.eventually_of_mem (hU_open.mem_nhds hy.2) fun w hw => ?_
        change eM (eM.symm (lift (eN (eN.symm w)))) = lift w
        rw [eN.right_inv hw.1, eM.right_inv hw.2]
    exact hcd_at.contMDiffWithinAt
  exact ⟨V, σ, hV_open, hfxV, hσ_cd, hσ_fx, hσ_right⟩

/-- **Submersions are open maps** (Lee, *Introduction to Smooth Manifolds*, Prop. 4.28),
pointwise-submersion version. -/
theorem isOpenMap_of_forall_isSubmersionAt
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} (h : ∀ x, Manifold.IsSubmersionAt I J n f x) :
    IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hxU, rfl⟩
  obtain ⟨V, σ, hV_open, hfxV, hσ_cd, hσ_fx, hσ_right⟩ :=
    exists_localSection_of_isSubmersionAt (h x)
  have hσ_cont : ContinuousAt σ (f x) :=
    (hσ_cd (f x) hfxV).continuousWithinAt.continuousAt (hV_open.mem_nhds hfxV)
  have hU_nhds : U ∈ 𝓝 (σ (f x)) := by
    rw [hσ_fx]
    exact hU.mem_nhds hxU
  have hW_mem : V ∩ σ ⁻¹' U ∈ 𝓝 (f x) :=
    Filter.inter_mem (hV_open.mem_nhds hfxV) (hσ_cont.preimage_mem_nhds hU_nhds)
  refine Filter.mem_of_superset hW_mem ?_
  rintro y ⟨hyV, hyU⟩
  exact ⟨σ y, hyU, hσ_right y hyV⟩

/-- **Submersions are open maps** (Lee, *Introduction to Smooth Manifolds*, Prop. 4.28). -/
theorem isOpenMap_of_isSubmersion
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    {f : M → N} (h : Manifold.IsSubmersion I J n f) :
    IsOpenMap f :=
  isOpenMap_of_forall_isSubmersionAt h.isSubmersionAt

/-- **An immersion is locally a topological embedding** (Lee, *Introduction to Smooth Manifolds*,
Thm. 4.25). -/
theorem exists_isEmbedding_nhds_of_isImmersionAt
    [I.Boundaryless] [J.Boundaryless]
    {f : M → N} {x : M} (h : Manifold.IsImmersionAt I J n f x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Topology.IsEmbedding (fun p : U => f p.1) := by
  let eM := chartExtendOpenPartialHomeomorph I h.domChart
  let eN := chartExtendOpenPartialHomeomorph J h.codChart
  have heM_eq : ∀ p ∈ h.domChart.source, eN (f p) = h.equiv (eM p, 0) :=
    fun p hp => immersionAt_writtenInCharts_apply h hp
  refine ⟨h.domChart.source, h.domChart.open_source, h.mem_domChart_source, ?_⟩
  have hcont : Continuous (fun p : h.domChart.source => f p.1) := by
    have hf_cont : ContinuousOn f h.domChart.source := by
      have hEq : EqOn f (fun p => eN.symm (h.equiv (eM p, 0))) h.domChart.source := by
        intro p hp
        have hfp_src : f p ∈ eN.source := by
          rw [chartExtendOpenPartialHomeomorph_source]
          exact h.source_subset_preimage_source hp
        have h1 : eN (f p) = h.equiv (eM p, 0) := heM_eq p hp
        change f p = eN.symm (h.equiv (eM p, 0))
        rw [← h1, eN.left_inv hfp_src]
      refine ContinuousOn.congr ?_ hEq
      intro p hp
      have hfp_src : f p ∈ eN.source := by
        rw [chartExtendOpenPartialHomeomorph_source]
        exact h.source_subset_preimage_source hp
      have h1 : h.equiv (eM p, 0) ∈ eN.target := by
        rw [← heM_eq p hp]
        exact eN.map_source hfp_src
      have hhp : p ∈ eM.source := by
        rw [chartExtendOpenPartialHomeomorph_source]; exact hp
      have hc1 : ContinuousAt (fun q : M => (eM q, (0 : h.complement))) p :=
        (eM.continuousAt hhp).prodMk continuousAt_const
      have hc2 : ContinuousAt (fun q : M => h.equiv (eM q, (0 : h.complement))) p :=
        ContinuousAt.comp (g := h.equiv) h.equiv.continuous.continuousAt hc1
      exact ((eN.symm.continuousAt h1).comp (f := fun q : M => h.equiv (eM q, (0 : h.complement))) hc2).continuousWithinAt
    exact hf_cont.domRestrict
  refine Topology.IsEmbedding.mk ?_ ?_
  · rw [Topology.isInducing_iff]
    refine le_antisymm hcont.le_induced ?_
    intro W hW
    obtain ⟨W', hW'_open, rfl⟩ := isOpen_induced_iff.mp hW
    let g : N → E := fun y => (h.equiv.symm (eN y)).1
    let V : Set N := eN.source ∩ g ⁻¹' (eM.target ∩ eM.symm ⁻¹' (W' ∩ h.domChart.source))
    have hV_open : IsOpen V := by
      have h1 : IsOpen (eM.target ∩ eM.symm ⁻¹' (W' ∩ h.domChart.source)) :=
        eM.isOpen_inter_preimage_symm (hW'_open.inter h.domChart.open_source)
      have h2 : ContinuousOn g eN.source :=
        continuous_fst.comp_continuousOn
          (h.equiv.symm.continuous.comp_continuousOn eN.continuousOn)
      exact h2.isOpen_inter_preimage eN.open_source h1
    rw [isOpen_induced_iff]
    refine ⟨V, hV_open, ?_⟩
    ext ⟨p, hp⟩
    have hp_eM : p ∈ eM.source := by rw [chartExtendOpenPartialHomeomorph_source]; exact hp
    have hp_tgt : eM p ∈ eM.target := eM.map_source hp_eM
    have hfp_src : f p ∈ eN.source := by
      rw [chartExtendOpenPartialHomeomorph_source]
      exact h.source_subset_preimage_source hp
    have hg_fp : g (f p) = eM p := by
      simp [g, heM_eq p hp]
    simp only [Set.mem_preimage]
    constructor
    · intro h1
      have h2 : eM.symm (g (f p)) ∈ W' ∩ h.domChart.source := h1.2.2
      rw [hg_fp, eM.left_inv hp_eM] at h2
      exact h2.1
    · intro h1
      refine ⟨hfp_src, ?_, ?_⟩
      · rw [hg_fp]; exact hp_tgt
      · change eM.symm (g (f p)) ∈ W' ∩ h.domChart.source; rw [hg_fp, eM.left_inv hp_eM]; exact ⟨h1, hp⟩
  · intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq
    have hfp : f p₁ = f p₂ := hEq
    have hp₁' : p₁ ∈ eM.source := by rw [chartExtendOpenPartialHomeomorph_source]; exact hp₁
    have hp₂' : p₂ ∈ eM.source := by rw [chartExtendOpenPartialHomeomorph_source]; exact hp₂
    have h1 : eM p₁ = (h.equiv.symm (eN (f p₁))).1 := by simp [heM_eq p₁ hp₁]
    have h2 : eM p₂ = (h.equiv.symm (eN (f p₂))).1 := by simp [heM_eq p₂ hp₂]
    have h3 : eM p₁ = eM p₂ := by rw [h1, h2, hfp]
    exact Subtype.ext (eM.injOn hp₁' hp₂' h3)

end ForwardGeneral

/-! ### Banach Local Submersion and Immersion Theorems (`RCLike 𝕜`) -/

section BanachSubmersionImmersion

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E'' : Type v} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- **Banach Local Submersion Theorem** (completes the TODO in
`Mathlib/Geometry/Manifold/Submersion.lean`): if `f : M → N` is `C^n` (`n ≠ 0`) near `x`
between boundaryless Banach manifolds over `ℝ` or `ℂ` and `mfderiv I J f x` admits a continuous
right inverse, then `f` is a `C^n` submersion at `x` (with complement `L.ker`). -/
theorem isSubmersionAt_of_hasRightInverse_mfderiv
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hR : (mfderiv I J f x).HasRightInverse) :
    Manifold.IsSubmersionAt I J n f x := by
  let eM := chartExtendOpenPartialHomeomorph I (chartAt H x)
  let eN := chartExtendOpenPartialHomeomorph J (chartAt G (f x))
  let g : E → E'' := writtenInExtChartAt I J x f
  let a : E := extChartAt I x x
  have hfx : ContMDiffAt I J n f x := hf.self_of_nhds
  have hdiff : MDifferentiableAt I J f x := hfx.mdifferentiableAt hn
  let L : E →L[𝕜] E'' := fderiv 𝕜 g a
  have hLR : L.HasRightInverse := by
    have h1 := mfderiv_eq_fderiv_writtenInExtChartAt hdiff
    have hR' :
        ((tangentSpaceCastModel J (f x) : TangentSpace J (f x) →L[𝕜] E'') ∘L
          (mfderiv I J f x) ∘L
          ((tangentSpaceCastModel I x).symm : E →L[𝕜] TangentSpace I x)).HasRightInverse :=
      (hR.comp_continuousLinearEquivalence).continuousLinearEquivalence_comp
    refine hR'.congr ?_
    rw [h1]
    ext v
    change (fderiv 𝕜 (writtenInExtChartAt I J x f) (extChartAt I x x)) v = _
    simp
  obtain ⟨R, hR_inv⟩ := hLR
  let equiv : E ≃L[𝕜] (E'' × L.ker) := ContinuousLinearEquiv.equivOfRightInverse L R hR_inv
  have hmem_M : {y | ContMDiffAt I J n f y ∧ y ∈ eM.source ∧ f y ∈ eN.source} ∈ 𝓝 x :=
    Filter.inter_mem hf
      (Filter.inter_mem (eM.open_source.mem_nhds (mem_chart_source H x))
        (hfx.continuousAt.preimage_mem_nhds (eN.open_source.mem_nhds (mem_chart_source G (f x)))))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hmem_M
  let V₀ : Set E := eM.target ∩ eM.symm ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := eM.isOpen_inter_preimage_symm hU₀_open
  have haV₀ : a ∈ V₀ := by
    refine ⟨?_, ?_⟩
    · rw [chartExtendOpenPartialHomeomorph_target]
      exact mem_extChartAt_target x
    · change (extChartAt I x).symm (extChartAt I x x) ∈ U₀
      rw [extChartAt_to_inv]; exact hxU₀
  have hg_cd : ∀ᶠ v in 𝓝 a, ContDiffAt 𝕜 n g v := by
    refine Filter.eventually_of_mem (hV₀_open.mem_nhds haV₀) fun v hv => ?_
    have ⟨hcd_y, hyM, hfyN⟩ := hU₀_sub hv.2
    have h1 := (contMDiffAt_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (f x))
      hyM hfyN).mp hcd_y |>.2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
    change ContDiffAt 𝕜 n g (eM (eM.symm v)) at h1
    rwa [eM.right_inv hv.1] at h1
  let projKer : E →L[𝕜] L.ker := ContinuousLinearMap.snd 𝕜 E'' L.ker ∘L equiv.toContinuousLinearMap
  let F : E → E'' × L.ker := fun v => (g v, projKer v)
  have hF_cd : ∀ᶠ v in 𝓝 a, ContDiffAt 𝕜 n F v :=
    hg_cd.mono fun v hv => hv.prodMk projKer.contDiff.contDiffAt
  have hF_fderiv : HasFDerivAt F (equiv : E →L[𝕜] E'' × L.ker) a := by
    have hg_fd : HasFDerivAt g L a := (hg_cd.self_of_nhds.differentiableAt hn).hasFDerivAt
    have h := hg_fd.prodMk projKer.hasFDerivAt
    convert h using 1
    ext v <;> simp [projKer, equiv]
  have hF_inv : (fderiv 𝕜 F a).IsInvertible := by
    rw [hF_fderiv.fderiv]
    exact ⟨equiv, rfl⟩
  obtain ⟨Φ₀, haΦ₀, hΦ₀_eq, hΦ₀_cd, hΦ₀_symm_cd⟩ :=
    exists_openPartialHomeomorph_contDiffOn hn hF_cd hF_inv
  let Φ : OpenPartialHomeomorph E (E'' × L.ker) := Φ₀.restrOpen V₀ hV₀_open
  have haΦ : a ∈ Φ.source := ⟨haΦ₀, haV₀⟩
  let ψ : OpenPartialHomeomorph E E := Φ.transHomeomorph equiv.symm.toHomeomorph
  have hψ_cd : ContDiffOn 𝕜 n ψ ψ.source :=
    equiv.symm.contDiff.comp_contDiffOn (hΦ₀_cd.mono fun _ hv => hv.1)
  have hψ_symm_cd : ContDiffOn 𝕜 n ψ.symm ψ.target := by
    intro w hw
    have hw_tgt : equiv w ∈ Φ₀.target := hw.1
    have h1 : ContDiffAt 𝕜 n Φ₀.symm (equiv w) :=
      hΦ₀_symm_cd.contDiffAt (Φ₀.open_target.mem_nhds hw_tgt)
    exact (h1.comp w equiv.contDiff.contDiffAt).contDiffWithinAt
  let domChart : OpenPartialHomeomorph M H :=
    ((chartAt H x).transHomeomorph I.toHomeomorph).trans
      (ψ.transHomeomorph I.toHomeomorph.symm)
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas I n M :=
    chart_trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hψ_cd hψ_symm_cd
  have hx_dom : x ∈ domChart.source := ⟨mem_chart_source H x, haΦ⟩
  have hsub_compl : Manifold.IsSubmersionAtOfComplement (L.ker) I J n f x := by
    refine Manifold.IsSubmersionAtOfComplement.mk_of_charts equiv domChart (chartAt G (f x))
      hx_dom (mem_chart_source G (f x)) hdom_mem (IsManifold.chart_mem_maximalAtlas (f x)) ?_ ?_
    · intro y hy
      have hyM : y ∈ eM.source := hy.1
      have heMy_V₀ : eM y ∈ V₀ := hy.2.2
      have hyU₀ : y ∈ U₀ := by
        have := heMy_V₀.2
        rwa [Set.mem_preimage, eM.left_inv hyM] at this
      exact (hU₀_sub hyU₀).2.2
    · intro w hw
      have hw_ψtgt : w ∈ ψ.target := by
        have h1 : w ∈ (chartExtendOpenPartialHomeomorph I domChart).target := by
          rw [chartExtendOpenPartialHomeomorph_target]; exact hw
        have h2 : I.toHomeomorph.symm w ∈ (ψ.transHomeomorph I.toHomeomorph.symm).target := h1.1
        simpa [OpenPartialHomeomorph.transHomeomorph_target, I.right_inv (I.range_eq_univ.symm ▸ mem_univ w)] using h2
      have hew_Φtgt : equiv w ∈ Φ.target := hw_ψtgt
      have hΦs_in : Φ.symm (equiv w) ∈ Φ.source := Φ.map_target hew_Φtgt
      have hsymm_eq : (domChart.extend I).symm w = eM.symm (Φ.symm (equiv w)) := by
        change (chartAt H x).symm (I.symm (Φ.symm (equiv (I (I.symm w))))) =
          (chartAt H x).symm (I.symm (Φ.symm (equiv w)))
        rw [I.right_inv (I.range_eq_univ.symm ▸ mem_univ w)]
      change eN (f ((domChart.extend I).symm w)) = (equiv w).1
      rw [hsymm_eq]
      change g (Φ.symm (equiv w)) = (equiv w).1
      have hF_eq : F (Φ.symm (equiv w)) = equiv w := by
        have h1 : Φ (Φ.symm (equiv w)) = equiv w := Φ.right_inv hew_Φtgt
        rw [← hΦ₀_eq _ hΦs_in.1]
        exact h1
      exact congrArg Prod.fst hF_eq
  exact hsub_compl.isSubmersionAt

/-- Characterization of `Manifold.IsSubmersionAt` on boundaryless Banach manifolds over `ℝ` or
`ℂ` for all `n ≠ 0` (including `n = ∞` and `n = ω`). -/
theorem isSubmersionAt_iff_hasRightInverse_mfderiv
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} :
    Manifold.IsSubmersionAt I J n f x ↔
      (∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) ∧ (mfderiv I J f x).HasRightInverse := by
  constructor
  · intro h
    refine ⟨?_, hasRightInverse_mfderiv_of_isSubmersionAt hn h⟩
    refine Filter.eventually_of_mem (h.domChart.open_source.mem_nhds h.mem_domChart_source)
      fun y hy => (h.contMDiffOn y hy).contMDiffAt (h.domChart.open_source.mem_nhds hy)
  · rintro ⟨hf, hR⟩
    exact isSubmersionAt_of_hasRightInverse_mfderiv hn hf hR

/-- Single-point `ContMDiffAt` characterization of `Manifold.IsSubmersionAt` for `n ≠ 0`, `n ≠ ∞`. -/
theorem isSubmersionAt_iff_hasRightInverse_mfderiv_of_ne_top
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0) (hn_top : n ≠ ∞)
    {f : M → N} {x : M} :
    Manifold.IsSubmersionAt I J n f x ↔
      ContMDiffAt I J n f x ∧ (mfderiv I J f x).HasRightInverse := by
  rw [isSubmersionAt_iff_hasRightInverse_mfderiv hn]
  refine ⟨fun ⟨h, hR⟩ => ⟨h.self_of_nhds, hR⟩, fun ⟨h, hR⟩ => ⟨?_, hR⟩⟩
  have h1 := (contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin hn_top).mp h
  simpa [ContMDiffAt] using h1

/-- Finite-dimensional characterization of `Manifold.IsSubmersionAt`: `f` is a `C^n` (`n ≠ 0`)
submersion at `x` iff `f` is `C^n` near `x` and `mfderiv I J f x` is surjective. -/
theorem isSubmersionAt_iff_surjective_mfderiv
    [CompleteSpace E] [FiniteDimensional 𝕜 E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} :
    Manifold.IsSubmersionAt I J n f x ↔
      (∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) ∧ Function.Surjective (mfderiv I J f x) := by
  rw [isSubmersionAt_iff_hasRightInverse_mfderiv hn]
  refine and_congr_right fun _ => ⟨fun h => h.surjective, fun h => ?_⟩
  have : FiniteDimensional 𝕜 (TangentSpace J (f x)) :=
    (tangentSpaceCastModel J (f x)).symm.finiteDimensional
  exact ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional h

/-- Single-point finite-dimensional characterization of `Manifold.IsSubmersionAt` for
`n ≠ 0`, `n ≠ ∞`. -/
theorem isSubmersionAt_iff_surjective_mfderiv_of_ne_top
    [CompleteSpace E] [FiniteDimensional 𝕜 E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0) (hn_top : n ≠ ∞)
    {f : M → N} {x : M} :
    Manifold.IsSubmersionAt I J n f x ↔
      ContMDiffAt I J n f x ∧ Function.Surjective (mfderiv I J f x) := by
  rw [isSubmersionAt_iff_surjective_mfderiv hn]
  refine ⟨fun ⟨h, hs⟩ => ⟨h.self_of_nhds, hs⟩, fun ⟨h, hs⟩ => ⟨?_, hs⟩⟩
  have h1 := (contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin hn_top).mp h
  simpa [ContMDiffAt] using h1

/-- Composition of submersions at a point (completes the TODO in
`Mathlib/Geometry/Manifold/Submersion.lean`). -/
theorem isSubmersionAt_comp
    {E''' : Type*} [NormedAddCommGroup E'''] [NormedSpace 𝕜 E''']
    {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕜 E''' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] [IsManifold K n P] (hn : n ≠ 0)
    {f : M → N} {g : N → P} {x : M}
    (hg : Manifold.IsSubmersionAt J K n g (f x))
    (hf : Manifold.IsSubmersionAt I J n f x) :
    Manifold.IsSubmersionAt I K n (g ∘ f) x := by
  rw [isSubmersionAt_iff_hasRightInverse_mfderiv hn]
  have hf_ev : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y :=
    ((isSubmersionAt_iff_hasRightInverse_mfderiv hn).mp hf).1
  have hg_ev : ∀ᶠ z in 𝓝 (f x), ContMDiffAt J K n g z :=
    Filter.eventually_of_mem (hg.domChart.open_source.mem_nhds hg.mem_domChart_source)
      fun z hz => (hg.contMDiffOn z hz).contMDiffAt (hg.domChart.open_source.mem_nhds hz)
  refine ⟨?_, ?_⟩
  · filter_upwards [hf_ev, hf.contMDiffAt.continuousAt.eventually hg_ev] with y hyf hyg
    exact hyg.comp y hyf
  · rw [mfderiv_comp x (hg.contMDiffAt.mdifferentiableAt hn) (hf.contMDiffAt.mdifferentiableAt hn)]
    exact (hasRightInverse_mfderiv_of_isSubmersionAt hn hg).comp
      (hasRightInverse_mfderiv_of_isSubmersionAt hn hf)

/-- A local diffeomorphism at `x` is a submersion at `x` (completes the TODO in
`Mathlib/Geometry/Manifold/Submersion.lean`). -/
theorem isSubmersionAt_of_isLocalDiffeomorphAt
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} (h : IsLocalDiffeomorphAt I J n f x) :
    Manifold.IsSubmersionAt I J n f x :=
  isSubmersionAt_of_hasRightInverse_mfderiv hn
    (eventually_contMDiffAt_of_isLocalDiffeomorphAt h)
    (ContinuousLinearMap.HasRightInverse.of_isInvertible (h.isInvertible_mfderiv hn))

/-- A local diffeomorphism is a submersion at every point with uniform trivial complement `PUnit`
(note: Mathlib v4.35.0 omits `@[expose]` on `IsSubmersionOfComplement`, so the pointwise
uniform-complement statement is stated explicitly). -/
theorem isSubmersionAtOfComplement_punit_of_isLocalDiffeomorph
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} (h : IsLocalDiffeomorph I J n f) (x : M) :
    Manifold.IsSubmersionAtOfComplement PUnit.{u + 1} I J n f x := by
  have hsub : Manifold.IsSubmersionAt I J n f x :=
    isSubmersionAt_of_isLocalDiffeomorphAt hn (h x)
  have hker : Subsingleton (mfderiv I J f x).ker := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    obtain ⟨e, he⟩ := (h x).isInvertible_mfderiv hn
    have ha : e a.1 = 0 := by
      change (e : TangentSpace I x →L[𝕜] TangentSpace J (f x)) a.1 = 0
      rw [he]; exact a.2
    have hb : e b.1 = 0 := by
      change (e : TangentSpace I x →L[𝕜] TangentSpace J (f x)) b.1 = 0
      rw [he]; exact b.2
    exact e.injective (ha.trans hb.symm)
  let eCompl : hsub.complement ≃L[𝕜] (mfderiv I J f x).ker :=
    submersionComplementEquivKer hn hsub
  have : Subsingleton hsub.complement := eCompl.injective.subsingleton
  let eUnit : hsub.complement ≃L[𝕜] PUnit.{u + 1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact hsub.isSubmersionAtOfComplement_complement.trans_F eUnit

private lemma exists_banach_immersion_diffeo
    [CompleteSpace E] [CompleteSpace E''] (hn : n ≠ 0)
    {g : E → E''} {a : E} (Q : E'' →L[𝕜] E)
    (hQ_inv : Function.LeftInverse Q (fderiv 𝕜 g a))
    (hg_cd : ∀ᶠ v in 𝓝 a, ContDiffAt 𝕜 n g v) :
    ∃ Φ₀ : OpenPartialHomeomorph (E × Q.ker) E'',
      (a, (0 : Q.ker)) ∈ Φ₀.source ∧
      (∀ p ∈ Φ₀.source, Φ₀ p = g p.1 + p.2.1) ∧
      ContDiffOn 𝕜 n Φ₀ Φ₀.source ∧ ContDiffOn 𝕜 n Φ₀.symm Φ₀.target := by
  let L : E →L[𝕜] E'' := fderiv 𝕜 g a
  let equiv : (E × Q.ker) ≃L[𝕜] E'' := (ContinuousLinearEquiv.equivOfRightInverse Q L hQ_inv).symm
  let F : E × Q.ker → E'' := fun p => g p.1 + p.2.1
  have hF_cd : ∀ᶠ p in 𝓝 (a, (0 : Q.ker)), ContDiffAt 𝕜 n F p := by
    have h1 : ∀ᶠ p : E × Q.ker in 𝓝 (a, (0 : Q.ker)), ContDiffAt 𝕜 n g p.1 :=
      continuous_fst.continuousAt.eventually hg_cd
    refine h1.mono fun p hp => ?_
    exact (hp.comp p contDiffAt_fst).add (Q.ker.subtypeL.contDiff.contDiffAt.comp p contDiffAt_snd)
  have hF_fderiv : HasFDerivAt F (equiv : (E × Q.ker) →L[𝕜] E'') (a, (0 : Q.ker)) := by
    have hg_fd : HasFDerivAt g L a := (hg_cd.self_of_nhds.differentiableAt hn).hasFDerivAt
    have h1 : HasFDerivAt (fun p : E × Q.ker => g p.1)
        (L ∘L ContinuousLinearMap.fst 𝕜 E Q.ker) (a, (0 : Q.ker)) :=
      HasFDerivAt.comp (f := Prod.fst) (g := g) (a, (0 : Q.ker)) hg_fd hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : E × Q.ker => p.2.1)
        (Q.ker.subtypeL ∘L ContinuousLinearMap.snd 𝕜 E Q.ker) (a, (0 : Q.ker)) :=
      HasFDerivAt.comp (f := Prod.snd) (g := (Q.ker.subtypeL : Q.ker → E''))
        (a, (0 : Q.ker)) Q.ker.subtypeL.hasFDerivAt hasFDerivAt_snd
    have hsum : (L ∘L ContinuousLinearMap.fst 𝕜 E Q.ker) +
        (Q.ker.subtypeL ∘L ContinuousLinearMap.snd 𝕜 E Q.ker) =
        (equiv : (E × Q.ker) →L[𝕜] E'') := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, k⟩
      rfl
    rw [← hsum]
    exact h1.add h2
  have hF_inv : (fderiv 𝕜 F (a, (0 : Q.ker))).IsInvertible := by
    rw [hF_fderiv.fderiv]
    exact ⟨equiv, rfl⟩
  have hclosed_ker : IsClosed (Q.ker : Set E'') := isClosed_eq Q.continuous continuous_const
  have : CompleteSpace (Q.ker) := hclosed_ker.completeSpace_coe
  exact exists_openPartialHomeomorph_contDiffOn hn hF_cd hF_inv

/-- **Banach Local Immersion Theorem**: if `f : M → N` is `C^n` (`n ≠ 0`) near `x` between
boundaryless Banach manifolds over `ℝ` or `ℂ` and `mfderiv I J f x` admits a continuous left
inverse (`IsDiffImmersionAt I J f x`), then `f` is a `C^n` immersion at `x`. -/
theorem isImmersionAt_of_isDiffImmersionAt
    [CompleteSpace E] [CompleteSpace E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hL : IsDiffImmersionAt I J f x) :
    Manifold.IsImmersionAt I J n f x := by
  let eM := chartExtendOpenPartialHomeomorph I (chartAt H x)
  let eN := chartExtendOpenPartialHomeomorph J (chartAt G (f x))
  let g : E → E'' := writtenInExtChartAt I J x f
  let a : E := extChartAt I x x
  have hfx : ContMDiffAt I J n f x := hf.self_of_nhds
  have hdiff : MDifferentiableAt I J f x := hfx.mdifferentiableAt hn
  have hLL : (fderiv 𝕜 g a).HasLeftInverse := by
    have h1 := mfderiv_eq_fderiv_writtenInExtChartAt hdiff
    have hL' :
        ((tangentSpaceCastModel J (f x) : TangentSpace J (f x) →L[𝕜] E'') ∘L
          (mfderiv I J f x) ∘L
          ((tangentSpaceCastModel I x).symm : E →L[𝕜] TangentSpace I x)).HasLeftInverse :=
      ((isDiffImmersionAt_iff.mp hL).comp_continuousLinearEquivalence).continuousLinearEquivalence_comp
    refine hL'.congr ?_
    rw [h1]
    ext v
    change (fderiv 𝕜 (writtenInExtChartAt I J x f) (extChartAt I x x)) v = _
    simp
  obtain ⟨Q, hQ_inv⟩ := hLL
  let equiv : (E × Q.ker) ≃L[𝕜] E'' := (ContinuousLinearEquiv.equivOfRightInverse Q (fderiv 𝕜 g a) hQ_inv).symm
  have hmem_M : {y | ContMDiffAt I J n f y ∧ y ∈ eM.source ∧ f y ∈ eN.source} ∈ 𝓝 x :=
    Filter.inter_mem hf
      (Filter.inter_mem (eM.open_source.mem_nhds (mem_chart_source H x))
        (hfx.continuousAt.preimage_mem_nhds (eN.open_source.mem_nhds (mem_chart_source G (f x)))))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hmem_M
  let V₀ : Set E := eM.target ∩ eM.symm ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := eM.isOpen_inter_preimage_symm hU₀_open
  have haV₀ : a ∈ V₀ := by
    refine ⟨?_, ?_⟩
    · rw [chartExtendOpenPartialHomeomorph_target]
      exact mem_extChartAt_target x
    · change (extChartAt I x).symm (extChartAt I x x) ∈ U₀
      rw [extChartAt_to_inv]; exact hxU₀
  have hg_cd : ∀ᶠ v in 𝓝 a, ContDiffAt 𝕜 n g v := by
    refine Filter.eventually_of_mem (hV₀_open.mem_nhds haV₀) fun v hv => ?_
    have ⟨hcd_y, hyM, hfyN⟩ := hU₀_sub hv.2
    have h1 := (contMDiffAt_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (f x))
      hyM hfyN).mp hcd_y |>.2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
    change ContDiffAt 𝕜 n g (eM (eM.symm v)) at h1
    rwa [eM.right_inv hv.1] at h1
  obtain ⟨Φ₀, haΦ₀, hΦ₀_eq, hΦ₀_cd, hΦ₀_symm_cd⟩ :=
    exists_banach_immersion_diffeo hn Q hQ_inv hg_cd
  let Φ₁ : OpenPartialHomeomorph E'' (E × Q.ker) :=
    Φ₀.symm.restrOpen eN.target eN.open_target
  have hΦ₀a_eq : Φ₀ (a, (0 : Q.ker)) = extChartAt J (f x) (f x) := by
    rw [hΦ₀_eq _ haΦ₀]
    change g a + 0 = extChartAt J (f x) (f x)
    rw [add_zero]
    change extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x x))) = _
    rw [extChartAt_to_inv]
  have hb_Φ₁ : extChartAt J (f x) (f x) ∈ Φ₁.source := by
    refine ⟨?_, ?_⟩
    · rw [← hΦ₀a_eq]; exact Φ₀.map_source haΦ₀
    · rw [chartExtendOpenPartialHomeomorph_target]; exact mem_extChartAt_target (f x)
  let ψ : OpenPartialHomeomorph E'' E'' := Φ₁.transHomeomorph equiv.toHomeomorph
  have hψ_cd : ContDiffOn 𝕜 n ψ ψ.source :=
    equiv.contDiff.comp_contDiffOn (hΦ₀_symm_cd.mono fun _ hw => hw.1)
  have hψ_symm_cd : ContDiffOn 𝕜 n ψ.symm ψ.target := by
    intro w hw
    have hw_Φ₁tgt : equiv.symm w ∈ Φ₁.target := hw
    have hw_Φ₀src : equiv.symm w ∈ Φ₀.source := hw_Φ₁tgt.1
    have h1 : ContDiffAt 𝕜 n Φ₀ (equiv.symm w) :=
      hΦ₀_cd.contDiffAt (Φ₀.open_source.mem_nhds hw_Φ₀src)
    exact (h1.comp w equiv.symm.contDiff.contDiffAt).contDiffWithinAt
  let codChart : OpenPartialHomeomorph N G :=
    ((chartAt G (f x)).transHomeomorph J.toHomeomorph).trans
      (ψ.transHomeomorph J.toHomeomorph.symm)
  have hcod_mem : codChart ∈ IsManifold.maximalAtlas J n N :=
    chart_trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hψ_cd hψ_symm_cd
  have hfx_cod : f x ∈ codChart.source := ⟨mem_chart_source G (f x), hb_Φ₁⟩
  have hW_mem :
      {y : M | y ∈ U₀ ∧ (eM y, (0 : Q.ker)) ∈ Φ₀.source ∧ f y ∈ codChart.source} ∈ 𝓝 x := by
    have h1 : U₀ ∈ 𝓝 x := hU₀_open.mem_nhds hxU₀
    have h2 : {y : M | (eM y, (0 : Q.ker)) ∈ Φ₀.source} ∈ 𝓝 x :=
      ((eM.continuousAt (mem_chart_source H x)).prodMk continuousAt_const).preimage_mem_nhds
        (Φ₀.open_source.mem_nhds haΦ₀)
    have h3 : f ⁻¹' codChart.source ∈ 𝓝 x :=
      hfx.continuousAt.preimage_mem_nhds (codChart.open_source.mem_nhds hfx_cod)
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := mem_nhds_iff.mp hW_mem
  let domChart : OpenPartialHomeomorph M H := (chartAt H x).restr W
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas I n M :=
    restr_mem_maximalAtlas (contDiffGroupoid n I) (IsManifold.chart_mem_maximalAtlas x) hW_open
  have hx_dom : x ∈ domChart.source := ⟨mem_chart_source H x, hW_open.interior_eq.symm ▸ hxW⟩
  have hcod_apply : ∀ z : N, codChart.extend J z = equiv (Φ₀.symm (eN z)) := fun z => by
    change J (J.symm (equiv (Φ₀.symm (eN z)))) = equiv (Φ₀.symm (eN z))
    exact J.right_inv (J.range_eq_univ.symm ▸ mem_univ _)
  have hdom_apply : ∀ y : M, domChart.extend I y = eM y := fun _ => rfl
  have hdom_symm : ∀ u : E, (domChart.extend I).symm u = (extChartAt I x).symm u := fun _ => rfl
  have hsource : domChart.source ⊆ f ⁻¹' codChart.source := fun y hy =>
    (hW_sub (interior_subset hy.2)).2.2
  have hwritten :
      EqOn ((codChart.extend J) ∘ f ∘ (domChart.extend I).symm) (equiv ∘ (·, (0 : Q.ker)))
        (domChart.extend I).target := by
    intro u hu
    have hy_src : (domChart.extend I).symm u ∈ domChart.source := by
      have h1 := (domChart.extend I).map_target hu
      rwa [OpenPartialHomeomorph.extend_source] at h1
    have hy_W : (domChart.extend I).symm u ∈ W := interior_subset hy_src.2
    have hdom_left : eM ((domChart.extend I).symm u) = u := by
      rw [← hdom_apply]
      exact (domChart.extend I).right_inv hu
    have hu_Φ₀ : (u, (0 : Q.ker)) ∈ Φ₀.source := by
      have := (hW_sub hy_W).2.1
      rwa [hdom_left] at this
    have hgu_eq : eN (f ((domChart.extend I).symm u)) = Φ₀ (u, (0 : Q.ker)) := by
      rw [hdom_symm]
      have h1 : Φ₀ (u, (0 : Q.ker)) = g u + (0 : E'') := hΦ₀_eq _ hu_Φ₀
      rw [add_zero] at h1
      exact h1.symm
    change codChart.extend J (f ((domChart.extend I).symm u)) = equiv (u, 0)
    rw [hcod_apply, hgu_eq, Φ₀.left_inv hu_Φ₀]
  exact (Manifold.IsImmersionAtOfComplement.mk_of_charts equiv domChart codChart
    hx_dom hfx_cod hdom_mem hcod_mem hsource hwritten).isImmersionAt

/-- Characterization of `Manifold.IsImmersionAt` on boundaryless Banach manifolds over `ℝ` or `ℂ`
for all `n ≠ 0` (including `n = ∞` and `n = ω`). -/
theorem isImmersionAt_iff_isDiffImmersionAt
    [CompleteSpace E] [CompleteSpace E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} :
    Manifold.IsImmersionAt I J n f x ↔
      (∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) ∧ IsDiffImmersionAt I J f x := by
  constructor
  · intro h
    refine ⟨?_, h.isDiffImmersionAt hn⟩
    refine Filter.eventually_of_mem (h.domChart.open_source.mem_nhds h.mem_domChart_source)
      fun y hy => (h.contMDiffOn y hy).contMDiffAt (h.domChart.open_source.mem_nhds hy)
  · rintro ⟨hf, hL⟩
    exact isImmersionAt_of_isDiffImmersionAt hn hf hL

/-- Single-point `ContMDiffAt` characterization of `Manifold.IsImmersionAt` for
`n ≠ 0`, `n ≠ ∞`. -/
theorem isImmersionAt_iff_isDiffImmersionAt_of_ne_top
    [CompleteSpace E] [CompleteSpace E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0) (hn_top : n ≠ ∞)
    {f : M → N} {x : M} :
    Manifold.IsImmersionAt I J n f x ↔
      ContMDiffAt I J n f x ∧ IsDiffImmersionAt I J f x := by
  rw [isImmersionAt_iff_isDiffImmersionAt hn]
  refine ⟨fun ⟨h, hL⟩ => ⟨h.self_of_nhds, hL⟩, fun ⟨h, hL⟩ => ⟨?_, hL⟩⟩
  have h1 := (contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin hn_top).mp h
  simpa [ContMDiffAt] using h1

/-- Finite-dimensional characterization of `Manifold.IsImmersionAt`: `f` is a `C^n` (`n ≠ 0`)
immersion at `x` iff `f` is `C^n` near `x` and `mfderiv I J f x` is injective. -/
theorem isImmersionAt_iff_injective_mfderiv
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} :
    Manifold.IsImmersionAt I J n f x ↔
      (∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) ∧ Function.Injective (mfderiv I J f x) := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have : CompleteSpace E'' := FiniteDimensional.complete 𝕜 E''
  rw [isImmersionAt_iff_isDiffImmersionAt hn]
  refine and_congr_right fun _ => ⟨fun h => h.mfderiv_injective, fun hinj => ?_⟩
  have : FiniteDimensional 𝕜 (TangentSpace J (f x)) :=
    (tangentSpaceCastModel J (f x)).symm.finiteDimensional
  exact IsDiffImmersionAt.of_injective_of_finiteDimensional hinj

/-- Single-point finite-dimensional characterization of `Manifold.IsImmersionAt` for
`n ≠ 0`, `n ≠ ∞`. -/
theorem isImmersionAt_iff_injective_mfderiv_of_ne_top
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0) (hn_top : n ≠ ∞)
    {f : M → N} {x : M} :
    Manifold.IsImmersionAt I J n f x ↔
      ContMDiffAt I J n f x ∧ Function.Injective (mfderiv I J f x) := by
  rw [isImmersionAt_iff_injective_mfderiv hn]
  refine ⟨fun ⟨h, hi⟩ => ⟨h.self_of_nhds, hi⟩, fun ⟨h, hi⟩ => ⟨?_, hi⟩⟩
  have h1 := (contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin hn_top).mp h
  simpa [ContMDiffAt] using h1

/-- Composition of immersions at a point (completes the TODO in
`Mathlib/Geometry/Manifold/Immersion.lean`). -/
theorem isImmersionAt_comp
    {E''' : Type*} [NormedAddCommGroup E'''] [NormedSpace 𝕜 E''']
    {G' : Type*} [TopologicalSpace G'] {K : ModelWithCorners 𝕜 E''' G'}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G' P]
    [CompleteSpace E] [CompleteSpace E'''] [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] [IsManifold K n P] (hn : n ≠ 0)
    {f : M → N} {g : N → P} {x : M}
    (hg : Manifold.IsImmersionAt J K n g (f x))
    (hf : Manifold.IsImmersionAt I J n f x) :
    Manifold.IsImmersionAt I K n (g ∘ f) x := by
  rw [isImmersionAt_iff_isDiffImmersionAt hn]
  have hf_ev : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y :=
    Filter.eventually_of_mem (hf.domChart.open_source.mem_nhds hf.mem_domChart_source)
      fun y hy => (hf.contMDiffOn y hy).contMDiffAt (hf.domChart.open_source.mem_nhds hy)
  have hg_ev : ∀ᶠ z in 𝓝 (f x), ContMDiffAt J K n g z :=
    Filter.eventually_of_mem (hg.domChart.open_source.mem_nhds hg.mem_domChart_source)
      fun z hz => (hg.contMDiffOn z hz).contMDiffAt (hg.domChart.open_source.mem_nhds hz)
  refine ⟨?_, ?_⟩
  · filter_upwards [hf_ev, hf.contMDiffAt.continuousAt.eventually hg_ev] with y hyf hyg
    exact hyg.comp y hyf
  · exact (hg.isDiffImmersionAt hn).comp (hf.isDiffImmersionAt hn)

/-- A local diffeomorphism at `x` is an immersion at `x`. -/
theorem isImmersionAt_of_isLocalDiffeomorphAt
    [CompleteSpace E] [CompleteSpace E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} (h : IsLocalDiffeomorphAt I J n f x) :
    Manifold.IsImmersionAt I J n f x :=
  isImmersionAt_of_isDiffImmersionAt hn
    (eventually_contMDiffAt_of_isLocalDiffeomorphAt h)
    (IsDiffImmersionAt.of_mfderiv_isInvertible (h.isInvertible_mfderiv hn))

/-- A local diffeomorphism is an immersion with trivial complement `PUnit`. -/
theorem isImmersion_of_isLocalDiffeomorph
    [CompleteSpace E] [CompleteSpace E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} (h : IsLocalDiffeomorph I J n f) :
    Manifold.IsImmersion I J n f := by
  have hcompl : Manifold.IsImmersionOfComplement PUnit.{v + 1} I J n f := fun x => by
    have himm : Manifold.IsImmersionAt I J n f x :=
      isImmersionAt_of_isLocalDiffeomorphAt hn (h x)
    have h1n : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
    have : IsManifold I 1 M := IsManifold.of_le h1n
    have : IsManifold J 1 N := IsManifold.of_le h1n
    have hdom1 : himm.domChart ∈ IsManifold.maximalAtlas I 1 M :=
      IsManifold.maximalAtlas_subset_of_le h1n himm.domChart_mem_maximalAtlas
    have hcod1 : himm.codChart ∈ IsManifold.maximalAtlas J 1 N :=
      IsManifold.maximalAtlas_subset_of_le h1n himm.codChart_mem_maximalAtlas
    have hsurj : Function.Surjective (mfderiv I J f x) :=
      (ContinuousLinearMap.HasRightInverse.of_isInvertible ((h x).isInvertible_mfderiv hn)).surjective
    have hsub_compl : Subsingleton himm.complement := by
      refine ⟨fun a b => ?_⟩
      suffices ∀ c : himm.complement, c = 0 by rw [this a, this b]
      intro c
      obtain ⟨eCod, heCod⟩ := isInvertible_mfderiv_extend hcod1 himm.mem_codChart_source
      obtain ⟨eDom, heDom⟩ := isInvertible_mfderiv_extend hdom1 himm.mem_domChart_source
      let target_v : E'' := himm.equiv (0, c)
      let w : TangentSpace J (f x) :=
        eCod.symm ((tangentSpaceCastModel 𝓘(𝕜, E'') (himm.codChart.extend J (f x))).symm target_v)
      obtain ⟨v, hv⟩ := hsurj w
      let Llin : E →L[𝕜] E'' :=
        himm.equiv.toContinuousLinearMap ∘L ContinuousLinearMap.inl 𝕜 E himm.complement
      have hEq : (himm.codChart.extend J ∘ f) =ᶠ[𝓝 x]
          ((Llin : E → E'') ∘ himm.domChart.extend I) := by
        refine Filter.eventually_of_mem (himm.domChart.open_source.mem_nhds himm.mem_domChart_source)
          fun y hy => immersionAt_writtenInCharts_apply himm hy
      have hcomp_lhs :
          mfderiv I 𝓘(𝕜, E'') (himm.codChart.extend J ∘ f) x =
            (mfderiv J 𝓘(𝕜, E'') (himm.codChart.extend J) (f x)) ∘L mfderiv I J f x :=
        mfderiv_comp x (himm.codChart.mdifferentiableAt_extend hcod1 himm.mem_codChart_source)
          (himm.contMDiffAt.mdifferentiableAt hn)
      have hcomp_rhs :
          mfderiv I 𝓘(𝕜, E'') (himm.codChart.extend J ∘ f) x =
            (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (Llin : E → E'') (himm.domChart.extend I x)) ∘L
              (eDom : TangentSpace I x →L[𝕜] _) := by
        rw [heDom, hEq.mfderiv_eq]
        exact mfderiv_comp x (mdifferentiableAt_iff_differentiableAt.mpr Llin.differentiableAt)
          (himm.domChart.mdifferentiableAt_extend hdom1 himm.mem_domChart_source)
      have hval := congrArg (fun A => A v) (hcomp_lhs.symm.trans hcomp_rhs)
      rw [← heCod] at hval
      simp only [ContinuousLinearMap.comp_apply, hv, w] at hval
      rw [mfderiv_eq_fderiv, Llin.hasFDerivAt.fderiv] at hval
      have hval2 : target_v = Llin (tangentSpaceCastModel 𝓘(𝕜, E) (himm.domChart.extend I x) (eDom v)) := by
        have h3 := congrArg (tangentSpaceCastModel 𝓘(𝕜, E'') (himm.codChart.extend J (f x))) hval
        have hpt : Llin (himm.domChart.extend I x) = himm.codChart.extend J (f x) :=
          (immersionAt_writtenInCharts_apply himm himm.mem_domChart_source).symm
        simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h3
        exact h3
      have hpair := himm.equiv.injective hval2
      exact congrArg Prod.snd hpair
    let eUnit : himm.complement ≃L[𝕜] PUnit.{v + 1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        continuous_toFun := continuous_const
        continuous_invFun := continuous_const }
    exact himm.isImmersionAtOfComplement_complement.trans_F eUnit
  exact hcompl.isImmersion

/-- A `C^n` (`n ≠ 0`) diffeomorphism is a smooth embedding (completes the TODO in
`Mathlib/Geometry/Manifold/SmoothEmbedding.lean`). -/
theorem isSmoothEmbedding_of_diffeomorph
    [CompleteSpace E] [CompleteSpace E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    (Φ : M ≃ₘ^n⟮I, J⟯ N) :
    Manifold.IsSmoothEmbedding I J n Φ :=
  ⟨isImmersion_of_isLocalDiffeomorph hn Φ.isLocalDiffeomorph, Φ.toHomeomorph.isEmbedding⟩

/-! ### Global finite-dimensional characterizations (uniform complement) -/

/-- Global finite-dimensional characterization of submersions (pointwise everywhere):
`f : M → N` is a `C^n` (`n ≠ 0`) submersion at every point iff `f` is `C^n` and `mfderiv I J f x`
is surjective at every `x : M`. -/
theorem forall_isSubmersionAt_iff_surjective_mfderiv
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} :
    (∀ x, Manifold.IsSubmersionAt I J n f x) ↔
      ContMDiff I J n f ∧ ∀ x, Function.Surjective (mfderiv I J f x) := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  constructor
  · intro h
    exact ⟨fun x => (h x).contMDiffAt, fun x => mfderiv_surjective_of_isSubmersionAt hn (h x)⟩
  · rintro ⟨hf, hsurj⟩ x
    exact (isSubmersionAt_iff_surjective_mfderiv hn).mpr
      ⟨Filter.Eventually.of_forall fun y => hf y, hsurj x⟩

/-- Uniform-complement global finite-dimensional submersion theorem: if `f : M → N` is `C^n`
(`n ≠ 0`) with surjective differential everywhere, then `f` is a submersion at every point with
the uniform complement `ULift (Fin (finrank 𝕜 E - finrank 𝕜 E'') → 𝕜)`. -/
theorem forall_isSubmersionAtOfComplement_of_surjective_mfderiv
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} (hf : ContMDiff I J n f) (hsurj : ∀ x, Function.Surjective (mfderiv I J f x)) :
    ∀ x, Manifold.IsSubmersionAtOfComplement
      (ULift.{u} (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜)) I J n f x := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let d : ℕ := Module.finrank 𝕜 E - Module.finrank 𝕜 E''
  intro x
  have hsub : Manifold.IsSubmersionAt I J n f x :=
    (isSubmersionAt_iff_surjective_mfderiv hn).mpr
      ⟨Filter.Eventually.of_forall fun y => hf y, hsurj x⟩
  have hker_dim : Module.finrank 𝕜 (mfderiv I J f x).ker = d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (mfderiv I J f x).toLinearMap
    have hrange : Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) =
        Module.finrank 𝕜 E'' := by
      have htop : LinearMap.range (mfderiv I J f x).toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr (hsurj x)
      rw [htop, finrank_top]
      exact (tangentSpaceCastModel J (f x)).toLinearEquiv.finrank_eq
    have hdom : Module.finrank 𝕜 (TangentSpace I x) = Module.finrank 𝕜 E :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
    rw [hrange, hdom] at h1
    omega
  have hcompl_dim : Module.finrank 𝕜 hsub.complement =
      Module.finrank 𝕜 (ULift.{u} (Fin d → 𝕜)) := by
    have h1 := (submersionComplementEquivKer hn hsub).toLinearEquiv.finrank_eq
    have h2 : Module.finrank 𝕜 (ULift.{u} (Fin d → 𝕜)) = d := by
      have eU : ULift.{u} (Fin d → 𝕜) ≃ₗ[𝕜] (Fin d → 𝕜) :=
        { toFun := ULift.down
          invFun := ULift.up
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [eU.finrank_eq, Module.finrank_fin_fun]
    rw [h1, hker_dim, h2]
  have : FiniteDimensional 𝕜 hsub.complement :=
    (submersionComplementEquivKer hn hsub).symm.finiteDimensional
  let eF : hsub.complement ≃L[𝕜] ULift.{u} (Fin d → 𝕜) :=
    (LinearEquiv.ofFinrankEq hsub.complement (ULift.{u} (Fin d → 𝕜)) hcompl_dim).toContinuousLinearEquiv
  exact hsub.isSubmersionAtOfComplement_complement.trans_F eF

/-- Global finite-dimensional characterization of immersions: a map `f : M → N` between
finite-dimensional boundaryless manifolds is a `C^n` (`n ≠ 0`) immersion iff it is `C^n` and
`mfderiv I J f x` is injective at every `x : M`. -/
theorem isImmersion_iff_injective_mfderiv
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E''] [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} :
    Manifold.IsImmersion I J n f ↔ ContMDiff I J n f ∧ ∀ x, Function.Injective (mfderiv I J f x) := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have : CompleteSpace E'' := FiniteDimensional.complete 𝕜 E''
  constructor
  · intro h
    exact ⟨h.contMDiff, fun x => (h.isImmersionAt x).mfderiv_injective hn⟩
  · rintro ⟨hf, hinj⟩
    let d : ℕ := Module.finrank 𝕜 E'' - Module.finrank 𝕜 E
    have hcompl : Manifold.IsImmersionOfComplement (ULift.{v} (Fin d → 𝕜)) I J n f := fun x => by
      have himm : Manifold.IsImmersionAt I J n f x :=
        (isImmersionAt_iff_injective_mfderiv hn).mpr
          ⟨Filter.Eventually.of_forall fun y => hf y, hinj x⟩
      have : FiniteDimensional 𝕜 (E × himm.complement) := himm.equiv.symm.finiteDimensional
      have : FiniteDimensional 𝕜 himm.complement :=
        FiniteDimensional.of_injective (LinearMap.inr 𝕜 E himm.complement)
          (fun _ _ h => congrArg Prod.snd h)
      have hdim_prod : Module.finrank 𝕜 E + Module.finrank 𝕜 himm.complement = Module.finrank 𝕜 E'' := by
        rw [← Module.finrank_prod]
        exact himm.equiv.toLinearEquiv.finrank_eq
      have hcompl_dim : Module.finrank 𝕜 himm.complement =
          Module.finrank 𝕜 (ULift.{v} (Fin d → 𝕜)) := by
        have h2 : Module.finrank 𝕜 (ULift.{v} (Fin d → 𝕜)) = d := by
          have eU : ULift.{v} (Fin d → 𝕜) ≃ₗ[𝕜] (Fin d → 𝕜) :=
            { toFun := ULift.down
              invFun := ULift.up
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [eU.finrank_eq, Module.finrank_fin_fun]
        rw [h2]; omega
      let eF : himm.complement ≃L[𝕜] ULift.{v} (Fin d → 𝕜) :=
        (LinearEquiv.ofFinrankEq himm.complement (ULift.{v} (Fin d → 𝕜)) hcompl_dim).toContinuousLinearEquiv
      exact himm.isImmersionAtOfComplement_complement.trans_F eF
    exact hcompl.isImmersion

end BanachSubmersionImmersion

end TruthMines.Core.Geometry.ConstantRank
