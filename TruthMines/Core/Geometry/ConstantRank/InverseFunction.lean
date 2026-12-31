/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Manifold Inverse Function Theorem

This module proves the Inverse Function Theorem for `C^n` (`n ≠ 0`) boundaryless Banach and
finite-dimensional manifolds (John M. Lee, *Introduction to Smooth Manifolds*, GTM 218, 2nd ed.,
Theorem 4.5), completing the converse of Mathlib's `IsLocalDiffeomorphAt.isInvertible_mfderiv`.

## Main results

* `exists_openPartialHomeomorph_contDiffOn_of_hasStrictFDerivAt`: Banach-space `C^n` inverse
  function theorem producing an `OpenPartialHomeomorph` with `C^n` forward and inverse maps on
  open neighborhoods.
* `isLocalDiffeomorphAt_of_hasStrictFDerivAt_writtenInExtChartAt`: Manifold inverse function
  theorem over any nontrivially normed field `𝕜` under strict Fréchet differentiability in charts.
* `isLocalDiffeomorphAt_of_isInvertible_mfderiv` and `isLocalDiffeomorphAt_iff_isInvertible_mfderiv`:
  Manifold inverse function theorem over `RCLike 𝕜` (`ℝ` or `ℂ`) for all `n ≠ 0` (including
  `n = ∞` and `n = ω`), assuming `f` is `C^n` on a neighborhood of `x`.
* `isLocalDiffeomorphAt_of_contMDiffAt` and `isLocalDiffeomorphAt_iff_contMDiffAt`: Single-point
  `ContMDiffAt` specialization for `n ≠ 0` and `n ≠ ∞`.
* `isLocalDiffeomorph_iff_isInvertible_mfderiv`: Global characterization of `C^n` local
  diffeomorphisms.
* `isLocalDiffeomorphAt_of_bijective_mfderiv`, `isLocalDiffeomorph_iff_bijective_mfderiv`,
  `diffeomorphOfBijectiveOfIsInvertibleMFDeriv`: Finite-dimensional and global diffeomorphism
  corollaries.
-/

set_option autoImplicit false

@[expose] public section

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace TruthMines.Core.Geometry.ConstantRank

section BanachSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Banach-space `C^n` (`n ≠ 0`) inverse function theorem returning an `OpenPartialHomeomorph`
whose forward and inverse maps are both `ContDiffOn 𝕜 n` on their open domains. -/
theorem exists_openPartialHomeomorph_contDiffOn_of_hasStrictFDerivAt
    {n : WithTop ℕ∞} (hn : n ≠ 0) {f : E → F} {e : E ≃L[𝕜] F} {a : E}
    (hf : ∀ᶠ x in 𝓝 a, ContDiffAt 𝕜 n f x)
    (hstrict : HasStrictFDerivAt f (e : E →L[𝕜] F) a) :
    ∃ Φ : OpenPartialHomeomorph E F,
      a ∈ Φ.source ∧ (∀ x ∈ Φ.source, Φ x = f x) ∧
      ContDiffOn 𝕜 n Φ Φ.source ∧ ContDiffOn 𝕜 n Φ.symm Φ.target := by
  let Φ₀ : OpenPartialHomeomorph E F := hstrict.toOpenPartialHomeomorph f
  have ha₀ : a ∈ Φ₀.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hfa : ContDiffAt 𝕜 n f a := hf.self_of_nhds
  have hcont_fderiv : ContinuousAt (fderiv 𝕜 f) a := hfa.continuousAt_fderiv hn
  have hinv_a : (fderiv 𝕜 f a).IsInvertible := by
    rw [hstrict.hasFDerivAt.fderiv]
    exact ⟨e, rfl⟩
  have hinv_ev : ∀ᶠ x in 𝓝 a, (fderiv 𝕜 f x).IsInvertible :=
    hcont_fderiv.eventually hinv_a.eventually_nhds
  have hmem : {x | ContDiffAt 𝕜 n f x ∧ (fderiv 𝕜 f x).IsInvertible} ∈ 𝓝 a :=
    hf.and hinv_ev
  obtain ⟨U, hU_sub, hU_open, haU⟩ := mem_nhds_iff.mp hmem
  let Φ : OpenPartialHomeomorph E F := Φ₀.restrOpen U hU_open
  refine ⟨Φ, ⟨ha₀, haU⟩, fun x _ => rfl, ?_, ?_⟩
  · intro x hx
    exact (hU_sub hx.2).1.contDiffWithinAt
  · intro y hy
    have hx_src : Φ.symm y ∈ Φ.source := Φ.map_target hy
    have hfx : ContDiffAt 𝕜 n f (Φ.symm y) := (hU_sub hx_src.2).1
    obtain ⟨ex, hex⟩ := (hU_sub hx_src.2).2
    have hderiv_x : HasFDerivAt Φ (ex : E →L[𝕜] F) (Φ.symm y) := by
      have h1 : HasFDerivAt f (ex : E →L[𝕜] F) (Φ.symm y) := by
        rw [hex]
        exact (hfx.differentiableAt hn).hasFDerivAt
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (Φ.open_source.mem_nhds hx_src)
        (fun _ _ => rfl))
    have hcd_Φ : ContDiffAt 𝕜 n Φ (Φ.symm y) :=
      hfx.congr_of_eventuallyEq (Filter.eventually_of_mem (Φ.open_source.mem_nhds hx_src)
        (fun _ _ => rfl))
    exact (Φ.contDiffAt_symm hy hderiv_x hcd_Φ).contDiffWithinAt

/-- Over `RCLike 𝕜` (`ℝ` or `ℂ`), `C^n` (`n ≠ 0`) near `a` with invertible `fderiv 𝕜 f a` yields
an `OpenPartialHomeomorph` whose forward and inverse maps are `ContDiffOn 𝕜 n`. -/
theorem exists_openPartialHomeomorph_contDiffOn
    {𝕂 : Type*} [RCLike 𝕂]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [CompleteSpace E']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕂 F']
    {n : WithTop ℕ∞} (hn : n ≠ 0) {f : E' → F'} {a : E'}
    (hf : ∀ᶠ x in 𝓝 a, ContDiffAt 𝕂 n f x)
    (hinv : (fderiv 𝕂 f a).IsInvertible) :
    ∃ Φ : OpenPartialHomeomorph E' F',
      a ∈ Φ.source ∧ (∀ x ∈ Φ.source, Φ x = f x) ∧
      ContDiffOn 𝕂 n Φ Φ.source ∧ ContDiffOn 𝕂 n Φ.symm Φ.target := by
  obtain ⟨e, he⟩ := hinv
  have hstrict : HasStrictFDerivAt f (e : E' →L[𝕂] F') a := by
    rw [he]
    exact hf.self_of_nhds.hasStrictFDerivAt hn
  exact exists_openPartialHomeomorph_contDiffOn_of_hasStrictFDerivAt hn hf hstrict

end BanachSpace

section ManifoldHelpers

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M]

/-- For a boundaryless model `I`, composing a chart `e : OpenPartialHomeomorph M H` with
`I.toHomeomorph : H ≃ₜ E` produces an `OpenPartialHomeomorph M E` whose underlying partial
equivalence agrees with `e.extend I`. -/
def chartExtendOpenPartialHomeomorph (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) : OpenPartialHomeomorph M E :=
  e.transHomeomorph I.toHomeomorph

@[simp]
lemma chartExtendOpenPartialHomeomorph_apply (e : OpenPartialHomeomorph M H) (x : M) :
    chartExtendOpenPartialHomeomorph I e x = e.extend I x := rfl

@[simp]
lemma chartExtendOpenPartialHomeomorph_symm_apply (e : OpenPartialHomeomorph M H) (v : E) :
    (chartExtendOpenPartialHomeomorph I e).symm v = (e.extend I).symm v := rfl

@[simp]
lemma chartExtendOpenPartialHomeomorph_source (e : OpenPartialHomeomorph M H) :
    (chartExtendOpenPartialHomeomorph I e).source = e.source := by
  simp [chartExtendOpenPartialHomeomorph, OpenPartialHomeomorph.transHomeomorph]

@[simp]
lemma chartExtendOpenPartialHomeomorph_target (e : OpenPartialHomeomorph M H) :
    (chartExtendOpenPartialHomeomorph I e).target = (e.extend I).target := by
  ext v
  simp only [chartExtendOpenPartialHomeomorph, OpenPartialHomeomorph.transHomeomorph_target,
    OpenPartialHomeomorph.extend_target, ModelWithCorners.range_eq_univ, inter_univ,
    mem_preimage]
  rfl

/-- Pulling back an `OpenPartialHomeomorph E E` along a boundaryless chart `e ∈ maximalAtlas`
produces a chart in `maximalAtlas` whenever both directions are `ContDiffOn 𝕜 n`. -/
lemma chart_trans_mem_maximalAtlas [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    {ψ : OpenPartialHomeomorph E E}
    (hψ : ContDiffOn 𝕜 n ψ ψ.source) (hψ_symm : ContDiffOn 𝕜 n ψ.symm ψ.target) :
    (e.transHomeomorph I.toHomeomorph).trans
      (ψ.transHomeomorph I.toHomeomorph.symm) ∈ IsManifold.maximalAtlas I n M := by
  let hH : OpenPartialHomeomorph H H :=
    (I.toHomeomorph.toOpenPartialHomeomorph.trans ψ).trans
      I.toHomeomorph.symm.toOpenPartialHomeomorph
  have hhH : hH ∈ contDiffGroupoid n I := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · change ContDiffOn 𝕜 n (I ∘ hH ∘ I.symm) (I.symm ⁻¹' hH.source ∩ range I)
      rw [ModelWithCorners.range_eq_univ, inter_univ]
      have hsrc : I.symm ⁻¹' hH.source = ψ.source := by
        ext v
        simp [hH, I.right_inv (I.range_eq_univ.symm ▸ mem_univ v)]
      rw [hsrc]
      refine hψ.congr fun v _ => ?_
      simp [hH, I.right_inv (I.range_eq_univ.symm ▸ mem_univ _)]
    · change ContDiffOn 𝕜 n (I ∘ hH.symm ∘ I.symm) (I.symm ⁻¹' hH.target ∩ range I)
      rw [ModelWithCorners.range_eq_univ, inter_univ]
      have htgt : I.symm ⁻¹' hH.target = ψ.target := by
        ext v
        simp [hH, I.right_inv (I.range_eq_univ.symm ▸ mem_univ v)]
      rw [htgt]
      refine hψ_symm.congr fun v _ => ?_
      simp [hH, I.right_inv (I.range_eq_univ.symm ▸ mem_univ _)]
  have hcomp : e.trans hH ∈ IsManifold.maximalAtlas I n M := by
    rw [IsManifold.maximalAtlas, mem_maximalAtlas_iff] at he ⊢
    intro e' he'
    obtain ⟨h1, h2⟩ := he e' he'
    constructor
    · have hmem : hH.symm.trans (e.symm.trans e') ∈ contDiffGroupoid n I :=
        (contDiffGroupoid n I).trans ((contDiffGroupoid n I).symm hhH) h1
      refine (contDiffGroupoid n I).mem_of_eqOnSource hmem ?_
      constructor
      · ext x; simp [and_assoc]
      · intro x _; simp
    · have hmem : (e'.symm.trans e).trans hH ∈ contDiffGroupoid n I :=
        (contDiffGroupoid n I).trans h2 hhH
      refine (contDiffGroupoid n I).mem_of_eqOnSource hmem ?_
      constructor
      · ext x; simp [and_assoc]
      · intro x _; simp
  refine StructureGroupoid.mem_maximalAtlas_of_eqOnSource ?_ hcomp
  constructor
  · ext x
    simp [hH, OpenPartialHomeomorph.transHomeomorph]
  · intro x _
    rfl

end ManifoldHelpers

section ManifoldIFT

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- **Manifold Inverse Function Theorem** (general nontrivially normed field version):
if `f : M → N` is `C^n` (`n ≠ 0`) near `x` between boundaryless Banach manifolds and its
coordinate representation `writtenInExtChartAt I J x f` has an invertible strict Fréchet
derivative at `extChartAt I x x`, then `f` is a `C^n` local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_hasStrictFDerivAt_writtenInExtChartAt
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} {e : E ≃L[𝕜] F}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hstrict : HasStrictFDerivAt (writtenInExtChartAt I J x f) (e : E →L[𝕜] F)
      (extChartAt I x x)) :
    IsLocalDiffeomorphAt I J n f x := by
  let eM := chartExtendOpenPartialHomeomorph I (chartAt H x)
  let eN := chartExtendOpenPartialHomeomorph J (chartAt G (f x))
  let g : E → F := writtenInExtChartAt I J x f
  let a : E := extChartAt I x x
  have hfx_at : ContMDiffAt I J n f x := hf.self_of_nhds
  have hcont_f : ContinuousAt f x := hfx_at.continuousAt
  -- Shrink to an open neighborhood of `x` where `f` is `C^n` and maps into `eN.source`.
  have hmem_M : {y | ContMDiffAt I J n f y ∧ y ∈ eM.source ∧ f y ∈ eN.source} ∈ 𝓝 x := by
    have h1 : eM.source ∈ 𝓝 x := eM.open_source.mem_nhds (mem_chart_source H x)
    have h2 : f ⁻¹' eN.source ∈ 𝓝 x :=
      hcont_f.preimage_mem_nhds (eN.open_source.mem_nhds (mem_chart_source G (f x)))
    exact Filter.inter_mem hf (Filter.inter_mem h1 h2)
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hmem_M
  -- Translate `U₀` to an open neighborhood of `a` in `E`.
  let V₀ : Set E := eM.target ∩ eM.symm ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := eM.isOpen_inter_preimage_symm hU₀_open
  have haV₀ : a ∈ V₀ := by
    refine ⟨?_, ?_⟩
    · rw [chartExtendOpenPartialHomeomorph_target]
      exact mem_extChartAt_target x
    · change (extChartAt I x).symm (extChartAt I x x) ∈ U₀
      rw [extChartAt_to_inv]
      exact hxU₀
  have hg_cd : ∀ᶠ v in 𝓝 a, ContDiffAt 𝕜 n g v := by
    refine Filter.eventually_of_mem (hV₀_open.mem_nhds haV₀) fun v hv => ?_
    have hyU₀ : eM.symm v ∈ U₀ := hv.2
    have ⟨hcd_y, hyM, hfyN⟩ := hU₀_sub hyU₀
    have hv_eq : eM (eM.symm v) = v := eM.right_inv hv.1
    have h1 := (contMDiffAt_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (f x))
      hyM hfyN).mp hcd_y |>.2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
    change ContDiffAt 𝕜 n g ((chartAt H x).extend I (eM.symm v)) at h1
    rwa [← chartExtendOpenPartialHomeomorph_apply, hv_eq] at h1
  -- Apply Banach IFT to `g` at `a`.
  obtain ⟨Φ₀, haΦ₀, hΦ₀_eq, _, hΦ₀_symm_cd⟩ :=
    exists_openPartialHomeomorph_contDiffOn_of_hasStrictFDerivAt hn hg_cd hstrict
  -- Restrict `Φ₀` to `V₀` (so `Φ.source ⊆ V₀ ⊆ eM.target`) and to `eN.target` on the codomain.
  let Φ₁ : OpenPartialHomeomorph E F := Φ₀.restrOpen V₀ hV₀_open
  let Φ : OpenPartialHomeomorph E F :=
    (Φ₁.symm.restrOpen eN.target eN.open_target).symm
  have haΦ₁ : a ∈ Φ₁.source := ⟨haΦ₀, haV₀⟩
  have hΦ₁a_mem : Φ₁ a ∈ eN.target := by
    have h1 : Φ₁ a = g a := hΦ₀_eq a haΦ₀
    rw [h1]
    change extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x x))) ∈ eN.target
    rw [extChartAt_to_inv, chartExtendOpenPartialHomeomorph_target]
    exact mem_extChartAt_target (f x)
  have haΦ : a ∈ Φ.source := by
    refine ⟨haΦ₁, ?_⟩
    simpa [Φ₁] using hΦ₁a_mem
  have hΦ_src_sub_V₀ : Φ.source ⊆ V₀ := fun v hv => hv.1.2
  have hΦ_src_sub_Φ₀ : Φ.source ⊆ Φ₀.source := fun v hv => hv.1.1
  have hΦ_tgt_sub_Φ₀ : Φ.target ⊆ Φ₀.target := fun w hw => hw.1.1
  have hΦ_tgt_sub_eN : Φ.target ⊆ eN.target := fun w hw => hw.2
  have hΦ_eq_g : ∀ v ∈ Φ.source, Φ v = g v := fun v hv => hΦ₀_eq v (hΦ_src_sub_Φ₀ hv)
  -- Conjugate `Φ` by `eM` and `eN` to obtain an `OpenPartialHomeomorph M N`.
  let Ψ : OpenPartialHomeomorph M N := (eM.trans Φ).trans eN.symm
  have hxΨ : x ∈ Ψ.source := by
    refine ⟨⟨mem_chart_source H x, haΦ⟩, ?_⟩
    exact hΦ_tgt_sub_eN (Φ.map_source haΦ)
  have hΨ_eq_f : EqOn f Ψ Ψ.source := by
    intro y hy
    have hyM : y ∈ eM.source := hy.1.1
    have heMy_Φ : eM y ∈ Φ.source := hy.1.2
    have hyeM_U₀ : y ∈ U₀ := by
      have := (hΦ_src_sub_V₀ heMy_Φ).2
      rwa [Set.mem_preimage, eM.left_inv hyM] at this
    have hfyN : f y ∈ eN.source := (hU₀_sub hyeM_U₀).2.2
    change f y = eN.symm (Φ (eM y))
    rw [hΦ_eq_g (eM y) heMy_Φ]
    change f y = (extChartAt J (f x)).symm (extChartAt J (f x) (f ((extChartAt I x).symm (eM y))))
    have hleft : (extChartAt I x).symm (eM y) = y := eM.left_inv hyM
    rw [hleft]
    exact (eN.left_inv hfyN).symm
  have hf_cd : CMDiff[Ψ.source] n f := by
    intro y hy
    have hyM : y ∈ eM.source := hy.1.1
    have heMy_Φ : eM y ∈ Φ.source := hy.1.2
    have hyU₀ : y ∈ U₀ := by
      have := (hΦ_src_sub_V₀ heMy_Φ).2
      rwa [Set.mem_preimage, eM.left_inv hyM] at this
    exact (hU₀_sub hyU₀).1.contMDiffWithinAt
  have hΨ_symm_cd : CMDiff[Ψ.target] n Ψ.symm := by
    intro z hz
    have hzN : z ∈ eN.source := hz.1
    have heNz_tgt : eN z ∈ Φ.target := hz.2.1
    have hsymm_in : Ψ.symm z ∈ eM.source := (Ψ.map_target hz).1.1
    have hcd_at : ContMDiffAt J I n Ψ.symm z := by
      rw [contMDiffAt_iff_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (f x)) (IsManifold.chart_mem_maximalAtlas x)
        hzN hsymm_in]
      refine ⟨Ψ.symm.continuousAt hz, ?_⟩
      rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
      have hcd_Φs : ContDiffAt 𝕜 n Φ₀.symm (eN z) :=
        hΦ₀_symm_cd.contDiffAt (Φ₀.open_target.mem_nhds (hΦ_tgt_sub_Φ₀ heNz_tgt))
      refine hcd_Φs.congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (Φ.open_target.mem_nhds heNz_tgt) fun w hw => ?_
      have hwN : w ∈ eN.target := hΦ_tgt_sub_eN hw
      have hΦsw_eM : Φ.symm w ∈ eM.target := (hΦ_src_sub_V₀ (Φ.map_target hw)).1
      change eM (eM.symm (Φ.symm (eN (eN.symm w)))) = Φ₀.symm w
      rw [eN.right_inv hwN, eM.right_inv hΦsw_eM]
      rfl
    exact hcd_at.contMDiffWithinAt
  -- Package directly as a `PartialDiffeomorph` whose `toFun` is `f` itself.
  let PD : PartialDiffeomorph I J M N n :=
    { toFun := f
      invFun := Ψ.symm
      source := Ψ.source
      target := Ψ.target
      map_source' := fun y hy => by rw [hΨ_eq_f hy]; exact Ψ.map_source hy
      map_target' := fun z hz => Ψ.map_target hz
      left_inv' := fun y hy => by rw [hΨ_eq_f hy]; exact Ψ.left_inv hy
      right_inv' := fun z hz => by
        rw [hΨ_eq_f (Ψ.map_target hz)]
        exact Ψ.right_inv hz
      open_source := Ψ.open_source
      open_target := Ψ.open_target
      contMDiffOn_toFun := hf_cd
      contMDiffOn_invFun := hΨ_symm_cd }
  exact PD.isLocalDiffeomorphAt I J n hxΨ

end ManifoldIFT

section RCLikeIFT

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- On boundaryless manifolds, `mfderiv I J f x` equals the ordinary Fréchet derivative of
`writtenInExtChartAt I J x f` at `extChartAt I x x`, conjugated by `tangentSpaceCastModel`. -/
lemma mfderiv_eq_fderiv_writtenInExtChartAt [I.Boundaryless] [J.Boundaryless]
    {f : M → N} {x : M} (hf : MDifferentiableAt I J f x) :
    mfderiv I J f x =
      ((tangentSpaceCastModel J (f x)).symm : F →L[𝕜] TangentSpace J (f x)) ∘L
        (fderiv 𝕜 (writtenInExtChartAt I J x f) (extChartAt I x x)) ∘L
        (tangentSpaceCastModel I x : TangentSpace I x →L[𝕜] E) := by
  have h1 : mfderiv I J f x =
      ((tangentSpaceCastModel J (f x)).symm : F →L[𝕜] TangentSpace J (f x)) ∘L
        (fderivWithin 𝕜 (writtenInExtChartAt I J x f) (range I) (extChartAt I x x)) ∘L
        (tangentSpaceCastModel I x : TangentSpace I x →L[𝕜] E) := by
    simp [mfderiv, hf]
  rw [h1, ModelWithCorners.range_eq_univ, fderivWithin_univ]

/-- **Manifold Inverse Function Theorem** (Lee, *Introduction to Smooth Manifolds*, Theorem 4.5):
if `f : M → N` is `C^n` (`n ≠ 0`) on a neighborhood of `x` between boundaryless Banach manifolds
over `ℝ` or `ℂ`, and `mfderiv I J f x` is invertible, then `f` is a `C^n` local diffeomorphism
at `x`. Works for all `n ≠ 0`, including `n = ∞` and `n = ω`. -/
theorem isLocalDiffeomorphAt_of_isInvertible_mfderiv
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hinv : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J n f x := by
  have hfx : ContMDiffAt I J n f x := hf.self_of_nhds
  have hdiff : MDifferentiableAt I J f x := hfx.mdifferentiableAt hn
  have hcd_g : ContDiffAt 𝕜 n (writtenInExtChartAt I J x f) (extChartAt I x x) := by
    have h := (contMDiffAt_iff.mp hfx).2
    rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  obtain ⟨e, he⟩ := hinv
  let eModel : E ≃L[𝕜] F :=
    (tangentSpaceCastModel I x).symm.trans (e.trans (tangentSpaceCastModel J (f x)))
  have heModel : (eModel : E →L[𝕜] F) =
      fderiv 𝕜 (writtenInExtChartAt I J x f) (extChartAt I x x) := by
    ext v
    have hcomp := congrArg (fun T : TangentSpace I x →L[𝕜] TangentSpace J (f x) =>
      tangentSpaceCastModel J (f x) (T ((tangentSpaceCastModel I x).symm v))) he
    rw [mfderiv_eq_fderiv_writtenInExtChartAt hdiff] at hcomp
    simpa [eModel] using hcomp
  have hstrict : HasStrictFDerivAt (writtenInExtChartAt I J x f) (eModel : E →L[𝕜] F)
      (extChartAt I x x) := by
    rw [heModel]
    exact hcd_g.hasStrictFDerivAt hn
  exact isLocalDiffeomorphAt_of_hasStrictFDerivAt_writtenInExtChartAt hn hf hstrict

/-- A local diffeomorphism at `x` is `C^n` at every point in a neighborhood of `x`. -/
lemma eventually_contMDiffAt_of_isLocalDiffeomorphAt
    {n : WithTop ℕ∞} {f : M → N} {x : M}
    (h : IsLocalDiffeomorphAt I J n f x) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y := by
  let U : Set M := h.localInverse.target ∩ f ⁻¹' h.localInverse.source
  have hU_mem : U ∈ 𝓝 x := Filter.inter_mem
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
    (h.contMDiffAt.continuousAt.preimage_mem_nhds
      (h.localInverse.open_source.mem_nhds h.localInverse_mem_source))
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_mem
  have hEq : EqOn f h.localInverse.symm V := by
    intro y hy
    have hy_tgt : y ∈ h.localInverse.target := (hVU hy).1
    have hfy_src : f y ∈ h.localInverse.source := (hVU hy).2
    have hleft : h.localInverse (f y) = y := h.localInverse_left_inv hy_tgt
    have h1 := h.localInverse.left_inv hfy_src
    change h.localInverse.symm (h.localInverse (f y)) = f y at h1
    rw [hleft] at h1
    exact h1.symm
  refine Filter.eventually_of_mem (hV_open.mem_nhds hxV) fun y hy => ?_
  have hcd_inv : ContMDiffAt I J n h.localInverse.symm y :=
    (h.localInverse.contMDiffOn_invFun y (hVU hy).1).contMDiffAt
      (h.localInverse.open_target.mem_nhds (hVU hy).1)
  exact hcd_inv.congr_of_eventuallyEq (Filter.eventually_of_mem (hV_open.mem_nhds hy) hEq)

/-- Equivalence characterizing `IsLocalDiffeomorphAt I J n f x` for all `n ≠ 0` (including
`n = ∞` and `n = ω`) on boundaryless Banach manifolds over `ℝ` or `ℂ`. -/
theorem isLocalDiffeomorphAt_iff_isInvertible_mfderiv
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M} :
    IsLocalDiffeomorphAt I J n f x ↔
      (∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) ∧ (mfderiv I J f x).IsInvertible :=
  ⟨fun h => ⟨eventually_contMDiffAt_of_isLocalDiffeomorphAt h, h.isInvertible_mfderiv hn⟩,
   fun ⟨hf, hinv⟩ => isLocalDiffeomorphAt_of_isInvertible_mfderiv hn hf hinv⟩

/-- Single-point `ContMDiffAt` version of the Manifold Inverse Function Theorem for `n ≠ 0` and
`n ≠ ∞` (e.g. any finite `C^k` with `k ≥ 1`, or real/complex analytic `n = ω`). -/
theorem isLocalDiffeomorphAt_of_contMDiffAt
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0) (hn_top : n ≠ ∞)
    {f : M → N} {x : M}
    (hf : ContMDiffAt I J n f x)
    (hinv : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J n f x := by
  have hev : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y := by
    have h := (contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin hn_top).mp hf
    simpa [ContMDiffAt] using h
  exact isLocalDiffeomorphAt_of_isInvertible_mfderiv hn hev hinv

/-- Single-point characterization of `IsLocalDiffeomorphAt I J n f x` for `n ≠ 0`, `n ≠ ∞`. -/
theorem isLocalDiffeomorphAt_iff_contMDiffAt
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0) (hn_top : n ≠ ∞)
    {f : M → N} {x : M} :
    IsLocalDiffeomorphAt I J n f x ↔
      ContMDiffAt I J n f x ∧ (mfderiv I J f x).IsInvertible := by
  rw [isLocalDiffeomorphAt_iff_isInvertible_mfderiv hn]
  refine ⟨fun ⟨h, hi⟩ => ⟨h.self_of_nhds, hi⟩, fun ⟨h, hi⟩ => ⟨?_, hi⟩⟩
  have h1 := (contMDiffWithinAt_iff_contMDiffWithinAt_nhdsWithin hn_top).mp h
  simpa [ContMDiffAt] using h1

/-- Global `C^n` map with invertible differential at `x` is a local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_contMDiff
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M}
    (hf : ContMDiff I J n f)
    (hinv : (mfderiv I J f x).IsInvertible) :
    IsLocalDiffeomorphAt I J n f x :=
  isLocalDiffeomorphAt_of_isInvertible_mfderiv hn (Filter.Eventually.of_forall fun y => hf y) hinv

/-- Global characterization: a map between boundaryless Banach manifolds is a `C^n` (`n ≠ 0`)
local diffeomorphism iff it is `C^n` and has invertible differential everywhere. -/
theorem isLocalDiffeomorph_iff_isInvertible_mfderiv
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} :
    IsLocalDiffeomorph I J n f ↔ ContMDiff I J n f ∧ ∀ x, (mfderiv I J f x).IsInvertible := by
  constructor
  · intro h
    exact ⟨h.contMDiff, fun x => (h x).isInvertible_mfderiv hn⟩
  · rintro ⟨hf, hinv⟩ x
    exact isLocalDiffeomorphAt_of_contMDiff hn hf (hinv x)

/-- Finite-dimensional Manifold Inverse Function Theorem: if `mfderiv I J f x` is bijective,
then `f` is a `C^n` local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hbij : Function.Bijective (mfderiv I J f x)) :
    IsLocalDiffeomorphAt I J n f x := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have hinv : (mfderiv I J f x).IsInvertible := by
    let eLin : TangentSpace I x ≃ₗ[𝕜] TangentSpace J (f x) :=
      LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap hbij
    exact ⟨eLin.toContinuousLinearEquiv, by ext v; rfl⟩
  exact isLocalDiffeomorphAt_of_isInvertible_mfderiv hn hf hinv

/-- Finite-dimensional global characterization of local diffeomorphisms via bijectivity of
`mfderiv`. -/
theorem isLocalDiffeomorph_iff_bijective_mfderiv
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} :
    IsLocalDiffeomorph I J n f ↔ ContMDiff I J n f ∧ ∀ x, Function.Bijective (mfderiv I J f x) := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  rw [isLocalDiffeomorph_iff_isInvertible_mfderiv hn]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  constructor
  · rintro ⟨e, he⟩
    rw [← he]
    exact e.bijective
  · intro hbij
    let eLin : TangentSpace I x ≃ₗ[𝕜] TangentSpace J (f x) :=
      LinearEquiv.ofBijective (mfderiv I J f x).toLinearMap hbij
    exact ⟨eLin.toContinuousLinearEquiv, by ext v; rfl⟩

/-- A bijective `C^n` (`n ≠ 0`) map between boundaryless Banach manifolds whose differential is
invertible everywhere is a `C^n` diffeomorphism. -/
def diffeomorphOfBijectiveOfIsInvertibleMFDeriv
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} (hf : ContMDiff I J n f)
    (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (hbij : Function.Bijective f) : M ≃ₘ^n⟮I, J⟯ N :=
  let e : M ≃ N := Equiv.ofBijective f hbij
  { toEquiv := e
    contMDiff_toFun := hf
    contMDiff_invFun := fun y => by
      have hfe : ∀ w : N, f (e.symm w) = w := fun w => e.apply_symm_apply w
      have hloc : IsLocalDiffeomorphAt I J n f (e.symm y) :=
        isLocalDiffeomorphAt_of_contMDiff hn hf (hinv (e.symm y))
      have hy_src : y ∈ hloc.localInverse.source := by
        have h := hloc.localInverse_mem_source
        rwa [hfe y] at h
      have hcd_inv : ContMDiffAt J I n hloc.localInverse y :=
        (hloc.contMDiffOn_localInverse y hy_src).contMDiffAt
          (hloc.localInverse_open_source.mem_nhds hy_src)
      refine hcd_inv.congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (hloc.localInverse_open_source.mem_nhds hy_src) fun z hz => ?_
      apply hbij.injective
      change f (e.symm z) = f (hloc.localInverse z)
      rw [hfe z, hloc.localInverse_right_inv hz] }

@[simp]
lemma diffeomorphOfBijectiveOfIsInvertibleMFDeriv_apply
    [CompleteSpace E] [I.Boundaryless] [J.Boundaryless]
    {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] (hn : n ≠ 0)
    {f : M → N} (hf : ContMDiff I J n f)
    (hinv : ∀ x, (mfderiv I J f x).IsInvertible)
    (hbij : Function.Bijective f) (x : M) :
    diffeomorphOfBijectiveOfIsInvertibleMFDeriv hn hf hinv hbij x = f x := rfl

end RCLikeIFT

end TruthMines.Core.Geometry.ConstantRank
