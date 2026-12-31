/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.ConstantRank.ConstantRank
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Dimension.Free

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
/-!
# Smooth Implicit Function Theorem and Regular / Constant-Rank Level Set Theorems

This file formalizes the Smooth Implicit Function Theorem on product manifolds and the
Constant-Rank and Regular Level Set Theorems (embedded submanifold structure on fibers),
following John M. Lee, *Introduction to Smooth Manifolds* (GTM 218, 2nd ed., Ch. 5:
Theorem 5.12 and Corollary 5.14).

## Main definitions and results

* `exists_implicit_contMDiffOn`: **Smooth Implicit Function Theorem on Product Manifolds** —
  for `C^n` (`n ≠ 0`) `f : M × N → P` between boundaryless Banach manifolds over `ℝ` or `ℂ` whose
  partial differential `mfderiv J K (fun y => f (x₀, y)) y₀` is invertible (with inverse `e.symm`),
  there exist open neighborhoods `U ∋ x₀`, `V ∋ y₀` and a `C^n` map `g : M → N` on `U` with
  `g x₀ = y₀`, `g '' U ⊆ V`, `f (x, y) = f (x₀, y₀) ↔ y = g x` on `U ×ˢ V`, and
  `mfderiv I J g x₀ = -(e.symm ∘L mfderiv I K (fun x => f (x, y₀)) x₀)`.
* `exists_implicit_contMDiffOn_of_bijective`: finite-dimensional version requiring only
  `Function.Bijective (mfderiv J K (fun y => f (x₀, y)) y₀)`.
* `constantRankLevelSetSliceChart`, `constantRankLevelSetChartedSpace`,
  `constantRankLevelSet_isManifold`, `constantRankLevelSet_isSmoothEmbedding`,
  `constantRankLevelSet_range_mfderiv_val`, and `constantRank_levelSet_theorem`:
  **Constant-Rank Level Set Theorem (Lee Thm. 5.12)** — for a `C^n` (`n ≠ 0`) map `f : M → N` of
  locally constant rank `r` near `S = f ⁻¹' {y}`, constructs the canonical slice-chart `C^n`
  manifold structure of dimension `dim M - r` on `S`, proves `Subtype.val : S → M` is a `C^n`
  smooth embedding (hence immersion and topological embedding), and identifies its tangent image
  at every `x : S` with `ker (mfderiv I J f x.1)`.
* `IsRegularValue`: predicate asserting that `mfderiv I J f x` is surjective at every
  `x ∈ f ⁻¹' {y}`.
* `regular_levelSet_theorem` and `regular_levelSet_isClosedEmbedding`:
  **Regular Level Set Theorem (Lee Cor. 5.14)** — every regular level set `f ⁻¹' {y}` is a
  (closed, when `N` is `T1` and `f` is continuous) embedded `C^n` submanifold of dimension
  `dim M - dim N` with tangent space `ker (mfderiv I J f x.1)`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, Graduate Texts in Mathematics 218,
  2nd edition, Springer (2013), Chapter 5 (Theorem 5.12 and Corollary 5.14).
-/

set_option autoImplicit false

open Topology Set Manifold Filter
open scoped ContDiff

@[expose] public section

namespace TruthMines.Core.Geometry.ConstantRank

section ImplicitFunctionTheorem

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {F : Type*} [TopologicalSpace F] {K : ModelWithCorners 𝕜 E'' F}
  {P : Type*} [TopologicalSpace P] [ChartedSpace F P]
  {n : ℕ∞ω}

/-- **Smooth Implicit Function Theorem on Product Manifolds**:
let `f : M × N → P` be `C^n` (`n ≠ 0`, including `∞` and `ω`) on a neighborhood of `(x₀, y₀)`
between boundaryless Banach manifolds over `ℝ` or `ℂ`, and suppose the partial differential
`mfderiv J K (fun y => f (x₀, y)) y₀` equals a continuous linear equivalence `e`.
Then there exist open neighborhoods `U` of `x₀` and `V` of `y₀`, and a map `g : M → N` that is
`C^n` on `U`, such that `g x₀ = y₀`, `g x ∈ V` for all `x ∈ U`,
`f (x, y) = f (x₀, y₀) ↔ y = g x` for all `x ∈ U` and `y ∈ V`, and
`mfderiv I J g x₀ = -(e.symm.toContinuousLinearMap ∘L mfderiv I K (fun x => f (x, y₀)) x₀)`. -/
theorem exists_implicit_contMDiffOn
    [CompleteSpace E] [CompleteSpace E'] [CompleteSpace E'']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] [IsManifold K n P]
    (hn : n ≠ 0) {f : M × N → P} {x₀ : M} {y₀ : N}
    (hf : ∀ᶠ p in 𝓝 (x₀, y₀), ContMDiffAt (I.prod J) K n f p)
    (e : TangentSpace J y₀ ≃L[𝕜] TangentSpace K (f (x₀, y₀)))
    (he : (e : TangentSpace J y₀ →L[𝕜] TangentSpace K (f (x₀, y₀))) =
      mfderiv J K (fun y => f (x₀, y)) y₀) :
    ∃ (U : Set M) (V : Set N) (g : M → N),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      ContMDiffOn I J n g U ∧
      g x₀ = y₀ ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = f (x₀, y₀) ↔ y = g x) ∧
      mfderiv I J g x₀ =
        -(e.symm.toContinuousLinearMap ∘L mfderiv I K (fun x => f (x, y₀)) x₀) := by
  let z₀ : P := f (x₀, y₀)
  let Φ : M × N → M × P := fun p => (p.1, f p)
  have hΦ_cd : ∀ᶠ p in 𝓝 (x₀, y₀), ContMDiffAt (I.prod J) (I.prod K) n Φ p :=
    hf.mono fun p hp => contMDiffAt_fst.prodMk hp
  have hf_md : MDifferentiableAt (I.prod J) K f (x₀, y₀) := hf.self_of_nhds.mdifferentiableAt hn
  let Dx : TangentSpace I x₀ →L[𝕜] TangentSpace K z₀ :=
    mfderiv I K (fun x => f (x, y₀)) x₀
  let Dy : TangentSpace J y₀ →L[𝕜] TangentSpace K z₀ :=
    mfderiv J K (fun y => f (x₀, y)) y₀
  have hDf_apply : ∀ (dx : TangentSpace I x₀) (dy : TangentSpace J y₀),
      mfderiv (I.prod J) K f (x₀, y₀) ((dx, dy) : TangentSpace (I.prod J) (x₀, y₀)) =
        Dx dx + Dy dy := by
    have hinl : HasMFDerivAt I (I.prod J) (fun x => (x, y₀)) x₀
        ((ContinuousLinearMap.id 𝕜 (TangentSpace I x₀)).prod
          (0 : TangentSpace I x₀ →L[𝕜] TangentSpace J y₀)) :=
      (hasMFDerivAt_id (I := I) x₀).prodMk (hasMFDerivAt_const y₀ x₀)
    have hinr : HasMFDerivAt J (I.prod J) (fun y => (x₀, y)) y₀
        ((0 : TangentSpace J y₀ →L[𝕜] TangentSpace I x₀).prod
          (ContinuousLinearMap.id 𝕜 (TangentSpace J y₀))) :=
      (hasMFDerivAt_const x₀ y₀).prodMk (hasMFDerivAt_id (I := J) y₀)
    have hDx_fd : HasMFDerivAt I K (fun x => f (x, y₀)) x₀
        ((mfderiv (I.prod J) K f (x₀, y₀)).comp
          ((ContinuousLinearMap.id 𝕜 (TangentSpace I x₀)).prod
            (0 : TangentSpace I x₀ →L[𝕜] TangentSpace J y₀))) :=
      hf_md.hasMFDerivAt.comp x₀ hinl
    have hDy_fd : HasMFDerivAt J K (fun y => f (x₀, y)) y₀
        ((mfderiv (I.prod J) K f (x₀, y₀)).comp
          ((0 : TangentSpace J y₀ →L[𝕜] TangentSpace I x₀).prod
            (ContinuousLinearMap.id 𝕜 (TangentSpace J y₀)))) :=
      hf_md.hasMFDerivAt.comp y₀ hinr
    have hDx_eq : Dx = (mfderiv (I.prod J) K f (x₀, y₀)).comp
        ((ContinuousLinearMap.id 𝕜 (TangentSpace I x₀)).prod
          (0 : TangentSpace I x₀ →L[𝕜] TangentSpace J y₀)) := hDx_fd.mfderiv
    have hDy_eq : Dy = (mfderiv (I.prod J) K f (x₀, y₀)).comp
        ((0 : TangentSpace J y₀ →L[𝕜] TangentSpace I x₀).prod
          (ContinuousLinearMap.id 𝕜 (TangentSpace J y₀))) := hDy_fd.mfderiv
    intro dx dy
    have hsplit : ((dx, dy) : TangentSpace I x₀ × TangentSpace J y₀) =
        (dx, (0 : TangentSpace J y₀)) + ((0 : TangentSpace I x₀), dy) := by
      ext <;> simp
    have hadd : mfderiv (I.prod J) K f (x₀, y₀)
        (((dx, (0 : TangentSpace J y₀)) + ((0 : TangentSpace I x₀), dy) :
          TangentSpace I x₀ × TangentSpace J y₀)) =
        mfderiv (I.prod J) K f (x₀, y₀) ((dx, (0 : TangentSpace J y₀)) : TangentSpace I x₀ × TangentSpace J y₀) +
        mfderiv (I.prod J) K f (x₀, y₀) (((0 : TangentSpace I x₀), dy) : TangentSpace I x₀ × TangentSpace J y₀) :=
      ContinuousLinearMap.map_add (mfderiv (I.prod J) K f (x₀, y₀))
        ((dx, (0 : TangentSpace J y₀)) : TangentSpace I x₀ × TangentSpace J y₀)
        (((0 : TangentSpace I x₀), dy) : TangentSpace I x₀ × TangentSpace J y₀)
    change mfderiv (I.prod J) K f (x₀, y₀) ((dx, dy) : TangentSpace I x₀ × TangentSpace J y₀) =
      Dx dx + Dy dy
    rw [hsplit, hadd, hDx_eq, hDy_eq]
    rfl
  have hDΦ_eq : HasMFDerivAt (I.prod J) (I.prod K) Φ (x₀, y₀)
      ((ContinuousLinearMap.fst 𝕜 (TangentSpace I x₀) (TangentSpace J y₀)).prod
        (mfderiv (I.prod J) K f (x₀, y₀))) :=
    (hasMFDerivAt_fst (I := I) (I' := J) (x := (x₀, y₀))).prodMk hf_md.hasMFDerivAt
  let blockEquivProd :
      (TangentSpace I x₀ × TangentSpace J y₀) ≃L[𝕜] (TangentSpace I x₀ × TangentSpace K z₀) :=
    { toFun := fun p => (p.1, Dx p.1 + e p.2)
      invFun := fun q => (q.1, e.symm (q.2 - Dx q.1))
      map_add' := fun p q => by
        apply Prod.ext
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel
      map_smul' := fun c p => by
        apply Prod.ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add]
      left_inv := fun ⟨dx, dy⟩ => by
        apply Prod.ext
        · rfl
        · dsimp only
          rw [add_sub_cancel_left, e.symm_apply_apply]
      right_inv := fun ⟨dx, dz⟩ => by
        apply Prod.ext
        · rfl
        · dsimp only
          rw [e.apply_symm_apply, add_sub_cancel]
      continuous_toFun := continuous_fst.prodMk
        ((Dx.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (e.symm.continuous.comp (continuous_snd.sub (Dx.continuous.comp continuous_fst))) }
  let blockEquiv :
      TangentSpace (I.prod J) (x₀, y₀) ≃L[𝕜] TangentSpace (I.prod K) (Φ (x₀, y₀)) :=
    blockEquivProd
  have hΦ_inv : (mfderiv (I.prod J) (I.prod K) Φ (x₀, y₀)).IsInvertible := by
    refine ⟨blockEquiv, ?_⟩
    rw [hDΦ_eq.mfderiv]
    apply ContinuousLinearMap.ext
    rintro ⟨dx, dy⟩
    apply Prod.ext
    · rfl
    · change Dx dx + e dy = mfderiv (I.prod J) K f (x₀, y₀) (dx, dy)
      rw [hDf_apply dx dy]
      have he_dy : e dy = Dy dy :=
        congrArg (fun T : TangentSpace J y₀ →L[𝕜] TangentSpace K z₀ => T dy) he
      rw [he_dy]
  have hΦ_loc : IsLocalDiffeomorphAt (I.prod J) (I.prod K) n Φ (x₀, y₀) :=
    isLocalDiffeomorphAt_of_isInvertible_mfderiv hn hΦ_cd hΦ_inv
  let ψ := hΦ_loc.localInverse
  have hxy_tgt : (x₀, y₀) ∈ ψ.target := hΦ_loc.localInverse_mem_target
  have hxz_src : (x₀, z₀) ∈ ψ.source := hΦ_loc.localInverse_mem_source
  have hψ_open_tgt : IsOpen ψ.target := ψ.open_target
  have hψ_open_src : IsOpen ψ.source := hΦ_loc.localInverse_open_source
  have hψ_at : ψ (x₀, z₀) = (x₀, y₀) := hΦ_loc.localInverse_left_inv hxy_tgt
  obtain ⟨U₁', hU₁'_nhds, V', hV'_nhds, hUV_sub⟩ :=
    mem_nhds_prod_iff.mp (hψ_open_tgt.mem_nhds hxy_tgt)
  obtain ⟨U₁, hU₁_sub, hU₁_open, hx₀U₁⟩ := mem_nhds_iff.mp hU₁'_nhds
  obtain ⟨V, hV_sub, hV_open, hy₀V⟩ := mem_nhds_iff.mp hV'_nhds
  have hU₁V_tgt : U₁ ×ˢ V ⊆ ψ.target := (Set.prod_mono hU₁_sub hV_sub).trans hUV_sub
  have hU_nhds : {x : M | x ∈ U₁ ∧ (x, z₀) ∈ ψ.source ∧ ψ (x, z₀) ∈ U₁ ×ˢ V} ∈ 𝓝 x₀ := by
    have h1 : U₁ ∈ 𝓝 x₀ := hU₁_open.mem_nhds hx₀U₁
    have hpair : ContinuousAt (fun x : M => (x, z₀)) x₀ := continuousAt_id.prodMk continuousAt_const
    have h2 : {x : M | (x, z₀) ∈ ψ.source} ∈ 𝓝 x₀ :=
      hpair.preimage_mem_nhds (hψ_open_src.mem_nhds hxz_src)
    have h3 : {x : M | ψ (x, z₀) ∈ U₁ ×ˢ V} ∈ 𝓝 x₀ := by
      have hψ_cont : ContinuousAt ψ (x₀, z₀) :=
        hΦ_loc.contMDiffOn_localInverse.continuousOn.continuousAt (hψ_open_src.mem_nhds hxz_src)
      have hcomp : ContinuousAt (fun x : M => ψ (x, z₀)) x₀ :=
        ContinuousAt.comp (g := ψ) (f := fun x : M => (x, z₀)) hψ_cont hpair
      exact hcomp.preimage_mem_nhds
        ((hU₁_open.prod hV_open).mem_nhds (by rw [hψ_at]; exact ⟨hx₀U₁, hy₀V⟩))
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.mp hU_nhds
  let g : M → N := fun x => (ψ (x, z₀)).2
  have hg_cd : ContMDiffOn I J n g U := by
    have hpair : ContMDiffOn I (I.prod K) n (fun x : M => (x, z₀)) U :=
      contMDiffOn_id.prodMk contMDiffOn_const
    have hcomp : ContMDiffOn I (I.prod J) n (fun x : M => ψ (x, z₀)) U :=
      hΦ_loc.contMDiffOn_localInverse.comp hpair (fun x hx => (hU_sub hx).2.1)
    exact contMDiff_snd.comp_contMDiffOn hcomp
  have hg_x₀ : g x₀ = y₀ := by
    change (ψ (x₀, z₀)).2 = y₀
    rw [hψ_at]
  have hg_in_V : ∀ x ∈ U, g x ∈ V := fun x hx => (hU_sub hx).2.2.2
  have hψ_fst : ∀ x ∈ U, (ψ (x, z₀)).1 = x := fun x hx => by
    have hright : Φ (ψ (x, z₀)) = (x, z₀) := hΦ_loc.localInverse_right_inv (hU_sub hx).2.1
    exact congrArg Prod.fst hright
  have hg_sol : ∀ x ∈ U, f (x, g x) = z₀ := fun x hx => by
    have hright : Φ (ψ (x, z₀)) = (x, z₀) := hΦ_loc.localInverse_right_inv (hU_sub hx).2.1
    have hpair : ψ (x, z₀) = (x, g x) := Prod.ext (hψ_fst x hx) rfl
    rw [hpair] at hright
    exact congrArg Prod.snd hright
  have hg_iff : ∀ x ∈ U, ∀ y ∈ V, f (x, y) = z₀ ↔ y = g x := by
    intro x hx y hy
    constructor
    · intro hfy
      have hmem : (x, y) ∈ ψ.target := hU₁V_tgt ⟨(hU_sub hx).1, hy⟩
      have hleft : ψ (Φ (x, y)) = (x, y) := hΦ_loc.localInverse_left_inv hmem
      have hΦxy : Φ (x, y) = (x, z₀) := Prod.ext rfl hfy
      rw [hΦxy] at hleft
      exact (congrArg Prod.snd hleft).symm
    · rintro rfl
      exact hg_sol x hx
  have hg_mfderiv : mfderiv I J g x₀ = -(e.symm.toContinuousLinearMap ∘L Dx) := by
    have hg_md : MDifferentiableAt I J g x₀ :=
      (hg_cd.contMDiffAt (hU_open.mem_nhds hx₀U)).mdifferentiableAt hn
    have hpair_fd : HasMFDerivAt I (I.prod J) (fun x => (x, g x)) x₀
        ((ContinuousLinearMap.id 𝕜 (TangentSpace I x₀)).prod (mfderiv I J g x₀)) :=
      (hasMFDerivAt_id (I := I) x₀).prodMk hg_md.hasMFDerivAt
    have hcomp_fd : HasMFDerivAt I K (fun x => f (x, g x)) x₀
        ((mfderiv (I.prod J) K f (x₀, y₀)).comp
          ((ContinuousLinearMap.id 𝕜 (TangentSpace I x₀)).prod (mfderiv I J g x₀))) := by
      have hf_at : HasMFDerivAt (I.prod J) K f (x₀, g x₀) (mfderiv (I.prod J) K f (x₀, y₀)) := by
        rw [hg_x₀]
        exact hf_md.hasMFDerivAt
      exact hf_at.comp x₀ hpair_fd
    have hconst_md : mfderiv I K (fun x => f (x, g x)) x₀ = 0 := by
      have hev : (fun x => f (x, g x)) =ᶠ[𝓝 x₀] (fun _ => z₀) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hx₀U) hg_sol
      rw [hev.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    apply ContinuousLinearMap.ext
    intro dx
    have hzero : mfderiv (I.prod J) K f (x₀, y₀)
        ((dx, mfderiv I J g x₀ dx) : TangentSpace (I.prod J) (x₀, y₀)) = 0 := by
      have h1 := congrArg (fun T : TangentSpace I x₀ →L[𝕜] TangentSpace K (f (x₀, g x₀)) => T dx)
        (hcomp_fd.mfderiv.symm.trans hconst_md)
      exact h1
    rw [hDf_apply dx (mfderiv I J g x₀ dx)] at hzero
    have he_val : e (mfderiv I J g x₀ dx) = -Dx dx := by
      have he_eq : e (mfderiv I J g x₀ dx) = Dy (mfderiv I J g x₀ dx) :=
        congrArg (fun T : TangentSpace J y₀ →L[𝕜] TangentSpace K z₀ => T (mfderiv I J g x₀ dx)) he
      rw [he_eq]
      exact eq_neg_of_add_eq_zero_right hzero
    exact (e.symm_apply_apply (mfderiv I J g x₀ dx)).symm.trans
      ((congrArg e.symm he_val).trans (map_neg e.symm (Dx dx)))
  exact ⟨U, V, g, hU_open, hx₀U, hV_open, hy₀V, hg_cd, hg_x₀, hg_in_V, hg_iff, hg_mfderiv⟩

/-- Finite-dimensional **Smooth Implicit Function Theorem on Product Manifolds**:
when `M, N, P` are finite-dimensional boundaryless `C^n` (`n ≠ 0`) manifolds over `ℝ` or `ℂ`,
bijectivity of the partial differential `mfderiv J K (fun y => f (x₀, y)) y₀` suffices to obtain
the local `C^n` implicit function `g : M → N`. -/
theorem exists_implicit_contMDiffOn_of_bijective
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E'] [FiniteDimensional 𝕜 E'']
    [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] [IsManifold K n P]
    (hn : n ≠ 0) {f : M × N → P} {x₀ : M} {y₀ : N}
    (hf : ∀ᶠ p in 𝓝 (x₀, y₀), ContMDiffAt (I.prod J) K n f p)
    (hbij : Function.Bijective (mfderiv J K (fun y => f (x₀, y)) y₀)) :
    ∃ (U : Set M) (V : Set N) (g : M → N),
      IsOpen U ∧ x₀ ∈ U ∧ IsOpen V ∧ y₀ ∈ V ∧
      ContMDiffOn I J n g U ∧
      g x₀ = y₀ ∧
      (∀ x ∈ U, g x ∈ V) ∧
      (∀ x ∈ U, ∀ y ∈ V, f (x, y) = f (x₀, y₀) ↔ y = g x) := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have : CompleteSpace E' := FiniteDimensional.complete 𝕜 E'
  have : CompleteSpace E'' := FiniteDimensional.complete 𝕜 E''
  let e₁ : TangentSpace J y₀ ≃L[𝕜] E' := tangentSpaceCastModel J y₀
  let e₂ : TangentSpace K (f (x₀, y₀)) ≃L[𝕜] E'' := tangentSpaceCastModel K (f (x₀, y₀))
  let L : E' →L[𝕜] E'' := e₂.toContinuousLinearMap ∘L
    (mfderiv J K (fun y => f (x₀, y)) y₀) ∘L e₁.symm.toContinuousLinearMap
  have hL_bij : Function.Bijective L.toLinearMap :=
    (e₂.bijective.comp hbij).comp e₁.symm.bijective
  let eL : E' ≃L[𝕜] E'' := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  let e : TangentSpace J y₀ ≃L[𝕜] TangentSpace K (f (x₀, y₀)) := e₁.trans (eL.trans e₂.symm)
  have he : (e : TangentSpace J y₀ →L[𝕜] TangentSpace K (f (x₀, y₀))) =
      mfderiv J K (fun y => f (x₀, y)) y₀ := by
    apply ContinuousLinearMap.ext
    intro v
    change e₂.symm (e₂ (mfderiv J K (fun y => f (x₀, y)) y₀ (e₁.symm (e₁ v)))) = _
    simp
  obtain ⟨U, V, g, hU, hx₀, hV, hy₀, hcd, hgx₀, hgin, hiff, _⟩ :=
    exists_implicit_contMDiffOn hn hf e he
  exact ⟨U, V, g, hU, hx₀, hV, hy₀, hcd, hgx₀, hgin, hiff⟩

end ImplicitFunctionTheorem

section LevelSetSubmanifold

open scoped Classical

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E'' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- Choose a continuous linear equivalence `C.V ≃L[𝕜] (Fin (finrank 𝕜 E - r) → 𝕜)` for the kernel
summand `C.V` of `ConstantRankCharts`. -/
noncomputable def constantRankKernelEquiv
    {f : M → N} {x : M} {r : ℕ} (C : ConstantRankCharts I J n f x r) :
    C.V ≃L[𝕜] (Fin (Module.finrank 𝕜 E - r) → 𝕜) := by
  have hdimV : Module.finrank 𝕜 C.V = Module.finrank 𝕜 E - r := by
    have h1 := C.eE.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, C.finrank_U] at h1
    omega
  exact (Module.finBasisOfFinrankEq 𝕜 C.V hdimV).equivFun.toContinuousLinearEquiv

/-- Slice chart on the level set `↥(f ⁻¹' {y})` around `x : ↥(f ⁻¹' {y})` induced by a
`ConstantRankCharts` witness `C` at `x.1`, taking values in `Fin (finrank 𝕜 E - r) → 𝕜`. -/
noncomputable def constantRankLevelSetSliceChart
    [I.Boundaryless] [J.Boundaryless]
    {f : M → N} {y : N} {r : ℕ} (x : ↥(f ⁻¹' {y}))
    (C : ConstantRankCharts I J n f x.1 r) :
    OpenPartialHomeomorph ↥(f ⁻¹' {y}) (Fin (Module.finrank 𝕜 E - r) → 𝕜) :=
  let σ : C.V ≃L[𝕜] (Fin (Module.finrank 𝕜 E - r) → 𝕜) := constantRankKernelEquiv C
  let u₀ : C.U := (C.eE (C.domChart.extend I x.1)).1
  have hx_tgt : C.domChart.extend I x.1 ∈ (C.domChart.extend I).target :=
    (C.domChart.extend I).map_source (by
      rw [OpenPartialHomeomorph.extend_source]; exact C.mem_domChart_source)
  have hu₀_mem : u₀ ∈ C.Ω_U := by
    have hbox : C.eE (C.domChart.extend I x.1) ∈ C.Ω_U ×ˢ C.Ω_V := by
      rwa [C.domChart_target_eq] at hx_tgt
    exact hbox.1
  let invM : (Fin (Module.finrank 𝕜 E - r) → 𝕜) → M :=
    fun w => (C.domChart.extend I).symm (C.eE.symm (u₀, σ.symm w))
  have hinv_mem : ∀ w ∈ σ.symm ⁻¹' C.Ω_V, invM w ∈ f ⁻¹' {y} := fun w hw => by
    have hz_tgt : C.eE.symm (u₀, σ.symm w) ∈ (C.domChart.extend I).target := by
      rw [C.domChart_target_eq, Set.mem_preimage, C.eE.apply_symm_apply]
      exact ⟨hu₀_mem, hw⟩
    have hq_src : invM w ∈ C.domChart.source := by
      have h := (C.domChart.extend I).map_target hz_tgt
      rwa [OpenPartialHomeomorph.extend_source] at h
    have hq_coord : C.domChart.extend I (invM w) = C.eE.symm (u₀, σ.symm w) :=
      (C.domChart.extend I).right_inv hz_tgt
    have hfq : f (invM w) = f x.1 := by
      rw [C.eq_iff_fst_eq hq_src C.mem_domChart_source, hq_coord, C.eE.apply_symm_apply]
    change f (invM w) = y
    exact hfq.trans x.2
  { toFun := fun p => σ (C.eE (C.domChart.extend I p.1)).2
    invFun := fun w => if hw : w ∈ σ.symm ⁻¹' C.Ω_V then ⟨invM w, hinv_mem w hw⟩ else x
    source := (Subtype.val : ↥(f ⁻¹' {y}) → M) ⁻¹' C.domChart.source
    target := σ.symm ⁻¹' C.Ω_V
    map_source' := fun p hp => by
      have hz_tgt : C.domChart.extend I p.1 ∈ (C.domChart.extend I).target :=
        (C.domChart.extend I).map_source (by
          rw [OpenPartialHomeomorph.extend_source]; exact hp)
      have hbox : C.eE (C.domChart.extend I p.1) ∈ C.Ω_U ×ˢ C.Ω_V := by
        rwa [C.domChart_target_eq] at hz_tgt
      change σ.symm (σ (C.eE (C.domChart.extend I p.1)).2) ∈ C.Ω_V
      rw [σ.symm_apply_apply]
      exact hbox.2
    map_target' := fun w hw => by
      change (if hw' : w ∈ σ.symm ⁻¹' C.Ω_V then ⟨invM w, hinv_mem w hw'⟩ else x).1 ∈
        C.domChart.source
      rw [dite_eq_left_of_eq_true (eq_true hw)]
      have hz_tgt : C.eE.symm (u₀, σ.symm w) ∈ (C.domChart.extend I).target := by
        rw [C.domChart_target_eq, Set.mem_preimage, C.eE.apply_symm_apply]
        exact ⟨hu₀_mem, hw⟩
      have h := (C.domChart.extend I).map_target hz_tgt
      rwa [OpenPartialHomeomorph.extend_source] at h
    left_inv' := fun p hp => by
      have hms : σ (C.eE (C.domChart.extend I p.1)).2 ∈ σ.symm ⁻¹' C.Ω_V := by
        have hz_tgt : C.domChart.extend I p.1 ∈ (C.domChart.extend I).target :=
          (C.domChart.extend I).map_source (by
            rw [OpenPartialHomeomorph.extend_source]; exact hp)
        have hbox : C.eE (C.domChart.extend I p.1) ∈ C.Ω_U ×ˢ C.Ω_V := by
          rwa [C.domChart_target_eq] at hz_tgt
        change σ.symm (σ (C.eE (C.domChart.extend I p.1)).2) ∈ C.Ω_V
        rw [σ.symm_apply_apply]
        exact hbox.2
      rw [dite_eq_left_of_eq_true (eq_true hms)]
      apply Subtype.ext
      change (C.domChart.extend I).symm
        (C.eE.symm (u₀, σ.symm (σ (C.eE (C.domChart.extend I p.1)).2))) = p.1
      rw [σ.symm_apply_apply]
      have hfst : (C.eE (C.domChart.extend I p.1)).1 = u₀ :=
        (C.eq_iff_fst_eq hp C.mem_domChart_source).mp (p.2.trans x.2.symm)
      have hpair : (u₀, (C.eE (C.domChart.extend I p.1)).2) = C.eE (C.domChart.extend I p.1) :=
        Prod.ext hfst.symm rfl
      rw [hpair, C.eE.symm_apply_apply]
      exact (C.domChart.extend I).left_inv (by
        rw [OpenPartialHomeomorph.extend_source]; exact hp)
    right_inv' := fun w hw => by
      rw [dite_eq_left_of_eq_true (eq_true hw)]
      have hz_tgt : C.eE.symm (u₀, σ.symm w) ∈ (C.domChart.extend I).target := by
        rw [C.domChart_target_eq, Set.mem_preimage, C.eE.apply_symm_apply]
        exact ⟨hu₀_mem, hw⟩
      have hcoord : C.domChart.extend I (invM w) = C.eE.symm (u₀, σ.symm w) :=
        (C.domChart.extend I).right_inv hz_tgt
      change σ (C.eE (C.domChart.extend I (invM w))).2 = w
      rw [hcoord, C.eE.apply_symm_apply, σ.apply_symm_apply]
    open_source := C.domChart.open_source.preimage continuous_subtype_val
    open_target := C.isOpen_Ω_V.preimage σ.symm.continuous
    continuousOn_toFun := by
      have h1 : ContinuousOn (C.domChart.extend I) C.domChart.source :=
        (chartExtendOpenPartialHomeomorph I C.domChart).continuousOn
      have h2 : ContinuousOn (fun p : ↥(f ⁻¹' {y}) => C.domChart.extend I p.1)
          ((Subtype.val : ↥(f ⁻¹' {y}) → M) ⁻¹' C.domChart.source) :=
        h1.comp continuous_subtype_val.continuousOn (fun _ hp => hp)
      exact (σ.continuous.comp (continuous_snd.comp C.eE.continuous)).comp_continuousOn h2
    continuousOn_invFun := by
      have hcont_invM : ContinuousOn invM (σ.symm ⁻¹' C.Ω_V) := by
        have h1 : ContinuousOn (C.domChart.extend I).symm (C.domChart.extend I).target := by
          have := (chartExtendOpenPartialHomeomorph I C.domChart).symm.continuousOn
          rwa [OpenPartialHomeomorph.symm_source, chartExtendOpenPartialHomeomorph_target] at this
        have h2 : Continuous (fun w => C.eE.symm (u₀, σ.symm w)) :=
          C.eE.symm.continuous.comp (continuous_const.prodMk σ.symm.continuous)
        refine h1.comp h2.continuousOn fun w hw => ?_
        rw [C.domChart_target_eq, Set.mem_preimage, C.eE.apply_symm_apply]
        exact ⟨hu₀_mem, hw⟩
      rw [continuousOn_iff_continuous_domRestrict]
      have hval : Continuous (fun w : ↥(σ.symm ⁻¹' C.Ω_V) =>
          ((if hw : w.1 ∈ σ.symm ⁻¹' C.Ω_V then ⟨invM w.1, hinv_mem w.1 hw⟩ else x) :
            ↥(f ⁻¹' {y})).1) := by
        have heq : (fun w : ↥(σ.symm ⁻¹' C.Ω_V) =>
            ((if hw : w.1 ∈ σ.symm ⁻¹' C.Ω_V then ⟨invM w.1, hinv_mem w.1 hw⟩ else x) :
              ↥(f ⁻¹' {y})).1) = (σ.symm ⁻¹' C.Ω_V).domRestrict invM := by
          funext w
          change (if hw : w.1 ∈ σ.symm ⁻¹' C.Ω_V then ⟨invM w.1, hinv_mem w.1 hw⟩ else x).1 =
            invM w.1
          rw [dite_eq_left_of_eq_true (eq_true w.2)]
        rw [heq]
        exact continuousOn_iff_continuous_domRestrict.mp hcont_invM
      exact hval.subtype_mk _ }

private lemma constantRankLevelSetSliceChart_symm_val
    [I.Boundaryless] [J.Boundaryless]
    {f : M → N} {y : N} {r : ℕ} (x : ↥(f ⁻¹' {y}))
    (C : ConstantRankCharts I J n f x.1 r)
    {w : Fin (Module.finrank 𝕜 E - r) → 𝕜}
    (hw : w ∈ (constantRankLevelSetSliceChart x C).target) :
    ((constantRankLevelSetSliceChart x C).symm w).1 =
      (C.domChart.extend I).symm
        (C.eE.symm ((C.eE (C.domChart.extend I x.1)).1, (constantRankKernelEquiv C).symm w)) := by
  change (if hw' : w ∈ (constantRankKernelEquiv C).symm ⁻¹' C.Ω_V then _ else x).1 = _
  have hw' : w ∈ (constantRankKernelEquiv C).symm ⁻¹' C.Ω_V := hw
  rw [dite_eq_left_of_eq_true (eq_true hw')]

private lemma constantRankLevelSetSliceChart_apply
    [I.Boundaryless] [J.Boundaryless]
    {f : M → N} {y : N} {r : ℕ} (x : ↥(f ⁻¹' {y}))
    (C : ConstantRankCharts I J n f x.1 r) (p : ↥(f ⁻¹' {y})) :
    constantRankLevelSetSliceChart x C p =
      constantRankKernelEquiv C (C.eE (C.domChart.extend I p.1)).2 := rfl

/-- Canonical slice-chart `ChartedSpace (Fin (finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y})` on a
constant-rank level set. -/
@[instance_reducible]
noncomputable def constantRankLevelSetChartedSpace
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y}) :=
  let ch : ↥(f ⁻¹' {y}) → OpenPartialHomeomorph ↥(f ⁻¹' {y}) (Fin (Module.finrank 𝕜 E - r) → 𝕜) :=
    fun x => constantRankLevelSetSliceChart x (constantRankCharts hn (hf x.1 x.2) (hrank x.1 x.2))
  { atlas := Set.range ch
    chartAt := ch
    mem_chart_source := fun x =>
      (constantRankCharts hn (hf x.1 x.2) (hrank x.1 x.2)).mem_domChart_source
    chart_mem_atlas := fun x => ⟨x, rfl⟩ }

/-- Smooth transition compatibility: the slice-chart atlas `constantRankLevelSetChartedSpace`
makes `↥(f ⁻¹' {y})` into a `C^n` manifold of dimension `finrank 𝕜 E - r`. -/
theorem constantRankLevelSet_isManifold
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    letI := constantRankLevelSetChartedSpace hn hf hrank
    IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) := by
  let _ : ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y}) :=
    constantRankLevelSetChartedSpace hn hf hrank
  refine isManifold_of_contDiffOn 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) ?_
  rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
  let C₁ := constantRankCharts hn (hf x₁.1 x₁.2) (hrank x₁.1 x₁.2)
  let C₂ := constantRankCharts hn (hf x₂.1 x₂.2) (hrank x₂.1 x₂.2)
  let e₁ := constantRankLevelSetSliceChart x₁ C₁
  let e₂ := constantRankLevelSetSliceChart x₂ C₂
  let u₁ : C₁.U := (C₁.eE (C₁.domChart.extend I x₁.1)).1
  let σ₁ := constantRankKernelEquiv C₁
  let σ₂ := constantRankKernelEquiv C₂
  let aff : (Fin (Module.finrank 𝕜 E - r) → 𝕜) → E :=
    fun w => C₁.eE.symm (u₁, σ₁.symm w)
  let proj : E → (Fin (Module.finrank 𝕜 E - r) → 𝕜) :=
    fun z => σ₂ (C₂.eE z).2
  have haff_cd : ContDiff 𝕜 n aff :=
    C₁.eE.symm.contDiff.comp (contDiff_const.prodMk σ₁.symm.contDiff)
  have hproj_cd : ContDiff 𝕜 n proj :=
    σ₂.contDiff.comp (contDiff_snd.comp C₂.eE.contDiff)
  have htrans_M : C₁.domChart.symm ≫ₕ C₂.domChart ∈ contDiffGroupoid n I :=
    IsManifold.compatible_of_mem_maximalAtlas C₁.domChart_mem_maximalAtlas
      C₂.domChart_mem_maximalAtlas
  have htrans_cd : ContDiffOn 𝕜 n
      (I ∘ (C₁.domChart.symm ≫ₕ C₂.domChart) ∘ I.symm)
      (I.symm ⁻¹' (C₁.domChart.symm ≫ₕ C₂.domChart).source ∩ Set.range I) :=
    htrans_M.1
  rw [ModelWithCorners.range_eq_univ, Set.inter_univ] at htrans_cd
  intro w hw
  have hw_src : w ∈ (e₁.symm ≫ₕ e₂).source := hw.1
  have hw_e₁ : w ∈ e₁.target := hw_src.1
  have hsymm_e₂ : e₁.symm w ∈ e₂.source := hw_src.2
  have haff_in : aff w ∈ I.symm ⁻¹' (C₁.domChart.symm ≫ₕ C₂.domChart).source := by
    have hz_tgt : aff w ∈ (C₁.domChart.extend I).target := by
      have hx₁_tgt : C₁.domChart.extend I x₁.1 ∈ (C₁.domChart.extend I).target :=
        (C₁.domChart.extend I).map_source (by
          rw [OpenPartialHomeomorph.extend_source]; exact C₁.mem_domChart_source)
      have hu₁ : u₁ ∈ C₁.Ω_U := (by rwa [C₁.domChart_target_eq] at hx₁_tgt : _ ∈ C₁.Ω_U ×ˢ C₁.Ω_V).1
      rw [C₁.domChart_target_eq, Set.mem_preimage, C₁.eE.apply_symm_apply]
      exact ⟨hu₁, hw_e₁⟩
    have h1 : I.symm (aff w) ∈ C₁.domChart.target := by
      have := hz_tgt
      rw [OpenPartialHomeomorph.extend_target] at this
      exact this.1
    have h2 : C₁.domChart.symm (I.symm (aff w)) ∈ C₂.domChart.source := by
      have hval := constantRankLevelSetSliceChart_symm_val x₁ C₁ hw_e₁
      have hmem : (e₁.symm w).1 ∈ C₂.domChart.source := hsymm_e₂
      rw [hval] at hmem
      exact hmem
    exact ⟨h1, h2⟩
  have hopen_src : IsOpen (e₁.symm ≫ₕ e₂).source := (e₁.symm ≫ₕ e₂).open_source
  have hopen_M : IsOpen (I.symm ⁻¹' (C₁.domChart.symm ≫ₕ C₂.domChart).source) :=
    (C₁.domChart.symm ≫ₕ C₂.domChart).open_source.preimage I.continuous_symm
  have hcd_at : ContDiffAt 𝕜 n
      (proj ∘ (I ∘ (C₁.domChart.symm ≫ₕ C₂.domChart) ∘ I.symm) ∘ aff) w := by
    have hmid : ContDiffAt 𝕜 n (I ∘ (C₁.domChart.symm ≫ₕ C₂.domChart) ∘ I.symm) (aff w) :=
      htrans_cd.contDiffAt (hopen_M.mem_nhds haff_in)
    exact (hproj_cd.contDiffAt.comp (aff w) hmid).comp w haff_cd.contDiffAt
  have hev : (e₁.symm ≫ₕ e₂ : (Fin (Module.finrank 𝕜 E - r) → 𝕜) → (Fin (Module.finrank 𝕜 E - r) → 𝕜)) =ᶠ[𝓝 w]
      (proj ∘ (I ∘ (C₁.domChart.symm ≫ₕ C₂.domChart) ∘ I.symm) ∘ aff) := by
    refine Filter.eventually_of_mem (hopen_src.mem_nhds hw_src) fun w' hw' => ?_
    change e₂ (e₁.symm w') = proj (I (C₂.domChart (C₁.domChart.symm (I.symm (aff w')))))
    rw [constantRankLevelSetSliceChart_apply, constantRankLevelSetSliceChart_symm_val x₁ C₁ hw'.1]
    rfl
  exact (hcd_at.congr_of_eventuallyEq hev).contDiffWithinAt

/-- The inclusion `Subtype.val : ↥(f ⁻¹' {y}) → M` is `C^n` with respect to the slice-chart
manifold structure on `↥(f ⁻¹' {y})`. -/
theorem constantRankLevelSet_contMDiff_val
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    letI := constantRankLevelSetChartedSpace hn hf hrank
    ContMDiff 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I n
      (Subtype.val : ↥(f ⁻¹' {y}) → M) := by
  let _ : ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y}) :=
    constantRankLevelSetChartedSpace hn hf hrank
  have : IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) :=
    constantRankLevelSet_isManifold hn hf hrank
  intro x
  let C := constantRankCharts hn (hf x.1 x.2) (hrank x.1 x.2)
  let eS := constantRankLevelSetSliceChart x C
  have hx_eS : x ∈ eS.source := C.mem_domChart_source
  have hS_atlas : eS ∈ IsManifold.maximalAtlas 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n
      ↥(f ⁻¹' {y}) := IsManifold.chart_mem_maximalAtlas x
  rw [contMDiffAt_iff_of_mem_maximalAtlas hS_atlas C.domChart_mem_maximalAtlas hx_eS
    C.mem_domChart_source]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  let u₀ : C.U := (C.eE (C.domChart.extend I x.1)).1
  let σ := constantRankKernelEquiv C
  let aff : (Fin (Module.finrank 𝕜 E - r) → 𝕜) → E := fun w => C.eE.symm (u₀, σ.symm w)
  have haff_cd : ContDiffAt 𝕜 n aff (eS x) :=
    (C.eE.symm.contDiff.comp (contDiff_const.prodMk σ.symm.contDiff)).contDiffAt
  have hev : (C.domChart.extend I ∘ Subtype.val ∘ (eS.extend 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜)).symm)
      =ᶠ[𝓝 (eS x)] aff := by
    refine Filter.eventually_of_mem (eS.open_target.mem_nhds (eS.map_source hx_eS)) fun w hw => ?_
    change C.domChart.extend I (eS.symm w).1 = aff w
    rw [constantRankLevelSetSliceChart_symm_val x C hw]
    have hx_tgt : C.domChart.extend I x.1 ∈ (C.domChart.extend I).target :=
      (C.domChart.extend I).map_source (by
        rw [OpenPartialHomeomorph.extend_source]; exact C.mem_domChart_source)
    have hu₀ : u₀ ∈ C.Ω_U := (by rwa [C.domChart_target_eq] at hx_tgt : _ ∈ C.Ω_U ×ˢ C.Ω_V).1
    have haff_tgt : aff w ∈ (C.domChart.extend I).target := by
      rw [C.domChart_target_eq, Set.mem_preimage, C.eE.apply_symm_apply]
      exact ⟨hu₀, hw⟩
    exact (C.domChart.extend I).right_inv haff_tgt
  exact haff_cd.congr_of_eventuallyEq hev

/-- At every point `x : ↥(f ⁻¹' {y})`, the differential of `Subtype.val : ↥(f ⁻¹' {y}) → M` is
injective. -/
theorem constantRankLevelSet_injective_mfderiv_val
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    letI := constantRankLevelSetChartedSpace hn hf hrank
    ∀ x : ↥(f ⁻¹' {y}),
      Function.Injective
        (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I (Subtype.val : ↥(f ⁻¹' {y}) → M) x) := by
  let _ : ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y}) :=
    constantRankLevelSetChartedSpace hn hf hrank
  have : IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) :=
    constantRankLevelSet_isManifold hn hf hrank
  have hval_cd : ContMDiff 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I n
      (Subtype.val : ↥(f ⁻¹' {y}) → M) := constantRankLevelSet_contMDiff_val hn hf hrank
  intro x
  let C := constantRankCharts hn (hf x.1 x.2) (hrank x.1 x.2)
  let eS := constantRankLevelSetSliceChart x C
  have hx_eS : x ∈ eS.source := C.mem_domChart_source
  let u₀ : C.U := (C.eE (C.domChart.extend I x.1)).1
  let σ := constantRankKernelEquiv C
  let aff : (Fin (Module.finrank 𝕜 E - r) → 𝕜) → E := fun w => C.eE.symm (u₀, σ.symm w)
  have h1n : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have : IsManifold I 1 M := IsManifold.of_le h1n
  have : IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 1 ↥(f ⁻¹' {y}) :=
    IsManifold.of_le h1n
  have hdom1 : C.domChart ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le h1n C.domChart_mem_maximalAtlas
  have heS1 : eS ∈ IsManifold.maximalAtlas 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 1 ↥(f ⁻¹' {y}) :=
    IsManifold.chart_mem_maximalAtlas x
  obtain ⟨eCod, heCod⟩ := isInvertible_mfderiv_extend hdom1 C.mem_domChart_source
  obtain ⟨eDom, heDom⟩ := isInvertible_mfderiv_extend heS1 hx_eS
  have hcod_md : MDifferentiableAt I 𝓘(𝕜, E) (C.domChart.extend I) x.1 :=
    C.domChart.mdifferentiableAt_extend hdom1 C.mem_domChart_source
  have hval_md : MDifferentiableAt 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
      (Subtype.val : ↥(f ⁻¹' {y}) → M) x := (hval_cd x).mdifferentiableAt hn
  let eS' := eS.extend 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜)
  have heS_md : MDifferentiableAt 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜)
      𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) eS' x :=
    eS.mdifferentiableAt_extend heS1 hx_eS
  have haff_md : MDifferentiableAt 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 𝓘(𝕜, E) aff (eS' x) :=
    (((C.eE.symm.contDiff (n := 1)).comp
      (contDiff_const.prodMk σ.symm.contDiff)).differentiable one_ne_zero (eS' x)).mdifferentiableAt
  have hev : ((C.domChart.extend I) ∘ (Subtype.val : ↥(f ⁻¹' {y}) → M)) =ᶠ[𝓝 x] (aff ∘ eS') := by
    refine Filter.eventually_of_mem (eS.open_source.mem_nhds hx_eS) fun p hp => ?_
    change C.domChart.extend I p.1 = C.eE.symm (u₀, σ.symm (eS p))
    rw [constantRankLevelSetSliceChart_apply, σ.symm_apply_apply]
    have hfst : (C.eE (C.domChart.extend I p.1)).1 = u₀ :=
      (C.eq_iff_fst_eq hp C.mem_domChart_source).mp (p.2.trans x.2.symm)
    have hpair : (u₀, (C.eE (C.domChart.extend I p.1)).2) = C.eE (C.domChart.extend I p.1) :=
      Prod.ext hfst.symm rfl
    rw [hpair, C.eE.symm_apply_apply]
  have hcomp_eq :
      (mfderiv I 𝓘(𝕜, E) (C.domChart.extend I) x.1) ∘L
        (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I (Subtype.val : ↥(f ⁻¹' {y}) → M) x) =
      (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 𝓘(𝕜, E) aff (eS' x)) ∘L
        (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜)
          𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) eS' x) := by
    rw [← mfderiv_comp x hcod_md hval_md, ← mfderiv_comp x haff_md heS_md]
    exact hev.mfderiv_eq
  have haff_fd : HasFDerivAt aff
      (C.eE.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr 𝕜 C.U C.V ∘L
        σ.symm.toContinuousLinearMap) (eS' x) := by
    have hpair : HasFDerivAt (fun w => (u₀, σ.symm w))
        (ContinuousLinearMap.inr 𝕜 C.U C.V ∘L σ.symm.toContinuousLinearMap) (eS' x) := by
      have h := (hasFDerivAt_const (𝕜 := 𝕜) u₀ (eS' x)).prodMk σ.symm.hasFDerivAt
      have heq : (0 : (Fin (Module.finrank 𝕜 E - r) → 𝕜) →L[𝕜] C.U).prod
          σ.symm.toContinuousLinearMap =
          ContinuousLinearMap.inr 𝕜 C.U C.V ∘L σ.symm.toContinuousLinearMap := by
        apply ContinuousLinearMap.ext; intro w; rfl
      rwa [heq] at h
    have hcomp := C.eE.symm.hasFDerivAt.comp (eS' x) hpair
    simpa [aff, Function.comp_def, ContinuousLinearMap.comp_assoc] using hcomp
  have haff_inj : Function.Injective (fderiv 𝕜 aff (eS' x)) := by
    rw [haff_fd.fderiv]
    intro w₁ w₂ hw
    have h1 : ((0 : C.U), σ.symm w₁) = ((0 : C.U), σ.symm w₂) := C.eE.symm.injective hw
    exact σ.symm.injective (congrArg Prod.snd h1)
  have haff_md_inj : Function.Injective
      (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 𝓘(𝕜, E) aff (eS' x)) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (aff (eS' x))).symm.injective.comp
      (haff_inj.comp (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (eS' x)).injective)
  intro v₁ v₂ hv
  have h1 : eCod (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
      (Subtype.val : ↥(f ⁻¹' {y}) → M) x v₁) =
      eCod (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
      (Subtype.val : ↥(f ⁻¹' {y}) → M) x v₂) := congrArg eCod hv
  have heval : ∀ v, eCod (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
      (Subtype.val : ↥(f ⁻¹' {y}) → M) x v) =
      mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 𝓘(𝕜, E) aff (eS' x) (eDom v) := fun v => by
    have h := congrArg (fun T : _ →L[𝕜] _ => T v) hcomp_eq
    change (mfderiv I 𝓘(𝕜, E) (C.domChart.extend I) x.1)
        (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
          (Subtype.val : ↥(f ⁻¹' {y}) → M) x v) =
      (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 𝓘(𝕜, E) aff (eS' x))
        ((mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜)
          𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) eS' x) v) at h
    rw [← heCod, ← heDom] at h
    exact h
  have h2 : mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 𝓘(𝕜, E) aff (eS' x) (eDom v₁) =
      mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) 𝓘(𝕜, E) aff (eS' x) (eDom v₂) :=
    (heval v₁).symm.trans (h1.trans (heval v₂))
  exact eDom.injective (haff_md_inj h2)

/-- The inclusion `Subtype.val : ↥(f ⁻¹' {y}) → M` of a constant-rank level set is a `C^n`
smooth embedding (`Manifold.IsSmoothEmbedding`). -/
theorem constantRankLevelSet_isSmoothEmbedding
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    letI := constantRankLevelSetChartedSpace hn hf hrank
    Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I n
      (Subtype.val : ↥(f ⁻¹' {y}) → M) := by
  let _ : ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y}) :=
    constantRankLevelSetChartedSpace hn hf hrank
  have : IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) :=
    constantRankLevelSet_isManifold hn hf hrank
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  rw [isImmersion_iff_injective_mfderiv hn]
  exact ⟨constantRankLevelSet_contMDiff_val hn hf hrank,
    constantRankLevelSet_injective_mfderiv_val hn hf hrank⟩

/-- **Tangent space of a constant-rank level set**: at every point `x : ↥(f ⁻¹' {y})`, the image of
`mfderiv Subtype.val x` inside `TangentSpace I x.1` equals `LinearMap.ker (mfderiv I J f x.1)`. -/
theorem constantRankLevelSet_range_mfderiv_val
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    letI := constantRankLevelSetChartedSpace hn hf hrank
    ∀ x : ↥(f ⁻¹' {y}),
      LinearMap.range
        (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
          (Subtype.val : ↥(f ⁻¹' {y}) → M) x).toLinearMap =
      LinearMap.ker (mfderiv I J f x.1).toLinearMap := by
  let _ : ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y}) :=
    constantRankLevelSetChartedSpace hn hf hrank
  have : IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) :=
    constantRankLevelSet_isManifold hn hf hrank
  have hval_cd := constantRankLevelSet_contMDiff_val hn hf hrank
  have hval_inj := constantRankLevelSet_injective_mfderiv_val hn hf hrank
  intro x
  have hle : LinearMap.range
      (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
        (Subtype.val : ↥(f ⁻¹' {y}) → M) x).toLinearMap ≤
      LinearMap.ker (mfderiv I J f x.1).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    have hf_md : MDifferentiableAt I J f x.1 := (hf x.1 x.2).self_of_nhds.mdifferentiableAt hn
    have hval_md : MDifferentiableAt 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
        (Subtype.val : ↥(f ⁻¹' {y}) → M) x := (hval_cd x).mdifferentiableAt hn
    have hconst : (f ∘ (Subtype.val : ↥(f ⁻¹' {y}) → M)) = fun _ => y := funext fun p => p.2
    have hcomp := mfderiv_comp x hf_md hval_md
    rw [hconst, mfderiv_const] at hcomp
    have hzero := congrArg (fun T : _ →L[𝕜] _ => T v) hcomp.symm
    exact hzero
  have hfin_lhs : Module.finrank 𝕜
      (LinearMap.range
        (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
          (Subtype.val : ↥(f ⁻¹' {y}) → M) x).toLinearMap) =
      Module.finrank 𝕜 E - r := by
    rw [LinearMap.finrank_range_of_inj (hval_inj x)]
    rw [(tangentSpaceCastModel 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) x).toLinearEquiv.finrank_eq]
    simp
  have hfin_rhs : Module.finrank 𝕜 (LinearMap.ker (mfderiv I J f x.1).toLinearMap) =
      Module.finrank 𝕜 E - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv I J f x.1).toLinearMap
    have hrx : Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x.1).toLinearMap) = r :=
      (hrank x.1 x.2).self_of_nhds
    have hdimT : Module.finrank 𝕜 (TangentSpace I x.1) = Module.finrank 𝕜 E :=
      (tangentSpaceCastModel I x.1).toLinearEquiv.finrank_eq
    rw [hrx, hdimT] at hrn
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_lhs.trans hfin_rhs.symm)

/-- **Constant-Rank Level Set Theorem (Lee, *Introduction to Smooth Manifolds*, Thm. 5.12)**:
if `f : M → N` is `C^n` (`n ≠ 0`) with locally constant rank `r` on a neighborhood of the fiber
`S = f ⁻¹' {y}`, then `S` carries a `C^n` manifold structure modeled on
`Fin (finrank 𝕜 E - r) → 𝕜` such that `Subtype.val : S → M` is a `C^n` smooth embedding whose
differential at every `x : S` has image `LinearMap.ker (mfderiv I J f x.1)`. -/
theorem constantRank_levelSet_theorem
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    ∃ (cs : ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y})),
      letI := cs
      IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) ∧
      Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I n
        (Subtype.val : ↥(f ⁻¹' {y}) → M) ∧
      ∀ x : ↥(f ⁻¹' {y}),
        LinearMap.range
          (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
            (Subtype.val : ↥(f ⁻¹' {y}) → M) x).toLinearMap =
        LinearMap.ker (mfderiv I J f x.1).toLinearMap :=
  ⟨constantRankLevelSetChartedSpace hn hf hrank,
    constantRankLevelSet_isManifold hn hf hrank,
    constantRankLevelSet_isSmoothEmbedding hn hf hrank,
    constantRankLevelSet_range_mfderiv_val hn hf hrank⟩

/-- Global `ContMDiff` version of the **Constant-Rank Level Set Theorem (Lee, *Introduction to
Smooth Manifolds*, Thm. 5.12)** on a `T1` codomain: the level set `f ⁻¹' {y}` is a **closed**
embedded `C^n` submanifold of dimension `dim M - r` (so `Subtype.val` is both a `C^n` smooth
embedding and a closed topological embedding). -/
theorem constantRank_levelSet_isClosedEmbedding
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N] [T1Space N]
    (hn : n ≠ 0) {f : M → N} {y : N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = r) :
    IsClosed (f ⁻¹' {y}) ∧
    Topology.IsClosedEmbedding (Subtype.val : ↥(f ⁻¹' {y}) → M) ∧
    ∃ (cs : ChartedSpace (Fin (Module.finrank 𝕜 E - r) → 𝕜) ↥(f ⁻¹' {y})),
      letI := cs
      IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) n ↥(f ⁻¹' {y}) ∧
      Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I n
        (Subtype.val : ↥(f ⁻¹' {y}) → M) ∧
      ∀ x : ↥(f ⁻¹' {y}),
        LinearMap.range
          (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - r) → 𝕜) I
            (Subtype.val : ↥(f ⁻¹' {y}) → M) x).toLinearMap =
        LinearMap.ker (mfderiv I J f x.1).toLinearMap := by
  have hclosed : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf.continuous
  exact ⟨hclosed, hclosed.isClosedEmbedding_subtypeVal,
    constantRank_levelSet_theorem hn (fun x _ => Filter.Eventually.of_forall fun p => hf p) hrank⟩

/-- A point `y : N` is a **regular value** of `f : M → N` if `mfderiv I J f x` is surjective at
every point `x ∈ f ⁻¹' {y}`. (Compare the Euclidean-space specialization
`TruthMines.Core.Topology.BrouwerDegree.IsRegularValue`.) -/
def IsRegularValue (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E'' G)
    (f : M → N) (y : N) : Prop :=
  ∀ x ∈ f ⁻¹' {y}, Function.Surjective (mfderiv I J f x)

/-- Near every point of a regular level set `f ⁻¹' {y}` of a `C^n` (`n ≠ 0`) map `f : M → N`,
the differential `mfderiv I J f` has constant rank equal to `Module.finrank 𝕜 E''`. -/
theorem eventually_finrank_range_eq_of_isRegularValue
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hreg : IsRegularValue I J f y) :
    ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f p).toLinearMap) = Module.finrank 𝕜 E'' := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  intro x hx
  have hsub : Manifold.IsSubmersionAt I J n f x :=
    (isSubmersionAt_iff_surjective_mfderiv hn).mpr ⟨hf x hx, hreg x hx⟩
  have hev_sub : ∀ᶠ p in 𝓝 x, Manifold.IsSubmersionAt I J n f p :=
    (isOpen_isSubmersionAt (I := I) (J := J) (n := n) (f := f)).mem_nhds hsub
  refine hev_sub.mono fun p hp => ?_
  have hsurj : Function.Surjective (mfderiv I J f p) :=
    (isSubmersionAt_iff_surjective_mfderiv hn).mp hp |>.2
  have htop : LinearMap.range (mfderiv I J f p).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [htop, finrank_top]
  exact (tangentSpaceCastModel J (f p)).toLinearEquiv.finrank_eq

/-- **Regular Level Set Theorem (Lee, *Introduction to Smooth Manifolds*, Cor. 5.14)**:
if `y : N` is a regular value of a `C^n` (`n ≠ 0`) map `f : M → N` between finite-dimensional
boundaryless manifolds over `ℝ` or `ℂ`, then `f ⁻¹' {y}` carries a `C^n` manifold structure
modeled on `Fin (finrank 𝕜 E - finrank 𝕜 E'') → 𝕜` such that `Subtype.val : ↥(f ⁻¹' {y}) → M` is
a `C^n` smooth embedding whose differential at every `x : ↥(f ⁻¹' {y})` has image
`LinearMap.ker (mfderiv I J f x.1)`. -/
theorem regular_levelSet_theorem
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {y : N}
    (hf : ∀ x ∈ f ⁻¹' {y}, ∀ᶠ p in 𝓝 x, ContMDiffAt I J n f p)
    (hreg : IsRegularValue I J f y) :
    ∃ (cs : ChartedSpace (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) ↥(f ⁻¹' {y})),
      letI := cs
      IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) n ↥(f ⁻¹' {y}) ∧
      Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) I n
        (Subtype.val : ↥(f ⁻¹' {y}) → M) ∧
      ∀ x : ↥(f ⁻¹' {y}),
        LinearMap.range
          (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) I
            (Subtype.val : ↥(f ⁻¹' {y}) → M) x).toLinearMap =
        LinearMap.ker (mfderiv I J f x.1).toLinearMap :=
  constantRank_levelSet_theorem hn hf (eventually_finrank_range_eq_of_isRegularValue hn hf hreg)

/-- Global `ContMDiff` version of the **Regular Level Set Theorem (Lee Cor. 5.14)** on a `T1`
codomain: the regular level set `f ⁻¹' {y}` is a **closed** embedded `C^n` submanifold of
dimension `dim M - dim N` (so `Subtype.val` is both a `C^n` smooth embedding and a closed
topological embedding). -/
theorem regular_levelSet_isClosedEmbedding
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N] [T1Space N]
    (hn : n ≠ 0) {f : M → N} {y : N}
    (hf : ContMDiff I J n f) (hreg : IsRegularValue I J f y) :
    IsClosed (f ⁻¹' {y}) ∧
    Topology.IsClosedEmbedding (Subtype.val : ↥(f ⁻¹' {y}) → M) ∧
    ∃ (cs : ChartedSpace (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) ↥(f ⁻¹' {y})),
      letI := cs
      IsManifold 𝓘(𝕜, Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) n ↥(f ⁻¹' {y}) ∧
      Manifold.IsSmoothEmbedding 𝓘(𝕜, Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) I n
        (Subtype.val : ↥(f ⁻¹' {y}) → M) ∧
      ∀ x : ↥(f ⁻¹' {y}),
        LinearMap.range
          (mfderiv 𝓘(𝕜, Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜) I
            (Subtype.val : ↥(f ⁻¹' {y}) → M) x).toLinearMap =
        LinearMap.ker (mfderiv I J f x.1).toLinearMap := by
  have hclosed : IsClosed (f ⁻¹' {y}) := isClosed_singleton.preimage hf.continuous
  exact ⟨hclosed, hclosed.isClosedEmbedding_subtypeVal,
    regular_levelSet_theorem hn (fun x _ => Filter.Eventually.of_forall fun p => hf p) hreg⟩

end LevelSetSubmanifold

end TruthMines.Core.Geometry.ConstantRank
