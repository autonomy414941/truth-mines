/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.ConstantRank.SubmersionImmersion
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Baire.Lemmas

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
/-!
# Constant-Rank Theorem and Global Rank Theorem on Smooth Manifolds

This file formalizes the Constant-Rank Theorem (Rank Theorem) and the Global Rank Theorem for
`C^n` (`n ≠ 0`, including `n = ∞` and `n = ω`) boundaryless finite-dimensional manifolds over
`ℝ` or `ℂ`, following John M. Lee, *Introduction to Smooth Manifolds* (GTM 218, 2nd ed., Ch. 4:
Theorems 4.12 and 4.14).

## Main definitions and results

* `LinearRankSplit`: for any continuous linear map `L : E →L[𝕜] E''` between finite-dimensional
  normed spaces, decomposes `E ≃L[𝕜] U × V` and `E'' ≃L[𝕜] U × W` with `finrank 𝕜 U = rank L`
  so that `L` corresponds to `(u, v) ↦ (u, 0)`.
* `ConstantRankCharts`: structured witness for the Rank Theorem around a point `x`, giving
  smooth charts `domChart` around `x` and `codChart` around `f x`, linear splittings
  `E ≃L[𝕜] U × V` and `E'' ≃L[𝕜] U × W` with `finrank 𝕜 U = r`, product target
  `Ω_U ×ˢ Ω_V`, and the canonical normal form `(u, v) ↦ (u, 0)`.
* `constantRankCharts`: **Rank Theorem / Constant-Rank Theorem (Lee Thm. 4.12)** — constructs
  `ConstantRankCharts` whenever `f` is `C^n` (`n ≠ 0`) near `x` and `mfderiv I J f` has
  constant rank `r` on a neighborhood of `x`.
* `rank_theorem`: existential form of the Rank Theorem.
* `ConstantRankCharts.eq_iff_fst_eq`: slice characterization `f p = f q ↔ u(p) = u(q)` on
  `domChart.source`.
* `isImmersion_of_injective_of_constantRank`: **Global Rank Theorem, part (b) (Lee Thm. 4.14)** —
  an injective `C^n` constant-rank map is a `C^n` immersion.
* `isSubmersionAt_of_surjective_of_constantRank`: **Global Rank Theorem, part (a) (Lee Thm. 4.14)** —
  a surjective `C^n` constant-rank map from a second-countable manifold to a `T2` manifold is a
  `C^n` submersion at every point (proved via the Baire Category Theorem).
* `diffeomorphOfBijectiveOfConstantRank`: **Global Rank Theorem, part (c) (Lee Thm. 4.14)** —
  a bijective `C^n` constant-rank map (under second-countability and `T2`, or equal dimensions)
  is a `C^n` diffeomorphism `M ≃ₘ^n⟮I, J⟯ N`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, Graduate Texts in Mathematics 218,
  2nd edition, Springer (2013), Chapter 4 (Theorems 4.12 and 4.14).
-/

set_option autoImplicit false

open Topology Set Manifold Filter
open scoped ContDiff

@[expose] public section

namespace TruthMines.Core.Geometry.ConstantRank

section LinearSplit

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']

/-- A linear rank splitting of a continuous linear map `L : E →L[𝕜] E''` between
finite-dimensional normed spaces into `E ≃L[𝕜] U × V` and `E'' ≃L[𝕜] U × W` where `L` takes the
canonical projection-inclusion form `(u, v) ↦ (u, 0)` and `finrank 𝕜 U = rank L`. -/
structure LinearRankSplit (L : E →L[𝕜] E'') where
  /-- The image summand `U ⊆ E''`. -/
  U : Submodule 𝕜 E''
  /-- The kernel summand `V ⊆ E`. -/
  V : Submodule 𝕜 E
  /-- The cokernel complement `W ⊆ E''`. -/
  W : Submodule 𝕜 E''
  /-- Domain splitting `E ≃L[𝕜] U × V`. -/
  eE : E ≃L[𝕜] (U × V)
  /-- Codomain splitting `E'' ≃L[𝕜] U × W`. -/
  eF : E'' ≃L[𝕜] (U × W)
  /-- `U` has dimension equal to the rank of `L`. -/
  finrank_U : Module.finrank 𝕜 U = Module.finrank 𝕜 (LinearMap.range L.toLinearMap)
  /-- In the split coordinates, `L` is `(u, v) ↦ (u, 0)`. -/
  apply_eq : ∀ p : U × V, eF (L (eE.symm p)) = (p.1, 0)

/-- Construct a `LinearRankSplit` for any continuous linear map `L : E →L[𝕜] E''` between
finite-dimensional normed spaces over a complete nontrivially normed field. -/
noncomputable def linearRankSplit (L : E →L[𝕜] E'') : LinearRankSplit L := by
  let V : Submodule 𝕜 E := LinearMap.ker L.toLinearMap
  let U : Submodule 𝕜 E'' := LinearMap.range L.toLinearMap
  let hU'ex := Submodule.exists_isCompl V
  let U' : Submodule 𝕜 E := hU'ex.choose
  have hVU' : IsCompl U' V := hU'ex.choose_spec.symm
  let hWex := Submodule.exists_isCompl U
  let W : Submodule 𝕜 E'' := hWex.choose
  have hUW : IsCompl U W := hWex.choose_spec
  let L₀ : U' →ₗ[𝕜] U :=
    LinearMap.codRestrict U (L.toLinearMap.domRestrict U') fun u' => ⟨u'.1, rfl⟩
  have hL₀_bij : Function.Bijective L₀ := by
    constructor
    · intro a b hab
      have hsub : L (a.1 - b.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val hab
      have hmemV : a.1 - b.1 ∈ V := hsub
      have hmemU' : a.1 - b.1 ∈ U' := U'.sub_mem a.2 b.2
      have hzero : a.1 - b.1 = 0 := by
        have hbot : a.1 - b.1 ∈ U' ⊓ V := ⟨hmemU', hmemV⟩
        rwa [hVU'.inf_eq_bot, Submodule.mem_bot] at hbot
      exact Subtype.ext (sub_eq_zero.mp hzero)
    · rintro ⟨y, ⟨x, rfl⟩⟩
      let eProd := Submodule.prodEquivOfIsCompl U' V hVU'
      let p := eProd.symm x
      have hx : (p.1 : E) + (p.2 : E) = x := eProd.apply_symm_apply x
      refine ⟨p.1, Subtype.ext ?_⟩
      change L p.1.1 = L x
      have hp2 : L p.2.1 = 0 := p.2.2
      rw [← hx, map_add, hp2, add_zero]
  let eU : U' ≃ₗ[𝕜] U := LinearEquiv.ofBijective L₀ hL₀_bij
  let eE_lin : E ≃ₗ[𝕜] (U × V) :=
    (Submodule.prodEquivOfIsCompl U' V hVU').symm.trans (eU.prodCongr (LinearEquiv.refl 𝕜 V))
  let eF_lin : E'' ≃ₗ[𝕜] (U × W) := (Submodule.prodEquivOfIsCompl U W hUW).symm
  let eE : E ≃L[𝕜] (U × V) := eE_lin.toContinuousLinearEquiv
  let eF : E'' ≃L[𝕜] (U × W) := eF_lin.toContinuousLinearEquiv
  refine ⟨U, V, W, eE, eF, rfl, ?_⟩
  rintro ⟨u, v⟩
  have heE_symm : eE.symm (u, v) = (eU.symm u : E) + (v : E) := by
    change Submodule.prodEquivOfIsCompl U' V hVU' (eU.symm u, v) = _
    rfl
  have hLv : L v.1 = 0 := v.2
  have hLu : L (eU.symm u : E) = u.1 := by
    have := congrArg Subtype.val (eU.apply_symm_apply u)
    exact this
  have hLval : L (eE.symm (u, v)) = (u : E'') + ((0 : W) : E'') := by
    rw [heE_symm, map_add, hLu, hLv]
    simp
  change eF_lin (L (eE.symm (u, v))) = (u, 0)
  apply eF_lin.symm.injective
  rw [eF_lin.symm_apply_apply]
  change L (eE.symm (u, v)) = (u : E'') + ((0 : W) : E'')
  exact hLval

omit [CompleteSpace 𝕜] in
lemma LinearRankSplit.finrank_add_finrank_domain {L : E →L[𝕜] E''} (S : LinearRankSplit L) :
    Module.finrank 𝕜 S.U + Module.finrank 𝕜 S.V = Module.finrank 𝕜 E := by
  have h1 := S.eE.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h1
  exact h1.symm

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
lemma LinearRankSplit.finrank_add_finrank_codomain {L : E →L[𝕜] E''} (S : LinearRankSplit L) :
    Module.finrank 𝕜 S.U + Module.finrank 𝕜 S.W = Module.finrank 𝕜 E'' := by
  have h1 := S.eF.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h1
  exact h1.symm

end LinearSplit

section EuclideanConstantRank

variable {𝕜 : Type*} [RCLike 𝕜]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U] [FiniteDimensional 𝕜 U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]
  {n : ℕ∞ω}

/-- Helper lemma: if `Φ : OpenPartialHomeomorph X Y` is `C^n` (`n ≠ 0`) together with its inverse,
then `fderiv 𝕜 Φ.symm q` is bijective at every `q ∈ Φ.target`. -/
private lemma bijective_fderiv_symm_of_contDiffOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hn : n ≠ 0) (Φ : OpenPartialHomeomorph X Y)
    (hΦ : ContDiffOn 𝕜 n Φ Φ.source) (hΦ_symm : ContDiffOn 𝕜 n Φ.symm Φ.target)
    {q : Y} (hq : q ∈ Φ.target) :
    Function.Bijective (fderiv 𝕜 Φ.symm q) := by
  have hp : Φ.symm q ∈ Φ.source := Φ.map_target hq
  have hd_symm : DifferentiableAt 𝕜 Φ.symm q :=
    (hΦ_symm.contDiffAt (Φ.open_target.mem_nhds hq)).differentiableAt hn
  have hd_to : DifferentiableAt 𝕜 Φ (Φ.symm q) :=
    (hΦ.contDiffAt (Φ.open_source.mem_nhds hp)).differentiableAt hn
  have hcomp1 : (fderiv 𝕜 Φ (Φ.symm q)).comp (fderiv 𝕜 Φ.symm q) =
      ContinuousLinearMap.id 𝕜 Y := by
    have h1 := (hd_to.hasFDerivAt.comp q hd_symm.hasFDerivAt)
    have heq : (Φ ∘ Φ.symm) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (Φ.open_target.mem_nhds hq) fun y hy => Φ.right_inv hy
    have h2 : HasFDerivAt (Φ ∘ Φ.symm) (ContinuousLinearMap.id 𝕜 Y) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq heq
    exact h1.unique h2
  have hcomp2 : (fderiv 𝕜 Φ.symm q).comp (fderiv 𝕜 Φ (Φ.symm q)) =
      ContinuousLinearMap.id 𝕜 X := by
    have hd_symm' : HasFDerivAt Φ.symm (fderiv 𝕜 Φ.symm q) (Φ (Φ.symm q)) := by
      simpa [Φ.right_inv hq] using hd_symm.hasFDerivAt
    have h1 := hd_symm'.comp (Φ.symm q) hd_to.hasFDerivAt
    have heq : (Φ.symm ∘ Φ) =ᶠ[𝓝 (Φ.symm q)] id :=
      Filter.eventually_of_mem (Φ.open_source.mem_nhds hp) fun x hx => Φ.left_inv hx
    have h2 : HasFDerivAt (Φ.symm ∘ Φ) (ContinuousLinearMap.id 𝕜 X) (Φ.symm q) :=
      (hasFDerivAt_id (Φ.symm q)).congr_of_eventuallyEq heq
    exact h1.unique h2
  exact ⟨Function.LeftInverse.injective (fun y => by
      have := congrArg (fun T : Y →L[𝕜] Y => T y) hcomp1
      simpa using this),
    Function.RightInverse.surjective (fun x => by
      have := congrArg (fun T : X →L[𝕜] X => T x) hcomp2
      simpa using this)⟩

/-- **Euclidean Constant-Rank Lemma**: if `F : U × V → U × W` is `C^n` (`n ≠ 0`) on a neighborhood
of `p₀ = (u₀, v₀)`, has derivative `(du, dv) ↦ (du, 0)` at `p₀`, and has constant differential rank
`finrank 𝕜 U` on a neighborhood of `p₀`, then there exist a local `C^n` diffeomorphism `Φ` on
`U × V` (whose target is a product `Ω_U ×ˢ Ω_V` with `Ω_V` an open ball) and a `C^n` shear
diffeomorphism `Ψ` on `Ω_U ×ˢ univ ⊆ U × W` such that `Ψ (F (Φ.symm (u, v))) = (u, 0)` on
`Ω_U ×ˢ Ω_V`. -/
private lemma exists_euclidean_constantRank_diffeos (hn : n ≠ 0)
    {F : U × V → U × W} {p₀ : U × V} {S_dom : Set (U × V)}
    (hS_open : IsOpen S_dom) (hp₀S : p₀ ∈ S_dom)
    (hF_cd : ∀ᶠ p in 𝓝 p₀, ContDiffAt 𝕜 n F p)
    (hF_deriv : HasFDerivAt F
      (ContinuousLinearMap.inl 𝕜 U W ∘L ContinuousLinearMap.fst 𝕜 U V) p₀)
    (hF_rank : ∀ᶠ p in 𝓝 p₀,
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 F p).toLinearMap) = Module.finrank 𝕜 U) :
    ∃ (Φ : OpenPartialHomeomorph (U × V) (U × V))
      (Ψ : OpenPartialHomeomorph (U × W) (U × W))
      (Ω_U : Set U) (Ω_V : Set V),
      IsOpen Ω_U ∧ IsOpen Ω_V ∧
      p₀ ∈ Φ.source ∧ Φ.source ⊆ S_dom ∧
      Φ.target = Ω_U ×ˢ Ω_V ∧
      F p₀ ∈ Ψ.source ∧
      Ψ.source = Ω_U ×ˢ Set.univ ∧
      ContDiffOn 𝕜 n Φ Φ.source ∧ ContDiffOn 𝕜 n Φ.symm Φ.target ∧
      ContDiffOn 𝕜 n Ψ Ψ.source ∧ ContDiffOn 𝕜 n Ψ.symm Ψ.target ∧
      (∀ q ∈ Ω_U ×ˢ Ω_V, F (Φ.symm q) ∈ Ψ.source ∧ Ψ (F (Φ.symm q)) = (q.1, 0)) := by
  have : CompleteSpace U := FiniteDimensional.complete 𝕜 U
  have : CompleteSpace V := FiniteDimensional.complete 𝕜 V
  have : CompleteSpace W := FiniteDimensional.complete 𝕜 W
  -- Step 1: Build Φ₀(u, v) = (F₁(u, v), v) with derivative id at p₀.
  let Φ_fun : U × V → U × V := fun p => ((F p).1, p.2)
  have hΦ_cd : ∀ᶠ p in 𝓝 p₀, ContDiffAt 𝕜 n Φ_fun p :=
    hF_cd.mono fun p hp => (contDiffAt_fst.comp p hp).prodMk contDiffAt_snd
  have hΦ_deriv : HasFDerivAt Φ_fun (ContinuousLinearMap.id 𝕜 (U × V)) p₀ := by
    have h1 : HasFDerivAt (fun p => (F p).1)
        ((ContinuousLinearMap.fst 𝕜 U W).comp
          (ContinuousLinearMap.inl 𝕜 U W ∘L ContinuousLinearMap.fst 𝕜 U V)) p₀ :=
      hasFDerivAt_fst.comp p₀ hF_deriv
    have h1' : HasFDerivAt (fun p => (F p).1) (ContinuousLinearMap.fst 𝕜 U V) p₀ := by
      have heq : (ContinuousLinearMap.fst 𝕜 U W).comp
          (ContinuousLinearMap.inl 𝕜 U W ∘L ContinuousLinearMap.fst 𝕜 U V) =
          ContinuousLinearMap.fst 𝕜 U V := by
        apply ContinuousLinearMap.ext; intro p; rfl
      rwa [heq] at h1
    have hprod := h1'.prodMk (hasFDerivAt_snd (𝕜 := 𝕜) (E := U) (F := V) (p := p₀))
    have hid : (ContinuousLinearMap.fst 𝕜 U V).prod (ContinuousLinearMap.snd 𝕜 U V) =
        ContinuousLinearMap.id 𝕜 (U × V) := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; rfl
    rwa [hid] at hprod
  have hΦ_inv : (fderiv 𝕜 Φ_fun p₀).IsInvertible := by
    rw [hΦ_deriv.fderiv]
    exact ⟨ContinuousLinearEquiv.refl 𝕜 (U × V), rfl⟩
  obtain ⟨Φ₀, hp₀Φ₀, hΦ₀_eq, hΦ₀_cd, hΦ₀_symm_cd⟩ :=
    exists_openPartialHomeomorph_contDiffOn hn hΦ_cd hΦ_inv
  -- Step 2: Shrink to a product neighborhood Ω_U ×ˢ Metric.ball p₀.2 δ inside Φ₀.target.
  let S_good : Set (U × V) :=
    {p | p ∈ S_dom ∧ ContDiffAt 𝕜 n F p ∧
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 F p).toLinearMap) = Module.finrank 𝕜 U}
  have hS_good_nhds : S_good ∈ 𝓝 p₀ :=
    Filter.inter_mem (hS_open.mem_nhds hp₀S) (Filter.inter_mem hF_cd hF_rank)
  let q₀ : U × V := Φ₀ p₀
  have hq₀_eq : q₀ = ((F p₀).1, p₀.2) := hΦ₀_eq p₀ hp₀Φ₀
  have hq₀_tgt : q₀ ∈ Φ₀.target := Φ₀.map_source hp₀Φ₀
  have hT_nhds : {q : U × V | q ∈ Φ₀.target ∧ Φ₀.symm q ∈ S_good} ∈ 𝓝 q₀ := by
    refine Filter.inter_mem (Φ₀.open_target.mem_nhds hq₀_tgt) ?_
    have hcont : ContinuousAt Φ₀.symm q₀ := Φ₀.symm.continuousAt hq₀_tgt
    have hsymm_q₀ : Φ₀.symm q₀ = p₀ := Φ₀.left_inv hp₀Φ₀
    exact hcont.preimage_mem_nhds (by rwa [hsymm_q₀])
  obtain ⟨Ω_U, hΩ_U_nhds, Ω_V', hΩ_V'_nhds, hprod_sub⟩ := mem_nhds_prod_iff.mp hT_nhds
  obtain ⟨Ω_U_open, hΩ_U_sub, hΩ_U_isOpen, hq₀1_mem⟩ := mem_nhds_iff.mp hΩ_U_nhds
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hΩ_V'_nhds
  have hq₀2_eq : q₀.2 = p₀.2 := by rw [hq₀_eq]
  let Ω_V : Set V := Metric.ball q₀.2 δ
  have hΩ_V_isOpen : IsOpen Ω_V := Metric.isOpen_ball
  have hq₀2_mem : q₀.2 ∈ Ω_V := Metric.mem_ball_self hδ_pos
  have hbox_sub : Ω_U_open ×ˢ Ω_V ⊆ {q : U × V | q ∈ Φ₀.target ∧ Φ₀.symm q ∈ S_good} :=
    (Set.prod_mono hΩ_U_sub hball_sub).trans hprod_sub
  -- Step 3: Restrict Φ₀ so its target is exactly Ω_U_open ×ˢ Ω_V.
  let Φ : OpenPartialHomeomorph (U × V) (U × V) :=
    (Φ₀.symm.restrOpen (Ω_U_open ×ˢ Ω_V) (hΩ_U_isOpen.prod hΩ_V_isOpen)).symm
  have hΦ_tgt : Φ.target = Ω_U_open ×ˢ Ω_V := by
    ext q
    change q ∈ Φ₀.target ∧ q ∈ Ω_U_open ×ˢ Ω_V ↔ q ∈ Ω_U_open ×ˢ Ω_V
    exact ⟨fun h => h.2, fun h => ⟨(hbox_sub h).1, h⟩⟩
  have hp₀_Φ : p₀ ∈ Φ.source := by
    have hq₀_box : q₀ ∈ Ω_U_open ×ˢ Ω_V := ⟨hq₀1_mem, hq₀2_mem⟩
    have hq₀_Φtgt : q₀ ∈ Φ.target := hΦ_tgt.symm ▸ hq₀_box
    have h1 := Φ.map_target hq₀_Φtgt
    have h2 : Φ.symm q₀ = p₀ := Φ₀.left_inv hp₀Φ₀
    rwa [h2] at h1
  have hΦ_src_sub_Φ₀ : Φ.source ⊆ Φ₀.source := fun p hp => by
    have hq : Φ p ∈ Φ.target := Φ.map_source hp
    have hq_box : Φ p ∈ Ω_U_open ×ˢ Ω_V := hΦ_tgt ▸ hq
    have h1 := Φ₀.map_target (hbox_sub hq_box).1
    have h2 : Φ₀.symm (Φ p) = p := Φ.left_inv hp
    rwa [h2] at h1
  have hΦ_src_sub_S : Φ.source ⊆ S_dom := fun p hp => by
    have hq : Φ p ∈ Ω_U_open ×ˢ Ω_V := hΦ_tgt ▸ Φ.map_source hp
    have hgood := (hbox_sub hq).2
    have h2 : Φ₀.symm (Φ p) = p := Φ.left_inv hp
    rw [h2] at hgood
    exact hgood.1
  have hΦ_cd' : ContDiffOn 𝕜 n Φ Φ.source := hΦ₀_cd.mono hΦ_src_sub_Φ₀
  have hΦ_symm_cd' : ContDiffOn 𝕜 n Φ.symm Φ.target :=
    hΦ₀_symm_cd.mono (fun q hq => (hbox_sub (hΦ_tgt ▸ hq)).1)
  -- Step 4: Analyze Ftilde = F ∘ Φ₀.symm on Ω_U_open ×ˢ Ω_V and prove ∂₂ H = 0.
  let Ftilde : U × V → U × W := F ∘ Φ₀.symm
  let H : U × V → W := fun q => (Ftilde q).2
  have hFtilde_fst : ∀ q ∈ Ω_U_open ×ˢ Ω_V, (Ftilde q).1 = q.1 := fun q hq => by
    have hqtgt : q ∈ Φ₀.target := (hbox_sub hq).1
    have hsrc : Φ₀.symm q ∈ Φ₀.source := Φ₀.map_target hqtgt
    have h1 : Φ₀ (Φ₀.symm q) = q := Φ₀.right_inv hqtgt
    have h2 : Φ₀ (Φ₀.symm q) = ((F (Φ₀.symm q)).1, (Φ₀.symm q).2) := hΦ₀_eq _ hsrc
    exact congrArg Prod.fst (h2.symm.trans h1)
  have hFtilde_cd : ContDiffOn 𝕜 n Ftilde (Ω_U_open ×ˢ Ω_V) := by
    intro q hq
    have hqtgt : q ∈ Φ₀.target := (hbox_sub hq).1
    have hcd_F : ContDiffAt 𝕜 n F (Φ₀.symm q) := (hbox_sub hq).2.2.1
    have hcd_Φs : ContDiffAt 𝕜 n Φ₀.symm q := hΦ₀_symm_cd.contDiffAt (Φ₀.open_target.mem_nhds hqtgt)
    exact (hcd_F.comp q hcd_Φs).contDiffWithinAt
  have hH_const : ∀ u ∈ Ω_U_open, ∀ v ∈ Ω_V, H (u, v) = H (u, q₀.2) := by
    intro u hu v hv
    let slice : V → W := fun v' => H (u, v')
    have hslice_diff : DifferentiableOn 𝕜 slice Ω_V := by
      intro v' hv'
      have hcd : ContDiffAt 𝕜 n Ftilde (u, v') :=
        hFtilde_cd.contDiffAt ((hΩ_U_isOpen.prod hΩ_V_isOpen).mem_nhds ⟨hu, hv'⟩)
      have hH_cd : ContDiffAt 𝕜 n H (u, v') := contDiffAt_snd.comp (u, v') hcd
      have hpair : ContDiffAt 𝕜 n (fun w : V => (u, w)) v' :=
        contDiffAt_const.prodMk contDiffAt_id
      exact ((hH_cd.comp v' hpair).differentiableAt hn).differentiableWithinAt
    have hslice_deriv : ∀ v' ∈ Ω_V, fderivWithin 𝕜 slice Ω_V v' = 0 := by
      intro v' hv'
      rw [fderivWithin_of_isOpen hΩ_V_isOpen hv']
      have hq : (u, v') ∈ Ω_U_open ×ˢ Ω_V := ⟨hu, hv'⟩
      have hqtgt : (u, v') ∈ Φ₀.target := (hbox_sub hq).1
      have hF_diff : DifferentiableAt 𝕜 F (Φ₀.symm (u, v')) :=
        (hbox_sub hq).2.2.1.differentiableAt hn
      have hΦs_diff : DifferentiableAt 𝕜 Φ₀.symm (u, v') :=
        (hΦ₀_symm_cd.contDiffAt (Φ₀.open_target.mem_nhds hqtgt)).differentiableAt hn
      have hFtilde_diff : DifferentiableAt 𝕜 Ftilde (u, v') := hF_diff.comp (u, v') hΦs_diff
      let D : (U × V) →L[𝕜] (U × W) := fderiv 𝕜 Ftilde (u, v')
      have hD_comp : D = (fderiv 𝕜 F (Φ₀.symm (u, v'))).comp (fderiv 𝕜 Φ₀.symm (u, v')) :=
        fderiv_comp (u, v') hF_diff hΦs_diff
      have hΦs_bij : Function.Bijective (fderiv 𝕜 Φ₀.symm (u, v')) :=
        bijective_fderiv_symm_of_contDiffOn hn Φ₀ hΦ₀_cd hΦ₀_symm_cd hqtgt
      have hrange_D : LinearMap.range D.toLinearMap =
          LinearMap.range (fderiv 𝕜 F (Φ₀.symm (u, v'))).toLinearMap := by
        rw [hD_comp]
        ext y
        simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
        exact ⟨fun ⟨x, hx⟩ => ⟨fderiv 𝕜 Φ₀.symm (u, v') x, hx⟩,
          fun ⟨z, hz⟩ => let ⟨x, hx⟩ := hΦs_bij.2 z; ⟨x, by rw [hx, hz]⟩⟩
      have hfinrank_D : Module.finrank 𝕜 (LinearMap.range D.toLinearMap) = Module.finrank 𝕜 U := by
        rw [hrange_D]
        exact (hbox_sub hq).2.2.2
      have hfst_D : (ContinuousLinearMap.fst 𝕜 U W).comp D = ContinuousLinearMap.fst 𝕜 U V := by
        have h1 : HasFDerivAt (fun q => (Ftilde q).1) ((ContinuousLinearMap.fst 𝕜 U W).comp D) (u, v') :=
          hasFDerivAt_fst.comp (u, v') hFtilde_diff.hasFDerivAt
        have heq : (fun q => (Ftilde q).1) =ᶠ[𝓝 (u, v')] Prod.fst :=
          Filter.eventually_of_mem ((hΩ_U_isOpen.prod hΩ_V_isOpen).mem_nhds hq) hFtilde_fst
        have h2 : HasFDerivAt (fun q => (Ftilde q).1) (ContinuousLinearMap.fst 𝕜 U V) (u, v') :=
          hasFDerivAt_fst.congr_of_eventuallyEq heq
        exact h1.unique h2
      let D₁ : U →L[𝕜] (U × W) := D.comp (ContinuousLinearMap.inl 𝕜 U V)
      have hD₁_inj : Function.Injective D₁.toLinearMap := by
        intro a b hab
        have h2 := congrArg (fun T : (U × V) →L[𝕜] U => T (a, 0)) hfst_D
        have h3 := congrArg (fun T : (U × V) →L[𝕜] U => T (b, 0)) hfst_D
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] at h2 h3
        exact h2.symm.trans ((congrArg Prod.fst hab).trans h3)
      have hD₁_le : LinearMap.range D₁.toLinearMap ≤ LinearMap.range D.toLinearMap := by
        rintro y ⟨a, rfl⟩
        exact ⟨(a, 0), rfl⟩
      have hD₁_eq : LinearMap.range D₁.toLinearMap = LinearMap.range D.toLinearMap := by
        apply Submodule.eq_of_le_of_finrank_eq hD₁_le
        rw [LinearMap.finrank_range_of_inj hD₁_inj, hfinrank_D]
      have hD_inr : ∀ dv : V, D (0, dv) = 0 := by
        intro dv
        have hmem : D (0, dv) ∈ LinearMap.range D₁.toLinearMap := hD₁_eq.symm ▸ ⟨(0, dv), rfl⟩
        obtain ⟨du, hdu⟩ := hmem
        have hfst0 : (ContinuousLinearMap.fst 𝕜 U W) (D (0, dv)) = 0 := by
          have := congrArg (fun T : (U × V) →L[𝕜] U => T (0, dv)) hfst_D
          simpa using this
        have hfst_du : (ContinuousLinearMap.fst 𝕜 U W) (D (du, 0)) = du := by
          have := congrArg (fun T : (U × V) →L[𝕜] U => T (du, 0)) hfst_D
          simpa using this
        have hdu0 : du = 0 := by
          rw [← hfst_du]
          change (ContinuousLinearMap.fst 𝕜 U W) (D₁.toLinearMap du) = 0
          rw [hdu, hfst0]
        rw [← hdu]
        change D (du, 0) = 0
        rw [hdu0]
        exact map_zero D
      have hpair_fd : HasFDerivAt (fun w : V => (u, w)) (ContinuousLinearMap.inr 𝕜 U V) v' := by
        have h := (hasFDerivAt_const (𝕜 := 𝕜) u v').prodMk (hasFDerivAt_id (𝕜 := 𝕜) v')
        have heq : (0 : V →L[𝕜] U).prod (ContinuousLinearMap.id 𝕜 V) =
            ContinuousLinearMap.inr 𝕜 U V := by
          apply ContinuousLinearMap.ext; intro w; rfl
        rwa [heq] at h
      have hslice_fd : HasFDerivAt slice
          (((ContinuousLinearMap.snd 𝕜 U W).comp D).comp (ContinuousLinearMap.inr 𝕜 U V)) v' :=
        (hasFDerivAt_snd.comp (u, v') hFtilde_diff.hasFDerivAt).comp v' hpair_fd
      rw [hslice_fd.fderiv]
      apply ContinuousLinearMap.ext
      intro dv
      simp [hD_inr dv]
    have : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
    exact (convex_ball q₀.2 δ).is_const_of_fderivWithin_eq_zero hslice_diff hslice_deriv hv hq₀2_mem
  -- Step 5: Build the straightening shear Ψ(u, w) = (u, w - h u) on Ω_U_open ×ˢ univ.
  let h : U → W := fun u => H (u, q₀.2)
  have hh_cd : ContDiffOn 𝕜 n h Ω_U_open := by
    intro u hu
    have hcd : ContDiffAt 𝕜 n Ftilde (u, q₀.2) :=
      hFtilde_cd.contDiffAt ((hΩ_U_isOpen.prod hΩ_V_isOpen).mem_nhds ⟨hu, hq₀2_mem⟩)
    have hH_cd : ContDiffAt 𝕜 n H (u, q₀.2) := contDiffAt_snd.comp (u, q₀.2) hcd
    exact (hH_cd.comp u (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  let Ψ : OpenPartialHomeomorph (U × W) (U × W) :=
    { toFun := fun p => (p.1, p.2 - h p.1)
      invFun := fun p => (p.1, p.2 + h p.1)
      source := Ω_U_open ×ˢ Set.univ
      target := Ω_U_open ×ˢ Set.univ
      map_source' := fun p hp => ⟨hp.1, trivial⟩
      map_target' := fun p hp => ⟨hp.1, trivial⟩
      left_inv' := fun p _ => by ext <;> simp
      right_inv' := fun p _ => by ext <;> simp
      open_source := hΩ_U_isOpen.prod isOpen_univ
      open_target := hΩ_U_isOpen.prod isOpen_univ
      continuousOn_toFun :=
        continuousOn_fst.prodMk (continuousOn_snd.sub (hh_cd.continuousOn.comp continuousOn_fst
          (fun _ hp => hp.1)))
      continuousOn_invFun :=
        continuousOn_fst.prodMk (continuousOn_snd.add (hh_cd.continuousOn.comp continuousOn_fst
          (fun _ hp => hp.1))) }
  have hΨ_cd : ContDiffOn 𝕜 n Ψ Ψ.source :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (hh_cd.comp contDiffOn_fst (fun _ hp => hp.1)))
  have hΨ_symm_cd : ContDiffOn 𝕜 n Ψ.symm Ψ.target :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hh_cd.comp contDiffOn_fst (fun _ hp => hp.1)))
  have hFp₀_mem : F p₀ ∈ Ψ.source := ⟨by rwa [← congrArg Prod.fst hq₀_eq], trivial⟩
  refine ⟨Φ, Ψ, Ω_U_open, Ω_V, hΩ_U_isOpen, hΩ_V_isOpen, hp₀_Φ, hΦ_src_sub_S, hΦ_tgt,
    hFp₀_mem, rfl, hΦ_cd', hΦ_symm_cd', hΨ_cd, hΨ_symm_cd, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  have hfst : (F (Φ.symm (u, v))).1 = u := hFtilde_fst (u, v) ⟨hu, hv⟩
  have hsnd : (F (Φ.symm (u, v))).2 = h u := hH_const u hu v hv
  refine ⟨⟨by rwa [hfst], trivial⟩, ?_⟩
  change ((F (Φ.symm (u, v))).1, (F (Φ.symm (u, v))).2 - h (F (Φ.symm (u, v))).1) = (u, 0)
  rw [hfst, hsnd, sub_self]

end EuclideanConstantRank

section RankTheorem

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E'' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- Helper: conjugate a local diffeomorphism `Φ : OpenPartialHomeomorph X X` by a continuous linear
equivalence `e : E ≃L[𝕜] X`. -/
private def conjOpenPartialHomeomorph {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : E ≃L[𝕜] X) (Φ : OpenPartialHomeomorph X X) : OpenPartialHomeomorph E E :=
  (e.toHomeomorph.toOpenPartialHomeomorph.trans Φ).transHomeomorph e.symm.toHomeomorph

omit [FiniteDimensional 𝕜 E] in
private lemma conjOpenPartialHomeomorph_source {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : E ≃L[𝕜] X) (Φ : OpenPartialHomeomorph X X) :
    (conjOpenPartialHomeomorph e Φ).source = e ⁻¹' Φ.source := by
  ext z
  simp [conjOpenPartialHomeomorph]

omit [FiniteDimensional 𝕜 E] in
private lemma conjOpenPartialHomeomorph_target {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : E ≃L[𝕜] X) (Φ : OpenPartialHomeomorph X X) :
    (conjOpenPartialHomeomorph e Φ).target = e ⁻¹' Φ.target := by
  ext z
  change e z ∈ Φ.target ∧ True ↔ e z ∈ Φ.target
  simp

omit [FiniteDimensional 𝕜 E] in
private lemma conjOpenPartialHomeomorph_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : E ≃L[𝕜] X) (Φ : OpenPartialHomeomorph X X)
    (hΦ : ContDiffOn 𝕜 n Φ Φ.source) :
    ContDiffOn 𝕜 n (conjOpenPartialHomeomorph e Φ) (conjOpenPartialHomeomorph e Φ).source := by
  rw [conjOpenPartialHomeomorph_source]
  exact (e.symm.contDiff (n := n)).comp_contDiffOn
    (hΦ.comp (e.contDiff (n := n)).contDiffOn (fun _ hz => hz))

omit [FiniteDimensional 𝕜 E] in
private lemma conjOpenPartialHomeomorph_symm_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : E ≃L[𝕜] X) (Φ : OpenPartialHomeomorph X X)
    (hΦ_symm : ContDiffOn 𝕜 n Φ.symm Φ.target) :
    ContDiffOn 𝕜 n (conjOpenPartialHomeomorph e Φ).symm (conjOpenPartialHomeomorph e Φ).target := by
  rw [conjOpenPartialHomeomorph_target]
  exact (e.symm.contDiff (n := n)).comp_contDiffOn
    (hΦ_symm.comp (e.contDiff (n := n)).contDiffOn (fun _ hz => hz))

/-- Structured witness for the **Constant-Rank Theorem (Rank Theorem, Lee Thm. 4.12)** around a
point `x : M` for a `C^n` map `f : M → N` of locally constant rank `r`.

In the charts `domChart` around `x` and `codChart` around `f x`, with linear splittings
`eE : E ≃L[𝕜] U × V` and `eF : E'' ≃L[𝕜] U × W` where `finrank 𝕜 U = r`:
- `(domChart.extend I).target = eE ⁻¹' (Ω_U ×ˢ Ω_V)` is a product box,
- `domChart.source ⊆ f ⁻¹' codChart.source`,
- `eF (codChart.extend J (f ((domChart.extend I).symm z))) = ((eE z).1, 0)` on
  `(domChart.extend I).target`. -/
structure ConstantRankCharts (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E'' G)
    (n : ℕ∞ω) (f : M → N) (x : M) (r : ℕ) where
  /-- The image summand `U ⊆ E''` of dimension `r`. -/
  U : Submodule 𝕜 E''
  /-- The kernel summand `V ⊆ E` of dimension `dim M - r`. -/
  V : Submodule 𝕜 E
  /-- The cokernel complement `W ⊆ E''` of dimension `dim N - r`. -/
  W : Submodule 𝕜 E''
  /-- Domain linear splitting `E ≃L[𝕜] U × V`. -/
  eE : E ≃L[𝕜] (U × V)
  /-- Codomain linear splitting `E'' ≃L[𝕜] U × W`. -/
  eF : E'' ≃L[𝕜] (U × W)
  /-- `finrank 𝕜 U = r`. -/
  finrank_U : Module.finrank 𝕜 U = r
  /-- Smooth chart on `M` around `x`. -/
  domChart : OpenPartialHomeomorph M H
  /-- Smooth chart on `N` around `f x`. -/
  codChart : OpenPartialHomeomorph N G
  /-- Open `U`-factor of the domain chart target. -/
  Ω_U : Set U
  /-- Open `V`-factor of the domain chart target. -/
  Ω_V : Set V
  isOpen_Ω_U : IsOpen Ω_U
  isOpen_Ω_V : IsOpen Ω_V
  mem_domChart_source : x ∈ domChart.source
  mem_codChart_source : f x ∈ codChart.source
  domChart_mem_maximalAtlas : domChart ∈ IsManifold.maximalAtlas I n M
  codChart_mem_maximalAtlas : codChart ∈ IsManifold.maximalAtlas J n N
  mapsTo_source : domChart.source ⊆ f ⁻¹' codChart.source
  domChart_target_eq : (domChart.extend I).target = eE ⁻¹' (Ω_U ×ˢ Ω_V)
  writtenInCharts : ∀ z ∈ (domChart.extend I).target,
    eF (codChart.extend J (f ((domChart.extend I).symm z))) = ((eE z).1, 0)

/-- **Constant-Rank Theorem / Rank Theorem (Lee, *Introduction to Smooth Manifolds*, Thm. 4.12)**:
if `f : M → N` is `C^n` (`n ≠ 0`, including `∞` and `ω`) on a neighborhood of `x` between
finite-dimensional boundaryless manifolds over `ℝ` or `ℂ`, and `mfderiv I J f` has constant rank `r`
on a neighborhood of `x`, then there exist smooth charts around `x` and `f x` in which `f` has the
canonical constant-rank normal form `(u, v) ↦ (u, 0)`. -/
theorem rank_theorem
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {x : M} {r : ℕ}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hrank : ∀ᶠ y in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) = r) :
    Nonempty (ConstantRankCharts I J n f x r) := by
  let eM := chartExtendOpenPartialHomeomorph I (chartAt H x)
  let eN := chartExtendOpenPartialHomeomorph J (chartAt G (f x))
  let g : E → E'' := writtenInExtChartAt I J x f
  let a : E := extChartAt I x x
  have hfx : ContMDiffAt I J n f x := hf.self_of_nhds
  have hdiff : MDifferentiableAt I J f x := hfx.mdifferentiableAt hn
  have hrank_x : Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) = r :=
    hrank.self_of_nhds
  -- Step 1: Linear rank splitting of L = fderiv 𝕜 g a.
  let L : E →L[𝕜] E'' := fderiv 𝕜 g a
  let S := linearRankSplit L
  have hrank_L : Module.finrank 𝕜 (LinearMap.range L.toLinearMap) = r := by
    have hmf := mfderiv_eq_fderiv_writtenInExtChartAt hdiff
    let e₁ : TangentSpace I x ≃L[𝕜] E := tangentSpaceCastModel I x
    let e₂ : TangentSpace J (f x) ≃L[𝕜] E'' := tangentSpaceCastModel J (f x)
    have hrange_eq : LinearMap.range L.toLinearMap =
        Submodule.map e₂.toLinearMap (LinearMap.range (mfderiv I J f x).toLinearMap) := by
      ext w
      simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨mfderiv I J f x (e₁.symm v), ⟨e₁.symm v, rfl⟩, ?_⟩
        rw [hmf]
        simp [L, g, a, e₁, e₂]
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
        refine ⟨e₁ v, ?_⟩
        rw [hmf]
        simp [L, g, a, e₁, e₂]
    rw [hrange_eq, LinearEquiv.finrank_map_eq e₂.toLinearEquiv, hrank_x]
  have hfinrank_U : Module.finrank 𝕜 S.U = r := S.finrank_U.trans hrank_L
  -- Step 2: Pull back smoothness and constant-rank hypotheses to F = eF ∘ g ∘ eE.symm.
  let F : S.U × S.V → S.U × S.W := fun p => S.eF (g (S.eE.symm p))
  let p₀ : S.U × S.V := S.eE a
  have hmem_M : {y | ContMDiffAt I J n f y ∧
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) = r ∧
      y ∈ eM.source ∧ f y ∈ eN.source} ∈ 𝓝 x :=
    Filter.inter_mem hf (Filter.inter_mem hrank
      (Filter.inter_mem (eM.open_source.mem_nhds (mem_chart_source H x))
        (hfx.continuousAt.preimage_mem_nhds (eN.open_source.mem_nhds (mem_chart_source G (f x))))))
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.mp hmem_M
  let V₀ : Set E := eM.target ∩ eM.symm ⁻¹' U₀
  have hV₀_open : IsOpen V₀ := eM.isOpen_inter_preimage_symm hU₀_open
  have haV₀ : a ∈ V₀ := by
    refine ⟨?_, ?_⟩
    · rw [chartExtendOpenPartialHomeomorph_target]; exact mem_extChartAt_target x
    · change (extChartAt I x).symm (extChartAt I x x) ∈ U₀
      rw [extChartAt_to_inv]; exact hxU₀
  let S_dom : Set (S.U × S.V) := S.eE.symm ⁻¹' V₀
  have hS_open : IsOpen S_dom := hV₀_open.preimage S.eE.symm.continuous
  have hp₀S : p₀ ∈ S_dom := by
    change S.eE.symm (S.eE a) ∈ V₀
    simpa using haV₀
  have hg_cd_on : ∀ v ∈ V₀, ContDiffAt 𝕜 n g v := fun v hv => by
    have ⟨hcd_y, _, hyM, hfyN⟩ := hU₀_sub hv.2
    have h1 := (contMDiffAt_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (f x))
      hyM hfyN).mp hcd_y |>.2
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h1
    change ContDiffAt 𝕜 n g (eM (eM.symm v)) at h1
    rwa [eM.right_inv hv.1] at h1
  have hF_cd : ∀ᶠ p in 𝓝 p₀, ContDiffAt 𝕜 n F p := by
    refine Filter.eventually_of_mem (hS_open.mem_nhds hp₀S) fun p hp => ?_
    exact S.eF.contDiff.contDiffAt.comp p ((hg_cd_on _ hp).comp p S.eE.symm.contDiff.contDiffAt)
  have hF_deriv : HasFDerivAt F
      (ContinuousLinearMap.inl 𝕜 S.U S.W ∘L ContinuousLinearMap.fst 𝕜 S.U S.V) p₀ := by
    have hg_fd : HasFDerivAt g L a := ((hg_cd_on a haV₀).differentiableAt hn).hasFDerivAt
    have h1 : HasFDerivAt F ((S.eF : E'' →L[𝕜] S.U × S.W) ∘L L ∘L (S.eE.symm : S.U × S.V →L[𝕜] E)) p₀ := by
      have hfg : HasFDerivAt (S.eF ∘ g) ((S.eF : E'' →L[𝕜] S.U × S.W) ∘L L) (S.eE.symm p₀) := by
        simpa [p₀] using S.eF.hasFDerivAt.comp a hg_fd
      have hcomp := hfg.comp p₀ S.eE.symm.hasFDerivAt
      simpa [F, Function.comp_def, ContinuousLinearMap.comp_assoc] using hcomp
    have heq : (S.eF : E'' →L[𝕜] S.U × S.W) ∘L L ∘L (S.eE.symm : S.U × S.V →L[𝕜] E) =
        ContinuousLinearMap.inl 𝕜 S.U S.W ∘L ContinuousLinearMap.fst 𝕜 S.U S.V := by
      apply ContinuousLinearMap.ext
      intro p
      exact S.apply_eq p
    rwa [heq] at h1
  have hF_rank : ∀ᶠ p in 𝓝 p₀,
      Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 F p).toLinearMap) = Module.finrank 𝕜 S.U := by
    refine Filter.eventually_of_mem (hS_open.mem_nhds hp₀S) fun p hp => ?_
    let v : E := S.eE.symm p
    let y : M := eM.symm v
    have hy_mem := hU₀_sub hp.2
    have hy_cd : ContMDiffAt I J n f y := hy_mem.1
    have hy_rank : Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) = r := hy_mem.2.1
    have hyM : y ∈ (chartAt H x).source := hy_mem.2.2.1
    have hfyN : f y ∈ (chartAt G (f x)).source := hy_mem.2.2.2
    have hv_eq : eM y = v := eM.right_inv hp.1
    -- Relate fderiv 𝕜 g v to mfderiv I J f y via chain rule on eN ∘ f ∘ eM.symm.
    have hg_diff : DifferentiableAt 𝕜 g v := (hg_cd_on v hp).differentiableAt hn
    have hF_fd : fderiv 𝕜 F p =
        (S.eF : E'' →L[𝕜] S.U × S.W) ∘L (fderiv 𝕜 g v) ∘L (S.eE.symm : S.U × S.V →L[𝕜] E) := by
      have hcomp := (S.eF.hasFDerivAt.comp v hg_diff.hasFDerivAt).comp p S.eE.symm.hasFDerivAt
      simpa [F, Function.comp_def, ContinuousLinearMap.comp_assoc] using hcomp.fderiv
    have hrange_Fg : Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 F p).toLinearMap) =
        Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 g v).toLinearMap) := by
      rw [hF_fd]
      have hmap : LinearMap.range ((S.eF : E'' →L[𝕜] S.U × S.W) ∘L (fderiv 𝕜 g v) ∘L
            (S.eE.symm : S.U × S.V →L[𝕜] E)).toLinearMap =
          Submodule.map S.eF.toLinearMap (LinearMap.range (fderiv 𝕜 g v).toLinearMap) := by
        ext z
        simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        exact ⟨fun ⟨q, hq⟩ => ⟨fderiv 𝕜 g v (S.eE.symm q), ⟨S.eE.symm q, rfl⟩, hq⟩,
          fun ⟨_, ⟨w, rfl⟩, hz⟩ => ⟨S.eE w, by simpa using hz⟩⟩
      rw [hmap, LinearEquiv.finrank_map_eq S.eF.toLinearEquiv]
    -- Relate fderiv 𝕜 g v to mfderiv I J f y via mfderiv of chart extensions.
    have hv_tgt : v ∈ (extChartAt I x).target := by
      have h := hp.1
      rwa [chartExtendOpenPartialHomeomorph_target] at h
    have heM_symm_md : MDifferentiableAt 𝓘(𝕜, E) I (extChartAt I x).symm v :=
      (contMDiffOn_extChartAt_symm (I := I) (n := n) (x := x) v hv_tgt).mdifferentiableWithinAt hn
        |>.mdifferentiableAt ((isOpen_extChartAt_target x).mem_nhds hv_tgt)
    have hf_md : MDifferentiableAt I J f y := hy_cd.mdifferentiableAt hn
    have heN_md : MDifferentiableAt J 𝓘(𝕜, E'') (extChartAt J (f x)) (f y) :=
      (contMDiffOn_extChartAt (I := J) (n := n) (x := f x) (f y) hfyN).mdifferentiableWithinAt hn
        |>.mdifferentiableAt ((chartAt G (f x)).open_source.mem_nhds hfyN)
    have hcomp_md : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') g v =
        (mfderiv J 𝓘(𝕜, E'') (extChartAt J (f x)) (f y)) ∘L
          (mfderiv I J f y) ∘L
          (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm v) := by
      have h1 : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') (extChartAt J (f x) ∘ (f ∘ (extChartAt I x).symm)) v =
          (mfderiv J 𝓘(𝕜, E'') (extChartAt J (f x)) (f y)) ∘L
            (mfderiv 𝓘(𝕜, E) J (f ∘ (extChartAt I x).symm) v) :=
        mfderiv_comp v heN_md (hf_md.comp v heM_symm_md)
      have h2 : mfderiv 𝓘(𝕜, E) J (f ∘ (extChartAt I x).symm) v =
          (mfderiv I J f y) ∘L (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm v) :=
        mfderiv_comp v hf_md heM_symm_md
      rw [h2] at h1
      exact h1
    have h1n : (1 : WithTop ℕ∞) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
    have : IsManifold I 1 M := IsManifold.of_le h1n
    have : IsManifold J 1 N := IsManifold.of_le h1n
    have hinv_eN : (mfderiv J 𝓘(𝕜, E'') (extChartAt J (f x)) (f y)).IsInvertible :=
      isInvertible_mfderiv_extend (I := J) (IsManifold.chart_mem_maximalAtlas (f x)) hfyN
    have hinv_eM : (mfderiv 𝓘(𝕜, E) I (extChartAt I x).symm v).IsInvertible := by
      have h := isInvertible_mfderivWithin_extend_symm (I := I)
        (IsManifold.chart_mem_maximalAtlas x) hv_tgt
      rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    obtain ⟨A, hA⟩ := hinv_eN
    obtain ⟨B, hB⟩ := hinv_eM
    have hrank_g_mf : Module.finrank 𝕜 (LinearMap.range (fderiv 𝕜 g v).toLinearMap) =
        Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) := by
      have hmg : mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') g v =
          (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (g v)).symm ∘L fderiv 𝕜 g v ∘L
            (NormedSpace.fromTangentSpace (𝕜 := 𝕜) v) := mfderiv_eq_fderiv
      have h1 : (fderiv 𝕜 g v) =
          (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (g v) : TangentSpace 𝓘(𝕜, E'') (g v) →L[𝕜] E'') ∘L
            (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E'') g v) ∘L
            ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) v).symm : E →L[𝕜] TangentSpace 𝓘(𝕜, E) v) := by
        rw [hmg]
        ext w; simp
      let L_left : TangentSpace J (f y) ≃L[𝕜] E'' :=
        A.trans (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (g v))
      let L_right : E ≃L[𝕜] TangentSpace I y :=
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) v).symm.trans B
      have hfg_apply : ∀ z : E, fderiv 𝕜 g v z = L_left (mfderiv I J f y (L_right z)) := by
        intro z
        have h2 := congrArg (fun T : E →L[𝕜] E'' => T z) h1
        rw [hcomp_md, ← hA, ← hB] at h2
        exact h2
      have hmap : LinearMap.range (fderiv 𝕜 g v).toLinearMap =
          Submodule.map L_left.toLinearMap (LinearMap.range (mfderiv I J f y).toLinearMap) := by
        ext w
        simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe]
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨mfderiv I J f y (L_right z), ⟨L_right z, rfl⟩, (hfg_apply z).symm⟩
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
          refine ⟨L_right.symm u, ?_⟩
          rw [hfg_apply, L_right.apply_symm_apply]
          rfl
      rw [hmap, LinearEquiv.finrank_map_eq L_left.toLinearEquiv]
    rw [hrange_Fg, hrank_g_mf, hy_rank, hfinrank_U]
  -- Step 3: Invoke the Euclidean Constant-Rank Lemma.
  obtain ⟨Φ, Ψ, Ω_U, Ω_V, hΩ_U_open, hΩ_V_open, hp₀Φ, hΦ_sub_S, hΦ_tgt,
    hFp₀Ψ, hΨ_src, hΦ_cd, hΦ_symm_cd, hΨ_cd, hΨ_symm_cd, hnormal⟩ :=
    exists_euclidean_constantRank_diffeos hn hS_open hp₀S hF_cd hF_deriv hF_rank
  -- Step 4: Lift Φ and Ψ to manifold charts domChart on M and codChart on N.
  let ψM : OpenPartialHomeomorph E E := conjOpenPartialHomeomorph S.eE Φ
  have hψM_cd : ContDiffOn 𝕜 n ψM ψM.source := conjOpenPartialHomeomorph_contDiffOn S.eE Φ hΦ_cd
  have hψM_symm_cd : ContDiffOn 𝕜 n ψM.symm ψM.target :=
    conjOpenPartialHomeomorph_symm_contDiffOn S.eE Φ hΦ_symm_cd
  let domChart : OpenPartialHomeomorph M H :=
    ((chartAt H x).transHomeomorph I.toHomeomorph).trans
      (ψM.transHomeomorph I.toHomeomorph.symm)
  have hdom_mem : domChart ∈ IsManifold.maximalAtlas I n M :=
    chart_trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hψM_cd hψM_symm_cd
  have hx_dom : x ∈ domChart.source := by
    refine ⟨mem_chart_source H x, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.transHomeomorph_source]
    change eM x ∈ ψM.source
    rw [conjOpenPartialHomeomorph_source]
    exact hp₀Φ
  let Ψ_res : OpenPartialHomeomorph (S.U × S.W) (S.U × S.W) :=
    Ψ.restrOpen (S.eF.symm ⁻¹' eN.target) (eN.open_target.preimage S.eF.symm.continuous)
  have hΨ_res_cd : ContDiffOn 𝕜 n Ψ_res Ψ_res.source :=
    hΨ_cd.mono (fun _ hp => hp.1)
  have hΨ_res_symm_cd : ContDiffOn 𝕜 n Ψ_res.symm Ψ_res.target :=
    hΨ_symm_cd.mono (fun _ hp => hp.1)
  let ψN : OpenPartialHomeomorph E'' E'' := conjOpenPartialHomeomorph S.eF Ψ_res
  have hψN_cd : ContDiffOn 𝕜 n ψN ψN.source :=
    conjOpenPartialHomeomorph_contDiffOn S.eF Ψ_res hΨ_res_cd
  have hψN_symm_cd : ContDiffOn 𝕜 n ψN.symm ψN.target :=
    conjOpenPartialHomeomorph_symm_contDiffOn S.eF Ψ_res hΨ_res_symm_cd
  let codChart : OpenPartialHomeomorph N G :=
    ((chartAt G (f x)).transHomeomorph J.toHomeomorph).trans
      (ψN.transHomeomorph J.toHomeomorph.symm)
  have hcod_mem : codChart ∈ IsManifold.maximalAtlas J n N :=
    chart_trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hψN_cd hψN_symm_cd
  have hfx_cod : f x ∈ codChart.source := by
    refine ⟨mem_chart_source G (f x), ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.transHomeomorph_source]
    change eN (f x) ∈ ψN.source
    rw [conjOpenPartialHomeomorph_source]
    change S.eF (eN (f x)) ∈ Ψ.source ∧ S.eF.symm (S.eF (eN (f x))) ∈ eN.target
    refine ⟨?_, ?_⟩
    · have hga : g a = eN (f x) := by
        change extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x x))) = _
        rw [extChartAt_to_inv]; rfl
      have hFp₀_eq : F p₀ = S.eF (eN (f x)) := by
        change S.eF (g (S.eE.symm (S.eE a))) = S.eF (eN (f x))
        rw [S.eE.symm_apply_apply, hga]
      rwa [← hFp₀_eq]
    · rw [S.eF.symm_apply_apply, chartExtendOpenPartialHomeomorph_target]
      exact mem_extChartAt_target (f x)
  have hψM_src_sub : ψM.source ⊆ eM.target := fun v hv => by
    have hv_Φ : S.eE v ∈ Φ.source := by rwa [conjOpenPartialHomeomorph_source] at hv
    have hv_V₀ : S.eE.symm (S.eE v) ∈ V₀ := hΦ_sub_S hv_Φ
    rw [S.eE.symm_apply_apply] at hv_V₀
    exact hv_V₀.1
  have hdom_tgt : (domChart.extend I).target = S.eE ⁻¹' (Ω_U ×ˢ Ω_V) := by
    ext z
    rw [← chartExtendOpenPartialHomeomorph_target]
    constructor
    · intro hz
      have h1 : I.toHomeomorph.symm z ∈ (ψM.transHomeomorph I.toHomeomorph.symm).target := hz.1
      have hz_ψM : z ∈ ψM.target := by
        simpa [OpenPartialHomeomorph.transHomeomorph_target,
          I.right_inv (I.range_eq_univ.symm ▸ mem_univ z)] using h1
      have hz_Φ : S.eE z ∈ Φ.target := by rwa [conjOpenPartialHomeomorph_target] at hz_ψM
      exact hΦ_tgt ▸ hz_Φ
    · intro hz
      have hz_Φ : S.eE z ∈ Φ.target := hΦ_tgt.symm ▸ hz
      have hz_ψM : z ∈ ψM.target := by
        rw [conjOpenPartialHomeomorph_target]; exact hz_Φ
      have hsymm_src : ψM.symm z ∈ eM.target := hψM_src_sub (ψM.map_target hz_ψM)
      refine ⟨?_, ?_⟩
      · simpa [OpenPartialHomeomorph.transHomeomorph_target,
          I.right_inv (I.range_eq_univ.symm ▸ mem_univ z)] using hz_ψM
      · change ψM.symm (I (I.symm z)) ∈ eM.target
        rwa [I.right_inv (I.range_eq_univ.symm ▸ mem_univ z)]
  have hmapsTo : domChart.source ⊆ f ⁻¹' codChart.source := by
    intro y hy
    have hyM : y ∈ eM.source := hy.1
    have hy_ψM : eM y ∈ ψM.source := hy.2
    have hy_Φ : S.eE (eM y) ∈ Φ.source := by rwa [conjOpenPartialHomeomorph_source] at hy_ψM
    have hy_V₀ : eM y ∈ V₀ := by
      have h1 : S.eE.symm (S.eE (eM y)) ∈ V₀ := hΦ_sub_S hy_Φ
      rwa [S.eE.symm_apply_apply] at h1
    have hy_U₀ : y ∈ U₀ := by
      have := hy_V₀.2
      rwa [Set.mem_preimage, eM.left_inv hyM] at this
    have hfyN : f y ∈ eN.source := (hU₀_sub hy_U₀).2.2.2
    have hq_box : Φ (S.eE (eM y)) ∈ Ω_U ×ˢ Ω_V := hΦ_tgt ▸ Φ.map_source hy_Φ
    have hF_in_Ψ : F (Φ.symm (Φ (S.eE (eM y)))) ∈ Ψ.source := (hnormal _ hq_box).1
    rw [Φ.left_inv hy_Φ] at hF_in_Ψ
    have hF_eq : F (S.eE (eM y)) = S.eF (eN (f y)) := by
      change S.eF (g (S.eE.symm (S.eE (eM y)))) = S.eF (eN (f y))
      rw [S.eE.symm_apply_apply]
      change S.eF (eN (f (eM.symm (eM y)))) = S.eF (eN (f y))
      rw [eM.left_inv hyM]
    refine ⟨hfyN, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.transHomeomorph_source]
    change eN (f y) ∈ ψN.source
    rw [conjOpenPartialHomeomorph_source]
    change S.eF (eN (f y)) ∈ Ψ.source ∧ S.eF.symm (S.eF (eN (f y))) ∈ eN.target
    exact ⟨hF_eq ▸ hF_in_Ψ, by rw [S.eF.symm_apply_apply]; exact eN.map_source hfyN⟩
  have hcod_apply : ∀ w : N, S.eF (codChart.extend J w) = Ψ (S.eF (eN w)) := fun w => by
    have h1 : codChart.extend J w = S.eF.symm (Ψ (S.eF (eN w))) := by
      change J (J.symm (S.eF.symm (Ψ (S.eF (eN w))))) = S.eF.symm (Ψ (S.eF (eN w)))
      exact J.right_inv (J.range_eq_univ.symm ▸ mem_univ _)
    rw [h1, S.eF.apply_symm_apply]
  have hdom_symm : ∀ z : E, (domChart.extend I).symm z = eM.symm (S.eE.symm (Φ.symm (S.eE z))) :=
    fun z => by
      change eM.symm (S.eE.symm (Φ.symm (S.eE (I (I.symm z))))) = _
      rw [I.right_inv (I.range_eq_univ.symm ▸ mem_univ z)]
  have hwritten : ∀ z ∈ (domChart.extend I).target,
      S.eF (codChart.extend J (f ((domChart.extend I).symm z))) = ((S.eE z).1, 0) := by
    intro z hz
    have hz_box : S.eE z ∈ Ω_U ×ˢ Ω_V := by rwa [hdom_tgt] at hz
    rw [hcod_apply, hdom_symm]
    exact (hnormal (S.eE z) hz_box).2
  exact ⟨⟨S.U, S.V, S.W, S.eE, S.eF, hfinrank_U, domChart, codChart, Ω_U, Ω_V,
    hΩ_U_open, hΩ_V_open, hx_dom, hfx_cod, hdom_mem, hcod_mem, hmapsTo, hdom_tgt, hwritten⟩⟩

/-- Choose a `ConstantRankCharts` witness given by the **Rank Theorem (Lee Thm. 4.12)**. -/
noncomputable def constantRankCharts
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {x : M} {r : ℕ}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
    (hrank : ∀ᶠ y in 𝓝 x,
      Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) = r) :
    ConstantRankCharts I J n f x r :=
  Classical.choice (rank_theorem hn hf hrank)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E''] in
/-- On the domain chart of `ConstantRankCharts`, `f` has the exact normal form
`eF (codChart.extend J (f p)) = ((eE (domChart.extend I p)).1, 0)` for all `p ∈ domChart.source`. -/
lemma ConstantRankCharts.apply_eq
    [I.Boundaryless] [J.Boundaryless]
    {f : M → N} {x : M} {r : ℕ} (C : ConstantRankCharts I J n f x r)
    {p : M} (hp : p ∈ C.domChart.source) :
    C.eF (C.codChart.extend J (f p)) = ((C.eE (C.domChart.extend I p)).1, 0) := by
  have hz : C.domChart.extend I p ∈ (C.domChart.extend I).target :=
    (C.domChart.extend I).map_source (by rwa [OpenPartialHomeomorph.extend_source])
  have hleft : (C.domChart.extend I).symm (C.domChart.extend I p) = p :=
    (C.domChart.extend I).left_inv (by rwa [OpenPartialHomeomorph.extend_source])
  have h := C.writtenInCharts _ hz
  rwa [hleft] at h

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E''] in
/-- **Slice property of constant-rank charts**: two points `p, q ∈ C.domChart.source` have the same
image `f p = f q` if and only if they have the same `U`-coordinate in `C.domChart`. -/
lemma ConstantRankCharts.eq_iff_fst_eq
    [I.Boundaryless] [J.Boundaryless]
    {f : M → N} {x : M} {r : ℕ} (C : ConstantRankCharts I J n f x r)
    {p q : M} (hp : p ∈ C.domChart.source) (hq : q ∈ C.domChart.source) :
    f p = f q ↔ (C.eE (C.domChart.extend I p)).1 = (C.eE (C.domChart.extend I q)).1 := by
  have hfp : f p ∈ (C.codChart.extend J).source := by
    rw [OpenPartialHomeomorph.extend_source]; exact C.mapsTo_source hp
  have hfq : f q ∈ (C.codChart.extend J).source := by
    rw [OpenPartialHomeomorph.extend_source]; exact C.mapsTo_source hq
  constructor
  · intro h
    have h1 := C.apply_eq hp
    have h2 := C.apply_eq hq
    rw [h] at h1
    exact congrArg (Prod.fst : C.U × C.W → C.U) (h1.symm.trans h2)
  · intro h
    have h1 : C.eF (C.codChart.extend J (f p)) = C.eF (C.codChart.extend J (f q)) := by
      rw [C.apply_eq hp, C.apply_eq hq, h]
    exact (C.codChart.extend J).injOn hfp hfq (C.eF.injective h1)

/-- Constant-rank charts from global `ContMDiff` and global constant rank. -/
noncomputable def constantRankCharts_of_contMDiff
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ y : M, Module.finrank 𝕜 (LinearMap.range (mfderiv I J f y).toLinearMap) = r)
    (x : M) : ConstantRankCharts I J n f x r :=
  constantRankCharts hn (Filter.Eventually.of_forall fun y => hf y)
    (Filter.Eventually.of_forall hrank)

end RankTheorem

section GlobalRankTheorem

universe u_E

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type u_E} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 E'' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- **Global Rank Theorem, part (b) (Lee Thm. 4.14)**: if `f : M → N` is an injective `C^n`
(`n ≠ 0`) map of constant rank `r` between finite-dimensional boundaryless manifolds over `ℝ` or
`ℂ`, then `f` is a `C^n` immersion. -/
theorem isImmersion_of_injective_of_constantRank
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) {f : M → N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ x : M, Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) = r)
    (hinj : Function.Injective f) :
    Manifold.IsImmersion I J n f := by
  rw [isImmersion_iff_injective_mfderiv hn]
  refine ⟨hf, fun x => ?_⟩
  let C := constantRankCharts_of_contMDiff hn hf hrank x
  have hfinrank_V : Module.finrank 𝕜 C.V = 0 := by
    by_contra hV
    have hV_pos : 0 < Module.finrank 𝕜 C.V := Nat.pos_of_ne_zero hV
    have hV_nontriv : Nontrivial C.V := Module.nontrivial_of_finrank_pos hV_pos
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : C.V)
    let z₀ : E := C.domChart.extend I x
    have hz₀_tgt : z₀ ∈ (C.domChart.extend I).target :=
      (C.domChart.extend I).map_source (by
        rw [OpenPartialHomeomorph.extend_source]; exact C.mem_domChart_source)
    have hbox₀ : C.eE z₀ ∈ C.Ω_U ×ˢ C.Ω_V := by rwa [C.domChart_target_eq] at hz₀_tgt
    have hnhds : C.Ω_V ∈ 𝓝 (C.eE z₀).2 := C.isOpen_Ω_V.mem_nhds hbox₀.2
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let t : ℝ := ε / (2 * ‖v₀‖)
    have ht_pos : 0 < t := div_pos hε_pos (mul_pos two_pos (norm_pos_iff.mpr hv₀))
    let w : C.V := (C.eE z₀).2 + (t : 𝕜) • v₀
    have hw_mem : w ∈ C.Ω_V := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w - (C.eE z₀).2 = (t : 𝕜) • v₀ := add_sub_cancel_left _ _
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos]
      have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
      calc
        ε / (2 * ‖v₀‖) * ‖v₀‖ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε_pos
    let z₁ : E := C.eE.symm ((C.eE z₀).1, w)
    have hz₁_tgt : z₁ ∈ (C.domChart.extend I).target := by
      rw [C.domChart_target_eq, Set.mem_preimage, C.eE.apply_symm_apply]
      exact ⟨hbox₀.1, hw_mem⟩
    let y : M := (C.domChart.extend I).symm z₁
    have hy_src : y ∈ C.domChart.source := by
      have h := (C.domChart.extend I).map_target hz₁_tgt
      rwa [OpenPartialHomeomorph.extend_source] at h
    have hy_coord : C.domChart.extend I y = z₁ := (C.domChart.extend I).right_inv hz₁_tgt
    have hfy_eq : f y = f x := by
      rw [C.eq_iff_fst_eq hy_src C.mem_domChart_source, hy_coord]
      simp [z₁, z₀]
    have hy_eq_x : y = x := hinj hfy_eq
    have hz₁_eq_z₀ : z₁ = z₀ := by rw [← hy_coord, hy_eq_x]
    have hw_eq : w = (C.eE z₀).2 := by
      have := congrArg (fun z => (C.eE z).2) hz₁_eq_z₀
      simpa [z₁] using this
    have htv0 : (t : 𝕜) • v₀ = 0 := by
      have := sub_eq_zero.mpr hw_eq
      rwa [add_sub_cancel_left] at this
    rcases smul_eq_zero.mp htv0 with ht0 | hv0
    · exact ht_pos.ne' (RCLike.ofReal_eq_zero.mp ht0)
    · exact hv₀ hv0
  have hfinrank_E : Module.finrank 𝕜 E = r := by
    have h1 := C.eE.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, C.finrank_U, hfinrank_V, add_zero] at h1
    exact h1
  have hfinrank_T : Module.finrank 𝕜 (TangentSpace I x) = r := by
    rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hfinrank_E]
  have hker_zero : Module.finrank 𝕜 (LinearMap.ker (mfderiv I J f x).toLinearMap) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv I J f x).toLinearMap
    rw [hrank x, hfinrank_T] at hrn
    omega
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp hker_zero

/-- **Global Rank Theorem, part (a) (Lee Thm. 4.14)**: if `f : M → N` is a surjective `C^n`
(`n ≠ 0`) map of constant rank `r` from a second-countable finite-dimensional boundaryless
manifold `M` to a Hausdorff (`T2Space`) finite-dimensional boundaryless manifold `N` over `ℝ` or
`ℂ`, then `f` is a `C^n` submersion at every point. -/
theorem isSubmersionAt_of_surjective_of_constantRank
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    [SecondCountableTopology M] [T2Space N]
    (hn : n ≠ 0) {f : M → N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ x : M, Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) = r)
    (hsurj : Function.Surjective f) :
    ∀ x : M, Manifold.IsSubmersionAt I J n f x := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  intro x₀
  rw [isSubmersionAt_iff_surjective_mfderiv hn]
  refine ⟨Filter.Eventually.of_forall fun y => hf y, ?_⟩
  -- It suffices to show r = finrank 𝕜 E''.
  suffices hr_eq : r = Module.finrank 𝕜 E'' by
    have hT : Module.finrank 𝕜 (TangentSpace J (f x₀)) = r := by
      rw [(tangentSpaceCastModel J (f x₀)).toLinearEquiv.finrank_eq, hr_eq]
    have htop : LinearMap.range (mfderiv I J f x₀).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((hrank x₀).trans hT.symm)
    exact LinearMap.range_eq_top.mp htop
  by_contra hr_ne
  -- Establish locally compact space on M and N (hence BaireSpace N).
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have : ProperSpace E'' := FiniteDimensional.proper_rclike 𝕜 E''
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  have : BaireSpace N := BaireSpace.of_t2Space_locallyCompactSpace
  -- For every p : M, pick compact neighborhood K p ⊆ (C p).domChart.source.
  have hK_exists : ∀ p : M, ∃ K : Set M,
      IsCompact K ∧ K ∈ 𝓝 p ∧
      ∃ C : ConstantRankCharts I J n f p r, K ⊆ C.domChart.source := by
    intro p
    let C := constantRankCharts_of_contMDiff hn hf hrank p
    obtain ⟨K, hK_comp, hK_int, hK_sub⟩ :=
      exists_compact_subset C.domChart.open_source C.mem_domChart_source
    exact ⟨K, hK_comp, mem_interior_iff_mem_nhds.mp hK_int, C, hK_sub⟩
  choose K hK_comp hK_nhds hK_chart using hK_exists
  -- Cover M by open sets interior (K p) and extract a countable subcover.
  have hcover : (⋃ p : M, interior (K p)) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨p, mem_interior_iff_mem_nhds.mpr (hK_nhds p)⟩
  obtain ⟨T, hT_count, hT_cover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun p : M => interior (K p))
      (fun _ => isOpen_interior)
  rw [hcover] at hT_cover
  -- Therefore N = ⋃ p : T, f '' K p.
  have hN_cover : (⋃ p : T, f '' K p.1) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨m, rfl⟩ := hsurj y
    have hm : m ∈ ⋃ p ∈ T, interior (K p) := hT_cover.symm ▸ Set.mem_univ m
    simp only [Set.mem_iUnion] at hm
    obtain ⟨p, hpT, hm_int⟩ := hm
    exact ⟨⟨p, hpT⟩, m, interior_subset hm_int, rfl⟩
  -- Each f '' K p is closed and has empty interior in N.
  have hclosed : ∀ p : T, IsClosed (f '' K p.1) := fun p =>
    ((hK_comp p.1).image hf.continuous).isClosed
  have hempty_int : ∀ p : T, interior (f '' K p.1) = ∅ := by
    intro p
    obtain ⟨C, hK_sub⟩ := hK_chart p.1
    by_contra hne
    obtain ⟨y, hy_int⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hsub_cod : f '' K p.1 ⊆ C.codChart.source := by
      rintro _ ⟨q, hqK, rfl⟩
      exact C.mapsTo_source (hK_sub hqK)
    have hint_sub : interior (f '' K p.1) ⊆ C.codChart.source :=
      interior_subset.trans hsub_cod
    have hy_cod : y ∈ C.codChart.source := hint_sub hy_int
    -- In codChart coordinates, f '' K p lies in U × {0}.
    have hsnd_zero : ∀ z ∈ f '' K p.1, (C.eF (C.codChart.extend J z)).2 = 0 := by
      rintro _ ⟨q, hqK, rfl⟩
      rw [C.apply_eq (hK_sub hqK)]
    -- Yet interior (f '' K p) maps to an open neighborhood of C.eF (C.codChart.extend J y).
    let eN := chartExtendOpenPartialHomeomorph J C.codChart
    have hopen_img : IsOpen (C.eF '' (eN '' interior (f '' K p.1))) := by
      have h1 : IsOpen (eN '' interior (f '' K p.1)) := by
        rw [eN.isOpen_image_iff_of_subset_source hint_sub]
        exact isOpen_interior
      exact C.eF.toHomeomorph.isOpenMap _ h1
    let w₀_pair : C.U × C.W := C.eF (eN y)
    have hw₀_mem : w₀_pair ∈ C.eF '' (eN '' interior (f '' K p.1)) :=
      ⟨eN y, ⟨y, hy_int, rfl⟩, rfl⟩
    have hw₀_snd : w₀_pair.2 = 0 := hsnd_zero y (interior_subset hy_int)
    -- Since r ≠ finrank 𝕜 E'' and finrank U + finrank W = finrank E'', W is nontrivial.
    have hW_pos : 0 < Module.finrank 𝕜 C.W := by
      have h1 := C.eF.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, C.finrank_U] at h1
      omega
    have : Nontrivial C.W := Module.nontrivial_of_finrank_pos hW_pos
    obtain ⟨v, hv⟩ := exists_ne (0 : C.W)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen_img w₀_pair hw₀_mem
    let t : ℝ := ε / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hε_pos (mul_pos two_pos (norm_pos_iff.mpr hv))
    let pt : C.U × C.W := (w₀_pair.1, (t : 𝕜) • v)
    have hpt_ball : pt ∈ Metric.ball w₀_pair ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : pt - w₀_pair = (0, (t : 𝕜) • v) := by
        ext
        · simp [pt]
        · simp [pt, hw₀_snd]
      rw [hsub, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
        norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos]
      have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      calc
        ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε_pos
    obtain ⟨_, ⟨z, hz_int, rfl⟩, hpt_eq⟩ := hball hpt_ball
    have htv0 : (t : 𝕜) • v = 0 := by
      have h1 := congrArg Prod.snd hpt_eq
      have h2 := hsnd_zero z (interior_subset hz_int)
      exact h1.symm.trans h2
    rcases smul_eq_zero.mp htv0 with ht0 | hv0
    · exact ht_pos.ne' (RCLike.ofReal_eq_zero.mp ht0)
    · exact hv hv0
  -- Contradict the Baire Category Theorem on N.
  have : Countable T := hT_count.to_subtype
  have : Nonempty N := ⟨f x₀⟩
  have hbaire := nonempty_interior_of_iUnion_of_closed hclosed hN_cover
  obtain ⟨p, hp⟩ := hbaire
  rw [hempty_int p] at hp
  exact Set.not_nonempty_empty hp

/-- Uniform-complement form of **Global Rank Theorem, part (a)**: a surjective `C^n` constant-rank
map from a second-countable manifold to a `T2` manifold is a `C^n` submersion at every point with
uniform complement `ULift (Fin (finrank 𝕜 E - finrank 𝕜 E'') → 𝕜)`. -/
theorem isSubmersionAtOfComplement_of_surjective_of_constantRank
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    [SecondCountableTopology M] [T2Space N]
    (hn : n ≠ 0) {f : M → N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ x : M, Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) = r)
    (hsurj : Function.Surjective f) :
    ∀ x : M, Manifold.IsSubmersionAtOfComplement
      (ULift.{u_E} (Fin (Module.finrank 𝕜 E - Module.finrank 𝕜 E'') → 𝕜)) I J n f x := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have hsub := isSubmersionAt_of_surjective_of_constantRank hn hf hrank hsurj
  have hsurj_mf : ∀ x : M, Function.Surjective (mfderiv I J f x) := fun x =>
    (isSubmersionAt_iff_surjective_mfderiv hn).mp (hsub x) |>.2
  exact forall_isSubmersionAtOfComplement_of_surjective_mfderiv hn hf hsurj_mf

/-- **Global Rank Theorem, part (c) (Lee Thm. 4.14)**: a bijective `C^n` (`n ≠ 0`) map of constant
rank between a second-countable manifold and a Hausdorff manifold over `ℝ` or `ℂ` is a `C^n`
diffeomorphism `M ≃ₘ^n⟮I, J⟯ N`. -/
noncomputable def diffeomorphOfBijectiveOfConstantRank
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    [SecondCountableTopology M] [T2Space N]
    (hn : n ≠ 0) {f : M → N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ x : M, Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) = r)
    (hbij : Function.Bijective f) :
    M ≃ₘ^n⟮I, J⟯ N := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have : CompleteSpace E'' := FiniteDimensional.complete 𝕜 E''
  have himm := isImmersion_of_injective_of_constantRank hn hf hrank hbij.1
  have hsub := isSubmersionAt_of_surjective_of_constantRank hn hf hrank hbij.2
  have hinv : ∀ x : M, (mfderiv I J f x).IsInvertible := fun x => by
    have hinj_mf : Function.Injective (mfderiv I J f x) :=
      (isImmersion_iff_injective_mfderiv hn).mp himm |>.2 x
    have hsurj_mf : Function.Surjective (mfderiv I J f x) :=
      (isSubmersionAt_iff_surjective_mfderiv hn).mp (hsub x) |>.2
    let e₁ : TangentSpace I x ≃L[𝕜] E := tangentSpaceCastModel I x
    let e₂ : TangentSpace J (f x) ≃L[𝕜] E'' := tangentSpaceCastModel J (f x)
    let L : E →L[𝕜] E'' := (e₂ : TangentSpace J (f x) →L[𝕜] E'') ∘L
      (mfderiv I J f x) ∘L (e₁.symm : E →L[𝕜] TangentSpace I x)
    have hL_bij : Function.Bijective L.toLinearMap :=
      (e₂.bijective.comp ⟨hinj_mf, hsurj_mf⟩).comp e₁.symm.bijective
    let eL : E ≃L[𝕜] E'' := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
    refine ⟨e₁.trans (eL.trans e₂.symm), ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change e₂.symm (e₂ (mfderiv I J f x (e₁.symm (e₁ v)))) = mfderiv I J f x v
    simp
  exact diffeomorphOfBijectiveOfIsInvertibleMFDeriv hn hf hinv hbij

@[simp]
lemma diffeomorphOfBijectiveOfConstantRank_apply
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    [SecondCountableTopology M] [T2Space N]
    (hn : n ≠ 0) {f : M → N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ x : M, Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) = r)
    (hbij : Function.Bijective f) (x : M) :
    diffeomorphOfBijectiveOfConstantRank hn hf hrank hbij x = f x := rfl

/-- Equal-dimension variant of **Global Rank Theorem, part (c)** without topological countability
or separation assumptions: a bijective `C^n` (`n ≠ 0`) constant-rank map between boundaryless
manifolds of equal finite dimension is a `C^n` diffeomorphism. -/
noncomputable def diffeomorphOfBijectiveOfConstantRankOfEqualDim
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
    (hn : n ≠ 0) (hdim : Module.finrank 𝕜 E = Module.finrank 𝕜 E'')
    {f : M → N} {r : ℕ}
    (hf : ContMDiff I J n f)
    (hrank : ∀ x : M, Module.finrank 𝕜 (LinearMap.range (mfderiv I J f x).toLinearMap) = r)
    (hbij : Function.Bijective f) :
    M ≃ₘ^n⟮I, J⟯ N := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  have : CompleteSpace E'' := FiniteDimensional.complete 𝕜 E''
  have himm := isImmersion_of_injective_of_constantRank hn hf hrank hbij.1
  have hinv : ∀ x : M, (mfderiv I J f x).IsInvertible := fun x => by
    have hinj_mf : Function.Injective (mfderiv I J f x) :=
      (isImmersion_iff_injective_mfderiv hn).mp himm |>.2 x
    have hdim_T : Module.finrank 𝕜 (TangentSpace I x) = Module.finrank 𝕜 (TangentSpace J (f x)) := by
      rw [(tangentSpaceCastModel I x).toLinearEquiv.finrank_eq,
        (tangentSpaceCastModel J (f x)).toLinearEquiv.finrank_eq, hdim]
    have hsurj_mf : Function.Surjective (mfderiv I J f x) :=
      LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_T |>.mp hinj_mf
    let e₁ : TangentSpace I x ≃L[𝕜] E := tangentSpaceCastModel I x
    let e₂ : TangentSpace J (f x) ≃L[𝕜] E'' := tangentSpaceCastModel J (f x)
    let L : E →L[𝕜] E'' := (e₂ : TangentSpace J (f x) →L[𝕜] E'') ∘L
      (mfderiv I J f x) ∘L (e₁.symm : E →L[𝕜] TangentSpace I x)
    have hL_bij : Function.Bijective L.toLinearMap :=
      (e₂.bijective.comp ⟨hinj_mf, hsurj_mf⟩).comp e₁.symm.bijective
    let eL : E ≃L[𝕜] E'' := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
    refine ⟨e₁.trans (eL.trans e₂.symm), ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    change e₂.symm (e₂ (mfderiv I J f x (e₁.symm (e₁ v)))) = mfderiv I J f x v
    simp
  exact diffeomorphOfBijectiveOfIsInvertibleMFDeriv hn hf hinv hbij

end GlobalRankTheorem

end TruthMines.Core.Geometry.ConstantRank
