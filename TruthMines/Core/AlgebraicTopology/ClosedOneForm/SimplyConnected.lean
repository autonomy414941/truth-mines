/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicTopology.ClosedOneForm.ManifoldOneForm

/-!
# Exactness of Closed 1-Forms on Simply Connected Manifolds and Open Sets

This module establishes the global exactness of smooth closed `1`-forms on simply connected
boundaryless smooth manifolds and on simply connected open subsets of arbitrary real normed spaces
(J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013, Chapter 11:
Theorem 11.39, Theorem 11.42, Theorem 11.49, Corollary 11.50).

## Main Results

### Smooth Manifolds
* `exists_const_sub_of_hasMFDerivAt` and `sub_eq_const_of_mfderiv_eq`: any two primitives of the
  same `1`-form on a connected boundaryless smooth manifold differ by a constant.
* `exists_primitive_of_simplyConnected`: on any simply connected boundaryless smooth manifold `M`,
  every smooth (`C^∞`) closed `1`-form `ω` is globally exact
  (`∃ f, ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧ ∀ x, mfderiv I 𝓘(ℝ, ℝ) f x = ω x`).
* `exists_unique_primitive_of_simplyConnected`: unique smooth primitive normalized at a basepoint.
* `exists_primitive_of_simplyConnected_C1`: `C¹` closed `1`-forms on simply connected manifolds
  admit global differentiable primitives.

### Open Subsets of Real Normed Spaces
* `openLocallyExactSystem`, `openPathIntegral`, `openPathIntegral_eq_of_homotopic`,
  `openPathIntegral_eq_integral`: subdivision line integral of a `C¹` closed `1`-form on an open
  subset `U ⊆ E` along continuous paths, homotopy invariance, and agreement with
  `∫ t in 0..1, ω (Γ t) (deriv Γ t)` along `C¹` curves.
* `openPeriodHom` and `openPeriodHomAb`: period homomorphism
  `FundamentalGroup U x₀ →* Multiplicative ℝ` factoring through `Abelianization`.
* `isExactOn_iff_openPeriodHom_eq_one` and `isExactOn_contDiffOn_iff_openPeriodHom_eq_one`:
  characterization of global exactness on path-connected open sets by vanishing periods.
* `exists_primitive_on_simplyConnected_open`,
  `exists_primitive_on_simplyConnected_open_of_contDiffOn`, and
  `exists_primitive_altOneForm_on_simplyConnected_open`: every closed `1`-form on a simply
  connected open subset `U ⊆ E` is globally exact on `U`, in both `E → E →L[ℝ] ℝ` and Mathlib's
  `extDeriv` alternating-form formulations.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.ClosedOneForm

open Filter MeasureTheory Set
open scoped Manifold Topology

section SimplyConnectedManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- Any two global primitives of the same `1`-form on a connected boundaryless smooth manifold
differ by a constant. -/
theorem exists_const_sub_of_hasMFDerivAt [PreconnectedSpace M]
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ} {f₁ f₂ : M → ℝ}
    (hf₁ : ∀ x : M, HasMFDerivAt I 𝓘(ℝ, ℝ) f₁ x (ω x))
    (hf₂ : ∀ x : M, HasMFDerivAt I 𝓘(ℝ, ℝ) f₂ x (ω x)) :
    ∃ c : ℝ, ∀ x : M, f₁ x - f₂ x = c := by
  by_cases hne : Nonempty M
  · rcases hne with ⟨x₀⟩
    have hlc : IsLocallyConstant (fun x : M => f₁ x - f₂ x) :=
      (isLocallyConstant_sub_of_hasMFDerivAt isOpen_univ (fun x _ => hf₁ x) (fun x _ => hf₂ x)).comp_continuous
        (continuous_id.subtype_mk (fun _ => Set.mem_univ _))
    refine ⟨f₁ x₀ - f₂ x₀, fun x => ?_⟩
    exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀)
  · exact ⟨0, fun x => (hne ⟨x⟩).elim⟩

/-- If two differentiable real-valued functions on a connected boundaryless smooth manifold have
the same exterior derivative everywhere, then they differ by a constant. -/
theorem sub_eq_const_of_mfderiv_eq [PreconnectedSpace M] {f₁ f₂ : M → ℝ}
    (hf₁ : MDifferentiable I 𝓘(ℝ, ℝ) f₁) (hf₂ : MDifferentiable I 𝓘(ℝ, ℝ) f₂)
    (heq : ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f₁ x = mfderiv I 𝓘(ℝ, ℝ) f₂ x) :
    ∃ c : ℝ, ∀ x : M, f₁ x - f₂ x = c := by
  let ω : (x : M) → TangentSpace I x →L[ℝ] ℝ := fun x =>
    (NormedSpace.fromTangentSpace (f₁ x)).toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, ℝ) f₁ x)
  have h1 : ∀ x : M, HasMFDerivAt I 𝓘(ℝ, ℝ) f₁ x (ω x) := fun x => (hf₁ x).hasMFDerivAt
  have h2 : ∀ x : M, HasMFDerivAt I 𝓘(ℝ, ℝ) f₂ x (ω x) := fun x => by
    have h := (hf₂ x).hasMFDerivAt
    rw [← heq x] at h
    exact h
  exact exists_const_sub_of_hasMFDerivAt h1 h2

/-- Two differentiable primitives of the same `1`-form on a connected boundaryless smooth manifold
that agree at one point are identical. -/
theorem eq_of_mfderiv_eq_of_eq_at [PreconnectedSpace M] {f₁ f₂ : M → ℝ}
    (hf₁ : MDifferentiable I 𝓘(ℝ, ℝ) f₁) (hf₂ : MDifferentiable I 𝓘(ℝ, ℝ) f₂)
    (heq : ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f₁ x = mfderiv I 𝓘(ℝ, ℝ) f₂ x)
    {x₀ : M} (h0 : f₁ x₀ = f₂ x₀) : f₁ = f₂ := by
  obtain ⟨c, hc⟩ := sub_eq_const_of_mfderiv_eq hf₁ hf₂ heq
  have hc0 : c = 0 := by
    have h := hc x₀
    linarith
  funext x
  have h := hc x
  linarith

/-- **Global Exactness of Smooth Closed `1`-Forms on Simply Connected Manifolds**:
On any simply connected boundaryless smooth manifold `M`, every smooth (`C^∞`) closed `1`-form `ω`
is globally exact. -/
theorem exists_primitive_of_simplyConnected [SimplyConnectedSpace M]
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I (⊤ : ℕ∞) ω) (hclosed : IsClosedOneForm I ω) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧ ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f x = ω x := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  rw [isExact_iff_periodHom_eq_one hω hclosed x₀]
  exact (manifoldLocallyExactSystem (hω.of_le (by simp)) hclosed).periodHom_eq_one_of_simplyConnected x₀

/-- Existence and uniqueness of a smooth primitive normalized at a basepoint `x₀` on a simply
connected boundaryless smooth manifold. -/
theorem exists_unique_primitive_of_simplyConnected [SimplyConnectedSpace M]
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I (⊤ : ℕ∞) ω) (hclosed : IsClosedOneForm I ω)
    (x₀ : M) (c₀ : ℝ) :
    ∃! f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧
      (∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f x = ω x) ∧ f x₀ = c₀ := by
  obtain ⟨f, hf_sm, hf_deriv⟩ := exists_primitive_of_simplyConnected hω hclosed
  let g : M → ℝ := fun x => f x + (c₀ - f x₀)
  have hg_sm : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) g := hf_sm.add contMDiff_const
  have hg_deriv : ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) g x = ω x := by
    intro x
    have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) f x (ω x) := by
      rw [← hf_deriv x]
      exact (hf_sm.mdifferentiable (by simp) x).hasMFDerivAt
    have hconst : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun _ : M => c₀ - f x₀) x
        (0 : TangentSpace I x →L[ℝ] ℝ) := hasMFDerivAt_const (c₀ - f x₀) x
    have hsum : HasMFDerivAt I 𝓘(ℝ, ℝ) g x (ω x + (0 : TangentSpace I x →L[ℝ] ℝ)) :=
      h1.add hconst
    rw [add_zero] at hsum
    exact hsum.mfderiv
  have hg0 : g x₀ = c₀ := by simp [g]
  refine ⟨g, ⟨hg_sm, hg_deriv, hg0⟩, ?_⟩
  rintro h ⟨hh_sm, hh_deriv, hh0⟩
  exact eq_of_mfderiv_eq_of_eq_at
    (hh_sm.mdifferentiable (by simp)) (hg_sm.mdifferentiable (by simp))
    (fun x => by rw [hh_deriv x, hg_deriv x]) (by rw [hh0, hg0])

/-- **Global Exactness of `C¹` Closed `1`-Forms on Simply Connected Manifolds**:
On any simply connected boundaryless smooth manifold `M`, every `C¹` closed `1`-form `ω` admits a
global `C²` primitive `f` (`ContMDiff I 𝓘(ℝ, ℝ) 2 f`) with `mfderiv I 𝓘(ℝ, ℝ) f x = ω x` everywhere. -/
theorem exists_primitive_of_simplyConnected_C1 [SimplyConnectedSpace M]
    {ω : (x : M) → TangentSpace I x →L[ℝ] ℝ}
    (hω : IsSmoothOneForm I 1 ω) (hclosed : IsClosedOneForm I ω) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 f ∧ ∀ x : M, mfderiv I 𝓘(ℝ, ℝ) f x = ω x := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := M)
  let S := manifoldLocallyExactSystem hω hclosed
  have hper : S.periodHom x₀ = 1 := S.periodHom_eq_one_of_simplyConnected x₀
  let F : M → ℝ := S.globalPrimitive x₀
  have hloc : ∀ x : M, ∃ (U : Set M) (f : M → ℝ) (c : ℝ),
      IsOpen U ∧ x ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U ∧
      (∀ y ∈ U, HasMFDerivAt I 𝓘(ℝ, ℝ) f y (ω y)) ∧ ∀ y ∈ U, F y = f y + c := by
    intro x
    obtain ⟨U, f, hU_open, hU_pc, hxU, hf_c2, hf_deriv⟩ :=
      exists_localPrimitive_of_isClosedOneForm hω hclosed x
    exact ⟨U, f, F x - f x, hU_open, hxU, hf_c2, hf_deriv,
      S.globalPrimitive_eq_local_add_const hper ⟨hU_open, hf_deriv⟩ Set.Subset.rfl hU_pc hxU⟩
  refine ⟨F, ?_, ?_⟩
  · intro x
    obtain ⟨U, f, c, hU_open, hxU, hf_c2, _, hFeq⟩ := hloc x
    have hev : F =ᶠ[𝓝 x] fun y => f y + c := Filter.eventually_of_mem (hU_open.mem_nhds hxU) hFeq
    have hf_at : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => f y + c) x :=
      (hf_c2.contMDiffAt (hU_open.mem_nhds hxU)).add contMDiffAt_const
    exact (hf_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro x
    obtain ⟨U, f, c, hU_open, hxU, _, hf_deriv, hFeq⟩ := hloc x
    have hev : F =ᶠ[𝓝 x] fun y => f y + c := Filter.eventually_of_mem (hU_open.mem_nhds hxU) hFeq
    have hconst : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun _ : M => c) x (0 : TangentSpace I x →L[ℝ] ℝ) :=
      hasMFDerivAt_const c x
    have hsum : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y => f y + c) x
        (ω x + (0 : TangentSpace I x →L[ℝ] ℝ)) := (hf_deriv x hxU).add hconst
    rw [add_zero] at hsum
    exact (hsum.congr_of_eventuallyEq hev).mfderiv

end SimplyConnectedManifold

section SimplyConnectedSmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

/-- **Global Exactness of Closed `CoefficientSmoothForm E M ℝ 1` on Simply Connected Manifolds**:
Every closed smooth real-valued `1`-form `α : CoefficientSmoothForm E M ℝ 1`
(`α.exteriorDerivative.field = 0`) on a simply connected smooth manifold `M` admits a smooth global
primitive `f : M → ℝ` whose differential equals `α`. -/
theorem exists_primitive_of_simplyConnected_coefficientSmoothForm [SimplyConnectedSpace M]
    (α : TruthMines.Core.AlgebraicGeometry.Hodge.CoefficientSmoothForm E M ℝ 1)
    (hclosed : α.exteriorDerivative.field = 0) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f ∧
      toAltOneFormField (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f) = α.field := by
  have hsm : IsSmoothOneForm 𝓘(ℝ, E) (⊤ : ℕ∞) (fromAltOneFormField α.field) :=
    (isSmoothOneForm_iff_mem_coefficientSmoothFormSubmodule _).mpr
      (by simp [toAltOneFormField_fromAltOneFormField])
  have hcl : IsClosedOneForm 𝓘(ℝ, E) (fromAltOneFormField α.field) :=
    (isClosedOneForm_iff_exteriorDerivative_eq_zero α).mpr hclosed
  obtain ⟨f, hf_sm, hf_deriv⟩ := exists_primitive_of_simplyConnected hsm hcl
  refine ⟨f, hf_sm, ?_⟩
  funext x
  rw [← toAltOneFormField_fromAltOneFormField α.field]
  exact congrArg (fun g => toAltOneFormField g x) (funext hf_deriv)

end SimplyConnectedSmoothForm

section OpenSetNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical `LocallyExactSystem` on an open subset `U` of a real normed space `E` for a `C¹`
closed `1`-form `ω : E → E →L[ℝ] ℝ`. -/
noncomputable def openLocallyExactSystem {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) :
    LocallyExactSystem U where
  IsLocalPrimitive V f :=
    IsOpen V ∧ ∃ F : E → ℝ, (∀ x ∈ V, F x.1 = f x) ∧ ∀ x ∈ V, HasFDerivAt F (ω x.1) x.1
  isOpen_of_isLocalPrimitive h := h.1
  exists_local x := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.1 x.2
    have hsym_ball : ∀ y ∈ Metric.ball x.1 r, ∀ v w,
        fderiv ℝ ω y v w = fderiv ℝ ω y w v :=
      fun y hy => (extDeriv_toAltOneForm_eq_zero_iff
        (((hω.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt one_ne_zero)).mp
        (hclosed y (hball hy))
    obtain ⟨F, hF_fd⟩ := (convex_ball x.1 r).exists_forall_hasFDerivAt_of_fderiv_symmetric
      Metric.isOpen_ball ((hω.mono hball).differentiableOn one_ne_zero) hsym_ball
    refine ⟨Subtype.val ⁻¹' Metric.ball x.1 r, fun y => F y.1, Metric.mem_ball_self hr,
      Metric.isOpen_ball.preimage continuous_subtype_val, F, fun _ _ => rfl,
      fun y hy => hF_fd y.1 hy⟩
  locallyConstant_sub := by
    rintro V₁ V₂ f₁ f₂ ⟨hV₁, F₁, hF₁_eq, hF₁_fd⟩ ⟨hV₂, F₂, hF₂_eq, hF₂_fd⟩
    let W : Set E := Subtype.val '' (V₁ ∩ V₂)
    have hW_open : IsOpen W := hU.isOpenMap_subtype_val _ (hV₁.inter hV₂)
    have hW_fd1 : ∀ y ∈ W, HasFDerivAt F₁ (ω y) y := by
      rintro y ⟨x, hx, rfl⟩
      exact hF₁_fd x hx.1
    have hW_fd2 : ∀ y ∈ W, HasFDerivAt F₂ (ω y) y := by
      rintro y ⟨x, hx, rfl⟩
      exact hF₂_fd x hx.2
    have hlcW : IsLocallyConstant (fun y : W => F₁ y.1 - F₂ y.1) :=
      isLocallyConstant_sub_of_hasFDerivAt hW_open hW_fd1 hW_fd2
    let ι : ↥(V₁ ∩ V₂) → W := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
    have hι_cont : Continuous ι :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hlc := hlcW.comp_continuous hι_cont
    have hfun : (fun p : ↥(V₁ ∩ V₂) => f₁ p.1 - f₂ p.1) = fun p => F₁ (ι p).1 - F₂ (ι p).1 := by
      funext p
      rw [hF₁_eq p.1 p.2.1, hF₂_eq p.1 p.2.2]
    rwa [hfun]

/-- Line integral of a `C¹` closed `1`-form `ω` on an open set `U ⊆ E` along any continuous path
`γ : Path a b` in `U`. -/
noncomputable def openPathIntegral {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {a b : U} (γ : Path a b) : ℝ :=
  (openLocallyExactSystem hU hω hclosed).pathIntegral γ

@[simp]
theorem openPathIntegral_refl {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) (a : U) :
    openPathIntegral hU hω hclosed (Path.refl a) = 0 :=
  (openLocallyExactSystem hU hω hclosed).pathIntegral_refl a

theorem openPathIntegral_trans {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {a b c : U} (γ₁ : Path a b) (γ₂ : Path b c) :
    openPathIntegral hU hω hclosed (γ₁.trans γ₂) =
      openPathIntegral hU hω hclosed γ₁ + openPathIntegral hU hω hclosed γ₂ :=
  (openLocallyExactSystem hU hω hclosed).pathIntegral_trans γ₁ γ₂

theorem openPathIntegral_symm {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {a b : U} (γ : Path a b) :
    openPathIntegral hU hω hclosed γ.symm = - openPathIntegral hU hω hclosed γ :=
  (openLocallyExactSystem hU hω hclosed).pathIntegral_symm γ

/-- Homotopy invariance of line integrals of closed `1`-forms on open sets in real normed spaces. -/
theorem openPathIntegral_eq_of_homotopic {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {a b : U} {γ₀ γ₁ : Path a b} (h : Path.Homotopic γ₀ γ₁) :
    openPathIntegral hU hω hclosed γ₀ = openPathIntegral hU hω hclosed γ₁ :=
  (openLocallyExactSystem hU hω hclosed).pathIntegral_eq_of_homotopic h

/-- Evaluation of `openPathIntegral` when `ω` has a primitive `F` on `U`. -/
theorem openPathIntegral_of_hasFDerivAt {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {F : E → ℝ} (hF : ∀ x ∈ U, HasFDerivAt F (ω x) x) {a b : U} (γ : Path a b) :
    openPathIntegral hU hω hclosed γ = F b.1 - F a.1 :=
  (openLocallyExactSystem hU hω hclosed).pathIntegral_of_isLocalPrimitive γ
    ⟨isOpen_univ, F, fun _ _ => rfl, fun x _ => hF x.1 x.2⟩ (Set.subset_univ _)

/-- Agreement of `openPathIntegral` with the classical interval integral
`∫ t in 0..1, ω (Γ t) (deriv Γ t)` along any `C¹` curve `Γ : ℝ → E` in `U`. -/
theorem openPathIntegral_eq_integral {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {Γ : ℝ → E} (hΓ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∈ U)
    (hΓ_sm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Γ t)
    (γ : Path ⟨Γ 0, hΓ_mem 0 ⟨le_rfl, zero_le_one⟩⟩ ⟨Γ 1, hΓ_mem 1 ⟨zero_le_one, le_rfl⟩⟩)
    (hγ : ∀ t : unitInterval, (γ t).1 = Γ t) :
    openPathIntegral hU hω hclosed γ = ∫ t in (0 : ℝ)..1, ω (Γ t) (deriv Γ t) := by
  let S := openLocallyExactSystem hU hω hclosed
  obtain ⟨P⟩ := exists_adaptedPartition S γ
  rw [openPathIntegral, S.pathIntegral_eq_sum P]
  have hcont_all : ContinuousOn (fun t => ω (Γ t) (deriv Γ t)) (Set.Icc 0 1) := by
    intro t₀ ht₀
    have hω_at : ContinuousAt ω (Γ t₀) :=
      (hω.contDiffAt (hU.mem_nhds (hΓ_mem t₀ ht₀))).continuousAt
    have hcont_ω : ContinuousAt (fun t => ω (Γ t)) t₀ :=
      hω_at.comp (hΓ_sm t₀ ht₀).continuousAt
    have hcont_d : ContinuousAt (fun t => deriv Γ t) t₀ := by
      have hfd : ContinuousAt (fun t => fderiv ℝ Γ t 1) t₀ :=
        (ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.continuousAt.comp
          ((hΓ_sm t₀ ht₀).continuousAt_fderiv one_ne_zero)
      simpa only [fderiv_apply_one_eq_deriv] using hfd
    exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.continuousAt.comp
      (hcont_ω.prodMk hcont_d)).continuousWithinAt
  have hseg : ∀ k : Fin P.n,
      P.f k (γ (P.t k.succ)) - P.f k (γ (P.t k.castSucc)) =
        ∫ t in (P.t k.castSucc : ℝ)..(P.t k.succ : ℝ), ω (Γ t) (deriv Γ t) := by
    intro k
    obtain ⟨_, F, hF_eq, hF_fd⟩ := P.isLocalPrimitive k
    have hle : (P.t k.castSucc : ℝ) ≤ (P.t k.succ : ℝ) := P.monotone (Fin.castSucc_le_succ k)
    have hderiv : ∀ t ∈ Set.uIcc (P.t k.castSucc : ℝ) (P.t k.succ : ℝ),
        HasDerivAt (F ∘ Γ) (ω (Γ t) (deriv Γ t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hle] at ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (unitInterval.nonneg _) ht.1, le_trans ht.2 (unitInterval.le_one _)⟩
      let τ : unitInterval := ⟨t, ht01⟩
      have hτ_mem : γ τ ∈ P.U k := P.subset_cover k ⟨τ, ht, rfl⟩
      have hF_at : HasFDerivAt F (ω (Γ t)) (Γ t) := by
        simpa [hγ τ] using hF_fd (γ τ) hτ_mem
      have hΓ_d : HasDerivAt Γ (deriv Γ t) t :=
        ((hΓ_sm t ht01).differentiableAt one_ne_zero).hasDerivAt
      exact hF_at.comp_hasDerivAt t hΓ_d
    have hint : IntervalIntegrable (fun t => ω (Γ t) (deriv Γ t)) volume
        (P.t k.castSucc : ℝ) (P.t k.succ : ℝ) := by
      refine (hcont_all.mono ?_).intervalIntegrable_of_Icc hle
      intro t ht
      exact ⟨le_trans (unitInterval.nonneg _) ht.1, le_trans ht.2 (unitInterval.le_one _)⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hleft : P.f k (γ (P.t k.castSucc)) = F (Γ (P.t k.castSucc : ℝ)) := by
      rw [← hF_eq (γ (P.t k.castSucc)) (P.subset_cover k ⟨P.t k.castSucc, ⟨le_rfl, hle⟩, rfl⟩), hγ]
    have hright : P.f k (γ (P.t k.succ)) = F (Γ (P.t k.succ : ℝ)) := by
      rw [← hF_eq (γ (P.t k.succ)) (P.subset_cover k ⟨P.t k.succ, ⟨hle, le_rfl⟩, rfl⟩), hγ]
    rw [hleft, hright]
    exact hftc.symm
  unfold AdaptedPartition.sum
  rw [Finset.sum_congr rfl fun k _ => hseg k]
  let a : ℕ → ℝ := fun k => if hk : k < P.n + 1 then (P.t ⟨k, hk⟩ : ℝ) else 1
  have hsum_eq : ∑ k : Fin P.n,
      (∫ s in (P.t k.castSucc : ℝ)..(P.t k.succ : ℝ), ω (Γ s) (deriv Γ s)) =
      ∑ k ∈ Finset.range P.n, ∫ s in a k..a (k + 1), ω (Γ s) (deriv Γ s) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => ∫ s in a k..a (k + 1), ω (Γ s) (deriv Γ s)) P.n]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [a, Nat.lt_succ_of_lt k.isLt, Nat.succ_lt_succ k.isLt, dite_true]
    rfl
  rw [hsum_eq, intervalIntegral.sum_integral_adjacent_intervals]
  · have ha0 : a 0 = 0 := by simp [a, P.start_eq]
    have han : a P.n = 1 := by
      have hlast : (⟨P.n, Nat.lt_succ_self P.n⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
      simp [a, hlast, P.end_eq]
    rw [ha0, han]
  · intro k hk
    have hk_lt : k < P.n := hk
    have hle : a k ≤ a (k + 1) := by
      simp only [a, Nat.lt_succ_of_lt hk_lt, Nat.succ_lt_succ hk_lt, dite_true]
      exact P.monotone (Fin.mk_le_mk.mpr (Nat.le_succ k))
    refine (hcont_all.mono ?_).intervalIntegrable_of_Icc hle
    intro s hs
    simp only [a, Nat.lt_succ_of_lt hk_lt, Nat.succ_lt_succ hk_lt, dite_true] at hs
    exact ⟨le_trans (unitInterval.nonneg _) hs.1, le_trans hs.2 (unitInterval.le_one _)⟩

/-- Agreement of `openPathIntegral` with Mathlib's `curveIntegral` (`∫ᶜ x in γ.map Subtype.val, ω x`)
along any `C¹` curve `Γ : ℝ → E` in `U` representing the path `γ`. -/
theorem openPathIntegral_eq_curveIntegral {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {Γ : ℝ → E} (hΓ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ t ∈ U)
    (hΓ_sm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Γ t)
    (γ : Path ⟨Γ 0, hΓ_mem 0 ⟨le_rfl, zero_le_one⟩⟩ ⟨Γ 1, hΓ_mem 1 ⟨zero_le_one, le_rfl⟩⟩)
    (hγ : ∀ t : unitInterval, (γ t).1 = Γ t) :
    openPathIntegral hU hω hclosed γ = ∫ᶜ x in γ.map continuous_subtype_val, ω x := by
  rw [openPathIntegral_eq_integral hU hω hclosed hΓ_mem hΓ_sm γ hγ, curveIntegral_def]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have heqOn : Set.EqOn (γ.map continuous_subtype_val).extend Γ (Set.Icc (0 : ℝ) 1) := by
    intro s hs
    have hval : (γ.map continuous_subtype_val).extend s = (γ.map continuous_subtype_val) ⟨s, hs⟩ :=
      Path.extend_apply (γ.map continuous_subtype_val) hs
    exact hval.trans (hγ ⟨s, hs⟩)
  have hderiv : derivWithin (γ.map continuous_subtype_val).extend (Set.Icc (0 : ℝ) 1) t =
      deriv Γ t := by
    rw [derivWithin_congr heqOn (heqOn ht)]
    exact ((hΓ_sm t ht).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [curveIntegralFun_def, heqOn ht, hderiv]

/-- Period homomorphism `FundamentalGroup U x₀ →* Multiplicative ℝ` of a `C¹` closed `1`-form `ω`
on an open set `U ⊆ E`. -/
noncomputable def openPeriodHom {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) (x₀ : U) :
    FundamentalGroup U x₀ →* Multiplicative ℝ :=
  (openLocallyExactSystem hU hω hclosed).periodHom x₀

/-- Abelianized period homomorphism `Abelianization (FundamentalGroup U x₀) →* Multiplicative ℝ`
of a `C¹` closed `1`-form on an open set `U ⊆ E`. -/
noncomputable def openPeriodHomAb {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) (x₀ : U) :
    Abelianization (FundamentalGroup U x₀) →* Multiplicative ℝ :=
  (openLocallyExactSystem hU hω hclosed).periodHomAb x₀

lemma openPeriodHomAb_comp_of {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ 1 ω U) (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) (x₀ : U) :
    (openPeriodHomAb hU hω hclosed x₀).comp (Abelianization.of) =
      openPeriodHom hU hω hclosed x₀ :=
  (openLocallyExactSystem hU hω hclosed).periodHomAb_comp_of x₀

private lemma isPathConnected_preimage_ball {U : Set E} {x : E} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ U) :
    IsPathConnected (Subtype.val ⁻¹' Metric.ball x r : Set U) := by
  let V : Set U := Subtype.val ⁻¹' Metric.ball x r
  refine ⟨⟨x, hball (Metric.mem_ball_self hr)⟩, Metric.mem_ball_self hr, ?_⟩
  intro y hy
  have hstar : StarConvex ℝ x (Metric.ball x r) := (convex_ball x r).starConvex (Metric.mem_ball_self hr)
  let γ_E : ℝ → E := fun t => (1 - t) • x + t • y.1
  have hγ_ball : ∀ t : unitInterval, γ_E t ∈ Metric.ball x r := fun t =>
    hstar hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  have hγ_cont : Continuous (fun t : unitInterval => (⟨γ_E t, hball (hγ_ball t)⟩ : U)) := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  refine ⟨⟨⟨fun t => ⟨γ_E t, hball (hγ_ball t)⟩, hγ_cont⟩, ?_, ?_⟩, fun t => hγ_ball t⟩
  · ext
    simp [γ_E]
  · ext
    simp [γ_E]

/-- **Exactness Criterion on Path-Connected Open Sets (Smooth Version)**:
On a path-connected open subset `U ⊆ E` of a real normed space, a smooth (`C^∞`) closed `1`-form
`ω : E → E →L[ℝ] ℝ` has a smooth global primitive `F : E → ℝ` on `U` if and only if its period
homomorphism vanishes identically. -/
theorem isExactOn_iff_openPeriodHom_eq_one {U : Set E} (hU : IsOpen U) [PathConnectedSpace U]
    {ω : E → E →L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) (x₀ : U) :
    (∃ F : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F U ∧ ∀ x ∈ U, HasFDerivAt F (ω x) x) ↔
      openPeriodHom hU (hω.of_le (by simp)) hclosed x₀ = 1 := by
  classical
  let hω1 : ContDiffOn ℝ 1 ω U := hω.of_le (by simp)
  let S := openLocallyExactSystem hU hω1 hclosed
  constructor
  · rintro ⟨F, _, hF_fd⟩
    rw [openPeriodHom, S.periodHom_eq_one_iff]
    intro g
    change S.pathIntegralQuot g.toPath = 0
    refine Quotient.inductionOn g.toPath fun γ => ?_
    have hmem : S.IsLocalPrimitive Set.univ (fun x : U => F x.1) :=
      ⟨isOpen_univ, F, fun _ _ => rfl, fun x _ => hF_fd x.1 x.2⟩
    rw [S.pathIntegralQuot_mk, S.pathIntegral_of_isLocalPrimitive γ hmem (Set.subset_univ _), sub_self]
  · intro hper
    let F : E → ℝ := fun x => if hx : x ∈ U then S.globalPrimitive x₀ ⟨x, hx⟩ else 0
    have hloc : ∀ x ∈ U, ∃ (r : ℝ) (g : E → ℝ) (c : ℝ),
        0 < r ∧ Metric.ball x r ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) g (Metric.ball x r) ∧
        (∀ y ∈ Metric.ball x r, HasFDerivAt g (ω y) y) ∧
        ∀ y ∈ Metric.ball x r, F y = g y + c := by
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨g, hg_sm, _, hg_fd⟩ := poincareLemma_ball hr (hω.mono hball)
        (fun y hy => hclosed y (hball hy))
      let V : Set U := Subtype.val ⁻¹' Metric.ball x r
      have hV_open : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
      have hV_pc : IsPathConnected V := isPathConnected_preimage_ball hr hball
      have hxV : (⟨x, hx⟩ : U) ∈ V := Metric.mem_ball_self hr
      have hV_prim : S.IsLocalPrimitive V (fun y : U => g y.1) :=
        ⟨hV_open, g, fun _ _ => rfl, fun y hy => hg_fd y.1 hy⟩
      have heq := S.globalPrimitive_eq_local_add_const hper hV_prim Set.Subset.rfl hV_pc hxV
      refine ⟨r, g, S.globalPrimitive x₀ ⟨x, hx⟩ - g x, hr, hball, hg_sm, hg_fd, ?_⟩
      intro y hy
      have hyU : y ∈ U := hball hy
      have hFy : F y = S.globalPrimitive x₀ ⟨y, hyU⟩ := by simp [F, hyU]
      rw [hFy]
      exact heq ⟨y, hyU⟩ hy
    refine ⟨F, ?_, ?_⟩
    · intro x hx
      obtain ⟨r, g, c, hr, _, hg_sm, _, hFeq⟩ := hloc x hx
      have hev : F =ᶠ[𝓝 x] fun y => g y + c :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) hFeq
      have hg_at : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => g y + c) x :=
        (hg_sm.contDiffAt (Metric.ball_mem_nhds x hr)).add contDiffAt_const
      exact (hg_at.congr_of_eventuallyEq hev).contDiffWithinAt
    · intro x hx
      obtain ⟨r, g, c, hr, _, _, hg_fd, hFeq⟩ := hloc x hx
      have hev : F =ᶠ[𝓝 x] fun y => g y + c :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) hFeq
      have hg_at : HasFDerivAt (fun y => g y + c) (ω x) x :=
        (hg_fd x (Metric.mem_ball_self hr)).add_const c
      exact hg_at.congr_of_eventuallyEq hev

/-- **Exactness Criterion on Path-Connected Open Sets (`C^n → C^{n+1}` Version)**:
On a path-connected open subset `U ⊆ E`, a `C^n` (`1 ≤ n`) closed `1`-form admits a `C^{n+1}`
global primitive on `U` if and only if its period homomorphism vanishes identically. -/
theorem isExactOn_contDiffOn_iff_openPeriodHom_eq_one {U : Set E} (hU : IsOpen U)
    [PathConnectedSpace U] {n : ℕ} (hn : 1 ≤ n) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ (n : WithTop ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) (x₀ : U) :
    (∃ F : E → ℝ, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F U ∧ ∀ x ∈ U, HasFDerivAt F (ω x) x) ↔
      openPeriodHom hU (hω.of_le (by exact_mod_cast hn)) hclosed x₀ = 1 := by
  classical
  have h1le : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  let hω1 : ContDiffOn ℝ 1 ω U := hω.of_le h1le
  let S := openLocallyExactSystem hU hω1 hclosed
  constructor
  · rintro ⟨F, _, hF_fd⟩
    rw [openPeriodHom, S.periodHom_eq_one_iff]
    intro g
    change S.pathIntegralQuot g.toPath = 0
    refine Quotient.inductionOn g.toPath fun γ => ?_
    have hmem : S.IsLocalPrimitive Set.univ (fun x : U => F x.1) :=
      ⟨isOpen_univ, F, fun _ _ => rfl, fun x _ => hF_fd x.1 x.2⟩
    rw [S.pathIntegralQuot_mk, S.pathIntegral_of_isLocalPrimitive γ hmem (Set.subset_univ _), sub_self]
  · intro hper
    let F : E → ℝ := fun x => if hx : x ∈ U then S.globalPrimitive x₀ ⟨x, hx⟩ else 0
    have hloc : ∀ x ∈ U, ∃ (r : ℝ) (g : E → ℝ) (c : ℝ),
        0 < r ∧ Metric.ball x r ⊆ U ∧
        ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g (Metric.ball x r) ∧
        (∀ y ∈ Metric.ball x r, HasFDerivAt g (ω y) y) ∧
        ∀ y ∈ Metric.ball x r, F y = g y + c := by
      intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      let g : E → ℝ := fun y => ∫ᶜ z in Path.segment x y, ω z
      have hstar : StarConvex ℝ x (Metric.ball x r) :=
        (convex_ball x r).starConvex (Metric.mem_ball_self hr)
      have hcl_ball : ∀ y ∈ Metric.ball x r, extDeriv (toAltOneForm ω) y = 0 :=
        fun y hy => hclosed y (hball hy)
      have hg_sm : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g (Metric.ball x r) :=
        contDiffOn_curveIntegral_segment_of_starConvex Metric.isOpen_ball hstar hn (hω.mono hball) hcl_ball
      have hg_fd : ∀ y ∈ Metric.ball x r, HasFDerivAt g (ω y) y :=
        fun y hy => hasFDerivAt_curveIntegral_segment_of_starConvex Metric.isOpen_ball hstar
          (hω1.mono hball) hcl_ball hy
      let V : Set U := Subtype.val ⁻¹' Metric.ball x r
      have hV_open : IsOpen V := Metric.isOpen_ball.preimage continuous_subtype_val
      have hV_pc : IsPathConnected V := isPathConnected_preimage_ball hr hball
      have hxV : (⟨x, hx⟩ : U) ∈ V := Metric.mem_ball_self hr
      have hV_prim : S.IsLocalPrimitive V (fun y : U => g y.1) :=
        ⟨hV_open, g, fun _ _ => rfl, fun y hy => hg_fd y.1 hy⟩
      have heq := S.globalPrimitive_eq_local_add_const hper hV_prim Set.Subset.rfl hV_pc hxV
      refine ⟨r, g, S.globalPrimitive x₀ ⟨x, hx⟩ - g x, hr, hball, hg_sm, hg_fd, ?_⟩
      intro y hy
      have hyU : y ∈ U := hball hy
      have hFy : F y = S.globalPrimitive x₀ ⟨y, hyU⟩ := by simp [F, hyU]
      rw [hFy]
      exact heq ⟨y, hyU⟩ hy
    refine ⟨F, ?_, ?_⟩
    · intro x hx
      obtain ⟨r, g, c, hr, _, hg_sm, _, hFeq⟩ := hloc x hx
      have hev : F =ᶠ[𝓝 x] fun y => g y + c :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) hFeq
      have hg_at : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun y => g y + c) x :=
        (hg_sm.contDiffAt (Metric.ball_mem_nhds x hr)).add contDiffAt_const
      exact (hg_at.congr_of_eventuallyEq hev).contDiffWithinAt
    · intro x hx
      obtain ⟨r, g, c, hr, _, _, hg_fd, hFeq⟩ := hloc x hx
      have hev : F =ᶠ[𝓝 x] fun y => g y + c :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) hFeq
      have hg_at : HasFDerivAt (fun y => g y + c) (ω x) x :=
        (hg_fd x (Metric.mem_ball_self hr)).add_const c
      exact hg_at.congr_of_eventuallyEq hev

/-- **Global Exactness on Simply Connected Open Sets (Smooth Version)**:
On any simply connected open subset `U` of a real normed space `E`, every smooth (`C^∞`) closed
`1`-form `ω : E → E →L[ℝ] ℝ` admits a smooth global primitive `F : E → ℝ` on `U`. -/
theorem exists_primitive_on_simplyConnected_open {U : Set E} (hU : IsOpen U)
    [SimplyConnectedSpace U] {ω : E → E →L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) :
    ∃ F : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F U ∧ ∀ x ∈ U, HasFDerivAt F (ω x) x := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := U)
  rw [isExactOn_iff_openPeriodHom_eq_one hU hω hclosed x₀]
  exact (openLocallyExactSystem hU (hω.of_le (by simp)) hclosed).periodHom_eq_one_of_simplyConnected x₀

/-- **Global Exactness on Simply Connected Open Sets (`C^n → C^{n+1}` Version)**:
On any simply connected open subset `U` of a real normed space `E`, every `C^n` (`1 ≤ n`) closed
`1`-form `ω : E → E →L[ℝ] ℝ` admits a `C^{n+1}` global primitive `F : E → ℝ` on `U`. -/
theorem exists_primitive_on_simplyConnected_open_of_contDiffOn {U : Set E} (hU : IsOpen U)
    [SimplyConnectedSpace U] {n : ℕ} (hn : 1 ≤ n) {ω : E → E →L[ℝ] ℝ}
    (hω : ContDiffOn ℝ (n : WithTop ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) :
    ∃ F : E → ℝ, ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) F U ∧ ∀ x ∈ U, HasFDerivAt F (ω x) x := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := U)
  rw [isExactOn_contDiffOn_iff_openPeriodHom_eq_one hU hn hω hclosed x₀]
  exact (openLocallyExactSystem hU (hω.of_le (by exact_mod_cast hn)) hclosed).periodHom_eq_one_of_simplyConnected x₀

/-- **Global Exactness on Simply Connected Open Sets (Mathlib `extDeriv` Formulation)**:
Every smooth closed alternating `1`-form `α : E → E [⋀^Fin 1]→L[ℝ] ℝ` on a simply connected open
subset `U ⊆ E` is globally exact: there exists a smooth `F : E → ℝ` on `U` with
`extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (F y)) x = α x` for all
`x ∈ U`. -/
theorem exists_primitive_altOneForm_on_simplyConnected_open {U : Set E} (hU : IsOpen U)
    [SimplyConnectedSpace U] {α : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContDiffOn ℝ (⊤ : ℕ∞) α U)
    (hclosed : ∀ x ∈ U, extDeriv α x = 0) :
    ∃ F : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F U ∧
      ∀ x ∈ U, extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (F y)) x =
        α x := by
  let ω : E → E →L[ℝ] ℝ := fromAltOneForm α
  have hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U := contDiffOn_fromAltOneForm hα
  have hcl : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0 := by
    simpa [ω] using hclosed
  obtain ⟨F, hF_sm, hF_fd⟩ := exists_primitive_on_simplyConnected_open hU hω hcl
  refine ⟨F, hF_sm, fun x hx => ?_⟩
  rw [extDeriv_constOfIsEmpty, (hF_fd x hx).fderiv]
  exact congrFun (toAltOneForm_fromAltOneForm α) x

end OpenSetNormedSpace

end TruthMines.Core.AlgebraicTopology.ClosedOneForm
