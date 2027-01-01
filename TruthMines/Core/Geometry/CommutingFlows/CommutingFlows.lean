/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import TruthMines.Core.Geometry.CommutingFlows.FlowLieDerivative
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.GlobalFlow

/-!
# Flow-Invariant Vector Fields and Commuting Flows

This module formalizes Theorem 9.42 (flow invariance of vector fields iff `[V, W] = 0`)
and Theorem 9.44 (commuting local and global flows iff vanishing Lie bracket) of
J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed., GTM 218, Springer, 2013, Chapter 9),
on both real Banach spaces and boundaryless smooth manifolds.

## Main results

### Banach space
* `pullback_flow_eq_of_lieBracket_eq_zero`, `fderiv_flow_apply_eq_of_lieBracket_eq_zero`,
  `lieBracket_eq_zero_of_pullback_flow_eq`, `lieBracket_eq_zero_of_fderiv_flow_apply_eq`,
  `flow_invariant_iff_lieBracket_eq_zero`: Lee, Theorem 9.42 on real Banach spaces.
* `commuting_localFlows_of_lieBracket_eq_zero`, `exists_commuting_box_of_lieBracket_eq_zero`,
  `lieBracket_eq_zero_of_commuting_localFlows`, `commuting_localFlows_iff_lieBracket_eq_zero`:
  Lee, Theorem 9.44 (local Banach-space commuting flows on some open neighborhood iff `[V, W] = 0`).

### Boundaryless smooth manifolds
Reuses `TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.GlobalFlow` (`globalFlow_add`,
`contMDiff_globalFlow`, `globalFlow_isInvertible_mfderiv`):
* `hasDerivAt_mpullback_globalFlow`: flow-pullback ODE along global flows (Lee, Proposition 9.41).
* `globalFlow_invariant_iff_mlieBracket_eq_zero`,
  `globalFlow_mfderiv_invariant_iff_mlieBracket_eq_zero`,
  `localFlow_invariant_iff_mlieBracket_eq_zero`: Lee, Theorem 9.42 on manifolds.
* `commuting_globalFlows_iff_mlieBracket_eq_zero`,
  `commuting_localFlows_manifold_iff_mlieBracket_eq_zero`: Lee, Theorem 9.44 on manifolds
  (global complete flows, and local smooth flows commuting on some neighborhood of `(0, 0, x₀)`).
-/

@[expose] public section

open Filter Set Metric
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
open scoped ContDiff Topology Manifold

noncomputable section

namespace TruthMines.Core.Geometry.CommutingFlows

set_option autoImplicit false

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Flow invariance from vanishing Lie bracket (Banach space, pullback form)**
(Lee, Theorem 9.42, `(←)`): if `[V, W]` vanishes along the trajectory `φ_t(x)` for
`t ∈ Ioo a b`, then `(φ_t)^* W(x) = W(x)` for all `t ∈ Ioo a b`. -/
theorem pullback_flow_eq_of_lieBracket_eq_zero
    {φ : ℝ → E → E} {V W : E → E} {a b : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hφ0 : ∀ y ∈ B, φ 0 y = y)
    (hV : ∀ t ∈ Ioo a b, DifferentiableAt ℝ V (φ t x))
    (hW : ∀ t ∈ Ioo a b, DifferentiableAt ℝ W (φ t x))
    (hode : ∀ t ∈ Ioo a b, ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ t y)) t)
    (hinv : ∀ t ∈ Ioo a b, (fderiv ℝ (φ t) x).IsInvertible)
    (hbr : ∀ t ∈ Ioo a b, VectorField.lieBracket ℝ V W (φ t x) = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    VectorField.pullback ℝ (φ t) W x = W x := by
  let g : ℝ → E := fun s => VectorField.pullback ℝ (φ s) W x
  have hdg : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := by
    intro s hs
    have hd := hasDerivAt_pullback_flow hB hs hx hφ (hV s hs) (hW s hs) (hode s hs) (hinv s hs)
    have hz : VectorField.pullback ℝ (φ s) (VectorField.lieBracket ℝ V W) x = 0 := by
      simp [VectorField.pullback, hbr s hs]
    rwa [hz] at hd
  have hconst : g t = g 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hdg s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hdg s hs).deriv) ht h0
  have hg0 : g 0 = W x := by
    have hfd0 : fderiv ℝ (φ 0) x = ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [hB.mem_nhds hx] with y hy
        exact hφ0 y hy)).fderiv
    simp [g, VectorField.pullback, hfd0, hφ0 x hx]
  exact hconst.trans hg0

/-- **Flow invariance from vanishing Lie bracket (Banach space, pushforward form)**
(Lee, Theorem 9.42, `(←)`): if `[V, W]` vanishes along `φ_t(x)`, then
`D_x φ_t(x) (W x) = W (φ_t(x))` for all `t ∈ Ioo a b`. -/
theorem fderiv_flow_apply_eq_of_lieBracket_eq_zero
    {φ : ℝ → E → E} {V W : E → E} {a b : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hφ0 : ∀ y ∈ B, φ 0 y = y)
    (hV : ∀ t ∈ Ioo a b, DifferentiableAt ℝ V (φ t x))
    (hW : ∀ t ∈ Ioo a b, DifferentiableAt ℝ W (φ t x))
    (hode : ∀ t ∈ Ioo a b, ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ t y)) t)
    (hinv : ∀ t ∈ Ioo a b, (fderiv ℝ (φ t) x).IsInvertible)
    (hbr : ∀ t ∈ Ioo a b, VectorField.lieBracket ℝ V W (φ t x) = 0)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    fderiv ℝ (φ t) x (W x) = W (φ t x) := by
  have hpb := pullback_flow_eq_of_lieBracket_eq_zero hB h0 hx hφ hφ0 hV hW hode hinv hbr ht
  have := congrArg (fderiv ℝ (φ t) x) hpb
  rw [VectorField.fderiv_pullback (φ t) W x (hinv t ht)] at this
  exact this.symm

/-- **Vanishing Lie bracket from flow invariance (Banach space, pullback form)**
(Lee, Theorem 9.42, `(→)`). -/
theorem lieBracket_eq_zero_of_pullback_flow_eq
    {φ : ℝ → E → E} {V W : E → E} {a b : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hφ0 : ∀ y ∈ B, φ 0 y = y)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ 0 y)) 0)
    (hinv_W : ∀ t ∈ Ioo a b, VectorField.pullback ℝ (φ t) W x = W x) :
    VectorField.lieBracket ℝ V W x = 0 := by
  have hd1 := hasDerivAt_pullback_flow_zero hB h0 hx hφ hφ0 hV hW hode
  have hd2 : HasDerivAt (fun s => VectorField.pullback ℝ (φ s) W x) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (W x)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
      exact hinv_W s hs)
  exact hd1.unique hd2

/-- **Vanishing Lie bracket from flow invariance (Banach space, pushforward form)**
(Lee, Theorem 9.42, `(→)`). -/
theorem lieBracket_eq_zero_of_fderiv_flow_apply_eq
    {φ : ℝ → E → E} {V W : E → E} {a b : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hφ0 : ∀ y ∈ B, φ 0 y = y)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ 0 y)) 0)
    (hinv_W : ∀ t ∈ Ioo a b, fderiv ℝ (φ t) x (W x) = W (φ t x)) :
    VectorField.lieBracket ℝ V W x = 0 := by
  have hfd_cont : ContinuousAt (fun s => fderiv ℝ (φ s) x) 0 := by
    have hF_cd : ContDiffAt ℝ 2 (Function.uncurry φ) (0, x) :=
      hφ.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds ⟨h0, hx⟩)
    have hfd_F_cont : ContinuousAt (fderiv ℝ (Function.uncurry φ)) (0, x) :=
      (hF_cd.fderiv_right (m := 1) (by norm_num)).continuousAt
    let post : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
    have hcurve : ContinuousAt (fun s : ℝ => (s, x)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hc : ContinuousAt (fun s => post (fderiv ℝ (Function.uncurry φ) (s, x))) 0 :=
      post.continuous.continuousAt.comp (hfd_F_cont.comp (f := fun s : ℝ => (s, x)) hcurve)
    refine hc.congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
    have hFs : DifferentiableAt ℝ (Function.uncurry φ) (s, x) :=
      (hφ.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds ⟨hs, hx⟩)).differentiableAt (by simp)
    have h1 : HasFDerivAt (φ s)
        ((fderiv ℝ (Function.uncurry φ) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      hFs.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    exact h1.fderiv.symm
  have hfd0 : fderiv ℝ (φ 0) x = ContinuousLinearMap.id ℝ E :=
    ((hasFDerivAt_id x).congr_of_eventuallyEq (by
      filter_upwards [hB.mem_nhds hx] with y hy
      exact hφ0 y hy)).fderiv
  have hinv0 : (fderiv ℝ (φ 0) x).IsInvertible := by
    rw [hfd0]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hev_inv : ∀ᶠ s in 𝓝 (0 : ℝ), (fderiv ℝ (φ s) x).IsInvertible :=
    hfd_cont.tendsto.eventually hinv0.eventually_nhds
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (isOpen_Ioo.mem_nhds h0) hev_inv)
  have hsub : Ioo (-ε) ε ⊆ Ioo a b := fun s hs => (hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)).1
  refine lieBracket_eq_zero_of_pullback_flow_eq (a := -ε) (b := ε) hB ⟨by linarith, hεpos⟩ hx
    (hφ.mono (Set.prod_mono_left hsub)) hφ0 hV hW hode ?_
  intro t ht
  have ht_mem := hεsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
  rw [VectorField.pullback, ← hinv_W t ht_mem.1]
  exact ht_mem.2.inverse_apply_self (W x)

/-- **Flow invariance equivalence (Banach space)** (Lee, Theorem 9.42):
for a `C²` local flow `φ` of `V` on `Ioo a b ×ˢ B` with invertible spatial differentials,
`W` is invariant under `φ_t` for all `t ∈ Ioo a b` and `x ∈ B` if and only if `[V, W] = 0`
along all trajectories `φ_t(x)`. -/
theorem flow_invariant_iff_lieBracket_eq_zero
    {φ : ℝ → E → E} {V W : E → E} {a b : ℝ} {B : Set E}
    (hB : IsOpen B) (h0 : (0 : ℝ) ∈ Ioo a b)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hφ0 : ∀ y ∈ B, φ 0 y = y)
    (hV : ∀ t ∈ Ioo a b, ∀ x ∈ B, DifferentiableAt ℝ V (φ t x))
    (hW : ∀ t ∈ Ioo a b, ∀ x ∈ B, DifferentiableAt ℝ W (φ t x))
    (hode : ∀ t ∈ Ioo a b, ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ t y)) t)
    (hinv : ∀ t ∈ Ioo a b, ∀ x ∈ B, (fderiv ℝ (φ t) x).IsInvertible) :
    (∀ t ∈ Ioo a b, ∀ x ∈ B, VectorField.pullback ℝ (φ t) W x = W x) ↔
      (∀ t ∈ Ioo a b, ∀ x ∈ B, VectorField.lieBracket ℝ V W (φ t x) = 0) := by
  constructor
  · intro h t ht x hx
    have hd := hasDerivAt_pullback_flow hB ht hx hφ (hV t ht x hx) (hW t ht x hx)
      (hode t ht) (hinv t ht x hx)
    have hconst : HasDerivAt (fun s => VectorField.pullback ℝ (φ s) W x) 0 t :=
      (hasDerivAt_const t (W x)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact h s hs x hx)
    have hpb0 : VectorField.pullback ℝ (φ t) (VectorField.lieBracket ℝ V W) x = 0 :=
      hd.unique hconst
    have := congrArg (fderiv ℝ (φ t) x) hpb0
    rw [VectorField.fderiv_pullback (φ t) _ x (hinv t ht x hx), map_zero] at this
    exact this
  · intro h t ht x hx
    exact pullback_flow_eq_of_lieBracket_eq_zero hB h0 hx hφ hφ0
      (fun s hs => hV s hs x hx) (fun s hs => hW s hs x hx) hode
      (fun s hs => hinv s hs x hx) (fun s hs => h s hs x hx) ht

/-- **Commuting local flows from vanishing Lie bracket (Banach space)** (Lee, Theorem 9.44, `(←)`):
if `[V, W] = 0` on `U`, then local smooth flows `φ` of `V` and `ψ` of `W` commute wherever
their compositions stay inside the domain. -/
theorem commuting_localFlows_of_lieBracket_eq_zero
    {U B₁ B₂ : Set E} {V W : E → E} {φ ψ : ℝ → E → E}
    {δ₁ δ₂ a b t : ℝ} {x : E}
    (hU : IsOpen U) (hB₁ : IsOpen B₁)
    (hW_cd : ContDiffOn ℝ 1 W U)
    (hV_diff : ∀ τ ∈ Ioo (-δ₁) δ₁, ∀ y ∈ B₁, DifferentiableAt ℝ V (φ τ y))
    (hφ_U : ∀ τ ∈ Ioo (-δ₁) δ₁, ∀ y ∈ B₁, φ τ y ∈ U)
    (hφ_cd : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo (-δ₁) δ₁ ×ˢ B₁))
    (hφ0 : ∀ y ∈ B₁, φ 0 y = y)
    (hφ_ode : ∀ τ ∈ Ioo (-δ₁) δ₁, ∀ y ∈ B₁, HasDerivAt (fun s => φ s y) (V (φ τ y)) τ)
    (hφ_inv : ∀ τ ∈ Ioo (-δ₁) δ₁, ∀ y ∈ B₁, (fderiv ℝ (φ τ) y).IsInvertible)
    (hψ0 : ∀ y ∈ B₂, ψ 0 y = y)
    (hψ_ode : ∀ s ∈ Ioo (-δ₂) δ₂, ∀ y ∈ B₂, HasDerivAt (fun u => ψ u y) (W (ψ s y)) s)
    (hbr : ∀ z ∈ U, VectorField.lieBracket ℝ V W z = 0)
    (hδ₁ : 0 < δ₁) (ht : t ∈ Ioo (-δ₁) δ₁)
    (h0ab : (0 : ℝ) ∈ Ioo a b) (hab : Ioo a b ⊆ Ioo (-δ₂) δ₂)
    (hxB₂ : x ∈ B₂) (hφtxB₂ : φ t x ∈ B₂)
    (hψxB₁ : ∀ s ∈ Ioo a b, ψ s x ∈ B₁)
    (hψφU : ∀ s ∈ Ioo a b, ψ s (φ t x) ∈ U) :
    ∀ s ∈ Ioo a b, φ t (ψ s x) = ψ s (φ t x) := by
  let vW : ℝ × E → E := fun q => W q.2
  let UW : Set (ℝ × E) := Set.univ ×ˢ U
  have hUW : IsOpen UW := isOpen_univ.prod hU
  have hvW : ContDiffOn ℝ 1 vW UW := hW_cd.comp contDiff_snd.contDiffOn (fun _ h => h.2)
  have h0_δ₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
  have hγ₁ : ∀ s ∈ Ioo a b,
      HasDerivAt (fun u => φ t (ψ u x)) (vW (s, φ t (ψ s x))) s ∧ (s, φ t (ψ s x)) ∈ UW := by
    intro s hs
    have hyB₁ : ψ s x ∈ B₁ := hψxB₁ s hs
    have hφt_diff : DifferentiableAt ℝ (φ t) (ψ s x) := by
      have hF : DifferentiableAt ℝ (Function.uncurry φ) (t, ψ s x) :=
        (hφ_cd.contDiffAt ((isOpen_Ioo.prod hB₁).mem_nhds ⟨ht, hyB₁⟩)).differentiableAt (by simp)
      exact (hF.hasFDerivAt.comp (ψ s x)
        ((hasFDerivAt_const t (ψ s x)).prodMk (hasFDerivAt_id (ψ s x)))).differentiableAt
    have hcomp := hφt_diff.hasFDerivAt.comp_hasDerivAt s (hψ_ode s (hab hs) x hxB₂)
    have hpush : fderiv ℝ (φ t) (ψ s x) (W (ψ s x)) = W (φ t (ψ s x)) :=
      fderiv_flow_apply_eq_of_lieBracket_eq_zero hB₁ h0_δ₁ hyB₁ hφ_cd hφ0
        (fun τ hτ => hV_diff τ hτ (ψ s x) hyB₁)
        (fun τ hτ => (hW_cd.contDiffAt (hU.mem_nhds (hφ_U τ hτ (ψ s x) hyB₁))).differentiableAt one_ne_zero)
        hφ_ode (fun τ hτ => hφ_inv τ hτ (ψ s x) hyB₁)
        (fun τ hτ => hbr (φ τ (ψ s x)) (hφ_U τ hτ (ψ s x) hyB₁)) ht
    rw [hpush] at hcomp
    exact ⟨hcomp, trivial, hφ_U t ht (ψ s x) hyB₁⟩
  have hγ₂ : ∀ s ∈ Ioo a b,
      HasDerivAt (fun u => ψ u (φ t x)) (vW (s, ψ s (φ t x))) s ∧ (s, ψ s (φ t x)) ∈ UW := by
    intro s hs
    exact ⟨hψ_ode s (hab hs) (φ t x) hφtxB₂, trivial, hψφU s hs⟩
  have hinit : φ t (ψ 0 x) = ψ 0 (φ t x) := by
    rw [hψ0 x hxB₂, hψ0 (φ t x) hφtxB₂]
  exact fun s hs =>
    TruthMines.Core.Analysis.ODE.eqOn_of_hasDerivAt_Ioo hUW hvW h0ab hγ₁ hγ₂ hinit hs

/-- Existence of a uniform commutation box around `x₀` for two `C²` local flows of vector
fields with vanishing Lie bracket on `U` (helper for both Theorem 9.44 and Theorem 9.46). -/
theorem exists_commuting_box_of_lieBracket_eq_zero
    {U : Set E} {V W : E → E} {φ ψ : ℝ → E → E} {x₀ : E} {δ₁ r₁ δ₂ r₂ : ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U)
    (hδ₁ : 0 < δ₁) (hr₁ : 0 < r₁) (hδ₂ : 0 < δ₂) (hr₂ : 0 < r₂)
    (hφ_U : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δ₁) δ₁ → x ∈ ball x₀ r₁ → φ t x ∈ U)
    (hφ0 : ∀ {x : E}, x ∈ ball x₀ r₁ → φ 0 x = x)
    (hφ_ode : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δ₁) δ₁ → x ∈ ball x₀ r₁ →
      HasDerivAt (fun s => φ s x) (V (φ t x)) t)
    (hφ_cd : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo (-δ₁) δ₁ ×ˢ ball x₀ r₁))
    (hψ_U : ∀ {s : ℝ} {x : E}, s ∈ Ioo (-δ₂) δ₂ → x ∈ ball x₀ r₂ → ψ s x ∈ U)
    (hψ0 : ∀ {x : E}, x ∈ ball x₀ r₂ → ψ 0 x = x)
    (hψ_ode : ∀ {s : ℝ} {x : E}, s ∈ Ioo (-δ₂) δ₂ → x ∈ ball x₀ r₂ →
      HasDerivAt (fun u => ψ u x) (W (ψ s x)) s)
    (hψ_cd : ContDiffOn ℝ 2 (Function.uncurry ψ) (Ioo (-δ₂) δ₂ ×ˢ ball x₀ r₂))
    (hbr : ∀ z ∈ U, VectorField.lieBracket ℝ V W z = 0) :
    ∃ ε > 0, ∃ ρ > 0,
      ε ≤ min δ₁ δ₂ ∧ ρ ≤ min r₁ r₂ ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε, ∀ x ∈ ball x₀ ρ, φ t (ψ s x) = ψ s (φ t x) := by
  have h0₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
  have h0₂ : (0 : ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨by linarith, hδ₂⟩
  -- 1. Shrink `δ₁', r₁'` so `fderiv ℝ (φ τ) y` is invertible on `Ioo (-δ₁') δ₁' ×ˢ ball x₀ r₁'`.
  have hF_cd : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo (-δ₁) δ₁ ×ˢ ball x₀ r₁) := hφ_cd
  have hfd_cont : ContinuousAt (fun q : ℝ × E =>
      (fderiv ℝ (Function.uncurry φ) q).comp (ContinuousLinearMap.inr ℝ ℝ E)) (0, x₀) := by
    let post : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
    have h1 := ((hF_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
      (show ((0 : ℝ), x₀) ∈ Ioo (-δ₁) δ₁ ×ˢ ball x₀ r₁ from ⟨h0₁, mem_ball_self hr₁⟩))).fderiv_right
      (m := 1) (by norm_num)).continuousAt
    exact post.continuous.continuousAt.comp h1
  have hfd_at_0 : (fderiv ℝ (Function.uncurry φ) (0, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      ContinuousLinearMap.id ℝ E := by
    have hF0 : DifferentiableAt ℝ (Function.uncurry φ) (0, x₀) :=
      (hF_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
        ⟨h0₁, mem_ball_self hr₁⟩)).differentiableAt (by simp)
    have h1 : HasFDerivAt (φ 0)
        ((fderiv ℝ (Function.uncurry φ) (0, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ :=
      hF0.hasFDerivAt.comp x₀ ((hasFDerivAt_const (0 : ℝ) x₀).prodMk (hasFDerivAt_id x₀))
    have h2 : HasFDerivAt (φ 0) (ContinuousLinearMap.id ℝ E) x₀ :=
      (hasFDerivAt_id x₀).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with y hy
        exact hφ0 hy)
    exact h1.unique h2
  have hinv0 : ((fderiv ℝ (Function.uncurry φ) (0, x₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible := by
    rw [hfd_at_0]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hinv_nhds : ∀ᶠ q : ℝ × E in 𝓝 (0, x₀),
      q ∈ Ioo (-δ₁) δ₁ ×ˢ ball x₀ r₁ ∧
      ((fderiv ℝ (Function.uncurry φ) q).comp (ContinuousLinearMap.inr ℝ ℝ E)).IsInvertible :=
    Filter.inter_mem
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h0₁, mem_ball_self hr₁⟩)
      (hfd_cont.tendsto.eventually hinv0.eventually_nhds)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hinv_nhds
  obtain ⟨p₁, hp₁, q₁, hq₁, hpq₁⟩ := hinv_nhds
  obtain ⟨δ₁', hδ₁'pos, hδ₁'sub⟩ := Metric.mem_nhds_iff.mp hp₁
  obtain ⟨r₁', hr₁'pos, hr₁'sub⟩ := Metric.mem_nhds_iff.mp hq₁
  let δ₁a := min δ₁' δ₁
  let r₁a := min r₁' r₁
  have hδ₁a : 0 < δ₁a := lt_min hδ₁'pos hδ₁
  have hr₁a : 0 < r₁a := lt_min hr₁'pos hr₁
  have hφ_inv_box : ∀ τ ∈ Ioo (-δ₁a) δ₁a, ∀ y ∈ ball x₀ r₁a, (fderiv ℝ (φ τ) y).IsInvertible := by
    intro τ hτ y hy
    have hτ' : τ ∈ ball (0 : ℝ) δ₁' := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hτ.1, min_le_left δ₁' δ₁], by linarith [hτ.2, min_le_left δ₁' δ₁]⟩
    have hy' : y ∈ ball x₀ r₁' := ball_subset_ball (min_le_left r₁' r₁) hy
    have hmem := hpq₁ (hδ₁'sub hτ') (hr₁'sub hy')
    have hF : DifferentiableAt ℝ (Function.uncurry φ) (τ, y) :=
      (hF_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hmem.1)).differentiableAt (by simp)
    have h1 : HasFDerivAt (φ τ)
        ((fderiv ℝ (Function.uncurry φ) (τ, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      hF.hasFDerivAt.comp y ((hasFDerivAt_const τ y).prodMk (hasFDerivAt_id y))
    rw [h1.fderiv]
    exact hmem.2
  -- 2. Shrink `ε, ρ` so `φ t x ∈ ball x₀ r₂` and `ψ s x ∈ ball x₀ r₁a`.
  have hφ_cont : ContinuousAt (Function.uncurry φ) (0, x₀) :=
    (hφ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h0₁, mem_ball_self hr₁⟩)).continuousAt
  have hψ_cont : ContinuousAt (Function.uncurry ψ) (0, x₀) :=
    (hψ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h0₂, mem_ball_self hr₂⟩)).continuousAt
  have hpre1 : (Function.uncurry φ) ⁻¹' ball x₀ r₂ ∈ 𝓝 (0, x₀) :=
    hφ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [hφ0 (mem_ball_self hr₁)] using hr₂))
  have hpre2 : (Function.uncurry ψ) ⁻¹' ball x₀ r₁a ∈ 𝓝 (0, x₀) :=
    hψ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [hψ0 (mem_ball_self hr₂)] using hr₁a))
  have hboth : (Function.uncurry φ) ⁻¹' ball x₀ r₂ ∩ (Function.uncurry ψ) ⁻¹' ball x₀ r₁a ∈ 𝓝 (0, x₀) :=
    Filter.inter_mem hpre1 hpre2
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hboth
  obtain ⟨S₀, hS₀, U₀, hU₀, hSU⟩ := hboth
  obtain ⟨ε₀, hε₀pos, hε₀sub⟩ := Metric.mem_nhds_iff.mp hS₀
  obtain ⟨ρ₀, hρ₀pos, hρ₀sub⟩ := Metric.mem_nhds_iff.mp hU₀
  let ε := min ε₀ (min δ₁a δ₂)
  let ρ := min ρ₀ (min r₁a r₂)
  have hεpos : 0 < ε := lt_min hε₀pos (lt_min hδ₁a hδ₂)
  have hρpos : 0 < ρ := lt_min hρ₀pos (lt_min hr₁a hr₂)
  refine ⟨ε, hεpos, ρ, hρpos,
    le_min ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans (min_le_right _ _)),
    le_min ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
  intro t ht s hs x hx
  have hε_le_δ₁a : ε ≤ δ₁a := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_δ₂ : ε ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ₁a_le_δ₁ : δ₁a ≤ δ₁ := min_le_right _ _
  have hr₁a_le_r₁ : r₁a ≤ r₁ := min_le_right _ _
  have hρ_le_r₂ : ρ ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have htx_ball : t ∈ ball (0 : ℝ) ε₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_left ε₀ (min δ₁a δ₂)],
      by linarith [ht.2, min_le_left ε₀ (min δ₁a δ₂)]⟩
  have hx_ball : x ∈ ball x₀ ρ₀ := ball_subset_ball (min_le_left _ _) hx
  have hφtx_B₂ : φ t x ∈ ball x₀ r₂ :=
    (hSU (show (t, x) ∈ S₀ ×ˢ U₀ from ⟨hε₀sub htx_ball, hρ₀sub hx_ball⟩)).1
  have hψx_B₁a : ∀ u ∈ Ioo (-ε) ε, ψ u x ∈ ball x₀ r₁a := fun u hu => by
    have hu_ball : u ∈ ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hu.1, min_le_left ε₀ (min δ₁a δ₂)],
        by linarith [hu.2, min_le_left ε₀ (min δ₁a δ₂)]⟩
    exact (hSU (show (u, x) ∈ S₀ ×ˢ U₀ from ⟨hε₀sub hu_ball, hρ₀sub hx_ball⟩)).2
  have hsub_φ : Ioo (-δ₁a) δ₁a ×ˢ ball x₀ r₁a ⊆ Ioo (-δ₁) δ₁ ×ˢ ball x₀ r₁ :=
    Set.prod_mono (Ioo_subset_Ioo (by linarith) hδ₁a_le_δ₁) (ball_subset_ball hr₁a_le_r₁)
  exact commuting_localFlows_of_lieBracket_eq_zero
    (B₁ := ball x₀ r₁a) (B₂ := ball x₀ r₂) (δ₁ := δ₁a) (δ₂ := δ₂) (a := -ε) (b := ε)
    hU isOpen_ball (hW.of_le (by norm_num))
    (fun τ hτ y hy => (hV.contDiffAt (hU.mem_nhds (hφ_U (Ioo_subset_Ioo (by linarith) hδ₁a_le_δ₁ hτ)
      (ball_subset_ball hr₁a_le_r₁ hy)))).differentiableAt (by simp))
    (fun τ hτ y hy => hφ_U (Ioo_subset_Ioo (by linarith) hδ₁a_le_δ₁ hτ)
      (ball_subset_ball hr₁a_le_r₁ hy))
    (hφ_cd.mono hsub_φ)
    (fun y hy => hφ0 (ball_subset_ball hr₁a_le_r₁ hy))
    (fun τ hτ y hy => hφ_ode (Ioo_subset_Ioo (by linarith) hδ₁a_le_δ₁ hτ)
      (ball_subset_ball hr₁a_le_r₁ hy))
    hφ_inv_box (fun y hy => hψ0 hy) (fun u hu y hy => hψ_ode hu hy)
    hbr hδ₁a ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨by linarith, hεpos⟩ (Ioo_subset_Ioo (by linarith) hε_le_δ₂)
    (ball_subset_ball hρ_le_r₂ hx) hφtx_B₂ hψx_B₁a
    (fun u hu => hψ_U (Ioo_subset_Ioo (by linarith) hε_le_δ₂ hu) hφtx_B₂) s hs

/-- **Vanishing Lie bracket from commuting local flows (Banach space)** (Lee, Theorem 9.44, `(→)`). -/
theorem lieBracket_eq_zero_of_commuting_localFlows
    {V W : E → E} {φ ψ : ℝ → E → E} {a b : ℝ} {B₁ B₂ : Set E} {x : E}
    (hB₁ : IsOpen B₁) (h0 : (0 : ℝ) ∈ Ioo a b) (hx₁ : x ∈ B₁) (hx₂ : x ∈ B₂)
    (hφ_cd : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B₁))
    (hφ0 : ∀ y ∈ B₁, φ 0 y = y)
    (hφ_ode : ∀ y ∈ B₁, HasDerivAt (fun s => φ s y) (V (φ 0 y)) 0)
    (hψ0 : ∀ y ∈ B₂, ψ 0 y = y)
    (hψ_ode : ∀ y ∈ B₂, HasDerivAt (fun s => ψ s y) (W (ψ 0 y)) 0)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hφx_B₂ : ∀ t ∈ Ioo a b, φ t x ∈ B₂)
    (hcomm : ∀ t ∈ Ioo a b, ∀ᶠ s in 𝓝 (0 : ℝ), φ t (ψ s x) = ψ s (φ t x)) :
    VectorField.lieBracket ℝ V W x = 0 := by
  refine lieBracket_eq_zero_of_fderiv_flow_apply_eq hB₁ h0 hx₁ hφ_cd hφ0 hV hW hφ_ode ?_
  intro t ht
  have hφt_diff : DifferentiableAt ℝ (φ t) x := by
    have hF : DifferentiableAt ℝ (Function.uncurry φ) (t, x) :=
      (hφ_cd.contDiffAt ((isOpen_Ioo.prod hB₁).mem_nhds ⟨ht, hx₁⟩)).differentiableAt (by simp)
    exact (hF.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).differentiableAt
  have hψx_deriv : HasDerivAt (fun s => ψ s x) (W x) 0 := by
    simpa [hψ0 x hx₂] using hψ_ode x hx₂
  have hφt_diff' : HasFDerivAt (φ t) (fderiv ℝ (φ t) x) (ψ 0 x) := by
    rw [hψ0 x hx₂]; exact hφt_diff.hasFDerivAt
  have hd_lhs : HasDerivAt (fun s => φ t (ψ s x)) (fderiv ℝ (φ t) x (W x)) 0 :=
    hφt_diff'.comp_hasDerivAt 0 hψx_deriv
  have hd_rhs : HasDerivAt (fun s => ψ s (φ t x)) (W (φ t x)) 0 := by
    simpa [hψ0 (φ t x) (hφx_B₂ t ht)] using hψ_ode (φ t x) (hφx_B₂ t ht)
  exact hd_lhs.unique (hd_rhs.congr_of_eventuallyEq (hcomm t ht))

/-- **Commuting Local Flows Theorem (Banach space)** (Lee, *Introduction to Smooth Manifolds*,
Theorem 9.44, local-neighborhood form): local `C²` flows `φ` of `V` and `ψ` of `W` commute on some neighborhood of
`(0, 0, x₀)` if and only if `[V, W] = 0` on some neighborhood of `x₀`. -/
theorem commuting_localFlows_iff_lieBracket_eq_zero
    {U : Set E} {V W : E → E} {φ ψ : ℝ → E → E} {x₀ : E} {δ₁ r₁ δ₂ r₂ : ℝ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ 2 V U) (hW : ContDiffOn ℝ 2 W U)
    (hδ₁ : 0 < δ₁) (hr₁ : 0 < r₁) (hδ₂ : 0 < δ₂) (hr₂ : 0 < r₂)
    (hball₁ : ball x₀ r₁ ⊆ U)
    (hφ0 : ∀ {x : E}, x ∈ ball x₀ r₁ → φ 0 x = x)
    (hφ_ode : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δ₁) δ₁ → x ∈ ball x₀ r₁ →
      HasDerivAt (fun s => φ s x) (V (φ t x)) t)
    (hφ_cd : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo (-δ₁) δ₁ ×ˢ ball x₀ r₁))
    (hψ0 : ∀ {x : E}, x ∈ ball x₀ r₂ → ψ 0 x = x)
    (hψ_ode : ∀ {s : ℝ} {x : E}, s ∈ Ioo (-δ₂) δ₂ → x ∈ ball x₀ r₂ →
      HasDerivAt (fun u => ψ u x) (W (ψ s x)) s)
    (hψ_cd : ContDiffOn ℝ 2 (Function.uncurry ψ) (Ioo (-δ₂) δ₂ ×ˢ ball x₀ r₂)) :
    (∃ ε > 0, ∃ ρ > 0, ∀ t ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε, ∀ x ∈ ball x₀ ρ,
      φ t (ψ s x) = ψ s (φ t x)) ↔
    (∃ ρ > 0, ∀ x ∈ ball x₀ ρ, VectorField.lieBracket ℝ V W x = 0) := by
  constructor
  · rintro ⟨ε, hεpos, ρ, hρpos, hcomm⟩
    have h0₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
    have hφ_cont : ContinuousAt (Function.uncurry φ) (0, x₀) :=
      (hφ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h0₁, mem_ball_self hr₁⟩)).continuousAt
    have hpre : (Function.uncurry φ) ⁻¹' ball x₀ r₂ ∈ 𝓝 (0, x₀) :=
      hφ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [hφ0 (mem_ball_self hr₁)] using hr₂))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨S₀, hS₀, U₀, hU₀, hSU⟩ := hpre
    obtain ⟨ε₁, hε₁pos, hε₁sub⟩ := Metric.mem_nhds_iff.mp hS₀
    obtain ⟨ρ₁, hρ₁pos, hρ₁sub⟩ := Metric.mem_nhds_iff.mp hU₀
    let ε' := min (min ε ε₁) (min δ₁ δ₂)
    let ρ' := min (min ρ ρ₁) (min r₁ r₂)
    have hε'pos : 0 < ε' := lt_min (lt_min hεpos hε₁pos) (lt_min hδ₁ hδ₂)
    have hρ'pos : 0 < ρ' := lt_min (lt_min hρpos hρ₁pos) (lt_min hr₁ hr₂)
    refine ⟨ρ', hρ'pos, fun x hx => ?_⟩
    have hε'_le_δ₁ : ε' ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hε'_le_ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hε'_le_ε₁ : ε' ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hρ'_le_r₁ : ρ' ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hρ'_le_r₂ : ρ' ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hρ'_le_ρ : ρ' ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    have hρ'_le_ρ₁ : ρ' ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hxU : x ∈ U := hball₁ (ball_subset_ball hρ'_le_r₁ hx)
    refine lieBracket_eq_zero_of_commuting_localFlows
      (a := -ε') (b := ε') (B₁ := ball x₀ r₁) (B₂ := ball x₀ r₂)
      isOpen_ball ⟨by linarith, hε'pos⟩ (ball_subset_ball hρ'_le_r₁ hx)
      (ball_subset_ball hρ'_le_r₂ hx)
      (hφ_cd.mono (Set.prod_mono_left (Ioo_subset_Ioo (by linarith) hε'_le_δ₁)))
      (fun y hy => hφ0 hy) (fun y hy => hφ_ode h0₁ hy)
      (fun y hy => hψ0 hy) (fun y hy => hψ_ode ⟨by linarith, hδ₂⟩ hy)
      ((hV.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      ((hW.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp))
      (fun t ht => hSU (show (t, x) ∈ S₀ ×ˢ U₀ from
        ⟨hε₁sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩),
         hρ₁sub (ball_subset_ball hρ'_le_ρ₁ hx)⟩))
      (fun t ht => by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hεpos⟩)] with s hs
        exact hcomm t ⟨by linarith [ht.1], by linarith [ht.2]⟩ s hs x (ball_subset_ball hρ'_le_ρ hx))
  · rintro ⟨ρ₀, hρ₀pos, hbr⟩
    let r₀ := min ρ₀ (min r₁ r₂)
    have hr₀pos : 0 < r₀ := lt_min hρ₀pos (lt_min hr₁ hr₂)
    have hball₀_U : ball x₀ r₀ ⊆ U := (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hball₁
    have h0₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
    have h0₂ : (0 : ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨by linarith, hδ₂⟩
    have hφ_cont : ContinuousAt (Function.uncurry φ) (0, x₀) :=
      (hφ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h0₁, mem_ball_self hr₁⟩)).continuousAt
    have hψ_cont : ContinuousAt (Function.uncurry ψ) (0, x₀) :=
      (hψ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨h0₂, mem_ball_self hr₂⟩)).continuousAt
    have hboth : (Function.uncurry φ) ⁻¹' ball x₀ r₀ ∩ (Function.uncurry ψ) ⁻¹' ball x₀ r₀ ∈ 𝓝 (0, x₀) :=
      Filter.inter_mem
        (hφ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [hφ0 (mem_ball_self hr₁)] using hr₀pos)))
        (hψ_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa [hψ0 (mem_ball_self hr₂)] using hr₀pos)))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hboth
    obtain ⟨S₀, hS₀, U₀, hU₀, hSU⟩ := hboth
    obtain ⟨δ', hδ'pos, hδ'sub⟩ := Metric.mem_nhds_iff.mp hS₀
    obtain ⟨r', hr'pos, hr'sub⟩ := Metric.mem_nhds_iff.mp hU₀
    let δa := min δ' (min δ₁ δ₂)
    let ra := min r' r₀
    have hδapos : 0 < δa := lt_min hδ'pos (lt_min hδ₁ hδ₂)
    have hrapos : 0 < ra := lt_min hr'pos hr₀pos
    have hδa_le_δ₁ : δa ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδa_le_δ₂ : δa ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hra_le_r₁ : ra ≤ r₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hra_le_r₂ : ra ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨ε, hεpos, ρ, hρpos, _, _, hcomm⟩ :=
      exists_commuting_box_of_lieBracket_eq_zero (U := ball x₀ r₀)
        (δ₁ := δa) (r₁ := ra) (δ₂ := δa) (r₂ := ra)
        isOpen_ball (hV.mono hball₀_U) (hW.mono hball₀_U)
        hδapos hrapos hδapos hrapos
        (fun {t x} ht hx => (hSU (show (t, x) ∈ S₀ ×ˢ U₀ from
          ⟨hδ'sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [ht.1, min_le_left δ' (min δ₁ δ₂)], by linarith [ht.2, min_le_left δ' (min δ₁ δ₂)]⟩),
           hr'sub (ball_subset_ball (min_le_left _ _) hx)⟩)).1)
        (fun {x} hx => hφ0 (ball_subset_ball hra_le_r₁ hx))
        (fun {t x} ht hx => hφ_ode (Ioo_subset_Ioo (by linarith) hδa_le_δ₁ ht)
          (ball_subset_ball hra_le_r₁ hx))
        (hφ_cd.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hδa_le_δ₁) (ball_subset_ball hra_le_r₁)))
        (fun {s x} hs hx => (hSU (show (s, x) ∈ S₀ ×ˢ U₀ from
          ⟨hδ'sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1, min_le_left δ' (min δ₁ δ₂)], by linarith [hs.2, min_le_left δ' (min δ₁ δ₂)]⟩),
           hr'sub (ball_subset_ball (min_le_left _ _) hx)⟩)).2)
        (fun {x} hx => hψ0 (ball_subset_ball hra_le_r₂ hx))
        (fun {s x} hs hx => hψ_ode (Ioo_subset_Ioo (by linarith) hδa_le_δ₂ hs)
          (ball_subset_ball hra_le_r₂ hx))
        (hψ_cd.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hδa_le_δ₂) (ball_subset_ball hra_le_r₂)))
        (fun z hz => hbr z (ball_subset_ball (min_le_left _ _) hz))
    exact ⟨ε, hεpos, ρ, hρpos, hcomm⟩

end Banach

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Flow-pullback ODE along a global smooth flow `Φ` on a Hausdorff boundaryless smooth
manifold (Lee, Proposition 9.41, global version). -/
theorem hasDerivAt_mpullback_globalFlow
    {V W : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    (hW : ContMDiff I I.tangent ∞ (T% W))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V)
    (t : ℝ) (x : M) :
    HasDerivAt (fun s => (VectorField.mpullback I I (Φ s) W x : E))
      (VectorField.mpullback I I (Φ t) (VectorField.mlieBracket I V W) x : E) t := by
  have hcm := contMDiff_globalFlow hV hΦ0 hΦ
  exact hasDerivAt_mpullback_flow (a := -1) (b := 1) (U := Set.univ)
    isOpen_univ ⟨by norm_num, by norm_num⟩ (mem_univ _) hcm.contMDiffOn
    (fun y _ => hΦ0 y) (hV.mdifferentiable (by simp) _) (hW.mdifferentiable (by simp) _)
    (fun y _ => hΦ y 0) (globalFlow_isInvertible_mfderiv hV hΦ0 hΦ t x).1
    (Filter.Eventually.of_forall fun p => by
      rw [add_comm t p.1]
      exact globalFlow_add (hV.of_le (by simp)) hΦ0 hΦ p.1 t p.2)

/-- **Global Flow Invariance Equivalence on Manifolds (pullback form)** (Lee, Theorem 9.42):
a global flow `Φ` of a smooth vector field `V` leaves `W` invariant (`(Φ_t)^* W = W`) if and
only if `[V, W] = 0` everywhere on `M`. -/
theorem globalFlow_invariant_iff_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    (hW : ContMDiff I I.tangent ∞ (T% W))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V) :
    (∀ t x, VectorField.mpullback I I (Φ t) W x = W x) ↔
      (∀ x, VectorField.mlieBracket I V W x = 0) := by
  constructor
  · intro h x
    let g : ℝ → E := fun s => (VectorField.mpullback I I (Φ s) W x : E)
    have hd1 : HasDerivAt g
        (VectorField.mpullback I I (Φ 0) (VectorField.mlieBracket I V W) x : E) 0 :=
      hasDerivAt_mpullback_globalFlow hV hW hΦ0 hΦ 0 x
    have hd2 : HasDerivAt g (0 : E) 0 := by
      let w0 : E := W x
      have hfun : g = fun _ => w0 :=
        funext fun s => congrArg (fun v : TangentSpace I x => (v : E)) (h s x)
      rw [hfun]
      exact hasDerivAt_const (0 : ℝ) w0
    have hpb0 : (VectorField.mpullback I I (Φ 0) (VectorField.mlieBracket I V W) x : E) =
        (VectorField.mlieBracket I V W x : E) := by
      have h0eq : Φ 0 = id := funext hΦ0
      have hval : VectorField.mpullback I I (Φ 0) (VectorField.mlieBracket I V W) x =
          VectorField.mlieBracket I V W x := by simp [h0eq]
      exact hval
    rw [hpb0] at hd1
    exact hd1.unique hd2
  · intro h t x
    let g : ℝ → E := fun s => (VectorField.mpullback I I (Φ s) W x : E)
    have hdg : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
      have hd : HasDerivAt g (VectorField.mpullback I I (Φ s) (VectorField.mlieBracket I V W) x : E) s :=
        hasDerivAt_mpullback_globalFlow hV hW hΦ0 hΦ s x
      have hz : (VectorField.mpullback I I (Φ s) (VectorField.mlieBracket I V W) x : E) = 0 :=
        congrArg (fun v : TangentSpace I x => (v : E)) (by simp [VectorField.mpullback_apply, h (Φ s x)])
      rwa [hz] at hd
    have hconst : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun s => (hdg s).differentiableAt) (fun s => (hdg s).deriv) t 0
    have hg0 : g 0 = (W x : E) := by
      have h0eq : Φ 0 = id := funext hΦ0
      have hval : VectorField.mpullback I I (Φ 0) W x = W x := by simp [h0eq]
      exact hval
    exact hconst.trans hg0

/-- **Global Flow Invariance Equivalence on Manifolds (pushforward form)** (Lee, Theorem 9.42):
`d(Φ_t)_x (W x) = W (Φ_t x)` for all `t, x` if and only if `[V, W] = 0` everywhere on `M`. -/
theorem globalFlow_mfderiv_invariant_iff_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    (hW : ContMDiff I I.tangent ∞ (T% W))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V) :
    (∀ t x, mfderiv I I (Φ t) x (W x) = W (Φ t x)) ↔
      (∀ x, VectorField.mlieBracket I V W x = 0) := by
  rw [← globalFlow_invariant_iff_mlieBracket_eq_zero hV hW hΦ0 hΦ]
  constructor
  · intro h t x
    have hinv := (globalFlow_isInvertible_mfderiv hV hΦ0 hΦ t x).1
    rw [VectorField.mpullback_apply, ← h t x]
    exact hinv.inverse_apply_self (W x)
  · intro h t x
    have hinv := (globalFlow_isInvertible_mfderiv hV hΦ0 hΦ t x).1
    have := congrArg (mfderiv I I (Φ t) x) (h t x)
    rw [VectorField.mpullback_apply, hinv.self_apply_inverse] at this
    exact this.symm

omit [T2Space M] in
/-- **Local Flow Invariance Equivalence on Manifolds** (Lee, Theorem 9.42, local version):
along a smooth local flow `Φ` of `V` on `Ioo a b ×ˢ U` satisfying the local group law,
`W` is invariant along `t ↦ Φ t x` on `Ioo a b` if and only if `[V, W]` vanishes along `t ↦ Φ t x`. -/
theorem localFlow_invariant_iff_mlieBracket_eq_zero
    {Φ : ℝ → M → M} {V W : (x : M) → TangentSpace I x}
    {a b : ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) (Ioo a b ×ˢ U))
    (hΦ0 : ∀ y ∈ U, Φ 0 y = y)
    (hΦ_U : ∀ t ∈ Ioo a b, Φ t x ∈ U)
    (hV : ∀ y ∈ U, MDiffAt (T% V) y) (hW : ∀ y ∈ U, MDiffAt (T% W) y)
    (hode : ∀ y ∈ U, HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun s => Φ s y) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ 0 y))))
    (hinv : ∀ t ∈ Ioo a b, (mfderiv I I (Φ t) x).IsInvertible)
    (hgroup : ∀ t ∈ Ioo a b, ∀ᶠ p : ℝ × M in 𝓝 (0, x), Φ (t + p.1) p.2 = Φ p.1 (Φ t p.2)) :
    (∀ t ∈ Ioo a b, VectorField.mpullback I I (Φ t) W x = W x) ↔
      (∀ t ∈ Ioo a b, VectorField.mlieBracket I V W (Φ t x) = 0) := by
  constructor
  · intro h t ht
    let g : ℝ → E := fun s => (VectorField.mpullback I I (Φ s) W x : E)
    have hd1 : HasDerivAt g
        (VectorField.mpullback I I (Φ t) (VectorField.mlieBracket I V W) x : E) t :=
      hasDerivAt_mpullback_flow hU h0 (hΦ_U t ht) hΦ hΦ0
        (hV (Φ t x) (hΦ_U t ht)) (hW (Φ t x) (hΦ_U t ht)) hode (hinv t ht) (hgroup t ht)
    have hd2 : HasDerivAt g (0 : E) t := by
      let w0 : E := W x
      exact (hasDerivAt_const t w0).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact congrArg (fun v : TangentSpace I x => (v : E)) (h s hs))
    have hpb0 : VectorField.mpullback I I (Φ t) (VectorField.mlieBracket I V W) x = 0 :=
      hd1.unique hd2
    have := congrArg (mfderiv I I (Φ t) x) hpb0
    rw [VectorField.mpullback_apply, (hinv t ht).self_apply_inverse, map_zero] at this
    exact this
  · intro h t ht
    let g : ℝ → E := fun s => (VectorField.mpullback I I (Φ s) W x : E)
    have hdg : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs => by
      have hd : HasDerivAt g (VectorField.mpullback I I (Φ s) (VectorField.mlieBracket I V W) x : E) s :=
        hasDerivAt_mpullback_flow hU h0 (hΦ_U s hs) hΦ hΦ0
          (hV (Φ s x) (hΦ_U s hs)) (hW (Φ s x) (hΦ_U s hs)) hode (hinv s hs) (hgroup s hs)
      have hz : (VectorField.mpullback I I (Φ s) (VectorField.mlieBracket I V W) x : E) = 0 :=
        congrArg (fun v : TangentSpace I x => (v : E)) (by simp [VectorField.mpullback_apply, h s hs])
      rwa [hz] at hd
    have hconst : g t = g 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs => (hdg s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hdg s hs).deriv) ht h0
    have hg0 : g 0 = (W x : E) := by
      have h0eq : Φ 0 =ᶠ[𝓝 x] id := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hΦ0 y hy
      let L : E →L[ℝ] E := mfderiv I I (Φ 0) x
      have hL : L = ContinuousLinearMap.id ℝ E :=
        ((hasMFDerivAt_id (I := I) (x := x)).congr_of_eventuallyEq h0eq).mfderiv
      let v : E := W (Φ 0 x)
      have hval : L.inverse v = (W x : E) := by
        rw [hL, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
        exact congrArg (fun y => (W y : E)) (hΦ0 x hx)
      exact hval
    exact hconst.trans hg0

/-- **Commuting Global Flows Theorem on Manifolds** (Lee, *Introduction to Smooth Manifolds*,
Theorem 9.44, global complete-flow version):
global flows `Φ, Ψ : ℝ → M → M` of complete `C^∞` vector fields `V, W` on a Hausdorff
boundaryless smooth Banach manifold commute (`∀ t s x, Φ t (Ψ s x) = Ψ s (Φ t x)`) if and
only if `∀ x, VectorField.mlieBracket I V W x = 0`. -/
theorem commuting_globalFlows_iff_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} {Φ Ψ : ℝ → M → M}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    (hW : ContMDiff I I.tangent ∞ (T% W))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V)
    (hΨ0 : ∀ x, Ψ 0 x = x) (hΨ : ∀ x, IsMIntegralCurve (fun s => Ψ s x) W) :
    (∀ t s x, Φ t (Ψ s x) = Ψ s (Φ t x)) ↔
      (∀ x, VectorField.mlieBracket I V W x = 0) := by
  have hΦ_cm := contMDiff_globalFlow hV hΦ0 hΦ
  constructor
  · intro hcomm
    rw [← globalFlow_mfderiv_invariant_iff_mlieBracket_eq_zero hV hW hΦ0 hΦ]
    intro t x
    have hΦt_diff : MDifferentiableAt I I (Φ t) (Ψ 0 x) :=
      (hΦ_cm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) (Ψ 0 x)
    have hd_lhs : HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun s => Φ t (Ψ s x)) 0
        ((mfderiv I I (Φ t) (Ψ 0 x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Ψ 0 x)))) :=
      hΦt_diff.hasMFDerivAt.comp 0 (hΨ x 0)
    have hd_rhs : HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun s => Ψ s (Φ t x)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Ψ 0 (Φ t x)))) :=
      hΨ (Φ t x) 0
    have hfun : (fun s => Φ t (Ψ s x)) = (fun s => Ψ s (Φ t x)) := funext fun s => hcomm t s x
    have h3 : (mfderiv (𝓘(ℝ, ℝ)) I (fun s => Φ t (Ψ s x)) 0 (1 : ℝ) : E) =
        (mfderiv (𝓘(ℝ, ℝ)) I (fun s => Ψ s (Φ t x)) 0 (1 : ℝ) : E) :=
      congrArg (fun γ : ℝ → M => (mfderiv (𝓘(ℝ, ℝ)) I γ 0 (1 : ℝ) : E)) hfun
    rw [hd_lhs.mfderiv, hd_rhs.mfderiv] at h3
    change (mfderiv I I (Φ t) (Ψ 0 x) ((1 : ℝ) • W (Ψ 0 x)) : E) = ((1 : ℝ) • W (Ψ 0 (Φ t x)) : E) at h3
    rw [one_smul, one_smul, hΨ0 x, hΨ0 (Φ t x)] at h3
    exact h3
  · intro hbr t s x
    have hpush := (globalFlow_mfderiv_invariant_iff_mlieBracket_eq_zero hV hW hΦ0 hΦ).mpr hbr
    have hγ₁ : IsMIntegralCurve (fun u => Φ t (Ψ u x)) W := by
      intro u
      have hΦt_diff : MDifferentiableAt I I (Φ t) (Ψ u x) :=
        (hΦ_cm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) (Ψ u x)
      have hcomp := hΦt_diff.hasMFDerivAt.comp u (hΨ x u)
      have hder : (mfderiv I I (Φ t) (Ψ u x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Ψ u x))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (W (Φ t (Ψ u x))) := by
        ext
        change (mfderiv I I (Φ t) (Ψ u x)) ((1 : ℝ) • W (Ψ u x)) = (1 : ℝ) • W (Φ t (Ψ u x))
        rw [one_smul, one_smul, hpush t (Ψ u x)]
      rw [← hder]
      exact hcomp
    have hγ₂ : IsMIntegralCurve (fun u => Ψ u (Φ t x)) W := hΨ (Φ t x)
    have hinit : Φ t (Ψ 0 x) = Ψ 0 (Φ t x) := by rw [hΨ0, hΨ0]
    exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (hW.of_le (by simp)) hγ₁ hγ₂ hinit) s

omit [T2Space M] in
/-- **Commuting Local Flows Theorem on Manifolds** (Lee, *Introduction to Smooth Manifolds*,
Theorem 9.44, local-neighborhood manifold version):
local smooth flows `Φ, Ψ` of `C^∞` vector fields `V, W` near `x₀` commute on some neighborhood
of `(0, 0, x₀)` if and only if `[V, W] = 0` on some open neighborhood of `x₀`. -/
theorem commuting_localFlows_manifold_iff_mlieBracket_eq_zero
    {V W : (x : M) → TangentSpace I x} {Φ Ψ : ℝ → M → M}
    {δ : ℝ} {U : Set M} {x₀ : M}
    (hδ : 0 < δ) (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hV : ContMDiffOn I I.tangent ∞ (T% V) U)
    (hW : ContMDiffOn I I.tangent ∞ (T% W) U)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) (Ioo (-δ) δ ×ˢ U))
    (hΦ0 : ∀ y ∈ U, Φ 0 y = y)
    (hΦ_ode : ∀ y ∈ U, IsMIntegralCurveOn (fun t => Φ t y) V (Ioo (-δ) δ))
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Ψ) (Ioo (-δ) δ ×ˢ U))
    (hΨ0 : ∀ y ∈ U, Ψ 0 y = y)
    (hΨ_ode : ∀ y ∈ U, IsMIntegralCurveOn (fun s => Ψ s y) W (Ioo (-δ) δ)) :
    (∃ ε > 0, ∃ U' ⊆ U, IsOpen U' ∧ x₀ ∈ U' ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ s ∈ Ioo (-ε) ε, ∀ x ∈ U', Φ t (Ψ s x) = Ψ s (Φ t x)) ↔
    (∃ U' ⊆ U, IsOpen U' ∧ x₀ ∈ U' ∧ ∀ x ∈ U', VectorField.mlieBracket I V W x = 0) := by
  let c := extChartAt I x₀
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_src : x₀ ∈ c.source := mem_extChartAt_source x₀
  have hc_src_open : IsOpen c.source := isOpen_extChartAt_source x₀
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H x₀).open_target.preimage I.continuous_symm
  let U_c : Set M := U ∩ c.source
  have hUc_open : IsOpen U_c := hU.inter hc_src_open
  have hx₀_Uc : x₀ ∈ U_c := ⟨hx₀, hc_src⟩
  let B_c : Set E := c.target ∩ c.symm ⁻¹' U_c
  have hBc_open : IsOpen B_c :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open hUc_open
  have hcx₀_Bc : c x₀ ∈ B_c := ⟨mem_extChartAt_target x₀, by simpa [c.left_inv hc_src] using hx₀_Uc⟩
  let V_loc : E → E := VectorField.mpullback 𝓘(ℝ, E) I c.symm V
  let W_loc : E → E := VectorField.mpullback 𝓘(ℝ, E) I c.symm W
  let φ_loc : ℝ → E → E := fun t u => c (Φ t (c.symm u))
  let ψ_loc : ℝ → E → E := fun s u => c (Ψ s (c.symm u))
  have hV_loc_cd : ContDiffOn ℝ 2 V_loc B_c := by
    have hV_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% (VectorField.mpullback 𝓘(ℝ, E) I c.symm V)) B_c := by
      intro u hu
      have hsymm_cd : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ c.symm (range I) u :=
        contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1
      have hsymm_inv : (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) u).IsInvertible :=
        isInvertible_mfderivWithin_extChartAt_symm hu.1
      have hmaps : c.symm ⁻¹' U ∈ 𝓝[B_c] u :=
        Filter.mem_of_superset self_mem_nhdsWithin (fun v hv => hv.2.1)
      have h1 := ContMDiffWithinAt.mpullbackWithin_vectorField_of_eq'
        (hV (c.symm u) hu.2.1) hsymm_cd hsymm_inv hu
        hBc_open.uniqueMDiffOn (by simp) hmaps
        (by rw [hrange]; exact subset_univ _) rfl
      simpa only [hrange, VectorField.mpullbackWithin_univ] using h1
    have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ V_loc B_c :=
      (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn hV_cm
    exact (contMDiffOn_iff_contDiffOn.mp hcomp).of_le (by simp)
  have hW_loc_cd : ContDiffOn ℝ 2 W_loc B_c := by
    have hW_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% (VectorField.mpullback 𝓘(ℝ, E) I c.symm W)) B_c := by
      intro u hu
      have hsymm_cd : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ c.symm (range I) u :=
        contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1
      have hsymm_inv : (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) u).IsInvertible :=
        isInvertible_mfderivWithin_extChartAt_symm hu.1
      have hmaps : c.symm ⁻¹' U ∈ 𝓝[B_c] u :=
        Filter.mem_of_superset self_mem_nhdsWithin (fun v hv => hv.2.1)
      have h1 := ContMDiffWithinAt.mpullbackWithin_vectorField_of_eq'
        (hW (c.symm u) hu.2.1) hsymm_cd hsymm_inv hu
        hBc_open.uniqueMDiffOn (by simp) hmaps
        (by rw [hrange]; exact subset_univ _) rfl
      simpa only [hrange, VectorField.mpullbackWithin_univ] using h1
    have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ W_loc B_c :=
      (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn hW_cm
    exact (contMDiffOn_iff_contDiffOn.mp hcomp).of_le (by simp)
  -- Shrink to a box `Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁` where `Φ` and `Ψ` map `c.symm` into `U_c`.
  have h0_δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hΦ_cont : ContinuousAt (Function.uncurry Φ) (0, x₀) :=
    (hΦ_cd.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨h0_δ, hx₀⟩)).continuousAt
  have hΨ_cont : ContinuousAt (Function.uncurry Ψ) (0, x₀) :=
    (hΨ_cd.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨h0_δ, hx₀⟩)).continuousAt
  have hpre : (Ioo (-δ) δ ×ˢ U_c) ∩ (Function.uncurry Φ) ⁻¹' U_c ∩
      (Function.uncurry Ψ) ⁻¹' U_c ∈ 𝓝 (0, x₀) :=
    Filter.inter_mem
      (Filter.inter_mem ((isOpen_Ioo.prod hUc_open).mem_nhds ⟨h0_δ, hx₀_Uc⟩)
        (hΦ_cont.preimage_mem_nhds (hUc_open.mem_nhds (by simpa [hΦ0 x₀ hx₀] using hx₀_Uc))))
      (hΨ_cont.preimage_mem_nhds (hUc_open.mem_nhds (by simpa [hΨ0 x₀ hx₀] using hx₀_Uc)))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨S₀, hS₀, U₀, hU₀, hSU⟩ := hpre
  obtain ⟨δ₁, hδ₁pos, hδ₁sub⟩ := Metric.mem_nhds_iff.mp hS₀
  obtain ⟨U₁, hU₁sub, hU₁open, hx₀U₁⟩ := _root_.mem_nhds_iff.mp hU₀
  let B₁ : Set E := c.target ∩ c.symm ⁻¹' (U_c ∩ U₁)
  have hB₁_open : IsOpen B₁ :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open (hUc_open.inter hU₁open)
  have hcx₀_B₁ : c x₀ ∈ B₁ :=
    ⟨mem_extChartAt_target x₀, by simpa [c.left_inv hc_src] using And.intro hx₀_Uc hx₀U₁⟩
  obtain ⟨r₁, hr₁pos, hr₁sub⟩ := Metric.isOpen_iff.mp hB₁_open (c x₀) hcx₀_B₁
  have hIoo_sub : Ioo (-δ₁) δ₁ ⊆ S₀ := fun t ht => hδ₁sub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
  have hball_Bc : ball (c x₀) r₁ ⊆ B_c := fun u hu => ⟨(hr₁sub hu).1, (hr₁sub hu).2.1⟩
  have hφ_loc_Bc : ∀ {t : ℝ} {u : E}, t ∈ Ioo (-δ₁) δ₁ → u ∈ ball (c x₀) r₁ → φ_loc t u ∈ B_c := by
    intro t u ht hu
    have hmem : Φ t (c.symm u) ∈ U_c := (hSU (show (t, c.symm u) ∈ S₀ ×ˢ U₀ from
      ⟨hIoo_sub ht, hU₁sub (hr₁sub hu).2.2⟩)).1.2
    refine ⟨c.map_source hmem.2, ?_⟩
    change c.symm (c (Φ t (c.symm u))) ∈ U_c
    rw [c.left_inv hmem.2]
    exact hmem
  have hψ_loc_Bc : ∀ {s : ℝ} {u : E}, s ∈ Ioo (-δ₁) δ₁ → u ∈ ball (c x₀) r₁ → ψ_loc s u ∈ B_c := by
    intro s u hs hu
    have hmem : Ψ s (c.symm u) ∈ U_c := (hSU (show (s, c.symm u) ∈ S₀ ×ˢ U₀ from
      ⟨hIoo_sub hs, hU₁sub (hr₁sub hu).2.2⟩)).2
    refine ⟨c.map_source hmem.2, ?_⟩
    change c.symm (c (Ψ s (c.symm u))) ∈ U_c
    rw [c.left_inv hmem.2]
    exact hmem
  have hφ_loc_0 : ∀ {u : E}, u ∈ ball (c x₀) r₁ → φ_loc 0 u = u := fun {u} hu => by
    simp only [φ_loc, hΦ0 (c.symm u) (hr₁sub hu).2.1.1, c.right_inv (hr₁sub hu).1]
  have hψ_loc_0 : ∀ {u : E}, u ∈ ball (c x₀) r₁ → ψ_loc 0 u = u := fun {u} hu => by
    simp only [ψ_loc, hΨ0 (c.symm u) (hr₁sub hu).2.1.1, c.right_inv (hr₁sub hu).1]
  have h_inv_c : ∀ y ∈ c.source,
      (mfderiv I 𝓘(ℝ, E) c y : E →L[ℝ] E) =
      ((mfderiv 𝓘(ℝ, E) I c.symm (c y)).inverse : E →L[ℝ] E) := by
    intro y hy
    have h := (extChartAt_mfderiv_inv (I := I) x₀ (c.map_source hy)).2.2
    change mfderiv I 𝓘(ℝ, E) c (c.symm (c y)) = (mfderiv 𝓘(ℝ, E) I c.symm (c y)).inverse at h
    rwa [c.left_inv hy] at h
  have hφ_loc_ode : ∀ {t : ℝ} {u : E}, t ∈ Ioo (-δ₁) δ₁ → u ∈ ball (c x₀) r₁ →
      HasDerivAt (fun τ => φ_loc τ u) (V_loc (φ_loc t u)) t := by
    intro t u ht hu
    have hmem := hSU (show (t, c.symm u) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub ht, hU₁sub (hr₁sub hu).2.2⟩)
    have hsrc : Φ t (c.symm u) ∈ c.source := hmem.1.2.2
    have hγ := (hΦ_ode (c.symm u) (hr₁sub hu).2.1.1 t hmem.1.1.1).hasMFDerivAt
      (isOpen_Ioo.mem_nhds hmem.1.1.1)
    have hc_diff : MDifferentiableAt I 𝓘(ℝ, E) c (Φ t (c.symm u)) :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source I x₀]; exact hsrc)
    have hcomp := hc_diff.hasMFDerivAt.comp t hγ
    have hfd0 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    have hinv_t := h_inv_c (Φ t (c.symm u)) hsrc
    have hLeq :
        ((mfderiv I 𝓘(ℝ, E) c (Φ t (c.symm u))).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t (c.symm u)))) : ℝ →L[ℝ] E) =
        ContinuousLinearMap.toSpanSingleton ℝ (V_loc (φ_loc t u)) := by
      ext
      change (mfderiv I 𝓘(ℝ, E) c (Φ t (c.symm u)) : E →L[ℝ] E) ((1 : ℝ) • (V (Φ t (c.symm u)) : E)) =
        (1 : ℝ) • V_loc (φ_loc t u)
      rw [one_smul, one_smul, hinv_t]
      change ((mfderiv 𝓘(ℝ, E) I c.symm (c (Φ t (c.symm u)))).inverse : E →L[ℝ] E) (V (Φ t (c.symm u)) : E) =
        ((mfderiv 𝓘(ℝ, E) I c.symm (c (Φ t (c.symm u)))).inverse : E →L[ℝ] E) (V (c.symm (c (Φ t (c.symm u)))) : E)
      exact congrArg (fun z => ((mfderiv 𝓘(ℝ, E) I c.symm (c (Φ t (c.symm u)))).inverse : E →L[ℝ] E) (V z : E))
        (c.left_inv hsrc).symm
    exact hasDerivAt_iff_hasFDerivAt.mpr (hLeq ▸ hfd0)
  have hψ_loc_ode : ∀ {s : ℝ} {u : E}, s ∈ Ioo (-δ₁) δ₁ → u ∈ ball (c x₀) r₁ →
      HasDerivAt (fun τ => ψ_loc τ u) (W_loc (ψ_loc s u)) s := by
    intro s u hs hu
    have hmem := hSU (show (s, c.symm u) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub hs, hU₁sub (hr₁sub hu).2.2⟩)
    have hsrc : Ψ s (c.symm u) ∈ c.source := hmem.2.2
    have hγ := (hΨ_ode (c.symm u) (hr₁sub hu).2.1.1 s hmem.1.1.1).hasMFDerivAt
      (isOpen_Ioo.mem_nhds hmem.1.1.1)
    have hc_diff : MDifferentiableAt I 𝓘(ℝ, E) c (Ψ s (c.symm u)) :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source I x₀]; exact hsrc)
    have hcomp := hc_diff.hasMFDerivAt.comp s hγ
    have hfd0 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    have hinv_s := h_inv_c (Ψ s (c.symm u)) hsrc
    have hLeq :
        ((mfderiv I 𝓘(ℝ, E) c (Ψ s (c.symm u))).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Ψ s (c.symm u)))) : ℝ →L[ℝ] E) =
        ContinuousLinearMap.toSpanSingleton ℝ (W_loc (ψ_loc s u)) := by
      ext
      change (mfderiv I 𝓘(ℝ, E) c (Ψ s (c.symm u)) : E →L[ℝ] E) ((1 : ℝ) • (W (Ψ s (c.symm u)) : E)) =
        (1 : ℝ) • W_loc (ψ_loc s u)
      rw [one_smul, one_smul, hinv_s]
      change ((mfderiv 𝓘(ℝ, E) I c.symm (c (Ψ s (c.symm u)))).inverse : E →L[ℝ] E) (W (Ψ s (c.symm u)) : E) =
        ((mfderiv 𝓘(ℝ, E) I c.symm (c (Ψ s (c.symm u)))).inverse : E →L[ℝ] E) (W (c.symm (c (Ψ s (c.symm u)))) : E)
      exact congrArg (fun z => ((mfderiv 𝓘(ℝ, E) I c.symm (c (Ψ s (c.symm u)))).inverse : E →L[ℝ] E) (W z : E))
        (c.left_inv hsrc).symm
    exact hasDerivAt_iff_hasFDerivAt.mpr (hLeq ▸ hfd0)
  have hφ_loc_cd : ContDiffOn ℝ 2 (Function.uncurry φ_loc) (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) := by
    have h_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry φ_loc)
        (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) := by
      have h_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × E => (p.1, c.symm p.2)) (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) :=
        contMDiffOn_fst.prodMk
          ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd (fun p hp => (hr₁sub hp.2).1))
      have h_comp1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
          (fun p : ℝ × E => Φ p.1 (c.symm p.2)) (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) :=
        hΦ_cd.comp h_symm (fun p hp => by
          have := (hSU (show (p.1, c.symm p.2) ∈ S₀ ×ˢ U₀ from
            ⟨hIoo_sub hp.1, hU₁sub (hr₁sub hp.2).2.2⟩)).1.1
          exact ⟨this.1, this.2.1⟩)
      exact (contMDiffOn_extChartAt (I := I) (x := x₀)).comp h_comp1 (fun p hp => by
        have hmem := (hSU (show (p.1, c.symm p.2) ∈ S₀ ×ˢ U₀ from
          ⟨hIoo_sub hp.1, hU₁sub (hr₁sub hp.2).2.2⟩)).1.2.2
        change Φ p.1 (c.symm p.2) ∈ (chartAt H x₀).source
        rwa [← extChartAt_source I x₀])
    exact (by simpa [extChartAt_prod, extChartAt_model_space_eq_id] using
      (contMDiffOn_iff.mp h_cm).2 (0, c x₀) (c x₀) : ContDiffOn ℝ ∞ _ _).of_le (by simp)
  have hψ_loc_cd : ContDiffOn ℝ 2 (Function.uncurry ψ_loc) (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) := by
    have h_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry ψ_loc)
        (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) := by
      have h_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × E => (p.1, c.symm p.2)) (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) :=
        contMDiffOn_fst.prodMk
          ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd (fun p hp => (hr₁sub hp.2).1))
      have h_comp1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
          (fun p : ℝ × E => Ψ p.1 (c.symm p.2)) (Ioo (-δ₁) δ₁ ×ˢ ball (c x₀) r₁) :=
        hΨ_cd.comp h_symm (fun p hp => by
          have := (hSU (show (p.1, c.symm p.2) ∈ S₀ ×ˢ U₀ from
            ⟨hIoo_sub hp.1, hU₁sub (hr₁sub hp.2).2.2⟩)).1.1
          exact ⟨this.1, this.2.1⟩)
      exact (contMDiffOn_extChartAt (I := I) (x := x₀)).comp h_comp1 (fun p hp => by
        have hmem := (hSU (show (p.1, c.symm p.2) ∈ S₀ ×ˢ U₀ from
          ⟨hIoo_sub hp.1, hU₁sub (hr₁sub hp.2).2.2⟩)).2.2
        change Ψ p.1 (c.symm p.2) ∈ (chartAt H x₀).source
        rwa [← extChartAt_source I x₀])
    exact (by simpa [extChartAt_prod, extChartAt_model_space_eq_id] using
      (contMDiffOn_iff.mp h_cm).2 (0, c x₀) (c x₀) : ContDiffOn ℝ ∞ _ _).of_le (by simp)
  -- Key bracket equivalence on `B_c`.
  have hbr_iff : ∀ u ∈ B_c,
      VectorField.lieBracket ℝ V_loc W_loc u = 0 ↔ VectorField.mlieBracket I V W (c.symm u) = 0 := by
    intro u hu
    have : IsManifold I (minSmoothness ℝ 2) M :=
      IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
    have hnat : VectorField.mpullback 𝓘(ℝ, E) I c.symm (VectorField.mlieBracket I V W) u =
        VectorField.mlieBracket 𝓘(ℝ, E)
          (VectorField.mpullback 𝓘(ℝ, E) I c.symm V)
          (VectorField.mpullback 𝓘(ℝ, E) I c.symm W) u :=
      VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
        ((hV.contMDiffAt (hU.mem_nhds hu.2.1)).mdifferentiableAt (by simp))
        ((hW.contMDiffAt (hU.mem_nhds hu.2.1)).mdifferentiableAt (by simp))
        ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hu.1).contMDiffAt
          (by rw [hrange]; exact Filter.univ_mem))
        (by simp [minSmoothness_of_isRCLikeNormedField])
    have hml_eq : (VectorField.mlieBracket 𝓘(ℝ, E)
        (VectorField.mpullback 𝓘(ℝ, E) I c.symm V)
        (VectorField.mpullback 𝓘(ℝ, E) I c.symm W) u : E) = VectorField.lieBracket ℝ V_loc W_loc u := by
      have h1 := congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin
        (𝕜 := ℝ) (E := E) (V := VectorField.mpullback 𝓘(ℝ, E) I c.symm V)
        (W := VectorField.mpullback 𝓘(ℝ, E) I c.symm W) (s := univ)) u
      rw [VectorField.mlieBracketWithin_univ] at h1
      have h2 := congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (V := V_loc) (W := W_loc)) u
      exact h1.trans h2
    have hinv_u : (mfderiv 𝓘(ℝ, E) I c.symm u).IsInvertible := by
      have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := x₀) hu.1
      rwa [hrange, mfderivWithin_univ] at h
    have heq_u : VectorField.lieBracket ℝ V_loc W_loc u =
        (mfderiv 𝓘(ℝ, E) I c.symm u).inverse (VectorField.mlieBracket I V W (c.symm u)) := by
      rw [← hml_eq, ← hnat, VectorField.mpullback_apply]
    rw [heq_u]
    constructor
    · intro h0
      have h0' : (mfderiv 𝓘(ℝ, E) I c.symm u).inverse (VectorField.mlieBracket I V W (c.symm u)) =
          (0 : TangentSpace 𝓘(ℝ, E) u) := h0
      have := congrArg (mfderiv 𝓘(ℝ, E) I c.symm u) h0'
      rw [hinv_u.self_apply_inverse, map_zero] at this
      exact this
    · intro h0
      rw [h0, map_zero]
      rfl
  have hbanach := commuting_localFlows_iff_lieBracket_eq_zero
    hBc_open hV_loc_cd hW_loc_cd hδ₁pos hr₁pos hδ₁pos hr₁pos hball_Bc
    hφ_loc_0 hφ_loc_ode hφ_loc_cd hψ_loc_0 hψ_loc_ode hψ_loc_cd
  constructor
  · rintro ⟨ε, hεpos, U', hU'U, hU'open, hx₀U', hcomm⟩
    have hU'B_open : IsOpen (B₁ ∩ c.symm ⁻¹' U') := by
      have heq : B₁ ∩ c.symm ⁻¹' U' = c.target ∩ c.symm ⁻¹' ((U_c ∩ U₁) ∩ U') := by
        ext u; simp [B₁, and_assoc]
      rw [heq]
      exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open
        ((hUc_open.inter hU₁open).inter hU'open)
    have hcx₀_in : c x₀ ∈ B₁ ∩ c.symm ⁻¹' U' :=
      ⟨hcx₀_B₁, by simpa [c.left_inv hc_src] using hx₀U'⟩
    obtain ⟨ρ₀, hρ₀pos, hρ₀sub⟩ := Metric.isOpen_iff.mp hU'B_open (c x₀) hcx₀_in
    let ε' := min ε δ₁
    let ρ' := min ρ₀ r₁
    have hε'pos : 0 < ε' := lt_min hεpos hδ₁pos
    have hρ'pos : 0 < ρ' := lt_min hρ₀pos hr₁pos
    have hloc_comm : ∃ ε₂ > 0, ∃ ρ₂ > 0,
        ∀ t ∈ Ioo (-ε₂) ε₂, ∀ s ∈ Ioo (-ε₂) ε₂, ∀ u ∈ ball (c x₀) ρ₂,
          φ_loc t (ψ_loc s u) = ψ_loc s (φ_loc t u) := by
      refine ⟨ε', hε'pos, ρ', hρ'pos, fun t ht s hs u hu => ?_⟩
      have ht₁ : t ∈ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (by linarith [min_le_right ε δ₁]) (min_le_right ε δ₁) ht
      have hs₁ : s ∈ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (by linarith [min_le_right ε δ₁]) (min_le_right ε δ₁) hs
      have hu₁ : u ∈ ball (c x₀) r₁ := ball_subset_ball (min_le_right ρ₀ r₁) hu
      have hψ_src : Ψ s (c.symm u) ∈ c.source :=
        (hSU (show (s, c.symm u) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub hs₁, hU₁sub (hr₁sub hu₁).2.2⟩)).2.2
      have hφ_src : Φ t (c.symm u) ∈ c.source :=
        (hSU (show (t, c.symm u) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub ht₁, hU₁sub (hr₁sub hu₁).2.2⟩)).1.2.2
      have huU' : c.symm u ∈ U' := (hρ₀sub (ball_subset_ball (min_le_left ρ₀ r₁) hu)).2
      have hts := hcomm t (Ioo_subset_Ioo (by linarith [min_le_left ε δ₁]) (min_le_left ε δ₁) ht)
        s (Ioo_subset_Ioo (by linarith [min_le_left ε δ₁]) (min_le_left ε δ₁) hs) (c.symm u) huU'
      simp only [φ_loc, ψ_loc, c.left_inv hψ_src, c.left_inv hφ_src, hts]
    obtain ⟨ρ, hρpos, hbr_loc⟩ := hbanach.mp hloc_comm
    let ρ₂ := min ρ r₁
    have hρ₂pos : 0 < ρ₂ := lt_min hρpos hr₁pos
    let U'' : Set M := c.source ∩ c ⁻¹' ball (c x₀) ρ₂
    have hU''open : IsOpen U'' :=
      (continuousOn_extChartAt x₀).isOpen_inter_preimage hc_src_open isOpen_ball
    refine ⟨U'', fun x hx => by
        have h := (hr₁sub (ball_subset_ball (min_le_right ρ r₁) hx.2)).2.1.1
        rwa [c.left_inv hx.1] at h,
      hU''open, ⟨hc_src, mem_ball_self hρ₂pos⟩, fun x hx => ?_⟩
    have hcx_Bc : c x ∈ B_c := hball_Bc (ball_subset_ball (min_le_right ρ r₁) hx.2)
    have h0 := (hbr_iff (c x) hcx_Bc).mp (hbr_loc (c x) (ball_subset_ball (min_le_left ρ r₁) hx.2))
    rwa [c.left_inv hx.1] at h0
  · rintro ⟨U', hU'U, hU'open, hx₀U', hbr⟩
    have hU'B_open : IsOpen (B_c ∩ c.symm ⁻¹' U') := by
      have heq : B_c ∩ c.symm ⁻¹' U' = c.target ∩ c.symm ⁻¹' (U_c ∩ U') := by
        ext u; simp [B_c, and_assoc]
      rw [heq]
      exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage hc_tgt_open (hUc_open.inter hU'open)
    have hcx₀_in : c x₀ ∈ B_c ∩ c.symm ⁻¹' U' :=
      ⟨hcx₀_Bc, by simpa [c.left_inv hc_src] using hx₀U'⟩
    obtain ⟨ρ₀, hρ₀pos, hρ₀sub⟩ := Metric.isOpen_iff.mp hU'B_open (c x₀) hcx₀_in
    have hbr_loc : ∃ ρ > 0, ∀ u ∈ ball (c x₀) ρ, VectorField.lieBracket ℝ V_loc W_loc u = 0 :=
      ⟨ρ₀, hρ₀pos, fun u hu => (hbr_iff u (hρ₀sub hu).1).mpr (hbr (c.symm u) (hρ₀sub hu).2)⟩
    obtain ⟨ε, hεpos, ρ, hρpos, hcomm_loc⟩ := hbanach.mpr hbr_loc
    -- Shrink further so `Φ t (Ψ s x)` and `Ψ s (Φ t x)` both stay in `c.source`.
    have h_pair_cont1 : ContinuousAt (fun q : (ℝ × ℝ) × M => Φ q.1.1 (Ψ q.1.2 q.2)) ((0, 0), x₀) := by
      have h0 : ContinuousAt (fun q : (ℝ × ℝ) × M => (q.1.2, q.2)) ((0, 0), x₀) :=
        (continuous_snd.comp continuous_fst).continuousAt.prodMk continuousAt_snd
      have hΨ_q : ContinuousAt (fun q : (ℝ × ℝ) × M => Ψ q.1.2 q.2) ((0, 0), x₀) :=
        ContinuousAt.comp (f := fun q : (ℝ × ℝ) × M => (q.1.2, q.2)) (g := Function.uncurry Ψ)
          (x := ((0, 0), x₀)) hΨ_cont h0
      have h1 : ContinuousAt (fun q : (ℝ × ℝ) × M => (q.1.1, Ψ q.1.2 q.2)) ((0, 0), x₀) :=
        (continuous_fst.comp continuous_fst).continuousAt.prodMk hΨ_q
      have hΦ' : ContinuousAt (Function.uncurry Φ) (0, Ψ 0 x₀) := by rwa [hΨ0 x₀ hx₀]
      exact ContinuousAt.comp (f := fun q : (ℝ × ℝ) × M => (q.1.1, Ψ q.1.2 q.2)) (g := Function.uncurry Φ)
        (x := ((0, 0), x₀)) hΦ' h1
    have h_pair_cont2 : ContinuousAt (fun q : (ℝ × ℝ) × M => Ψ q.1.2 (Φ q.1.1 q.2)) ((0, 0), x₀) := by
      have h0 : ContinuousAt (fun q : (ℝ × ℝ) × M => (q.1.1, q.2)) ((0, 0), x₀) :=
        (continuous_fst.comp continuous_fst).continuousAt.prodMk continuousAt_snd
      have hΦ_q : ContinuousAt (fun q : (ℝ × ℝ) × M => Φ q.1.1 q.2) ((0, 0), x₀) :=
        ContinuousAt.comp (f := fun q : (ℝ × ℝ) × M => (q.1.1, q.2)) (g := Function.uncurry Φ)
          (x := ((0, 0), x₀)) hΦ_cont h0
      have h1 : ContinuousAt (fun q : (ℝ × ℝ) × M => (q.1.2, Φ q.1.1 q.2)) ((0, 0), x₀) :=
        (continuous_snd.comp continuous_fst).continuousAt.prodMk hΦ_q
      have hΨ' : ContinuousAt (Function.uncurry Ψ) (0, Φ 0 x₀) := by rwa [hΦ0 x₀ hx₀]
      exact ContinuousAt.comp (f := fun q : (ℝ × ℝ) × M => (q.1.2, Φ q.1.1 q.2)) (g := Function.uncurry Ψ)
        (x := ((0, 0), x₀)) hΨ' h1
    have h_in_src : (fun q : (ℝ × ℝ) × M => Φ q.1.1 (Ψ q.1.2 q.2)) ⁻¹' c.source ∩
        (fun q : (ℝ × ℝ) × M => Ψ q.1.2 (Φ q.1.1 q.2)) ⁻¹' c.source ∈ 𝓝 ((0, 0), x₀) :=
      Filter.inter_mem
        (h_pair_cont1.preimage_mem_nhds (hc_src_open.mem_nhds (by simpa [hΦ0 x₀ hx₀, hΨ0 x₀ hx₀] using hc_src)))
        (h_pair_cont2.preimage_mem_nhds (hc_src_open.mem_nhds (by simpa [hΦ0 x₀ hx₀, hΨ0 x₀ hx₀] using hc_src)))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at h_in_src
    obtain ⟨T₀, hT₀, V₀, hV₀, hTV⟩ := h_in_src
    obtain ⟨ε₂, hε₂pos, hε₂sub⟩ := Metric.mem_nhds_iff.mp hT₀
    obtain ⟨V₁, hV₁sub, hV₁open, hx₀V₁⟩ := _root_.mem_nhds_iff.mp hV₀
    let ε' := min (min ε ε₂) δ₁
    let ρ' := min ρ r₁
    have hε'pos : 0 < ε' := lt_min (lt_min hεpos hε₂pos) hδ₁pos
    have hρ'pos : 0 < ρ' := lt_min hρpos hr₁pos
    let U'' : Set M := (c.source ∩ c ⁻¹' ball (c x₀) ρ') ∩ V₁
    have hU''open : IsOpen U'' :=
      ((continuousOn_extChartAt x₀).isOpen_inter_preimage hc_src_open isOpen_ball).inter hV₁open
    refine ⟨ε', hε'pos, U'', fun x hx => by
        have h := (hr₁sub (ball_subset_ball (min_le_right ρ r₁) hx.1.2)).2.1.1
        rwa [c.left_inv hx.1.1] at h,
      hU''open, ⟨⟨hc_src, mem_ball_self hρ'pos⟩, hx₀V₁⟩, fun t ht s hs x hx => ?_⟩
    have ht₁ : t ∈ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (by linarith [min_le_right (min ε ε₂) δ₁]) (min_le_right _ _) ht
    have hs₁ : s ∈ Ioo (-δ₁) δ₁ := Ioo_subset_Ioo (by linarith [min_le_right (min ε ε₂) δ₁]) (min_le_right _ _) hs
    have hcx₁ : c x ∈ ball (c x₀) r₁ := ball_subset_ball (min_le_right ρ r₁) hx.1.2
    have hψ_src : Ψ s x ∈ c.source := by
      have h := (hSU (show (s, c.symm (c x)) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub hs₁, hU₁sub (hr₁sub hcx₁).2.2⟩)).2.2
      rwa [c.left_inv hx.1.1] at h
    have hφ_src : Φ t x ∈ c.source := by
      have h := (hSU (show (t, c.symm (c x)) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub ht₁, hU₁sub (hr₁sub hcx₁).2.2⟩)).1.2.2
      rwa [c.left_inv hx.1.1] at h
    have hts_ball : (t, s) ∈ ball ((0 : ℝ), (0 : ℝ)) ε₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      have hle : ε' ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
             by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    have hboth_src := hTV (show ((t, s), x) ∈ T₀ ×ˢ V₀ from ⟨hε₂sub hts_ball, hV₁sub hx.2⟩)
    have hle_ε : ε' ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hloc := hcomm_loc t (Ioo_subset_Ioo (by linarith) hle_ε ht)
      s (Ioo_subset_Ioo (by linarith) hle_ε hs) (c x) (ball_subset_ball (min_le_left ρ r₁) hx.1.2)
    simp only [φ_loc, ψ_loc, c.left_inv hx.1.1, c.left_inv hψ_src, c.left_inv hφ_src] at hloc
    exact c.injOn hboth_src.1 hboth_src.2 hloc

end Manifold

end TruthMines.Core.Geometry.CommutingFlows
