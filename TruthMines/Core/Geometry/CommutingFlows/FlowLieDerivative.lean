/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TruthMines.Core.Analysis.ODE.SmoothFlow

/-!
# Dynamic Lie Derivative Along Smooth Flows

This module establishes the dynamic characterization of the Lie bracket as the time derivative
of vector-field pullback along a smooth flow (J. M. Lee, *Introduction to Smooth Manifolds*,
2nd ed., GTM 218, Springer, 2013, Chapter 9, Theorem 9.38 and Proposition 9.41), on both real Banach spaces and
boundaryless smooth manifolds.

## Main results

* `hasDerivAt_clm_inverse`: time derivative of `s ↦ (A s).inverse` at an invertible
  continuous linear endomorphism `A t : E →L[ℝ] E`.
* `hasDerivAt_fderiv_flow_space`: spatial variational equation
  `d/dt (D_x φ_t(x)) = DV(φ_t(x)) ∘ D_x φ_t(x)` via symmetry of mixed partials
  (`ContDiffAt.isSymmSndFDerivAt`).
* `hasDerivAt_pullback_flow`: Banach-space flow-pullback ODE
  `d/dt ((φ_t)^* W)(x) = ((φ_t)^* [V, W])(x)` along a `C²` local flow `φ` of `V`.
* `hasDerivAt_pullback_flow_inv`: equivalent explicit inverse-flow differential form
  `d/dt (D_x φ_{-t}(φ_t(x)) (W (φ_t(x)))) = D_x φ_{-t}(φ_t(x)) ([V, W] (φ_t(x)))`.
* `hasDerivAt_pullback_flow_zero` and `deriv_pullback_flow_zero`: Banach-space dynamic Lie
  derivative formula `d/dt|_{t=0} ((φ_t)^* W)(x) = [V, W](x)` (Lee, Theorem 9.38).
* `hasDerivAt_mpullback_flow_zero`, `deriv_mpullback_flow_zero`, and `hasDerivAt_mpullback_flow`:
  manifold versions on boundaryless smooth Banach manifolds using `VectorField.mpullback` and
  `VectorField.mlieBracket` (Lee, Theorem 9.38 and Proposition 9.41).
-/

@[expose] public section

open Filter Set Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace TruthMines.Core.Geometry.CommutingFlows

set_option autoImplicit false

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- For a continuous linear endomorphism `A : E →L[ℝ] E`, `A.inverse` agrees with
`Ring.inverse A` in the Banach algebra `E →L[ℝ] E`. -/
private lemma clm_inverse_eq_ringInverse (A : E →L[ℝ] E) :
    A.inverse = Ring.inverse A := by
  simpa using ContinuousLinearMap.inverse_eq_ringInverse (ContinuousLinearEquiv.refl ℝ E) A

/-- Time derivative of the inverse of a differentiable curve of continuous linear endomorphisms
`A : ℝ → E →L[ℝ] E` at a time `t` where `A t` is invertible:
`d/dt (A(t)⁻¹) = - A(t)⁻¹ ∘ A'(t) ∘ A(t)⁻¹`. -/
theorem hasDerivAt_clm_inverse {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A A' t) (hinv : (A t).IsInvertible) :
    HasDerivAt (fun s => (A s).inverse)
      (-((A t).inverse.comp (A'.comp (A t).inverse))) t := by
  obtain ⟨e, he⟩ := hinv
  let u : (E →L[ℝ] E)ˣ :=
    { val := e
      inv := e.symm
      val_inv := by ext x; simp
      inv_val := by ext x; simp }
  have hu_val : (u : E →L[ℝ] E) = A t := he
  have hri : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (↑u⁻¹) (↑u⁻¹)) (A t) := by
    rw [← hu_val]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcomp := hri.comp_hasDerivAt t hA
  have hfun : (fun s => (A s).inverse) = (Ring.inverse ∘ A) :=
    funext fun s => clm_inverse_eq_ringInverse (A s)
  rw [hfun]
  have hval : (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) (↑u⁻¹) (↑u⁻¹)) A' =
      -((A t).inverse.comp (A'.comp (A t).inverse)) := by
    have hinv_eq : (A t).inverse = (e.symm : E →L[ℝ] E) := by
      rw [← he]; exact ContinuousLinearMap.inverse_equiv e
    rw [hinv_eq]
    ext x
    simp [u, ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_def]
  rwa [hval] at hcomp

omit [CompleteSpace E] in
/-- Spatial variational equation for a `C²` local flow `φ : ℝ → E → E` of `V`:
`d/dt (D_x φ_t(x)) = DV(φ_t(x)) ∘ D_x φ_t(x)`, proved via symmetry of mixed partial
derivatives (`ContDiffAt.isSymmSndFDerivAt`).

Complements `TruthMines.Core.Analysis.ODE.hasDerivAt_fderiv_x_flow`, which derives the
variational equation for the constructed flow of a `C¹` vector field; here `φ` is any given
`C²` local flow and `V` need only be differentiable at `φ t x`. -/
theorem hasDerivAt_fderiv_flow_space
    {φ : ℝ → E → E} {V : E → E} {a b t : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (ht : t ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hV : DifferentiableAt ℝ V (φ t x))
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ t y)) t) :
    HasDerivAt (fun s => fderiv ℝ (φ s) x)
      ((fderiv ℝ V (φ t x)).comp (fderiv ℝ (φ t) x)) t := by
  let F : ℝ × E → E := Function.uncurry φ
  have hF_cd : ContDiffAt ℝ 2 F (t, x) :=
    hφ.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds ⟨ht, hx⟩)
  have hF_fd_diff : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hF_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : ∀ v w : ℝ × E,
      fderiv ℝ (fderiv ℝ F) (t, x) v w = fderiv ℝ (fderiv ℝ F) (t, x) w v :=
    fun v w => (hF_cd.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])).eq v w
  -- 1. Differentiate `s ↦ fderiv ℝ (φ s) x` at `t` using `fderiv ℝ F`.
  have h_eq_s : ∀ᶠ s in 𝓝 t,
      fderiv ℝ (φ s) x = (fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hFs : DifferentiableAt ℝ F (s, x) :=
      (hφ.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds ⟨hs, hx⟩)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun y => F (s, y))
        ((fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
      have hc : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
        (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
      exact hFs.hasFDerivAt.comp x hc
    exact h1.fderiv
  have h_s_deriv : HasDerivAt (fun s => (fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) t := by
    let post : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (ContinuousLinearMap.inr ℝ ℝ E)
    have hc : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t := by
      simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun s => fderiv ℝ F (s, x)) (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)) t :=
      hF_fd_diff.hasFDerivAt.comp_hasDerivAt t hc
    have h2 := post.hasFDerivAt.comp_hasDerivAt t h1
    simpa [post, Function.comp_def] using h2
  -- 2. Differentiate `y ↦ fderiv ℝ F (t, y) (1, 0) = V (φ t y)` at `x`.
  have h_eq_y : ∀ᶠ y in 𝓝 x, fderiv ℝ F (t, y) (1, 0) = V (φ t y) := by
    filter_upwards [hB.mem_nhds hx] with y hy
    have hFy : DifferentiableAt ℝ F (t, y) :=
      (hφ.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds ⟨ht, hy⟩)).differentiableAt (by simp)
    have hc : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) t := by
      simpa using ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t y).hasFDerivAt).hasDerivAt
    have h1 : HasDerivAt (fun s => φ s y) (fderiv ℝ F (t, y) (1, 0)) t := by
      simpa [Function.comp_def, F] using hFy.hasFDerivAt.comp_hasDerivAt t hc
    exact h1.unique (hode y hy)
  have h_lhs_y : HasFDerivAt (fun y => fderiv ℝ F (t, y) (1, 0))
      (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
        (fderiv ℝ (fderiv ℝ F) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    have hc : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have h1 : HasFDerivAt (fun y => fderiv ℝ F (t, y))
        ((fderiv ℝ (fderiv ℝ F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      hF_fd_diff.hasFDerivAt.comp x hc
    have h2 := (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).hasFDerivAt.comp x h1
    simpa [Function.comp_def, ContinuousLinearMap.comp_assoc] using h2
  have h_rhs_y : HasFDerivAt (fun y => V (φ t y))
      ((fderiv ℝ V (φ t x)).comp (fderiv ℝ (φ t) x)) x := by
    have hφt_diff : DifferentiableAt ℝ (φ t) x := by
      have hFt : DifferentiableAt ℝ F (t, x) := hF_cd.differentiableAt (by simp)
      have hc : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      exact (hFt.hasFDerivAt.comp x hc).differentiableAt
    exact hV.hasFDerivAt.comp x hφt_diff.hasFDerivAt
  have h_y_eq :
      (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : E))).comp
        (fderiv ℝ (fderiv ℝ F) (t, x))).comp (ContinuousLinearMap.inr ℝ ℝ E)) =
      (fderiv ℝ V (φ t x)).comp (fderiv ℝ (φ t) x) :=
    (h_lhs_y.congr_of_eventuallyEq (h_eq_y.mono fun _ hy => hy.symm)).unique h_rhs_y
  -- 3. Combine with symmetry of mixed partials.
  have h_deriv_eq :
      ((fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ E)) =
      (fderiv ℝ V (φ t x)).comp (fderiv ℝ (φ t) x) := by
    ext v
    have hv := congrArg (fun L : E →L[ℝ] E => L v) h_y_eq
    simpa [hsymm (1, 0) (0, v)] using hv
  rw [h_deriv_eq] at h_s_deriv
  exact h_s_deriv.congr_of_eventuallyEq h_eq_s

/-- Time derivative of the inverse spatial differential `(D_x φ_t(x))⁻¹` along a `C²` local flow
`φ` of `V`:
`d/dt ((D_x φ_t(x))⁻¹) = - (D_x φ_t(x))⁻¹ ∘ DV(φ_t(x))`. -/
theorem hasDerivAt_fderiv_flow_space_inverse
    {φ : ℝ → E → E} {V : E → E} {a b t : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (ht : t ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hV : DifferentiableAt ℝ V (φ t x))
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ t y)) t)
    (hinv : (fderiv ℝ (φ t) x).IsInvertible) :
    HasDerivAt (fun s => (fderiv ℝ (φ s) x).inverse)
      (-((fderiv ℝ (φ t) x).inverse.comp (fderiv ℝ V (φ t x)))) t := by
  have h1 := hasDerivAt_clm_inverse (hasDerivAt_fderiv_flow_space hB ht hx hφ hV hode) hinv
  have hsimp :
      -((fderiv ℝ (φ t) x).inverse.comp
        (((fderiv ℝ V (φ t x)).comp (fderiv ℝ (φ t) x)).comp (fderiv ℝ (φ t) x).inverse)) =
      -((fderiv ℝ (φ t) x).inverse.comp (fderiv ℝ V (φ t x))) := by
    obtain ⟨e, he⟩ := hinv
    rw [← he, ContinuousLinearMap.inverse_equiv]
    ext v
    simp
  rwa [hsimp] at h1

/-- **Flow-pullback ODE (Banach space)** (Lee, *Introduction to Smooth Manifolds*, Proposition 9.41):
along a `C²` local flow `φ` of `V` whose spatial differential at `(t, x)` is invertible, the
pullback `s ↦ VectorField.pullback ℝ (φ s) W x` satisfies
`d/dt ((φ_t)^* W)(x) = ((φ_t)^* [V, W])(x)`. -/
theorem hasDerivAt_pullback_flow
    {φ : ℝ → E → E} {V W : E → E} {a b t : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (ht : t ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hV : DifferentiableAt ℝ V (φ t x))
    (hW : DifferentiableAt ℝ W (φ t x))
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ t y)) t)
    (hinv : (fderiv ℝ (φ t) x).IsInvertible) :
    HasDerivAt (fun s => VectorField.pullback ℝ (φ s) W x)
      (VectorField.pullback ℝ (φ t) (VectorField.lieBracket ℝ V W) x) t := by
  have hInvDeriv := hasDerivAt_fderiv_flow_space_inverse hB ht hx hφ hV hode hinv
  have hWDeriv : HasDerivAt (fun s => W (φ s x)) (fderiv ℝ W (φ t x) (V (φ t x))) t :=
    hW.hasFDerivAt.comp_hasDerivAt t (hode x hx)
  have hprod := hInvDeriv.clm_apply hWDeriv
  have hrhs :
      (-((fderiv ℝ (φ t) x).inverse.comp (fderiv ℝ V (φ t x)))) (W (φ t x)) +
        (fderiv ℝ (φ t) x).inverse (fderiv ℝ W (φ t x) (V (φ t x))) =
      VectorField.pullback ℝ (φ t) (VectorField.lieBracket ℝ V W) x := by
    simp [VectorField.pullback, VectorField.lieBracket, sub_eq_add_neg, add_comm]
  simpa only [VectorField.pullback, hrhs] using hprod

/-- Explicit inverse-differential form of the flow-pullback ODE when `φ` satisfies the local
inverse-flow identities `φ (-s) (φ s y) = y` and `φ s (φ (-s) z) = z` near `(t, x)`:
`d/dt (D_x φ_{-t}(φ_t(x)) (W (φ_t(x)))) = D_x φ_{-t}(φ_t(x)) ([V, W] (φ_t(x)))`. -/
theorem hasDerivAt_pullback_flow_inv
    {φ : ℝ → E → E} {V W : E → E} {a b t : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (ht : t ∈ Ioo a b) (hnt : -t ∈ Ioo a b) (hx : x ∈ B) (hφtx : φ t x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hV : DifferentiableAt ℝ V (φ t x))
    (hW : DifferentiableAt ℝ W (φ t x))
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ t y)) t)
    (hleft : ∀ᶠ p : ℝ × E in 𝓝 (t, x), φ (-p.1) (φ p.1 p.2) = p.2)
    (hright : ∀ᶠ p : ℝ × E in 𝓝 (t, φ t x), φ p.1 (φ (-p.1) p.2) = p.2) :
    HasDerivAt (fun s => fderiv ℝ (φ (-s)) (φ s x) (W (φ s x)))
      (fderiv ℝ (φ (-t)) (φ t x) (VectorField.lieBracket ℝ V W (φ t x))) t := by
  have hinv_near : ∀ᶠ s in 𝓝 t,
      (fderiv ℝ (φ s) x).IsInvertible ∧
      (fderiv ℝ (φ s) x).inverse = fderiv ℝ (φ (-s)) (φ s x) := by
    have hcont_t : ContinuousAt (fun s => φ s x) t := (hode x hx).continuousAt
    have h1 : ∀ᶠ s in 𝓝 t, s ∈ Ioo a b := isOpen_Ioo.mem_nhds ht
    have h2 : ∀ᶠ s in 𝓝 t, -s ∈ Ioo a b :=
      continuous_neg.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hnt)
    have h3 : ∀ᶠ s in 𝓝 t, φ s x ∈ B := hcont_t.preimage_mem_nhds (hB.mem_nhds hφtx)
    have h4 : ∀ᶠ s in 𝓝 t, ∀ᶠ y in 𝓝 x, φ (-s) (φ s y) = y := by
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hleft
      obtain ⟨p, hp, q, hq, hpq⟩ := hleft
      filter_upwards [hp] with s hs
      filter_upwards [hq] with y hy
      exact hpq hs hy
    have h5 : ∀ᶠ s in 𝓝 t, ∀ᶠ z in 𝓝 (φ s x), φ s (φ (-s) z) = z := by
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hright
      obtain ⟨p, hp, q, hq, hpq⟩ := hright
      have hmem_q : ∀ᶠ s in 𝓝 t, {z | q z} ∈ 𝓝 (φ s x) := by
        obtain ⟨Q, hQq, hQo, hQmem⟩ := _root_.mem_nhds_iff.mp hq
        filter_upwards [hcont_t.preimage_mem_nhds (hQo.mem_nhds hQmem)] with s hs
        exact Filter.mem_of_superset (hQo.mem_nhds hs) hQq
      filter_upwards [hp, hmem_q] with s hs hqs
      filter_upwards [hqs] with z hz
      exact hpq hs hz
    filter_upwards [h1, h2, h3, h4, h5] with s hs hns hφsx hL hR
    have hds : DifferentiableAt ℝ (φ s) x := by
      have hF : DifferentiableAt ℝ (Function.uncurry φ) (s, x) :=
        (hφ.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds ⟨hs, hx⟩)).differentiableAt (by simp)
      exact (hF.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).differentiableAt
    have hdns : DifferentiableAt ℝ (φ (-s)) (φ s x) := by
      have hF : DifferentiableAt ℝ (Function.uncurry φ) (-s, φ s x) :=
        (hφ.contDiffAt ((isOpen_Ioo.prod hB).mem_nhds ⟨hns, hφsx⟩)).differentiableAt (by simp)
      exact (hF.hasFDerivAt.comp (φ s x)
        ((hasFDerivAt_const (-s) (φ s x)).prodMk (hasFDerivAt_id (φ s x)))).differentiableAt
    have hcompL : (fderiv ℝ (φ (-s)) (φ s x)).comp (fderiv ℝ (φ s) x) =
        ContinuousLinearMap.id ℝ E := by
      have hc := hdns.hasFDerivAt.comp x hds.hasFDerivAt
      exact (hc.congr_of_eventuallyEq (hL.mono fun _ hy => hy.symm)).unique (hasFDerivAt_id x)
    have hcompR : (fderiv ℝ (φ s) x).comp (fderiv ℝ (φ (-s)) (φ s x)) =
        ContinuousLinearMap.id ℝ E := by
      have hds' : HasFDerivAt (φ s) (fderiv ℝ (φ s) x) (φ (-s) (φ s x)) := by
        rw [hL.self_of_nhds]; exact hds.hasFDerivAt
      have hc := hds'.comp (φ s x) hdns.hasFDerivAt
      exact (hc.congr_of_eventuallyEq (hR.mono fun _ hz => hz.symm)).unique (hasFDerivAt_id (φ s x))
    let e : E ≃L[ℝ] E :=
      ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (φ s) x) (fderiv ℝ (φ (-s)) (φ s x))
        (fun v => by simpa using congrArg (fun L : E →L[ℝ] E => L v) hcompL)
        (fun v => by simpa using congrArg (fun L : E →L[ℝ] E => L v) hcompR)
    refine ⟨⟨e, rfl⟩, ?_⟩
    change (e : E →L[ℝ] E).inverse = fderiv ℝ (φ (-s)) (φ s x)
    rw [ContinuousLinearMap.inverse_equiv]
    rfl
  have ht_inv := hinv_near.self_of_nhds
  have hmain := hasDerivAt_pullback_flow hB ht hx hφ hV hW hode ht_inv.1
  rw [VectorField.pullback, ht_inv.2] at hmain
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hinv_near] with s hs
  simp [VectorField.pullback, hs.2]

/-- **Dynamic Lie Derivative Formula at `t = 0` (Banach space)** (Lee, Theorem 9.38):
along a `C²` local flow `φ` of `V` with `φ 0 = id` near `x`,
`HasDerivAt (fun s => VectorField.pullback ℝ (φ s) W x) (VectorField.lieBracket ℝ V W x) 0`. -/
theorem hasDerivAt_pullback_flow_zero
    {φ : ℝ → E → E} {V W : E → E} {a b : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hφ0 : ∀ y ∈ B, φ 0 y = y)
    (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x)
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ 0 y)) 0) :
    HasDerivAt (fun s => VectorField.pullback ℝ (φ s) W x)
      (VectorField.lieBracket ℝ V W x) 0 := by
  have hfd0 : fderiv ℝ (φ 0) x = ContinuousLinearMap.id ℝ E := by
    have h1 : HasFDerivAt (φ 0) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [hB.mem_nhds hx] with y hy
        exact hφ0 y hy)
    exact h1.fderiv
  have hinv0 : (fderiv ℝ (φ 0) x).IsInvertible := by
    rw [hfd0]; exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hV0 : DifferentiableAt ℝ V (φ 0 x) := by rwa [hφ0 x hx]
  have hW0 : DifferentiableAt ℝ W (φ 0 x) := by rwa [hφ0 x hx]
  have hmain := hasDerivAt_pullback_flow hB h0 hx hφ hV0 hW0 hode hinv0
  have hpb0 : VectorField.pullback ℝ (φ 0) (VectorField.lieBracket ℝ V W) x =
      VectorField.lieBracket ℝ V W x := by
    simp [VectorField.pullback, hfd0, hφ0 x hx]
  rwa [hpb0] at hmain

/-- `deriv` form of the Banach-space Dynamic Lie Derivative Formula (Lee, Theorem 9.38). -/
theorem deriv_pullback_flow_zero
    {φ : ℝ → E → E} {V W : E → E} {a b : ℝ} {B : Set E} {x : E}
    (hB : IsOpen B) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ B)
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Ioo a b ×ˢ B))
    (hφ0 : ∀ y ∈ B, φ 0 y = y)
    (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x)
    (hode : ∀ y ∈ B, HasDerivAt (fun s => φ s y) (V (φ 0 y)) 0) :
    deriv (fun s => VectorField.pullback ℝ (φ s) W x) 0 =
      VectorField.lieBracket ℝ V W x :=
  (hasDerivAt_pullback_flow_zero hB h0 hx hφ hφ0 hV hW hode).deriv

end Banach

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
/-- Mutual-inverse relationship between the manifold derivatives of `extChartAt I x` and
`(extChartAt I x).symm` at any point `u ∈ (extChartAt I x).target` on a boundaryless smooth
manifold. -/
lemma extChartAt_mfderiv_inv
    (x : M) {u : E} (hu : u ∈ (extChartAt I x).target) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm u).IsInvertible ∧
    (mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm u)).IsInvertible ∧
    mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm u) =
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm u).inverse := by
  let c := extChartAt I x
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_src_open : IsOpen c.source := isOpen_extChartAt_source x
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H x).open_target.preimage I.continuous_symm
  have hysrc : c.symm u ∈ c.source := c.map_target hu
  have hc_diff : MDifferentiableAt I 𝓘(ℝ, E) c (c.symm u) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I x])
  have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I c.symm u :=
    ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x hu).contMDiffAt
      (by rw [hrange]; exact Filter.univ_mem)).mdifferentiableAt (by simp)
  have hL : (mfderiv I 𝓘(ℝ, E) c (c.symm u)).comp (mfderiv 𝓘(ℝ, E) I c.symm u) =
      ContinuousLinearMap.id ℝ E := by
    have h1 := hc_diff.hasMFDerivAt.comp u hsymm_diff.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ c.symm) u (ContinuousLinearMap.id ℝ E) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (x := u)).congr_of_eventuallyEq (by
        filter_upwards [hc_tgt_open.mem_nhds hu] with v hv
        exact c.right_inv hv)
    exact h1.mfderiv.symm.trans h2.mfderiv
  have hR : (mfderiv 𝓘(ℝ, E) I c.symm u).comp (mfderiv I 𝓘(ℝ, E) c (c.symm u)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (c.symm u)) := by
    have hsymm_diff' : HasMFDerivAt 𝓘(ℝ, E) I c.symm (c (c.symm u))
        (mfderiv 𝓘(ℝ, E) I c.symm u) := by
      rw [c.right_inv hu]; exact hsymm_diff.hasMFDerivAt
    have h1 := hsymm_diff'.comp (c.symm u) hc_diff.hasMFDerivAt
    have h2 : HasMFDerivAt I I (c.symm ∘ c) (c.symm u)
        (ContinuousLinearMap.id ℝ (TangentSpace I (c.symm u))) :=
      (hasMFDerivAt_id (I := I) (x := c.symm u)).congr_of_eventuallyEq (by
        filter_upwards [hc_src_open.mem_nhds hysrc] with y hy
        exact c.left_inv hy)
    exact h1.mfderiv.symm.trans h2.mfderiv
  let e : E ≃L[ℝ] TangentSpace I (c.symm u) :=
    ContinuousLinearEquiv.equivOfInverse (mfderiv 𝓘(ℝ, E) I c.symm u) (mfderiv I 𝓘(ℝ, E) c (c.symm u))
      (fun v => congrArg (fun L : E →L[ℝ] E => L v) hL)
      (fun v => congrArg (fun L : TangentSpace I (c.symm u) →L[ℝ] TangentSpace I (c.symm u) => L v) hR)
  refine ⟨⟨e, rfl⟩, ⟨e.symm, rfl⟩, ?_⟩
  change (e.symm : TangentSpace I (c.symm u) →L[ℝ] E) = (e : E →L[ℝ] TangentSpace I (c.symm u)).inverse
  rw [ContinuousLinearMap.inverse_equiv]

omit [CompleteSpace E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Congruence of `VectorField.mpullback` under local equality of maps near `x`. -/
private lemma mpullback_congr_of_eventuallyEq
    {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {f g : M → M'} {W : (y : M') → TangentSpace I' y} {x : M}
    (h : f =ᶠ[𝓝 x] g) :
    VectorField.mpullback I I' f W x = VectorField.mpullback I I' g W x := by
  have hmf : mfderiv I I' f x =
      (tangentSpaceCast I' (g x) (f x) : TangentSpace I' (g x) →L[ℝ] TangentSpace I' (f x)).comp
        (mfderiv I I' g x) := h.mfderiv_eq
  have hpt : f x = g x := h.self_of_nhds
  rw [VectorField.mpullback_apply, VectorField.mpullback_apply, hmf,
    ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.comp_apply]
  congr 1
  change (W (f x) : E') = (W (g x) : E')
  rw [hpt]

/-- **Dynamic Lie Derivative Formula at `t = 0` on a boundaryless smooth manifold**
(Lee, *Introduction to Smooth Manifolds*, Theorem 9.38):
for a smooth local flow `Φ : ℝ → M → M` of `V` on `Ioo a b ×ˢ U` with `Φ 0 = id` on `U`,
`HasDerivAt (fun s => (VectorField.mpullback I I (Φ s) W x : E)) (VectorField.mlieBracket I V W x : E) 0`. -/
theorem hasDerivAt_mpullback_flow_zero
    {Φ : ℝ → M → M} {V W : (x : M) → TangentSpace I x}
    {a b : ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) (Ioo a b ×ˢ U))
    (hΦ0 : ∀ y ∈ U, Φ 0 y = y)
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hode : ∀ y ∈ U, HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun s => Φ s y) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ 0 y)))) :
    HasDerivAt (fun s => (VectorField.mpullback I I (Φ s) W x : E))
      (VectorField.mlieBracket I V W x : E) 0 := by
  let c := extChartAt I x
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_src : x ∈ c.source := mem_extChartAt_source x
  have hc_src_open : IsOpen c.source := isOpen_extChartAt_source x
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H x).open_target.preimage I.continuous_symm
  have hΦ_cont : ContinuousAt (Function.uncurry Φ) (0, x) :=
    (hΦ.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨h0, hx⟩)).continuousAt
  have hpre : (Function.uncurry Φ) ⁻¹' c.source ∈ 𝓝 (0, x) :=
    hΦ_cont.preimage_mem_nhds (hc_src_open.mem_nhds (by simpa [hΦ0 x hx] using hc_src))
  have hmem_nhds : (Ioo a b ×ˢ (U ∩ c.source)) ∩ (Function.uncurry Φ) ⁻¹' c.source ∈ 𝓝 (0, x) :=
    Filter.inter_mem
      ((isOpen_Ioo.prod (hU.inter hc_src_open)).mem_nhds ⟨h0, hx, hc_src⟩) hpre
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨S₀, hS₀, U₀, hU₀, hS₀U₀⟩ := hmem_nhds
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hS₀
  obtain ⟨U₁, hU₁sub, hU₁open, hxU₁⟩ := _root_.mem_nhds_iff.mp hU₀
  have hIoo_sub : Ioo (-ε) ε ⊆ S₀ := fun s hs => hεsub (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs)
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hεpos⟩
  -- Local chart domain `B ⊆ c.target`
  let B : Set E := c.target ∩ c.symm ⁻¹' U₁
  have hB_open : IsOpen B :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage hc_tgt_open hU₁open
  have hcx_B : c x ∈ B := ⟨mem_extChartAt_target x, by simpa [c.left_inv hc_src] using hxU₁⟩
  have hB_symm_U : ∀ u ∈ B, c.symm u ∈ U := fun u hu =>
    (hS₀U₀ (show (0, c.symm u) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub h0_Ioo, hU₁sub hu.2⟩)).1.2.1
  have hB_symm_src : ∀ u ∈ B, c.symm u ∈ c.source := fun u hu => c.map_target hu.1
  -- Local coordinate representations
  let φ_loc : ℝ → E → E := fun s u => c (Φ s (c.symm u))
  let V_loc : E → E := VectorField.mpullback 𝓘(ℝ, E) I c.symm V
  let W_loc : E → E := VectorField.mpullback 𝓘(ℝ, E) I c.symm W
  have hφ_loc_cd : ContDiffOn ℝ 2 (Function.uncurry φ_loc) (Ioo (-ε) ε ×ˢ B) := by
    have h_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry φ_loc)
        (Ioo (-ε) ε ×ˢ B) := by
      have h_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × E => (p.1, c.symm p.2)) (Ioo (-ε) ε ×ˢ B) :=
        contMDiffOn_fst.prodMk
          ((contMDiffOn_extChartAt_symm x).comp contMDiffOn_snd (fun p hp => hp.2.1))
      have h_comp1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
          (fun p : ℝ × E => Φ p.1 (c.symm p.2)) (Ioo (-ε) ε ×ˢ B) :=
        hΦ.comp h_symm (fun p hp => by
          have := hS₀U₀ (show (p.1, c.symm p.2) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub hp.1, hU₁sub hp.2.2⟩)
          exact ⟨this.1.1, this.1.2.1⟩)
      exact (contMDiffOn_extChartAt (I := I) (x := x)).comp h_comp1 (fun p hp => by
        have hmem := (hS₀U₀ (show (p.1, c.symm p.2) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub hp.1, hU₁sub hp.2.2⟩)).2
        change Φ p.1 (c.symm p.2) ∈ (chartAt H x).source
        rwa [← extChartAt_source I x])
    have h_cd_inf : ContDiffOn ℝ ∞ (Function.uncurry φ_loc) (Ioo (-ε) ε ×ˢ B) := by
      have h2 := (contMDiffOn_iff.mp h_cm).2 (0, c x) (c x)
      simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h2
    exact h_cd_inf.of_le (by simp)
  have hφ_loc_0 : ∀ u ∈ B, φ_loc 0 u = u := fun u hu => by
    simp only [φ_loc, hΦ0 (c.symm u) (hB_symm_U u hu), c.right_inv hu.1]
  have h_chart_inv : ∀ u ∈ c.target,
      (mfderiv 𝓘(ℝ, E) I c.symm u).IsInvertible ∧
      (mfderiv I 𝓘(ℝ, E) c (c.symm u)).IsInvertible ∧
      mfderiv I 𝓘(ℝ, E) c (c.symm u) = (mfderiv 𝓘(ℝ, E) I c.symm u).inverse :=
    fun _ hu => extChartAt_mfderiv_inv x hu
  have hφ_loc_ode : ∀ u ∈ B, HasDerivAt (fun s => φ_loc s u) (V_loc (φ_loc 0 u)) 0 := by
    intro u hu
    rw [hφ_loc_0 u hu]
    have hyU : c.symm u ∈ U := hB_symm_U u hu
    have hysrc : c.symm u ∈ c.source := hB_symm_src u hu
    have hγ := hode (c.symm u) hyU
    rw [hΦ0 (c.symm u) hyU] at hγ
    have hc_diff : MDifferentiableAt I 𝓘(ℝ, E) c (c.symm u) :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I x])
    have hc_diff' : HasMFDerivAt I 𝓘(ℝ, E) c (Φ 0 (c.symm u)) (mfderiv I 𝓘(ℝ, E) c (c.symm u)) := by
      rw [hΦ0 (c.symm u) hyU]; exact hc_diff.hasMFDerivAt
    have hcomp := hc_diff'.comp 0 hγ
    have hinv_c := (h_chart_inv u hu.1).2.2
    have hfd0 := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    have hLeq :
        ((mfderiv I 𝓘(ℝ, E) c (c.symm u)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (c.symm u))) : ℝ →L[ℝ] E) =
        ContinuousLinearMap.toSpanSingleton ℝ (V_loc u) := by
      ext
      change (mfderiv I 𝓘(ℝ, E) c (c.symm u)) ((1 : ℝ) • V (c.symm u)) = (1 : ℝ) • V_loc u
      rw [one_smul, one_smul, hinv_c]
      rfl
    exact hasDerivAt_iff_hasFDerivAt.mpr (hLeq ▸ hfd0)
  -- Differentiability of `V_loc` and `W_loc` at `c x`.
  have hsymm_inv : (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) (c x)).IsInvertible := by
    rw [hrange, mfderivWithin_univ]
    exact (h_chart_inv (c x) (mem_extChartAt_target x)).1
  have hV_loc_diff : DifferentiableAt ℝ V_loc (c x) := by
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent)
        (T% (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm V (range I))) (range I ∩ c.symm ⁻¹' univ) (c x) := by
      have hV' : MDifferentiableWithinAt I I.tangent (T% V) univ (c.symm (c x)) := by
        rw [c.left_inv hc_src]; exact hV.mdifferentiableWithinAt
      exact hV'.mpullbackWithin_vectorField_inter
        (contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := ∞) x) hsymm_inv
        (by rw [hrange]; exact mem_univ _) (by rw [hrange]; exact uniqueMDiffOn_univ) (by simp)
    rw [hrange, preimage_univ, inter_univ, mdifferentiableWithinAt_univ,
      VectorField.mpullbackWithin_univ] at h1
    have hsnd : MDifferentiableAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E)
        (fun p : TangentBundle 𝓘(ℝ, E) E => p.2) (T% V_loc (c x)) :=
      (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.mdifferentiableAt one_ne_zero
    exact mdifferentiableAt_iff_differentiableAt.mp (hsnd.comp (c x) h1)
  have hW_loc_diff : DifferentiableAt ℝ W_loc (c x) := by
    have h1 : MDifferentiableWithinAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent)
        (T% (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm W (range I))) (range I ∩ c.symm ⁻¹' univ) (c x) := by
      have hW' : MDifferentiableWithinAt I I.tangent (T% W) univ (c.symm (c x)) := by
        rw [c.left_inv hc_src]; exact hW.mdifferentiableWithinAt
      exact hW'.mpullbackWithin_vectorField_inter
        (contMDiffWithinAt_extChartAt_symm_range_self (I := I) (n := ∞) x) hsymm_inv
        (by rw [hrange]; exact mem_univ _) (by rw [hrange]; exact uniqueMDiffOn_univ) (by simp)
    rw [hrange, preimage_univ, inter_univ, mdifferentiableWithinAt_univ,
      VectorField.mpullbackWithin_univ] at h1
    have hsnd : MDifferentiableAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E)
        (fun p : TangentBundle 𝓘(ℝ, E) E => p.2) (T% W_loc (c x)) :=
      (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).contMDiffAt.mdifferentiableAt one_ne_zero
    exact mdifferentiableAt_iff_differentiableAt.mp (hsnd.comp (c x) h1)
  -- Apply the Banach-space theorem to `(φ_loc, V_loc, W_loc)` at `(0, c x)`.
  have hbanach := hasDerivAt_pullback_flow_zero hB_open h0_Ioo hcx_B
    hφ_loc_cd hφ_loc_0 hV_loc_diff hW_loc_diff hφ_loc_ode
  -- Push back to `E = TangentSpace I x` via the constant CLM `(mfderiv I 𝓘(ℝ, E) c x).inverse`.
  let L : E →L[ℝ] E := (mfderiv I 𝓘(ℝ, E) c x).inverse
  have hL_deriv : HasDerivAt (fun s => L (VectorField.pullback ℝ (φ_loc s) W_loc (c x)))
      (L (VectorField.lieBracket ℝ V_loc W_loc (c x))) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hbanach
  -- Identify the RHS with `VectorField.mlieBracket I V W x`.
  have hrhs : L (VectorField.lieBracket ℝ V_loc W_loc (c x)) = (VectorField.mlieBracket I V W x : E) := by
    have hVeq : (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm V (range I) : E → E) = V_loc := by
      rw [hrange, VectorField.mpullbackWithin_univ]
    have hWeq : (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm W (range I) : E → E) = W_loc := by
      rw [hrange, VectorField.mpullbackWithin_univ]
    have hseq : c.symm ⁻¹' (univ : Set M) ∩ range I = univ := by
      rw [hrange, preimage_univ, inter_univ]
    have hml := VectorField.mlieBracketWithin_apply (I := I) (V := V) (W := W) (s := univ) (x₀ := x)
    rw [VectorField.mlieBracketWithin_univ] at hml
    rw [hml]
    change L (VectorField.lieBracket ℝ V_loc W_loc (c x)) =
      L (VectorField.lieBracketWithin (E := E) ℝ
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm V (range I))
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm W (range I))
        (c.symm ⁻¹' (univ : Set M) ∩ range I) (c x))
    rw [hVeq, hWeq, hseq, VectorField.lieBracketWithin_univ]
  -- Identify the LHS with `VectorField.mpullback I I (Φ s) W x` for `s ∈ Ioo (-ε) ε`.
  have hlhs : (fun s => (VectorField.mpullback I I (Φ s) W x : E)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => L (VectorField.pullback ℝ (φ_loc s) W_loc (c x))) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_Ioo] with s hs
    have hΦs_src : Φ s x ∈ c.source :=
      (hS₀U₀ (show (s, x) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub hs, hU₁sub hxU₁⟩)).2
    have hΦs_eq : Φ s =ᶠ[𝓝 x] ((c.symm ∘ φ_loc s) ∘ c) := by
      filter_upwards [(hU₁open.inter hc_src_open).mem_nhds ⟨hxU₁, hc_src⟩] with y hy
      have hΦy_src : Φ s y ∈ c.source :=
        (hS₀U₀ (show (s, y) ∈ S₀ ×ˢ U₀ from ⟨hIoo_sub hs, hU₁sub hy.1⟩)).2
      simp only [Function.comp_apply, φ_loc, c.left_inv hy.2, c.left_inv hΦy_src]
    have hc_inv : (mfderiv I 𝓘(ℝ, E) c x).IsInvertible := by
      have h := (h_chart_inv (c x) (mem_extChartAt_target x)).2.1
      rwa [c.left_inv hc_src] at h
    have hcsymm_inv_s : (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc s (c x))).IsInvertible := by
      have hu_tgt : φ_loc s (c x) ∈ c.target := by
        simp only [φ_loc, c.left_inv hc_src]
        exact c.map_source hΦs_src
      exact (h_chart_inv (φ_loc s (c x)) hu_tgt).1
    have hφs_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ_loc s) (c x) := by
      have hcd : ContDiffAt ℝ 2 (Function.uncurry φ_loc) (s, c x) :=
        hφ_loc_cd.contDiffAt ((isOpen_Ioo.prod hB_open).mem_nhds ⟨hs, hcx_B⟩)
      have hdiff : DifferentiableAt ℝ (φ_loc s) (c x) :=
        ((hcd.differentiableAt (by simp)).hasFDerivAt.comp (c x)
          ((hasFDerivAt_const s (c x)).prodMk (hasFDerivAt_id (c x)))).differentiableAt
      exact hdiff.mdifferentiableAt
    have hcomp1 : VectorField.mpullback I I (Φ s) W x =
        VectorField.mpullback I I ((c.symm ∘ φ_loc s) ∘ c) W x :=
      mpullback_congr_of_eventuallyEq hΦs_eq
    have hcomp2 : VectorField.mpullback I I ((c.symm ∘ φ_loc s) ∘ c) W x =
        VectorField.mpullback I 𝓘(ℝ, E) c (VectorField.mpullback 𝓘(ℝ, E) I (c.symm ∘ φ_loc s) W) x := by
      have hmd : MDifferentiableAt 𝓘(ℝ, E) I (c.symm ∘ φ_loc s) (c x) :=
        (((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x (by
          simp only [φ_loc, c.left_inv hc_src]; exact c.map_source hΦs_src)).contMDiffAt
            (by rw [hrange]; exact Filter.univ_mem)).mdifferentiableAt (by simp)).comp (c x) hφs_mdiff
      simpa only [← VectorField.mpullbackWithin_univ] using
        VectorField.mpullbackWithin_comp_of_right (I := I) (I' := 𝓘(ℝ, E)) (I'' := I)
          hmd.mdifferentiableWithinAt (mapsTo_univ _ _) (uniqueMDiffWithinAt_univ I)
          (by simpa [mfderivWithin_univ] using hc_inv)
    have hcomp3 : VectorField.mpullback 𝓘(ℝ, E) I (c.symm ∘ φ_loc s) W (c x) =
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (φ_loc s) W_loc (c x) := by
      simpa only [← VectorField.mpullbackWithin_univ, W_loc] using
        VectorField.mpullbackWithin_comp_of_left (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := I)
          hφs_mdiff.mdifferentiableWithinAt (mapsTo_univ _ _) (uniqueMDiffWithinAt_univ 𝓘(ℝ, E))
          (by simpa [mfderivWithin_univ] using hcsymm_inv_s)
    change (VectorField.mpullback I I (Φ s) W x : E) = L (VectorField.pullback ℝ (φ_loc s) W_loc (c x))
    rw [hcomp1, hcomp2, VectorField.mpullback_apply, hcomp3, VectorField.mpullback_eq_pullback]
    rfl
  rw [hrhs] at hL_deriv
  exact hL_deriv.congr_of_eventuallyEq hlhs

/-- `deriv` form of the manifold Dynamic Lie Derivative Formula at `t = 0` (Lee, Theorem 9.38). -/
theorem deriv_mpullback_flow_zero
    {Φ : ℝ → M → M} {V W : (x : M) → TangentSpace I x}
    {a b : ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ Ioo a b) (hx : x ∈ U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) (Ioo a b ×ˢ U))
    (hΦ0 : ∀ y ∈ U, Φ 0 y = y)
    (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (hode : ∀ y ∈ U, HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun s => Φ s y) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ 0 y)))) :
    deriv ((fun s => VectorField.mpullback I I (Φ s) W x) : ℝ → E) 0 =
      (VectorField.mlieBracket I V W x : E) := by
  have h : HasDerivAt (F := E) ((fun s => VectorField.mpullback I I (Φ s) W x) : ℝ → E)
      (VectorField.mlieBracket I V W x : E) 0 :=
    hasDerivAt_mpullback_flow_zero hU h0 hx hΦ hΦ0 hV hW hode
  exact h.deriv

/-- **Manifold Flow-Pullback ODE along `t`** (Lee, *Introduction to Smooth Manifolds*,
Proposition 9.41): along a smooth local flow `Φ` of `V` satisfying the local group law
`Φ (t + h) y = Φ h (Φ t y)` near `(0, x)`,
`d/dt ((Φ_t)^* W)(x) = ((Φ_t)^* [V, W])(x)`. -/
theorem hasDerivAt_mpullback_flow
    {Φ : ℝ → M → M} {V W : (x : M) → TangentSpace I x}
    {a b t : ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (h0 : (0 : ℝ) ∈ Ioo a b) (hΦtx : Φ t x ∈ U)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) (Ioo a b ×ˢ U))
    (hΦ0 : ∀ y ∈ U, Φ 0 y = y)
    (hV : MDiffAt (T% V) (Φ t x)) (hW : MDiffAt (T% W) (Φ t x))
    (hode : ∀ y ∈ U, HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun s => Φ s y) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ 0 y))))
    (hinv : (mfderiv I I (Φ t) x).IsInvertible)
    (hgroup : ∀ᶠ p : ℝ × M in 𝓝 (0, x), Φ (t + p.1) p.2 = Φ p.1 (Φ t p.2)) :
    HasDerivAt (fun s => (VectorField.mpullback I I (Φ s) W x : E))
      (VectorField.mpullback I I (Φ t) (VectorField.mlieBracket I V W) x : E) t := by
  have h0_deriv := hasDerivAt_mpullback_flow_zero hU h0 hΦtx hΦ hΦ0 hV hW hode
  let L : E →L[ℝ] E := (mfderiv I I (Φ t) x).inverse
  have hL_deriv : HasDerivAt (fun h => L (VectorField.mpullback I I (Φ h) W (Φ t x) : E))
      (L (VectorField.mlieBracket I V W (Φ t x) : E)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 h0_deriv
  have hshift : HasDerivAt (fun s => L (VectorField.mpullback I I (Φ (s - t)) W (Φ t x) : E))
      (L (VectorField.mlieBracket I V W (Φ t x) : E)) t := by
    have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h0' : HasDerivAt (fun h => L (VectorField.mpullback I I (Φ h) W (Φ t x) : E))
        (L (VectorField.mlieBracket I V W (Φ t x) : E)) (t - t) := by
      simpa using hL_deriv
    simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (h := fun s => s - t) t h0' hsub
  have hev : (fun s => L (VectorField.mpullback I I (Φ (s - t)) W (Φ t x) : E)) =ᶠ[𝓝 t]
      (fun s => (VectorField.mpullback I I (Φ s) W x : E)) := by
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hgroup
    obtain ⟨p, hp, q, hq, hpq⟩ := hgroup
    have h1 : ∀ᶠ s in 𝓝 t, p (s - t) := by
      have htend : Filter.Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
        have hc : ContinuousAt (fun s : ℝ => s - t) t := continuousAt_id.sub continuousAt_const
        simpa [sub_self] using hc.tendsto
      exact htend.eventually hp
    have h2 : ∀ᶠ s in 𝓝 t, s - t ∈ Ioo a b :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa [sub_self] using isOpen_Ioo.mem_nhds h0)
    filter_upwards [h1, h2] with s hs1 hs2
    have hfun_eq : Φ s =ᶠ[𝓝 x] (Φ (s - t) ∘ Φ t) := by
      filter_upwards [hq] with y hy
      have := hpq hs1 hy
      simpa [add_sub_cancel] using this
    have hΦst_mdiff : MDifferentiableAt I I (Φ (s - t)) (Φ t x) := by
      have hcd : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) (s - t, Φ t x) :=
        hΦ.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨hs2, hΦtx⟩)
      have hconst : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y => (s - t, y)) (Φ t x) :=
        contMDiffAt_const.prodMk contMDiffAt_id
      exact (hcd.comp (Φ t x) hconst).mdifferentiableAt (by simp)
    have hcomp : VectorField.mpullback I I (Φ (s - t) ∘ Φ t) W x =
        VectorField.mpullback I I (Φ t) (VectorField.mpullback I I (Φ (s - t)) W) x := by
      simpa only [← VectorField.mpullbackWithin_univ] using
        VectorField.mpullbackWithin_comp_of_right (I := I) (I' := I) (I'' := I)
          hΦst_mdiff.mdifferentiableWithinAt (mapsTo_univ _ _) (uniqueMDiffWithinAt_univ I)
          (by simpa [mfderivWithin_univ] using hinv)
    have hcongr : VectorField.mpullback I I (Φ s) W x =
        VectorField.mpullback I I (Φ (s - t) ∘ Φ t) W x :=
      mpullback_congr_of_eventuallyEq hfun_eq
    rw [hcongr, hcomp]
    rfl
  exact hshift.congr_of_eventuallyEq hev.symm

end Manifold

end TruthMines.Core.Geometry.CommutingFlows
