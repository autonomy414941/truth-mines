/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TruthMines.Core.Analysis.ODE.SmoothFlow

/-!
# Global Flows on General Boundaryless Smooth Banach Manifolds

This module complements `TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.FundamentalTheorem`
(which constructs maximal flows on finite-dimensional manifolds modeled on `𝓘(ℝ, E)` using the
chart-connection layer) by proving the group law, automatic joint `C^∞` smoothness, and
invertibility of the spatial manifold differential for any given global flow `Φ : ℝ → M → M` of a
smooth vector field on an arbitrary Hausdorff boundaryless smooth Banach manifold
(`[CompleteSpace E]`, arbitrary `[I.Boundaryless]` `ModelWithCorners`), relying solely on
`TruthMines.Core.Analysis.ODE.SmoothFlow` and Mathlib's `IntegralCurve` / `VectorField.mpullback`
API without `[FiniteDimensional ℝ E]` or Lorentzian chart-connection dependencies.

## Main results

* `globalFlow_add`: group law `Φ (t + s) x = Φ t (Φ s x)` for any global flow of a `C¹` vector field.
* `contMDiff_globalFlow`: automatic joint `C^∞` smoothness of any global flow of a `C^∞` vector
  field (J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Theorem 9.12, global
  Banach-manifold version).
* `globalFlow_isInvertible_mfderiv`: invertibility of `mfderiv I I (Φ t) x` with explicit inverse
  `mfderiv I I (Φ (-t)) (Φ t x)`.
-/

@[expose] public section

open Filter Set Metric
open scoped ContDiff Topology Manifold

noncomputable section

namespace TruthMines.Core.Geometry.Lorentzian.ManifoldFlow

set_option autoImplicit false

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
/-- Group law `Φ (t + s) x = Φ t (Φ s x)` for any global flow of a `C¹` vector field on a
Hausdorff boundaryless smooth manifold. -/
theorem globalFlow_add
    {V : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hV : ContMDiff I I.tangent 1 (T% V))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V)
    (t s : ℝ) (x : M) :
    Φ (t + s) x = Φ t (Φ s x) := by
  have h1 : IsMIntegralCurve (fun τ => Φ (τ + s) x) V := (hΦ x).comp_add s
  have h2 : IsMIntegralCurve (fun τ => Φ τ (Φ s x)) V := hΦ (Φ s x)
  have h0 : Φ (0 + s) x = Φ 0 (Φ s x) := by rw [zero_add, hΦ0]
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hV h1 h2 h0
  exact congrFun heq t

/-- Local `C^∞` smoothness of a global flow near `(0, p)` obtained by matching it with a local
Banach-space smooth flow from `TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow` in
`extChartAt I p`. -/
private lemma local_contMDiffOn_globalFlow
    {V : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V)
    (p : M) :
    ∃ (δ : ℝ) (U : Set M), 0 < δ ∧ IsOpen U ∧ p ∈ U ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) (Ioo (-δ) δ ×ˢ U) := by
  let c := extChartAt I p
  have hrange : range I = Set.univ := I.range_eq_univ
  have hc_src : p ∈ c.source := mem_extChartAt_source p
  have hc_src_open : IsOpen c.source := isOpen_extChartAt_source p
  have hc_tgt_open : IsOpen c.target := by
    rw [extChartAt_target, hrange, inter_univ]
    exact (chartAt H p).open_target.preimage I.continuous_symm
  let V_loc : E → E := VectorField.mpullback 𝓘(ℝ, E) I c.symm V
  -- Show `V_loc` is `C^∞` on the open set `c.target`.
  have hV_loc_cd : ContDiffOn ℝ ∞ V_loc c.target := by
    have hV_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% (VectorField.mpullback 𝓘(ℝ, E) I c.symm V)) c.target := by
      intro u hu
      have hsymm_cd : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ c.symm (range I) u :=
        contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) p hu
      have hsymm_inv : (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) u).IsInvertible :=
        isInvertible_mfderivWithin_extChartAt_symm hu
      have h1 : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (T% (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm V (range I)))
          (c.target ∩ c.symm ⁻¹' (univ : Set M)) u :=
        ContMDiffWithinAt.mpullbackWithin_vectorField_of_eq' (t := (univ : Set M))
          (hV (c.symm u)).contMDiffWithinAt
          hsymm_cd hsymm_inv (by simp [hu])
          (by simpa [preimage_univ, inter_univ] using hc_tgt_open.uniqueMDiffOn)
          (by simp)
          (by simp)
          (by rw [preimage_univ, inter_univ, hrange]; exact subset_univ _)
          rfl
      simpa only [preimage_univ, inter_univ, hrange, VectorField.mpullbackWithin_univ] using h1
    have hsnd : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (fun q : TangentBundle 𝓘(ℝ, E) E => q.2) :=
      contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)
    have hcomp : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ V_loc c.target :=
      hsnd.comp_contMDiffOn hV_cm
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  -- Build the local `C^∞` Banach-space flow of `V_loc` around `c p`.
  obtain ⟨φ_loc, δ, r, hδpos, hrpos, hball_sub, hφ_tgt, hφ0, hφ_ode, _, _, hφ_cd⟩ :=
    TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow (n := ∞) (by simp) le_rfl
      hc_tgt_open hV_loc_cd (mem_extChartAt_target p)
  -- Pull back to the open neighborhood `U := c.source ∩ c ⁻¹' ball (c p) r` of `p`.
  let U : Set M := c.source ∩ c ⁻¹' ball (c p) r
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt p).isOpen_inter_preimage hc_src_open isOpen_ball
  have hpU : p ∈ U := ⟨hc_src, mem_ball_self hrpos⟩
  -- For every `y ∈ U`, `t ↦ c.symm (φ_loc t (c y))` is an integral curve of `V` on `Ioo (-δ) δ`.
  have h_eq : ∀ t ∈ Ioo (-δ) δ, ∀ y ∈ U, Φ t y = c.symm (φ_loc t (c y)) := by
    intro t ht y hy
    have hγ₁ : IsMIntegralCurveOn (fun s => Φ s y) V (Ioo (-δ) δ) :=
      (hΦ y).isMIntegralCurveOn (Ioo (-δ) δ)
    have hγ₂ : IsMIntegralCurveOn (fun s => c.symm (φ_loc s (c y))) V (Ioo (-δ) δ) := by
      intro s hs
      have hu_tgt : φ_loc s (c y) ∈ c.target := hφ_tgt hs hy.2
      have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I c.symm (φ_loc s (c y)) :=
        ((contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) p hu_tgt).contMDiffAt
          (by rw [hrange]; exact Filter.univ_mem)).mdifferentiableAt (by simp)
      have hφ_mf : HasMFDerivAt (𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (fun τ => φ_loc τ (c y)) s
          (ContinuousLinearMap.toSpanSingleton ℝ (V_loc (φ_loc s (c y)))) :=
        hasMFDerivAt_iff_hasFDerivAt.mpr (hφ_ode hs hy.2).hasFDerivAt
      have hcomp := hsymm_diff.hasMFDerivAt.comp s hφ_mf
      have hsymm_inv : (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc s (c y))).IsInvertible := by
        have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (x := p) hu_tgt
        rwa [hrange, mfderivWithin_univ] at h
      have hder_eq :
          (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc s (c y))).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (V_loc (φ_loc s (c y)))) =
          (1 : ℝ →L[ℝ] ℝ).smulRight (V (c.symm (φ_loc s (c y)))) := by
        ext
        change (mfderiv 𝓘(ℝ, E) I c.symm (φ_loc s (c y))) ((1 : ℝ) • V_loc (φ_loc s (c y))) =
          (1 : ℝ) • V (c.symm (φ_loc s (c y)))
        rw [one_smul, one_smul]
        exact hsymm_inv.self_apply_inverse (V (c.symm (φ_loc s (c y))))
      have hcomp' : HasMFDerivAt (𝓘(ℝ, ℝ)) I (fun τ => c.symm (φ_loc τ (c y))) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (c.symm (φ_loc s (c y))))) := by
        rw [← hder_eq]
        exact hcomp
      exact hcomp'.hasMFDerivWithinAt
    have hinit : Φ 0 y = c.symm (φ_loc 0 (c y)) := by
      rw [hΦ0 y, hφ0 hy.2, c.left_inv hy.1]
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδpos⟩
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0_Ioo
      (hV.of_le (by simp)) hγ₁ hγ₂ hinit ht
  refine ⟨δ, U, hδpos, hU_open, hpU, ?_⟩
  have h_cm_rhs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => c.symm (φ_loc q.1 (c q.2))) (Ioo (-δ) δ ×ˢ U) := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (q.1, c q.2)) (Ioo (-δ) δ ×ˢ U) :=
      contMDiffOn_fst.prodMk
        ((contMDiffOn_extChartAt (I := I) (x := p)).comp contMDiffOn_snd
          (fun q hq => by
            change q.2 ∈ (chartAt H p).source
            rw [← extChartAt_source I p]
            exact hq.2.1))
    have hφ_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (Function.uncurry φ_loc) (Ioo (-δ) δ ×ˢ ball (c p) r) := by
      rw [contMDiffOn_iff]
      refine ⟨hφ_cd.continuousOn, fun a b => ?_⟩
      simpa [extChartAt_prod, extChartAt_model_space_eq_id] using
        (show ContDiffOn ℝ ∞ (Function.uncurry φ_loc) (Ioo (-δ) δ ×ˢ ball (c p) r) from hφ_cd)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
        (fun q : ℝ × M => φ_loc q.1 (c q.2)) (Ioo (-δ) δ ×ˢ U) :=
      hφ_cm.comp h1 (fun q hq => ⟨hq.1, hq.2.2⟩)
    exact (contMDiffOn_extChartAt_symm (I := I) (x := p)).comp h2
      (fun q hq => hφ_tgt hq.1 hq.2.2)
  exact h_cm_rhs.congr (fun q hq => h_eq q.1 hq.1 q.2 hq.2)

/-- **Automatic Smoothness of Global Flows** (Lee, Theorem 9.12, global version):
any global flow `Φ : ℝ → M → M` of a `C^∞` vector field `V` on a Hausdorff boundaryless smooth
Banach manifold is jointly `C^∞` on `ℝ × M`. -/
theorem contMDiff_globalFlow
    {V : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) := by
  intro ⟨t₀, x₀⟩
  let S : Set ℝ := {t : ℝ | ∃ W : Set (ℝ × M), IsOpen W ∧ (t, x₀) ∈ W ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) W}
  have h0S : (0 : ℝ) ∈ S := by
    obtain ⟨δ, U, hδpos, hU_open, hx₀U, hcm⟩ := local_contMDiffOn_globalFlow hV hΦ0 hΦ x₀
    exact ⟨Ioo (-δ) δ ×ˢ U, isOpen_Ioo.prod hU_open, ⟨⟨by linarith, hδpos⟩, hx₀U⟩, hcm⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨W, hW_open, htW, hW_cm⟩
    have hpre : (fun s : ℝ => (s, x₀)) ⁻¹' W ∈ 𝓝 t :=
      (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (hW_open.mem_nhds htW)
    exact Filter.mem_of_superset hpre (fun s hs => ⟨W, hW_open, hs, hW_cm⟩)
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro t ht
    obtain ⟨ε, U, hεpos, hU_open, hΦtx₀_U, hU_cm⟩ :=
      local_contMDiffOn_globalFlow hV hΦ0 hΦ (Φ t x₀)
    have hcont_curve : ContinuousAt (fun s => Φ s x₀) t :=
      (hΦ x₀ t).mdifferentiableAt.continuousAt
    have hnhds_t : {s : ℝ | s ∈ ball t (ε / 2) ∧ Φ s x₀ ∈ U} ∈ 𝓝 t :=
      Filter.inter_mem (Metric.ball_mem_nhds t (half_pos hεpos))
        (hcont_curve.preimage_mem_nhds (hU_open.mem_nhds hΦtx₀_U))
    obtain ⟨t₁, ⟨ht₁_ball, hΦt₁_U⟩, ht₁_S⟩ := mem_closure_iff_nhds.mp ht _ hnhds_t
    obtain ⟨W₁, hW₁_open, ht₁W₁, hW₁_cm⟩ := ht₁_S
    -- `y ↦ Φ t₁ y` is `C^∞` on an open neighborhood `U₁` of `x₀`.
    let U₁ : Set M := (fun y : M => (t₁, y)) ⁻¹' W₁
    have hU₁_open : IsOpen U₁ := hW₁_open.preimage (continuous_const.prodMk continuous_id)
    have hx₀U₁ : x₀ ∈ U₁ := ht₁W₁
    have hΦt₁_cm : ContMDiffOn I I ∞ (Φ t₁) U₁ :=
      hW₁_cm.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hy => hy)
    let U₂ : Set M := U₁ ∩ (Φ t₁) ⁻¹' U
    have hU₂_open : IsOpen U₂ := hΦt₁_cm.continuousOn.isOpen_inter_preimage hU₁_open hU_open
    have hx₀U₂ : x₀ ∈ U₂ := ⟨hx₀U₁, hΦt₁_U⟩
    let W₂ : Set (ℝ × M) := ball t (ε / 2) ×ˢ U₂
    have hW₂_open : IsOpen W₂ := isOpen_ball.prod hU₂_open
    have htW₂ : (t, x₀) ∈ W₂ := ⟨mem_ball_self (half_pos hεpos), hx₀U₂⟩
    have hW₂_cm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry Φ) W₂ := by
      have h_rhs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
          (fun q : ℝ × M => Φ (q.1 - t₁) (Φ t₁ q.2)) W₂ := by
        have hsub : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => q.1 - t₁) W₂ :=
          (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn contMDiffOn_fst
        have hsp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ t₁ q.2) W₂ :=
          hΦt₁_cm.comp contMDiffOn_snd (fun q hq => hq.2.1)
        refine hU_cm.comp (hsub.prodMk hsp) (fun q hq => ⟨?_, hq.2.2⟩)
        have hdist : dist q.1 t₁ < ε := by
          have d1 : dist q.1 t < ε / 2 := hq.1
          have d2 : dist t t₁ < ε / 2 := by rw [dist_comm]; exact ht₁_ball
          calc dist q.1 t₁ ≤ dist q.1 t + dist t t₁ := dist_triangle _ _ _
            _ < ε / 2 + ε / 2 := add_lt_add d1 d2
            _ = ε := add_halves ε
        rw [Real.dist_eq, abs_lt] at hdist
        exact hdist
      refine h_rhs.congr (fun q _ => ?_)
      have hadd := globalFlow_add (hV.of_le (by simp)) hΦ0 hΦ (q.1 - t₁) t₁ q.2
      change Φ q.1 q.2 = Φ (q.1 - t₁) (Φ t₁ q.2)
      simpa [sub_add_cancel] using hadd
    exact ⟨W₂, hW₂_open, htW₂, hW₂_cm⟩
  have hS_univ : S = Set.univ := isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (by
    exact Set.nonempty_iff_ne_empty.mp ⟨0, h0S⟩)
  obtain ⟨W, hW_open, ht₀W, hW_cm⟩ := show t₀ ∈ S from hS_univ ▸ mem_univ t₀
  exact hW_cm.contMDiffAt (hW_open.mem_nhds ht₀W)

/-- For any global flow `Φ` of a `C^∞` vector field `V`, `mfderiv I I (Φ t) x` is invertible
with explicit inverse `mfderiv I I (Φ (-t)) (Φ t x)`. -/
theorem globalFlow_isInvertible_mfderiv
    {V : (x : M) → TangentSpace I x} {Φ : ℝ → M → M}
    (hV : ContMDiff I I.tangent ∞ (T% V))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) V)
    (t : ℝ) (x : M) :
    (mfderiv I I (Φ t) x).IsInvertible ∧
    (mfderiv I I (Φ t) x).inverse = mfderiv I I (Φ (-t)) (Φ t x) := by
  have hcm := contMDiff_globalFlow hV hΦ0 hΦ
  have hΦt_diff : MDifferentiableAt I I (Φ t) x :=
    (hcm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) x
  have hΦnt_diff : MDifferentiableAt I I (Φ (-t)) (Φ t x) :=
    (hcm.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) (Φ t x)
  have hL : (mfderiv I I (Φ (-t)) (Φ t x)).comp (mfderiv I I (Φ t) x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    have h1 := hΦnt_diff.hasMFDerivAt.comp x hΦt_diff.hasMFDerivAt
    have hfun : Φ (-t) ∘ Φ t = id := funext fun y => by
      simp only [Function.comp_apply, id_eq]
      rw [← globalFlow_add (hV.of_le (by simp)) hΦ0 hΦ (-t) t y, neg_add_cancel, hΦ0]
    rw [hfun] at h1
    exact h1.mfderiv.symm.trans (hasMFDerivAt_id (I := I) (x := x)).mfderiv
  have hR : (mfderiv I I (Φ t) x).comp (mfderiv I I (Φ (-t)) (Φ t x)) =
      ContinuousLinearMap.id ℝ (TangentSpace I (Φ t x)) := by
    have hΦt_diff' : HasMFDerivAt I I (Φ t) (Φ (-t) (Φ t x)) (mfderiv I I (Φ t) x) := by
      have hback : Φ (-t) (Φ t x) = x := by
        rw [← globalFlow_add (hV.of_le (by simp)) hΦ0 hΦ (-t) t x, neg_add_cancel, hΦ0]
      rw [hback]; exact hΦt_diff.hasMFDerivAt
    have h1 := hΦt_diff'.comp (Φ t x) hΦnt_diff.hasMFDerivAt
    have hfun : Φ t ∘ Φ (-t) = id := funext fun y => by
      simp only [Function.comp_apply, id_eq]
      rw [← globalFlow_add (hV.of_le (by simp)) hΦ0 hΦ t (-t) y, add_neg_cancel, hΦ0]
    rw [hfun] at h1
    exact h1.mfderiv.symm.trans (hasMFDerivAt_id (I := I) (x := Φ t x)).mfderiv
  let e : TangentSpace I x ≃L[ℝ] TangentSpace I (Φ t x) :=
    ContinuousLinearEquiv.equivOfInverse (mfderiv I I (Φ t) x) (mfderiv I I (Φ (-t)) (Φ t x))
      (fun v => congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v) hL)
      (fun v => congrArg (fun L : TangentSpace I (Φ t x) →L[ℝ] TangentSpace I (Φ t x) => L v) hR)
  refine ⟨⟨e, rfl⟩, ?_⟩
  change (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ t x)).inverse = mfderiv I I (Φ (-t)) (Φ t x)
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

end GlobalFlow

end TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
