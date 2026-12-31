/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Star
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Poincaré Lemma for Closed 1-Forms on Star-Shaped Open Sets

This module establishes the Poincaré lemma for closed `1`-forms on star-shaped (and convex) open
subsets of an arbitrary real normed space (J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed.,
GTM 218, Springer, 2013, Chapter 11, Theorem 11.49), together with the explicit bridge to Mathlib's
exterior derivative `extDeriv` and the converse that every exact `C¹` `1`-form is closed.

## Main Definitions and Results

* `toAltOneForm` and `fromAltOneForm`: linear-isometric identification between `E → (E →L[ℝ] ℝ)`
  and Mathlib's `1`-form representation `E → E [⋀^Fin 1]→L[ℝ] ℝ`.
* `extDeriv_toAltOneForm_apply` and `extDeriv_toAltOneForm_eq_zero_iff`: explicit evaluation of
  `extDeriv` on a `1`-form showing that `dω(x) = 0` is equivalent to symmetry of `fderiv ℝ ω x`.
* `extDeriv_toAltOneForm_eq_zero_of_hasFDerivAt`: converse — every exact differentiable `1`-form
  is closed (`d(df) = 0`).
* `hasFDerivAt_curveIntegral_segment_of_starConvex`, `contDiffOn_curveIntegral_segment_of_starConvex`,
  `contDiffOn_infty_curveIntegral_segment_of_starConvex`: star-shaped extension of Mathlib's
  convex segment integral `fun x => ∫ᶜ y in Path.segment x₀ x, ω y` on any star-shaped open subset
  `U` of an arbitrary real normed space `E`, proving `HasFDerivAt` and `C^{n+1}` / `C^∞` regularity.
* `poincareLemma_starConvex`, `poincareLemma_convex`, `poincareLemma_ball`, and
  `poincareLemma_altOneForm_starConvex`: packaged exactness statements in both continuous-linear-map
  and `ContinuousAlternatingMap` (`extDeriv`) form.
* `isLocallyConstant_sub_of_hasFDerivAt`: any two primitives of the same `1`-form on an open set
  differ by a locally constant function (complementing Mathlib's `IsOpen.exists_eq_add_of_fderiv_eq`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.AlgebraicTopology.ClosedOneForm

open ContinuousAlternatingMap Filter MeasureTheory Set
open scoped Topology

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- View a covector field `ω : E → (E →L[ℝ] ℝ)` as a Mathlib `1`-form
`E → E [⋀^Fin 1]→L[ℝ] ℝ` via `ContinuousAlternatingMap.ofSubsingleton`. -/
noncomputable def toAltOneForm (ω : E → E →L[ℝ] ℝ) : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (ω x)

/-- View a Mathlib `1`-form `α : E → E [⋀^Fin 1]→L[ℝ] ℝ` as a covector field
`E → (E →L[ℝ] ℝ)`. -/
noncomputable def fromAltOneForm (α : E → E [⋀^Fin 1]→L[ℝ] ℝ) : E → E →L[ℝ] ℝ :=
  fun x => (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
    (α x)

@[simp]
lemma toAltOneForm_apply (ω : E → E →L[ℝ] ℝ) (x : E) (v : Fin 1 → E) :
    toAltOneForm ω x v = ω x (v 0) :=
  rfl

@[simp]
lemma fromAltOneForm_apply (α : E → E [⋀^Fin 1]→L[ℝ] ℝ) (x : E) (v : E) :
    fromAltOneForm α x v = α x (fun _ => v) :=
  rfl

@[simp]
lemma fromAltOneForm_toAltOneForm (ω : E → E →L[ℝ] ℝ) :
    fromAltOneForm (toAltOneForm ω) = ω := by
  funext x
  ext v
  rfl

@[simp]
lemma toAltOneForm_fromAltOneForm (α : E → E [⋀^Fin 1]→L[ℝ] ℝ) :
    toAltOneForm (fromAltOneForm α) = α := by
  funext x
  ext v
  have hv : (fun _ : Fin 1 => v 0) = v := funext fun i => by rw [Fin.eq_zero i]
  simp [hv]

lemma differentiableAt_toAltOneForm_iff {ω : E → E →L[ℝ] ℝ} {x : E} :
    DifferentiableAt ℝ (toAltOneForm ω) x ↔ DifferentiableAt ℝ ω x := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  constructor
  · intro h
    have h' : DifferentiableAt ℝ (fun y => e.symm (toAltOneForm ω y)) x :=
      e.symm.differentiableAt.comp x h
    simpa [e, toAltOneForm] using h'
  · intro h
    exact e.differentiableAt.comp x h

lemma contDiffOn_fromAltOneForm {α : E → E [⋀^Fin 1]→L[ℝ] ℝ} {U : Set E} {n : WithTop ℕ∞}
    (hα : ContDiffOn ℝ n α U) : ContDiffOn ℝ n (fromAltOneForm α) U :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    hα

/-- Explicit evaluation of Mathlib's `extDeriv` on a differentiable `1`-form `ω : E → (E →L[ℝ] ℝ)`:
`dω(x)(v₀, v₁) = (Dω(x) v₀)(v₁) - (Dω(x) v₁)(v₀)`. -/
theorem extDeriv_toAltOneForm_apply {ω : E → E →L[ℝ] ℝ} {x : E}
    (hω : DifferentiableAt ℝ ω x) (v : Fin 2 → E) :
    extDeriv (toAltOneForm ω) x v =
      fderiv ℝ ω x (v 0) (v 1) - fderiv ℝ ω x (v 1) (v 0) := by
  have hω' : DifferentiableAt ℝ (toAltOneForm ω) x := differentiableAt_toAltOneForm_iff.mpr hω
  rw [extDeriv_apply hω' v, Fin.sum_univ_two]
  have h0 : fderiv ℝ (fun y => toAltOneForm ω y (Fin.removeNth 0 v)) x (v 0) =
      fderiv ℝ ω x (v 0) (v 1) := by
    have hfun : (fun y => toAltOneForm ω y (Fin.removeNth 0 v)) =
        (fun y => (ContinuousLinearMap.apply ℝ ℝ (v 1)) (ω y)) := by
      funext y
      rfl
    rw [hfun]
    exact congrArg (fun L => L (v 0))
      ((ContinuousLinearMap.apply ℝ ℝ (v 1)).hasFDerivAt.comp x hω.hasFDerivAt).fderiv
  have h1 : fderiv ℝ (fun y => toAltOneForm ω y (Fin.removeNth 1 v)) x (v 1) =
      fderiv ℝ ω x (v 1) (v 0) := by
    have hfun : (fun y => toAltOneForm ω y (Fin.removeNth 1 v)) =
        (fun y => (ContinuousLinearMap.apply ℝ ℝ (v 0)) (ω y)) := by
      funext y
      rfl
    rw [hfun]
    exact congrArg (fun L => L (v 1))
      ((ContinuousLinearMap.apply ℝ ℝ (v 0)).hasFDerivAt.comp x hω.hasFDerivAt).fderiv
  rw [h0, h1]
  simp [sub_eq_add_neg]

/-- A differentiable `1`-form `ω : E → (E →L[ℝ] ℝ)` is closed at `x` (`extDeriv (toAltOneForm ω) x = 0`)
if and only if its Fréchet derivative `fderiv ℝ ω x` is symmetric. -/
theorem extDeriv_toAltOneForm_eq_zero_iff {ω : E → E →L[ℝ] ℝ} {x : E}
    (hω : DifferentiableAt ℝ ω x) :
    extDeriv (toAltOneForm ω) x = 0 ↔ ∀ v w : E, fderiv ℝ ω x v w = fderiv ℝ ω x w v := by
  constructor
  · intro h v w
    have hv := congrArg (fun A => A ![v, w]) h
    rw [extDeriv_toAltOneForm_apply hω ![v, w]] at hv
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_eq_zero] at hv
    exact hv
  · intro hsym
    ext v
    rw [extDeriv_toAltOneForm_apply hω v, hsym (v 0) (v 1), sub_self]
    rfl

/-- Converse to the Poincaré lemma: every exact `1`-form whose covector field is differentiable
at `x` is closed at `x`. -/
theorem extDeriv_toAltOneForm_eq_zero_of_hasFDerivAt {f : E → ℝ} {ω : E → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, HasFDerivAt f (ω y) y) (hω : DifferentiableAt ℝ ω x) :
    extDeriv (toAltOneForm ω) x = 0 := by
  rw [extDeriv_toAltOneForm_eq_zero_iff hω]
  intro v w
  exact second_derivative_symmetric_of_eventually_of_real hf hω.hasFDerivAt v w

/-- Converse on an open set `U`: if `f` has Fréchet derivative `ω` on `U` and `ω` is differentiable
on `U`, then `dω = 0` on `U`. -/
theorem extDeriv_toAltOneForm_eq_zero_on {f : E → ℝ} {ω : E → E →L[ℝ] ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ∀ x ∈ U, HasFDerivAt f (ω x) x)
    (hω : DifferentiableOn ℝ ω U) :
    ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0 := fun _ hx =>
  extDeriv_toAltOneForm_eq_zero_of_hasFDerivAt
    (Filter.eventually_of_mem (hU.mem_nhds hx) hf)
    (hω.differentiableAt (hU.mem_nhds hx))

/-- Exactness in `extDeriv` notation for a `C²` function `f : E → ℝ`: `d(df) = 0`. -/
theorem extDeriv_extDeriv_constOfIsEmpty {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    extDeriv (extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y))) x =
      0 := by
  have h0 : ContDiffAt ℝ 2 (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
      x hf
  exact extDeriv_extDeriv_apply h0 (by simp)

end Bridge

section RadialPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Express Mathlib's segment curve integral `∫ᶜ y in Path.segment x₀ x, ω y` explicitly as the
radial interval integral `∫ t in 0..1, ω (x₀ + t • (x - x₀)) (x - x₀)`. -/
private lemma curveIntegral_segment_eq_radial (ω : E → E →L[ℝ] ℝ) (x₀ x : E) :
    ∫ᶜ y in Path.segment x₀ x, ω y = ∫ t in (0 : ℝ)..1, ω (x₀ + t • (x - x₀)) (x - x₀) := by
  rw [curveIntegral_segment]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

private lemma curveIntegral_segment_self (ω : E → E →L[ℝ] ℝ) (x₀ : E) :
    ∫ᶜ y in Path.segment x₀ x₀, ω y = 0 := by simp

/-- Compactness (tube-lemma) uniform bound on `U` along the segment `[0, 1]`: for a continuous map
`G : E → ℝ → ℝ` on an open set containing `{x} × [0, 1]` and a star-shaped open set `U` at `x₀`,
there is an open ball around `x` on which the radial segment stays in `U` and `G` is uniformly
bounded. -/
private lemma exists_ball_segment_subset_and_bound
    {U : Set E} (hU : IsOpen U) {x₀ x : E} (hstar : StarConvex ℝ x₀ U) (hx : x ∈ U)
    {G : E → ℝ → ℝ}
    (hG : ContinuousOn (fun p : E × ℝ => G p.1 p.2)
      {p : E × ℝ | x₀ + p.2 • (p.1 - x₀) ∈ U}) :
    ∃ (r : ℝ) (M : ℝ), 0 < r ∧
      (∀ y ∈ Metric.ball x r, ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (y - x₀) ∈ U) ∧
      (∀ y ∈ Metric.ball x r, ∀ t ∈ Icc (0 : ℝ) 1, G y t ≤ M) := by
  let Ω : Set (E × ℝ) := {p : E × ℝ | x₀ + p.2 • (p.1 - x₀) ∈ U}
  have hγ_cont : Continuous (fun p : E × ℝ => x₀ + p.2 • (p.1 - x₀)) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hΩ_open : IsOpen Ω := hU.preimage hγ_cont
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ Ω := fun t ht =>
    hstar.add_smul_sub_mem hx ht.1 ht.2
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ (r_t : ℝ) (V_t : Set ℝ), 0 < r_t ∧ IsOpen V_t ∧ t ∈ V_t ∧
        Metric.ball x r_t ×ˢ V_t ⊆ Ω ∧
        ∀ y ∈ Metric.ball x r_t, ∀ s ∈ V_t, G y s ≤ G x t + 1 := by
    intro t ht
    have hmem : (x, t) ∈ Ω := hseg t ht
    have hcont_at : ContinuousAt (fun p : E × ℝ => G p.1 p.2) (x, t) :=
      hG.continuousAt (hΩ_open.mem_nhds hmem)
    have hnhds1 : Ω ∈ 𝓝 (x, t) := hΩ_open.mem_nhds hmem
    have hnhds2 : {p : E × ℝ | G p.1 p.2 < G x t + 1} ∈ 𝓝 (x, t) :=
      hcont_at.preimage_mem_nhds (Iio_mem_nhds (lt_add_one (G x t)))
    have hnhds : (Ω ∩ {p : E × ℝ | G p.1 p.2 < G x t + 1}) ∈ 𝓝 (x, t) :=
      Filter.inter_mem hnhds1 hnhds2
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨A, hA, B, hB, hAB⟩
    rcases Metric.mem_nhds_iff.mp hA with ⟨r_t, hr_t, hball⟩
    rcases mem_nhds_iff.mp hB with ⟨V_t, hV_sub, hV_open, htV⟩
    refine ⟨r_t, V_t, hr_t, hV_open, htV, ?_, ?_⟩
    · intro p hp
      exact (hAB ⟨hball hp.1, hV_sub hp.2⟩).1
    · intro y hy s hs
      have hlt : G y s < G x t + 1 := (hAB (show (y, s) ∈ A ×ˢ B from ⟨hball hy, hV_sub hs⟩)).2
      exact le_of_lt hlt
  choose r_t V_t hr_t hV_open htV hsubΩ hbound using fun t : Icc (0 : ℝ) 1 => hloc t.1 t.2
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ t : Icc (0 : ℝ) 1, V_t t := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, htV ⟨s, hs⟩⟩
  obtain ⟨S, hScov⟩ := isCompact_Icc.elim_finite_subcover V_t hV_open hcov
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have := hScov h0
    simp [h] at this
  let r : ℝ := S.inf' hSne r_t
  let M : ℝ := S.sup' hSne (fun t => G x t.1 + 1)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hSne).mpr fun t _ => hr_t t
  refine ⟨r, M, hr_pos, ?_, ?_⟩
  · intro y hy s hs
    have hs' := hScov hs
    rw [Set.mem_iUnion₂] at hs'
    rcases hs' with ⟨t, htS, hsVt⟩
    have hy' : y ∈ Metric.ball x (r_t t) :=
      Metric.ball_subset_ball (Finset.inf'_le r_t htS) hy
    exact hsubΩ t (show (y, s) ∈ Metric.ball x (r_t t) ×ˢ V_t t from ⟨hy', hsVt⟩)
  · intro y hy s hs
    have hs' := hScov hs
    rw [Set.mem_iUnion₂] at hs'
    rcases hs' with ⟨t, htS, hsVt⟩
    have hy' : y ∈ Metric.ball x (r_t t) :=
      Metric.ball_subset_ball (Finset.inf'_le r_t htS) hy
    exact (hbound t y hy' s hsVt).trans (Finset.le_sup' (fun t : Icc (0 : ℝ) 1 => G x t.1 + 1) htS)

/-- **Poincaré Lemma for Closed `1`-Forms (First Derivative)**
(J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Ch. 11, Theorem 11.49,
generalized to arbitrary real normed spaces):
If `U` is a star-shaped open subset of a real normed space `E`, and `ω : E → (E →L[ℝ] ℝ)` is
`C¹` and closed on `U`, then `(fun y => ∫ᶜ z in Path.segment x₀ y, ω z)` has Fréchet derivative `ω x` at every `x ∈ U`. -/
theorem hasFDerivAt_curveIntegral_segment_of_starConvex
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hstar : StarConvex ℝ x₀ U)
    {ω : E → E →L[ℝ] ℝ} (hω : ContDiffOn ℝ 1 ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ᶜ z in Path.segment x₀ y, ω z) (ω x) x := by
  have hfun_eq : (fun y => ∫ᶜ z in Path.segment x₀ y, ω z) =
      fun y => ∫ t in (0 : ℝ)..1, ω (x₀ + t • (y - x₀)) (y - x₀) := by
    funext y; exact curveIntegral_segment_eq_radial ω x₀ y
  rw [hfun_eq]
  let γ : E → ℝ → E := fun y t => x₀ + t • (y - x₀)
  let F : E → ℝ → ℝ := fun y t => ω (γ y t) (y - x₀)
  let F' : E → ℝ → E →L[ℝ] ℝ := fun y t =>
    t • ((ContinuousLinearMap.apply ℝ ℝ (y - x₀)).comp (fderiv ℝ ω (γ y t))) + ω (γ y t)
  have hγ_cont : Continuous (fun p : E × ℝ => γ p.1 p.2) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  let Ω : Set (E × ℝ) := {p : E × ℝ | γ p.1 p.2 ∈ U}
  have hω_cont : ContinuousOn ω U := hω.continuousOn
  have hdfω_cont : ContinuousOn (fderiv ℝ ω) U :=
    hω.continuousOn_fderiv_of_isOpen hU le_rfl
  have hF'_cont : ContinuousOn (fun p : E × ℝ => F' p.1 p.2) Ω := by
    have h1 : ContinuousOn (fun p : E × ℝ => fderiv ℝ ω (γ p.1 p.2)) Ω :=
      hdfω_cont.comp hγ_cont.continuousOn (fun _ hp => hp)
    have h2 : ContinuousOn (fun p : E × ℝ =>
        ContinuousLinearMap.apply ℝ ℝ (p.1 - x₀)) Ω := by
      have : Continuous (fun p : E × ℝ => ContinuousLinearMap.apply ℝ ℝ (p.1 - x₀)) :=
        (ContinuousLinearMap.flip (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))).continuous.comp
          (continuous_fst.sub continuous_const)
      exact this.continuousOn
    have h3 : ContinuousOn (fun p : E × ℝ =>
        (ContinuousLinearMap.apply ℝ ℝ (p.1 - x₀)).comp (fderiv ℝ ω (γ p.1 p.2))) Ω :=
      (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ) (G := ℝ)).continuous.comp_continuousOn
        (h2.prodMk h1)
    have h4 : ContinuousOn (fun p : E × ℝ => ω (γ p.1 p.2)) Ω :=
      hω_cont.comp hγ_cont.continuousOn (fun _ hp => hp)
    exact (continuousOn_snd.smul h3).add h4
  obtain ⟨r, M, hr_pos, hball_mem, hball_bound⟩ :=
    exists_ball_segment_subset_and_bound hU hstar hx
      (G := fun y t => ‖F' y t‖) (continuous_norm.comp_continuousOn hF'_cont)
  have hball_nhds : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x hr_pos
  have hF_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (F y) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    filter_upwards [hball_nhds] with y hy
    rw [Set.uIoc_of_le zero_le_one]
    have hc : ContinuousOn (F y) (Icc (0 : ℝ) 1) := by
      have hγy : ContinuousOn (fun t => γ y t) (Icc (0 : ℝ) 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hωy : ContinuousOn (fun t => ω (γ y t)) (Icc (0 : ℝ) 1) :=
        hω_cont.comp hγy (fun t ht => hball_mem y hy t ht)
      exact (ContinuousLinearMap.apply ℝ ℝ (y - x₀)).continuous.comp_continuousOn hωy
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_int : IntervalIntegrable (F x) volume (0 : ℝ) 1 := by
    have hc : ContinuousOn (F x) (Icc (0 : ℝ) 1) := by
      have hγx : ContinuousOn (fun t => γ x t) (Icc (0 : ℝ) 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hωx : ContinuousOn (fun t => ω (γ x t)) (Icc (0 : ℝ) 1) :=
        hω_cont.comp hγx (fun t ht => hstar.add_smul_sub_mem hx ht.1 ht.2)
      exact (ContinuousLinearMap.apply ℝ ℝ (x - x₀)).continuous.comp_continuousOn hωx
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hF'_cont_x : ContinuousOn (F' x) (Icc (0 : ℝ) 1) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => hstar.add_smul_sub_mem hx ht.1 ht.2)
  have hF'_int : IntervalIntegrable (F' x) volume (0 : ℝ) 1 :=
    hF'_cont_x.intervalIntegrable_of_Icc zero_le_one
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
    hF'_int.aestronglyMeasurable_restrict_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.ball x r, ‖F' y t‖ ≤ M := by
    filter_upwards with t ht y hy
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hball_bound y hy t ⟨ht.1.le, ht.2⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.ball x r,
      HasFDerivAt (fun z => F z t) (F' y t) y := by
    filter_upwards with t ht y hy
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : γ y t ∈ U := hball_mem y hy t ⟨ht.1.le, ht.2⟩
    have hω_diff : DifferentiableAt ℝ ω (γ y t) :=
      (hω.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero
    have hγ_fd : HasFDerivAt (fun z => γ z t) (t • ContinuousLinearMap.id ℝ E) y :=
      (((hasFDerivAt_id y).sub_const x₀).const_smul t).const_add x₀
    have hωγ_fd : HasFDerivAt (fun z => ω (γ z t))
        ((fderiv ℝ ω (γ y t)).comp (t • ContinuousLinearMap.id ℝ E)) y :=
      hω_diff.hasFDerivAt.comp y hγ_fd
    have hsub_fd : HasFDerivAt (fun z => z - x₀) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const x₀
    have hprod := hωγ_fd.clm_apply hsub_fd
    convert hprod using 1
    ext v
    simp only [F', _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, map_smul]
    ring
  have hfd : HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t) (∫ t in (0 : ℝ)..1, F' x t) x :=
    intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) hball_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  have hint_eq : (∫ t in (0 : ℝ)..1, F' x t) = ω x := by
    ext v
    rw [ContinuousLinearMap.intervalIntegral_apply hF'_int v]
    let g : ℝ → ℝ := fun t => t * ω (γ x t) v
    have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (F' x t v) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem : γ x t ∈ U := hstar.add_smul_sub_mem hx ht.1 ht.2
      have hω_diff : DifferentiableAt ℝ ω (γ x t) :=
        (hω.contDiffAt (hU.mem_nhds hmem)).differentiableAt one_ne_zero
      have hsym := (extDeriv_toAltOneForm_eq_zero_iff hω_diff).mp (hclosed (γ x t) hmem)
      have hγ_d : HasDerivAt (fun s => γ x s) (x - x₀) t := by
        have h1 : HasDerivAt (fun s : ℝ => s • (x - x₀)) ((1 : ℝ) • (x - x₀)) t :=
          (hasDerivAt_id t).smul_const (x - x₀)
        simpa [γ] using h1.const_add x₀
      have hωv_d : HasDerivAt (fun s => ω (γ x s) v)
          (fderiv ℝ ω (γ x t) (x - x₀) v) t := by
        have hcomp : HasDerivAt (fun s => ω (γ x s)) (fderiv ℝ ω (γ x t) (x - x₀)) t :=
          hω_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
        exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
      have hmul : HasDerivAt g (1 * ω (γ x t) v + t * fderiv ℝ ω (γ x t) (x - x₀) v) t :=
        (hasDerivAt_id t).mul hωv_d
      have heq : 1 * ω (γ x t) v + t * fderiv ℝ ω (γ x t) (x - x₀) v = F' x t v := by
        change 1 * ω (γ x t) v + t * fderiv ℝ ω (γ x t) (x - x₀) v =
          t * fderiv ℝ ω (γ x t) v (x - x₀) + ω (γ x t) v
        rw [hsym v (x - x₀)]
        ring
      rwa [heq] at hmul
    have hF'v_int : IntervalIntegrable (fun t => F' x t v) volume (0 : ℝ) 1 :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hF'_cont_x).intervalIntegrable_of_Icc
        zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hF'v_int]
    simp [g, γ]
  rwa [hint_eq] at hfd

/-- Higher finite regularity of Mathlib's segment curve integral: if `ω` is `C^n` (`1 ≤ n`) and closed on a
star-shaped open set `U`, then `(fun y => ∫ᶜ z in Path.segment x₀ y, ω z)` is `C^{n+1}` on `U`. -/
theorem contDiffOn_curveIntegral_segment_of_starConvex
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hstar : StarConvex ℝ x₀ U)
    {ω : E → E →L[ℝ] ℝ} {n : ℕ} (hn : 1 ≤ n) (hω : ContDiffOn ℝ n ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) :
    ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) ((fun y => ∫ᶜ z in Path.segment x₀ y, ω z)) U := by
  have hω1 : ContDiffOn ℝ 1 ω U := hω.of_le (by exact_mod_cast hn)
  have hfd : ∀ x ∈ U, HasFDerivAt ((fun y => ∫ᶜ z in Path.segment x₀ y, ω z)) (ω x) x :=
    fun x hx => hasFDerivAt_curveIntegral_segment_of_starConvex hU hstar hω1 hclosed hx
  have hiff := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (n : WithTop ℕ∞)) hU
    (f := (fun y => ∫ᶜ z in Path.segment x₀ y, ω z))
  rw [Nat.cast_add, Nat.cast_one]
  refine hiff.mpr ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt,
    fun h => (WithTop.coe_ne_top h).elim, ?_⟩
  exact hω.congr fun x hx => (hfd x hx).fderiv

/-- Smoothness (`C^∞`) of the segment curve integral: if `ω` is smooth (`C^∞`) and closed on a star-shaped
open set `U`, then `(fun y => ∫ᶜ z in Path.segment x₀ y, ω z)` is `C^∞` on `U`. -/
theorem contDiffOn_infty_curveIntegral_segment_of_starConvex
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hstar : StarConvex ℝ x₀ U)
    {ω : E → E →L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((fun y => ∫ᶜ z in Path.segment x₀ y, ω z)) U := by
  have hω1 : ContDiffOn ℝ 1 ω U := hω.of_le (by simp)
  have hfd : ∀ x ∈ U, HasFDerivAt ((fun y => ∫ᶜ z in Path.segment x₀ y, ω z)) (ω x) x :=
    fun x hx => hasFDerivAt_curveIntegral_segment_of_starConvex hU hstar hω1 hclosed hx
  refine (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr
    ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact hω.congr fun x hx => (hfd x hx).fderiv

/-- **Poincaré Lemma on Star-Shaped Open Sets** (Lee, Theorem 11.49):
Every smooth closed `1`-form on a star-shaped open subset `U` of a real normed space `E` is exact
on `U`, with a smooth primitive vanishing at the star center `x₀`. -/
theorem poincareLemma_starConvex
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hstar : StarConvex ℝ x₀ U)
    {ω : E → E →L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) :
    ∃ f : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ f x₀ = 0 ∧ ∀ x ∈ U, HasFDerivAt f (ω x) x :=
  ⟨(fun y => ∫ᶜ z in Path.segment x₀ y, ω z), contDiffOn_infty_curveIntegral_segment_of_starConvex hU hstar hω hclosed,
    curveIntegral_segment_self ω x₀,
    fun _ hx => hasFDerivAt_curveIntegral_segment_of_starConvex hU hstar (hω.of_le (by simp)) hclosed hx⟩

/-- **Poincaré Lemma on Convex Open Sets** (smooth regularity upgrade of Mathlib's
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`): every smooth closed `1`-form on a convex
open subset `U` of a real normed space `E` has a `C^∞` primitive on `U`. -/
theorem poincareLemma_convex
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {ω : E → E →L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U)
    (hclosed : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0) :
    ∃ f : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ x ∈ U, HasFDerivAt f (ω x) x := by
  have hsym : ∀ a ∈ U, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x := fun a ha =>
    (extDeriv_toAltOneForm_eq_zero_iff
      ((hω.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp))).mp (hclosed a ha)
  obtain ⟨f, hf⟩ := hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hω.differentiableOn (by simp)) hsym
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr
      ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt,
        hω.congr fun x hx => (hf x hx).fderiv⟩
  exact ⟨f, hf_sm, hf⟩

/-- **Poincaré Lemma on Open Balls** (derived from Mathlib's
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`): every smooth closed `1`-form on
`Metric.ball x₀ r` in a real normed space `E` has a smooth primitive vanishing at `x₀`. -/
theorem poincareLemma_ball
    {x₀ : E} {r : ℝ} (_hr : 0 < r)
    {ω : E → E →L[ℝ] ℝ} (hω : ContDiffOn ℝ (⊤ : ℕ∞) ω (Metric.ball x₀ r))
    (hclosed : ∀ x ∈ Metric.ball x₀ r, extDeriv (toAltOneForm ω) x = 0) :
    ∃ f : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball x₀ r) ∧ f x₀ = 0 ∧
      ∀ x ∈ Metric.ball x₀ r, HasFDerivAt f (ω x) x := by
  obtain ⟨f, hf_sm, hf⟩ := poincareLemma_convex Metric.isOpen_ball (convex_ball x₀ r) hω hclosed
  exact ⟨fun x => f x - f x₀, hf_sm.sub contDiffOn_const, sub_self _,
    fun x hx => (hf x hx).sub_const (f x₀)⟩

/-- **Poincaré Lemma in Mathlib's `extDeriv` Formulation**:
If `α : E → E [⋀^Fin 1]→L[ℝ] ℝ` is a smooth `1`-form on a star-shaped open set `U` satisfying
`extDeriv α x = 0` for all `x ∈ U`, then there exists a smooth `0`-form `f : E → ℝ` on `U` with
`extDeriv (fun y => constOfIsEmpty ℝ E (Fin 0) (f y)) x = α x` for all `x ∈ U`. -/
theorem poincareLemma_altOneForm_starConvex
    {U : Set E} (hU : IsOpen U) {x₀ : E} (hstar : StarConvex ℝ x₀ U)
    {α : E → E [⋀^Fin 1]→L[ℝ] ℝ} (hα : ContDiffOn ℝ (⊤ : ℕ∞) α U)
    (hclosed : ∀ x ∈ U, extDeriv α x = 0) :
    ∃ f : E → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ f x₀ = 0 ∧
      ∀ x ∈ U, extDeriv (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x =
        α x := by
  let ω : E → E →L[ℝ] ℝ := fromAltOneForm α
  have hω : ContDiffOn ℝ (⊤ : ℕ∞) ω U := contDiffOn_fromAltOneForm hα
  have hcl : ∀ x ∈ U, extDeriv (toAltOneForm ω) x = 0 := by
    simpa [ω] using hclosed
  obtain ⟨f, hf_sm, hf0, hf_deriv⟩ := poincareLemma_starConvex hU hstar hω hcl
  refine ⟨f, hf_sm, hf0, fun x hx => ?_⟩
  rw [extDeriv_constOfIsEmpty, (hf_deriv x hx).fderiv]
  exact congrFun (toAltOneForm_fromAltOneForm α) x

end RadialPoincare

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any two primitives of the same `1`-form on an open set `U` differ by a locally constant
function on `U`. -/
theorem isLocallyConstant_sub_of_hasFDerivAt
    {U : Set E} (hU : IsOpen U) {ω : E → E →L[ℝ] ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : ∀ x ∈ U, HasFDerivAt f₁ (ω x) x) (hf₂ : ∀ x ∈ U, HasFDerivAt f₂ (ω x) x) :
    IsLocallyConstant (fun p : U => f₁ p.1 - f₂ p.1) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p.1 p.2
  have hmem : (Subtype.val ⁻¹' Metric.ball p.1 r : Set U) ∈ 𝓝 p :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds p.1 hr)
  filter_upwards [hmem] with q hq
  have hzero : ∀ y ∈ Metric.ball p.1 r,
      fderivWithin ℝ (fun z => f₁ z - f₂ z) (Metric.ball p.1 r) y = 0 := by
    intro y hy
    have hfd : HasFDerivAt (fun z => f₁ z - f₂ z) (ω y - ω y) y :=
      (hf₁ y (hball hy)).sub (hf₂ y (hball hy))
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, hfd.fderiv, sub_self]
  have hdiff : DifferentiableOn ℝ (fun z => f₁ z - f₂ z) (Metric.ball p.1 r) := fun y hy =>
    ((hf₁ y (hball hy)).sub (hf₂ y (hball hy))).differentiableAt.differentiableWithinAt
  exact (convex_ball p.1 r).is_const_of_fderivWithin_eq_zero hdiff hzero
    hq (Metric.mem_ball_self hr)

end Uniqueness

end TruthMines.Core.AlgebraicTopology.ClosedOneForm
