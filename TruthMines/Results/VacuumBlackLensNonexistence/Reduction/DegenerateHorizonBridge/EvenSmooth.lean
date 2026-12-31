module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Function Square-Coordinate Lifting and Smooth Rectangle Division

Provides elementary real-analysis primitives for the degenerate-horizon collar bridge:
1. `ContDiffOn ℝ ∞` smoothness of parametric unit-interval integrals `x ↦ ∫ t in 0..1, F (x, t)`
   on an open set `U ⊆ ℝ × ℝ`.
2. Partial derivatives `p1, p2` on `ℝ × ℝ`, smoothness preservation, mixed-partial symmetry, and
   vanishing of odd derivatives at `0` for locally even `C^∞` functions.
3. Smooth `s²`-division `smoothDivByS2` for even `C^∞` functions vanishing at `s = 0`.
4. `C2Rect` and `C1Rect` records on `[0, r₀] × [0, uMax]`, the even square-coordinate lift
   `evenSquareLift` (`G(r, u) = g(r, √u)`), and smooth FTC divisions `divByFirstSub` and
   `divBySecond`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

/-! ## Section 1: Parametric Unit-Interval Integral Smoothness -/

/-- Differentiating a parametric integral over `[0, 1]` on an open set `U ⊆ ℝ × ℝ` when the
integrand `F` is `C^∞` on an open set `W ⊇ U ×ˢ [0, 1]`. -/
theorem hasFDerivAt_unitInterval_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set (ℝ × ℝ)} {W : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W)
    {F : (ℝ × ℝ) × ℝ → E} (hF : ContDiffOn ℝ ∞ F W) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (x, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ F (x₀, t)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) x₀ := by
  have hsub : {x₀} ×ˢ Icc (0 : ℝ) 1 ⊆ W :=
    (prod_mono (singleton_subset_iff.mpr hx₀) Subset.rfl).trans hUW
  obtain ⟨U₀, V₀, hU₀_open, _hV₀_open, hx₀U₀, hIccV₀, hprodW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hsub
  have hx₀U₀' : x₀ ∈ U₀ ∩ U := ⟨hx₀U₀ (mem_singleton x₀), hx₀⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (hU₀_open.inter hU) x₀ hx₀U₀'
  let s : Set (ℝ × ℝ) := Metric.closedBall x₀ (ε / 2)
  have hs_sub : s ⊆ U₀ ∩ U :=
    (Metric.closedBall_subset_ball (half_lt_self hε_pos)).trans hball
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ (half_pos hε_pos)
  have hprod_sub : s ×ˢ Icc (0 : ℝ) 1 ⊆ W :=
    (prod_mono (hs_sub.trans inter_subset_left) hIccV₀).trans hprodW
  let F' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) →L[ℝ] E) := fun p =>
    (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
  have hfderiv_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) W :=
    hF.fderiv_of_isOpen hW (by simp)
  have hF'_cd : ContDiffOn ℝ ∞ F' W :=
    ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) E).flip
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)).contDiff.comp_contDiffOn hfderiv_cd
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ (ε / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cd.continuousOn.mono hprod_sub)
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun t => F (x, t)) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [hs_nhds] with x hx
    have hcont : ContinuousOn (fun t => F (x, t)) (Icc (0 : ℝ) 1) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => hprod_sub ⟨hx, ht⟩)
    rw [uIoc_of_le zero_le_one]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (fun t => F (x₀, t)) volume 0 1 :=
    (hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => hprod_sub ⟨Metric.mem_closedBall_self (half_pos hε_pos).le, ht⟩)).intervalIntegrable_of_Icc
      zero_le_one
  have hF'_meas : AEStronglyMeasurable (fun t => F' (x₀, t)) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (fun t => F' (x₀, t)) (Icc (0 : ℝ) 1) :=
      hF'_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => hprod_sub ⟨Metric.mem_closedBall_self (half_pos hε_pos).le, ht⟩)
    rw [uIoc_of_le zero_le_one]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ s, ‖F' (x, t)‖ ≤ max M 0 := by
    refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact (hM (x, t) ⟨hx, Ioc_subset_Icc_self ht⟩).trans (le_max_left M 0)
  have hdiff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 → ∀ x ∈ s,
      HasFDerivAt (fun y => F (y, t)) (F' (x, t)) x := by
    refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [uIoc_of_le zero_le_one] at ht
    have hmem : (x, t) ∈ W := hprod_sub ⟨hx, Ioc_subset_Icc_self ht⟩
    have hd : HasFDerivAt F (fderiv ℝ F (x, t)) (x, t) :=
      ((hF.contDiffAt (hW.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    hs_nhds hF_meas hF_int hF'_meas hbound intervalIntegrable_const hdiff

private theorem contDiffOn_nat_unitInterval_integral :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {U : Set (ℝ × ℝ)} {W : Set ((ℝ × ℝ) × ℝ)},
      IsOpen U → IsOpen W → U ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      ∀ {F : (ℝ × ℝ) × ℝ → E}, ContDiffOn ℝ ∞ F W →
      ContDiffOn ℝ (n : ℕ∞) (fun x : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (x, t)) U
  | 0, E, _, _, _, U, W, hU, hW, hUW, F, hF => by
    change ContDiffOn ℝ (0 : WithTop ℕ∞) (fun x : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (x, t)) U
    rw [contDiffOn_zero]
    intro x₀ hx₀
    exact (hasFDerivAt_unitInterval_integral hU hW hUW hF hx₀).continuousAt.continuousWithinAt
  | n + 1, E, _, _, _, U, W, hU, hW, hUW, F, hF => by
    let F' : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) →L[ℝ] E) := fun p =>
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
    have hfderiv_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) W :=
      hF.fderiv_of_isOpen hW (by simp)
    have hF'_cd : ContDiffOn ℝ ∞ F' W :=
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) E).flip
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)).contDiff.comp_contDiffOn hfderiv_cd
    have hhas : ∀ x ∈ U,
        HasFDerivAt (fun y : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (y, t))
          (∫ t in (0 : ℝ)..1, F' (x, t)) x :=
      fun x hx => hasFDerivAt_unitInterval_integral hU hW hUW hF hx
    change ContDiffOn ℝ (((n : ℕ) : WithTop ℕ∞) + 1)
      (fun x : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (x, t)) U
    rw [contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨fun x hx => (hhas x hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · have hih := contDiffOn_nat_unitInterval_integral n hU hW hUW hF'_cd
      refine hih.congr fun x hx => ?_
      rw [fderivWithin_of_isOpen hU hx, (hhas x hx).fderiv]

/-- A parametric integral `x ↦ ∫ t in 0..1, F (x, t)` is `C^∞` on an open set `U ⊆ ℝ × ℝ`
whenever `F` is `C^∞` on an open set `W ⊇ U ×ˢ [0, 1]`. -/
theorem contDiffOn_unitInterval_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set (ℝ × ℝ)} {W : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W)
    {F : (ℝ × ℝ) × ℝ → E} (hF : ContDiffOn ℝ ∞ F W) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => ∫ t in (0 : ℝ)..1, F (x, t)) U :=
  contDiffOn_infty.mpr fun n => contDiffOn_nat_unitInterval_integral n hU hW hUW hF

/-! ## Section 2: Partial Derivatives on `ℝ × ℝ` and Even-Function Vanishing -/

/-- First coordinate partial derivative `∂₁ f(r, s)`. -/
def p1 (f : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  deriv (fun u => f u s) r

/-- Second coordinate partial derivative `∂₂ f(r, s)`. -/
def p2 (f : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  deriv (fun t => f r t) s

lemma p1_eq_fderiv {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) {r s : ℝ} (hrs : (r, s) ∈ U) :
    p1 f r s = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (r, s) (1, 0) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (r, s)) (r, s) :=
    ((hf.contDiffAt (hU.mem_nhds hrs)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun u : ℝ => (u, s)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r s)
  exact (hd.comp_hasDerivAt r h1).deriv

lemma p2_eq_fderiv {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) {r s : ℝ} (hrs : (r, s) ∈ U) :
    p2 f r s = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (r, s) (0, 1) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (r, s)) (r, s) :=
    ((hf.contDiffAt (hU.mem_nhds hrs)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (r, t)) (0, 1) s :=
    (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
  exact (hd.comp_hasDerivAt s h2).deriv

lemma hasDerivAt_p1 {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) {r s : ℝ} (hrs : (r, s) ∈ U) :
    HasDerivAt (fun u => f u s) (p1 f r s) r := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (r, s)) (r, s) :=
    ((hf.contDiffAt (hU.mem_nhds hrs)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun u : ℝ => (u, s)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r s)
  have hcomp := hd.comp_hasDerivAt r h1
  rwa [← p1_eq_fderiv hU hf hrs] at hcomp

lemma hasDerivAt_p2 {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) {r s : ℝ} (hrs : (r, s) ∈ U) :
    HasDerivAt (fun t => f r t) (p2 f r s) s := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (r, s)) (r, s) :=
    ((hf.contDiffAt (hU.mem_nhds hrs)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (r, t)) (0, 1) s :=
    (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
  have hcomp := hd.comp_hasDerivAt s h2
  rwa [← p2_eq_fderiv hU hf hrs] at hcomp

lemma contDiffOn_p1 {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p1 f p.1 p.2) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2)) U :=
    hf.fderiv_of_isOpen hU (by simp)
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have heval : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (1, 0)) U :=
    ev.contDiff.comp_contDiffOn hfd
  exact heval.congr fun p hp => p1_eq_fderiv hU hf hp

lemma contDiffOn_p2 {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 f p.1 p.2) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2)) U :=
    hf.fderiv_of_isOpen hU (by simp)
  let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  have heval : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (0, 1)) U :=
    ev.contDiff.comp_contDiffOn hfd
  exact heval.congr fun p hp => p2_eq_fderiv hU hf hp

/-- Symmetry of mixed second partial derivatives `∂₁ ∂₂ f = ∂₂ ∂₁ f` on an open set `U ⊆ ℝ × ℝ`. -/
lemma p1_p2_eq_p2_p1 {f : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) {r s : ℝ} (hrs : (r, s) ∈ U) :
    p1 (p2 f) r s = p2 (p1 f) r s := by
  let F : ℝ × ℝ → ℝ := fun p => f p.1 p.2
  have hF_cd : ContDiffAt ℝ ∞ F (r, s) := hf.contDiffAt (hU.mem_nhds hrs)
  have hsym := (hF_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hf.fderiv_of_isOpen hU (by simp)
  have hfd_at : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (r, s)) (r, s) :=
    ((hfd_cd.contDiffAt (hU.mem_nhds hrs)).differentiableAt (by simp)).hasFDerivAt
  have hp2_ev : (fun u => p2 f u s) =ᶠ[𝓝 r] (fun u => fderiv ℝ F (u, s) (0, 1)) := by
    have hmem : (fun u => (u, s)) ⁻¹' U ∈ 𝓝 r :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hrs)
    filter_upwards [hmem] with u hu
    exact p2_eq_fderiv hU hf hu
  have hp1_ev : (fun t => p1 f r t) =ᶠ[𝓝 s] (fun t => fderiv ℝ F (r, t) (1, 0)) := by
    have hmem : (fun t => (r, t)) ⁻¹' U ∈ 𝓝 s :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hrs)
    filter_upwards [hmem] with t ht
    exact p1_eq_fderiv hU hf ht
  let ev01 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  let ev10 : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  have hd12 : HasDerivAt (fun u => fderiv ℝ F (u, s) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (r, s) (1, 0) (0, 1)) r := by
    have hA := ev01.hasFDerivAt.comp (r, s) hfd_at
    have hcurve : HasDerivAt (fun u : ℝ => (u, s)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r s)
    exact hA.comp_hasDerivAt r hcurve
  have hd21 : HasDerivAt (fun t => fderiv ℝ F (r, t) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (r, s) (0, 1) (1, 0)) s := by
    have hA := ev10.hasFDerivAt.comp (r, s) hfd_at
    have hcurve : HasDerivAt (fun t : ℝ => (r, t)) (0, 1) s :=
      (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
    exact hA.comp_hasDerivAt s hcurve
  have h1 : p1 (p2 f) r s = fderiv ℝ (fderiv ℝ F) (r, s) (1, 0) (0, 1) := by
    unfold p1
    rw [hp2_ev.deriv_eq, hd12.deriv]
  have h2 : p2 (p1 f) r s = fderiv ℝ (fderiv ℝ F) (r, s) (0, 1) (1, 0) := by
    unfold p2
    rw [hp1_ev.deriv_eq, hd21.deriv]
  rw [h1, h2]
  exact hsym.eq (1, 0) (0, 1)

lemma deriv_even_is_odd {g : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ)
    (hg_diff : ∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℝ g t)
    (heven : ∀ t ∈ Ioo (-δ) δ, g (-t) = g t) :
    ∀ t ∈ Ioo (-δ) δ, deriv g (-t) = -deriv g t := by
  intro t ht
  have hnt : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hneg : HasDerivAt (fun u => g (-u)) (-deriv g (-t)) t := by
    have h1 : HasDerivAt (fun u => g (-u)) (deriv g (-t) * (-1)) t :=
      (hg_diff (-t) hnt).hasDerivAt.comp t (hasDerivAt_neg t)
    rwa [mul_neg_one] at h1
  have hev : (fun u => g (-u)) =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact heven u hu
  have h2 := hneg.congr_of_eventuallyEq hev.symm
  have heq : -deriv g (-t) = deriv g t := h2.unique (hg_diff t ht).hasDerivAt
  linarith

lemma deriv_odd_is_even {g : ℝ → ℝ} {δ : ℝ} (_hδ : 0 < δ)
    (hg_diff : ∀ t ∈ Ioo (-δ) δ, DifferentiableAt ℝ g t)
    (hodd : ∀ t ∈ Ioo (-δ) δ, g (-t) = -g t) :
    ∀ t ∈ Ioo (-δ) δ, deriv g (-t) = deriv g t := by
  intro t ht
  have hnt : -t ∈ Ioo (-δ) δ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hneg : HasDerivAt (fun u => g (-u)) (-deriv g (-t)) t := by
    have h1 : HasDerivAt (fun u => g (-u)) (deriv g (-t) * (-1)) t :=
      (hg_diff (-t) hnt).hasDerivAt.comp t (hasDerivAt_neg t)
    rwa [mul_neg_one] at h1
  have hev : (fun u => g (-u)) =ᶠ[𝓝 t] (fun u => -g u) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact hodd u hu
  have h2 := hneg.congr_of_eventuallyEq hev.symm
  have heq : -deriv g (-t) = -deriv g t := h2.unique (hg_diff t ht).hasDerivAt.neg
  linarith

lemma even_p2_odd {g : ℝ → ℝ → ℝ} {a b c d δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : Ioo (-δ) δ ⊆ Ioo c d)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (heven : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, g r (-s) = g r s) :
    ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, p2 g r (-s) = -p2 g r s := by
  intro r hr
  exact deriv_even_is_odd hδ
    (fun t ht => (hasDerivAt_p2 (isOpen_Ioo.prod isOpen_Ioo) hg ⟨hr, hδ_sub ht⟩).differentiableAt)
    (heven r hr)

lemma odd_p2_even {g : ℝ → ℝ → ℝ} {a b c d δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : Ioo (-δ) δ ⊆ Ioo c d)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (hodd : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, g r (-s) = -g r s) :
    ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, p2 g r (-s) = p2 g r s := by
  intro r hr
  exact deriv_odd_is_even hδ
    (fun t ht => (hasDerivAt_p2 (isOpen_Ioo.prod isOpen_Ioo) hg ⟨hr, hδ_sub ht⟩).differentiableAt)
    (hodd r hr)

lemma even_p2_zero {g : ℝ → ℝ → ℝ} {a b c d δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : Ioo (-δ) δ ⊆ Ioo c d)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (heven : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, g r (-s) = g r s)
    {r : ℝ} (hr : r ∈ Ioo a b) : p2 g r 0 = 0 := by
  have h := even_p2_odd hδ hδ_sub hg heven r hr 0 ⟨by linarith, hδ⟩
  simp only [neg_zero] at h
  linarith

lemma even_p2_p2_even {g : ℝ → ℝ → ℝ} {a b c d δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : Ioo (-δ) δ ⊆ Ioo c d)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (heven : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, g r (-s) = g r s) :
    ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, p2 (p2 g) r (-s) = p2 (p2 g) r s :=
  odd_p2_even hδ hδ_sub (contDiffOn_p2 (isOpen_Ioo.prod isOpen_Ioo) hg)
    (even_p2_odd hδ hδ_sub hg heven)

lemma even_p2_cubed_zero {g : ℝ → ℝ → ℝ} {a b c d δ : ℝ} (hδ : 0 < δ)
    (hδ_sub : Ioo (-δ) δ ⊆ Ioo c d)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (heven : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, g r (-s) = g r s)
    {r : ℝ} (hr : r ∈ Ioo a b) : p2 (p2 (p2 g)) r 0 = 0 :=
  even_p2_zero hδ hδ_sub
    (contDiffOn_p2 (isOpen_Ioo.prod isOpen_Ioo) (contDiffOn_p2 (isOpen_Ioo.prod isOpen_Ioo) hg))
    (even_p2_p2_even hδ hδ_sub hg heven) hr

/-! ## Section 3: Smooth `s²`-Division for Even `C^∞` Functions -/

/-- Smooth double-integral division `h(r, s) = ∫₀¹ ∫₀¹ t * ∂₂² g(r, v t s) dv dt` of an even `C^∞`
function `g` vanishing at `s = 0`. -/
def smoothDivByS2 (g : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, t * p2 (p2 g) r (v * t * s)

lemma mul_mem_Ioo_of_zero_mem {c d s t : ℝ} (hc : c < 0) (hd : 0 < d)
    (hs : s ∈ Ioo c d) (ht : t ∈ Icc (0 : ℝ) 1) : t * s ∈ Ioo c d := by
  rcases le_total 0 s with hs0 | hs0 <;> constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]

lemma uIcc_zero_subset_Ioo {c d w : ℝ} (hc : c < 0) (hd : 0 < d) (hw : w ∈ Ioo c d) :
    uIcc 0 w ⊆ Ioo c d := by
  intro u hu
  rw [mem_uIcc] at hu
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

theorem smoothDivByS2_spec {g : ℝ → ℝ → ℝ} {a b c d δ : ℝ}
    (hc : c < 0) (hd : 0 < d) (hδ : 0 < δ) (hδ_sub : Ioo (-δ) δ ⊆ Ioo c d)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo c d))
    (hzero : ∀ r ∈ Ioo a b, g r 0 = 0)
    (heven : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, g r (-s) = g r s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => smoothDivByS2 g p.1 p.2) (Ioo a b ×ˢ Ioo c d) ∧
    (∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, smoothDivByS2 g r (-s) = smoothDivByS2 g r s) ∧
    (∀ r ∈ Ioo a b, ∀ s ∈ Ioo c d, g r s = s ^ 2 * smoothDivByS2 g r s) := by
  let U : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hg1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 g p.1 p.2) U := contDiffOn_p2 hU hg
  have hg2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 g) p.1 p.2) U := contDiffOn_p2 hU hg1
  have hg2_even : ∀ r ∈ Ioo a b, ∀ s ∈ Ioo (-δ) δ, p2 (p2 g) r (-s) = p2 (p2 g) r s :=
    even_p2_p2_even hδ hδ_sub hg heven
  let I₁ : ℝ → ℝ → ℝ := fun r w => ∫ v in (0 : ℝ)..1, p2 (p2 g) r (v * w)
  have hI₁_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => I₁ p.1 p.2) U := by
    let W₁ : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2 * q.1.2) ∈ U}
    have hmap₁ : Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2 * q.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.mul (continuous_snd.comp continuous_fst))
    have hW₁ : IsOpen W₁ := hU.preimage hmap₁
    have hUW₁ : U ×ˢ Icc (0 : ℝ) 1 ⊆ W₁ := fun ⟨⟨r, w⟩, v⟩ ⟨⟨hr, hw⟩, hv⟩ =>
      ⟨hr, mul_mem_Ioo_of_zero_mem hc hd hw hv⟩
    have hF₁ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) W₁ :=
      hg2.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq)
    exact contDiffOn_unitInterval_integral hU hW₁ hUW₁ hF₁
  have hdiv_eq : ∀ r s, smoothDivByS2 g r s = ∫ t in (0 : ℝ)..1, t * I₁ r (t * s) := by
    intro r s
    unfold smoothDivByS2
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [I₁]
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  have hdiv_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => smoothDivByS2 g p.1 p.2) U := by
    have heq : (fun p : ℝ × ℝ => smoothDivByS2 g p.1 p.2) =
        fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, t * I₁ p.1 (t * p.2) :=
      funext fun p => hdiv_eq p.1 p.2
    rw [heq]
    let W₂ : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2 * q.1.2) ∈ U}
    have hmap₂ : Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2 * q.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.mul (continuous_snd.comp continuous_fst))
    have hW₂ : IsOpen W₂ := hU.preimage hmap₂
    have hUW₂ : U ×ˢ Icc (0 : ℝ) 1 ⊆ W₂ := fun ⟨⟨r, s⟩, t⟩ ⟨⟨hr, hs⟩, ht⟩ =>
      ⟨hr, mul_mem_Ioo_of_zero_mem hc hd hs ht⟩
    have hF₂ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.2 * I₁ q.1.1 (q.2 * q.1.2)) W₂ :=
      contDiff_snd.contDiffOn.mul
        (hI₁_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
          (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq))
    exact contDiffOn_unitInterval_integral hU hW₂ hUW₂ hF₂
  refine ⟨hdiv_cd, ?_, ?_⟩
  · intro r hr s hs
    unfold smoothDivByS2
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le zero_le_one] at hv
    have hvts : v * t * s ∈ Ioo (-δ) δ := by
      have hvt : v * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hv.1 ht.1, by nlinarith [hv.1, hv.2, ht.1, ht.2]⟩
      have h1 := mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδ) hδ hs hvt
      simpa [mul_assoc] using h1
    have harg : v * t * -s = -(v * t * s) := by ring
    rw [harg, hg2_even r hr _ hvts]
  · intro r hr s hs
    rw [hdiv_eq]
    have hftc1 : ∀ w ∈ Ioo c d, p2 g r w = w * I₁ r w := by
      intro w hw
      by_cases hw0 : w = 0
      · subst hw0; simp [even_p2_zero hδ hδ_sub hg heven hr]
      · have hcomp := intervalIntegral.integral_comp_mul_right (fun u => p2 (p2 g) r u) hw0
          (a := (0 : ℝ)) (b := 1)
        simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
        have hsub : uIcc 0 w ⊆ Ioo c d := uIcc_zero_subset_Ioo hc hd hw
        have hderiv : ∀ u ∈ uIcc 0 w, HasDerivAt (fun x => p2 g r x) (p2 (p2 g) r u) u :=
          fun u hu => hasDerivAt_p2 hU hg1 ⟨hr, hsub hu⟩
        have hint : IntervalIntegrable (fun u => p2 (p2 g) r u) volume 0 w :=
          (hg2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            (fun u hu => ⟨hr, hsub hu⟩)).intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        rw [even_p2_zero hδ hδ_sub hg heven hr, sub_zero] at hftc
        dsimp only [I₁]
        rw [hcomp, hftc]
        field_simp [hw0]
    by_cases hs0 : s = 0
    · subst hs0; simp [hzero r hr]
    · have hsub : uIcc 0 s ⊆ Ioo c d := uIcc_zero_subset_Ioo hc hd hs
      have hderiv : ∀ u ∈ uIcc 0 s, HasDerivAt (fun x => g r x) (p2 g r u) u :=
        fun u hu => hasDerivAt_p2 hU hg ⟨hr, hsub hu⟩
      have hint : IntervalIntegrable (fun u => p2 g r u) volume 0 s :=
        (hg1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun u hu => ⟨hr, hsub hu⟩)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [hzero r hr, sub_zero] at hftc
      have hcomp := intervalIntegral.integral_comp_mul_right (fun u => p2 g r u) hs0
        (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
      have hcongr : ∫ t in (0 : ℝ)..1, p2 g r (t * s) =
          ∫ t in (0 : ℝ)..1, (t * s) * I₁ r (t * s) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact hftc1 (t * s) (mul_mem_Ioo_of_zero_mem hc hd hs ht)
      have hpull : ∫ t in (0 : ℝ)..1, (t * s) * I₁ r (t * s) =
          s * ∫ t in (0 : ℝ)..1, t * I₁ r (t * s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_; ring
      rw [← hftc]
      have hmul : s * (∫ t in (0 : ℝ)..1, p2 g r (t * s)) = ∫ u in (0 : ℝ)..s, p2 g r u := by
        rw [hcomp]; field_simp [hs0]
      rw [← hmul, hcongr, hpull]
      ring

/-! ## Section 4: `C¹` and `C²` Rectangles, Even Square Lift, and Smooth Division -/

/-- A `C¹` function on `[0, r₀] × [0, uMax]` matching the regularity fields of
`CollarPoleRegularity`. -/
structure C1Rect (r₀ uMax : ℝ) (G : ℝ → ℝ → ℝ) where
  Gr : ℝ → ℝ → ℝ
  Gu : ℝ → ℝ → ℝ
  G_cont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  Gr_cont : ContinuousOn (fun p : ℝ × ℝ => Gr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  Gu_cont : ContinuousOn (fun p : ℝ × ℝ => Gu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  G_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => G x u) (Gr r u) r
  G_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => G r y) (Gu r u) u

/-- A `C²` function on `[0, r₀] × [0, uMax]` with first derivatives valid on the boundary strips
`(0, r₀) × [0, uMax]` and `[0, r₀] × (0, uMax)` as required by `CollarPoleRegularity`. -/
structure C2Rect (r₀ uMax : ℝ) (G : ℝ → ℝ → ℝ) where
  Gr : ℝ → ℝ → ℝ
  Gu : ℝ → ℝ → ℝ
  Grr : ℝ → ℝ → ℝ
  Gru : ℝ → ℝ → ℝ
  Guu : ℝ → ℝ → ℝ
  G_cont : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  Gr_cont : ContinuousOn (fun p : ℝ × ℝ => Gr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  Gu_cont : ContinuousOn (fun p : ℝ × ℝ => Gu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  Grr_cont : ContinuousOn (fun p : ℝ × ℝ => Grr p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  Gru_cont : ContinuousOn (fun p : ℝ × ℝ => Gru p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  Guu_cont : ContinuousOn (fun p : ℝ × ℝ => Guu p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax)
  G_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Icc 0 uMax, HasDerivAt (fun x => G x u) (Gr r u) r
  G_du : ∀ r ∈ Icc 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => G r y) (Gu r u) u
  Gr_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => Gr x u) (Grr r u) r
  Gr_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => Gr r y) (Gru r u) u
  Gu_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => Gu x u) (Gru r u) r
  Gu_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => Gu r y) (Guu r u) u

/-- Forget second derivatives of a `C2Rect` to obtain a `C1Rect`. -/
def C2Rect.toC1 {r₀ uMax : ℝ} {G : ℝ → ℝ → ℝ} (h : C2Rect r₀ uMax G) : C1Rect r₀ uMax G where
  Gr := h.Gr
  Gu := h.Gu
  G_cont := h.G_cont
  Gr_cont := h.Gr_cont
  Gu_cont := h.Gu_cont
  G_dr := fun r hr u hu => h.G_dr r hr u (Ioo_subset_Icc_self hu)
  G_du := fun r hr u hu => h.G_du r (Ioo_subset_Icc_self hr) u hu

/-- Integral representation of `u`-derivative `(1/2) ∫₀¹ ∂₂² g(r, t s) dt` for even `g`. -/
def evenLiftIu (g : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, p2 (p2 g) r (t * s)

/-- Integral representation of mixed `ru`-derivative `(1/2) ∫₀¹ ∂₁ ∂₂² g(r, t s) dt`. -/
def evenLiftIru (g : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, p1 (p2 (p2 g)) r (t * s)

/-- Integral representation of second `uu`-derivative `(1/4) ∫₀¹ ∫₀¹ t² ∂₂⁴ g(r, v t s) dv dt`. -/
def evenLiftIuu (g : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, t ^ 2 * p2 (p2 (p2 (p2 g))) r (v * t * s)

lemma evenLift_gs_div {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)))
    (heven : ∀ r ∈ Ioo (-δ_r) (r₀ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, g r (-s) = g r s)
    {r : ℝ} (hr : r ∈ Ioo (-δ_r) (r₀ + δ_r)) {s : ℝ} (hs : s ∈ Ioo 0 (sMax + δ_s)) :
    p2 g r s / (2 * s) = evenLiftIu g r s := by
  let U : Set (ℝ × ℝ) := Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hδ_sub : Ioo (-δ_s) δ_s ⊆ Ioo (-δ_s) (sMax + δ_s) :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hg_s : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 g p.1 p.2) U := contDiffOn_p2 hU hg
  have hg_ss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 g) p.1 p.2) U := contDiffOn_p2 hU hg_s
  have hsub : uIcc 0 s ⊆ Ioo (-δ_s) (sMax + δ_s) :=
    uIcc_zero_subset_Ioo (neg_lt_zero.mpr hδs) (by linarith) ⟨by linarith [hs.1], hs.2⟩
  have hderiv : ∀ u ∈ uIcc 0 s, HasDerivAt (fun x => p2 g r x) (p2 (p2 g) r u) u :=
    fun u hu => hasDerivAt_p2 hU hg_s ⟨hr, hsub hu⟩
  have hint : IntervalIntegrable (fun u => p2 (p2 g) r u) volume 0 s :=
    (hg_ss.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu => ⟨hr, hsub hu⟩)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [even_p2_zero hδs hδ_sub hg heven hr, sub_zero] at hftc
  have hcomp := intervalIntegral.integral_comp_mul_right (fun u => p2 (p2 g) r u) hs.1.ne'
    (a := (0 : ℝ)) (b := 1)
  simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
  unfold evenLiftIu
  rw [hcomp, hftc]
  field_simp [hs.1.ne']

lemma evenLift_grs_div {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)))
    (heven : ∀ r ∈ Ioo (-δ_r) (r₀ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, g r (-s) = g r s)
    {r : ℝ} (hr : r ∈ Ioo (-δ_r) (r₀ + δ_r)) {s : ℝ} (hs : s ∈ Ioo 0 (sMax + δ_s)) :
    p2 (p1 g) r s / (2 * s) = evenLiftIru g r s := by
  let U : Set (ℝ × ℝ) := Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hδ_sub : Ioo (-δ_s) δ_s ⊆ Ioo (-δ_s) (sMax + δ_s) :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hg_r : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p1 g p.1 p.2) U := contDiffOn_p1 hU hg
  have hg_s : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 g p.1 p.2) U := contDiffOn_p2 hU hg
  have hg_ss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 g) p.1 p.2) U := contDiffOn_p2 hU hg_s
  have hg_rss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p1 (p2 (p2 g)) p.1 p.2) U := contDiffOn_p1 hU hg_ss
  have hgr_even : ∀ x ∈ Ioo (-δ_r) (r₀ + δ_r), ∀ t ∈ Ioo (-δ_s) δ_s, p1 g x (-t) = p1 g x t := by
    intro x hx t ht
    unfold p1
    have hev : (fun u => g u (-t)) =ᶠ[𝓝 x] (fun u => g u t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      exact heven u hu t ht
    exact hev.deriv_eq
  have hsub : uIcc 0 s ⊆ Ioo (-δ_s) (sMax + δ_s) :=
    uIcc_zero_subset_Ioo (neg_lt_zero.mpr hδs) (by linarith) ⟨by linarith [hs.1], hs.2⟩
  have hderiv_eq : ∀ u ∈ uIcc 0 s, p2 (p2 (p1 g)) r u = p1 (p2 (p2 g)) r u := by
    intro u hu
    have huU : (r, u) ∈ U := ⟨hr, hsub hu⟩
    have h1 : p2 (p2 (p1 g)) r u = p2 (p1 (p2 g)) r u := by
      unfold p2
      have hpre : (fun t => (r, t)) ⁻¹' U ∈ 𝓝 u :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds huU)
      have hev : (fun t => p2 (p1 g) r t) =ᶠ[𝓝 u] (fun t => p1 (p2 g) r t) := by
        filter_upwards [hpre] with t ht
        exact (p1_p2_eq_p2_p1 hU hg ht).symm
      exact hev.deriv_eq
    rw [h1]
    exact (p1_p2_eq_p2_p1 hU hg_s huU).symm
  have hderiv : ∀ u ∈ uIcc 0 s, HasDerivAt (fun x => p2 (p1 g) r x) (p1 (p2 (p2 g)) r u) u := by
    intro u hu
    have h := hasDerivAt_p2 hU (contDiffOn_p2 hU hg_r) ⟨hr, hsub hu⟩
    rwa [hderiv_eq u hu] at h
  have hint : IntervalIntegrable (fun u => p1 (p2 (p2 g)) r u) volume 0 s :=
    (hg_rss.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun u hu => ⟨hr, hsub hu⟩)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [even_p2_zero hδs hδ_sub hg_r hgr_even hr, sub_zero] at hftc
  have hcomp := intervalIntegral.integral_comp_mul_right (fun u => p1 (p2 (p2 g)) r u) hs.1.ne'
    (a := (0 : ℝ)) (b := 1)
  simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
  unfold evenLiftIru
  rw [hcomp, hftc]
  field_simp [hs.1.ne']

lemma evenLift_Iu_deriv_r {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)))
    {r : ℝ} (hr : r ∈ Ioo (-δ_r) (r₀ + δ_r)) {s : ℝ} (hs : s ∈ Ioo (-δ_s) (sMax + δ_s)) :
    HasDerivAt (fun x => evenLiftIu g x s) (evenLiftIru g r s) r := by
  let U : Set (ℝ × ℝ) := Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hg_ss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 g) p.1 p.2) U :=
    contDiffOn_p2 hU (contDiffOn_p2 hU hg)
  let W : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2 * q.1.2) ∈ U}
  have hW_open : IsOpen W :=
    hU.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst)))
  have hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W := fun ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩ =>
    ⟨hx, mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hy ht⟩
  have hF_cd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) W :=
    hg_ss.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq)
  have hfd := hasFDerivAt_unitInterval_integral hU hW_open hUW hF_cd (x₀ := (r, s)) ⟨hr, hs⟩
  have hcurve : HasDerivAt (fun u : ℝ => (u, s)) (1, 0) r :=
    (hasDerivAt_id r).prodMk (hasDerivAt_const r s)
  have hd := (hfd.comp_hasDerivAt r hcurve).const_mul (1 / 2 : ℝ)
  have hint : IntervalIntegrable
      (fun t => (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) volume 0 1 := by
    have hf' := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)).contDiff.comp_contDiffOn
      (hF_cd.fderiv_of_isOpen hW_open (m := 0) (by simp))
    exact (hf'.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => hUW ⟨⟨hr, hs⟩, ht⟩)).intervalIntegrable_of_Icc zero_le_one
  have hval : (1 / 2 : ℝ) *
      (∫ t in (0 : ℝ)..1,
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) (1, 0) =
      evenLiftIru g r s := by
    unfold evenLiftIru
    congr 1
    rw [ContinuousLinearMap.intervalIntegral_apply hint]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hts : t * s ∈ Ioo (-δ_s) (sMax + δ_s) :=
      mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hs ht
    have hmem : ((r, s), t) ∈ W := ⟨hr, hts⟩
    have h1 : HasDerivAt (fun x => p2 (p2 g) x (t * s)) (p1 (p2 (p2 g)) r (t * s)) r :=
      hasDerivAt_p1 hU hg_ss ⟨hr, hts⟩
    have h2 : HasDerivAt (fun x => p2 (p2 g) x (t * s))
        ((fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (1, 0)) r := by
      have hdF : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2))
          (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t))
          ((r, s), t) :=
        ((hF_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      exact (hdF.comp (r, s) ((hasFDerivAt_id (r, s)).prodMk (hasFDerivAt_const t (r, s)))).comp_hasDerivAt
        r hcurve
    exact h2.unique h1
  change HasDerivAt (fun x => evenLiftIu g x s) _ r at hd
  rwa [hval] at hd

lemma evenLift_Iu_deriv_s {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)))
    (heven : ∀ r ∈ Ioo (-δ_r) (r₀ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, g r (-s) = g r s)
    {r : ℝ} (hr : r ∈ Ioo (-δ_r) (r₀ + δ_r)) {s : ℝ} (hs : s ∈ Ioo 0 (sMax + δ_s)) :
    HasDerivAt (fun y => evenLiftIu g r y) (2 * s * evenLiftIuu g r s) s := by
  let U : Set (ℝ × ℝ) := Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hδ_sub : Ioo (-δ_s) δ_s ⊆ Ioo (-δ_s) (sMax + δ_s) :=
    Ioo_subset_Ioo le_rfl (by linarith)
  have hg_ss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 g) p.1 p.2) U :=
    contDiffOn_p2 hU (contDiffOn_p2 hU hg)
  have hg_sss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 (p2 g)) p.1 p.2) U :=
    contDiffOn_p2 hU hg_ss
  have hg_ssss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 (p2 (p2 g))) p.1 p.2) U :=
    contDiffOn_p2 hU hg_sss
  have hs_mem : s ∈ Ioo (-δ_s) (sMax + δ_s) := ⟨by linarith [hs.1], hs.2⟩
  let W : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2 * q.1.2) ∈ U}
  have hW_open : IsOpen W :=
    hU.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst)))
  have hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W := fun ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩ =>
    ⟨hx, mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hy ht⟩
  have hF_cd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) W :=
    hg_ss.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq)
  have hfd := hasFDerivAt_unitInterval_integral hU hW_open hUW hF_cd (x₀ := (r, s)) ⟨hr, hs_mem⟩
  have hcurve : HasDerivAt (fun y : ℝ => (r, y)) (0, 1) s :=
    (hasDerivAt_const s r).prodMk (hasDerivAt_id s)
  have hd := (hfd.comp_hasDerivAt s hcurve).const_mul (1 / 2 : ℝ)
  have hint : IntervalIntegrable
      (fun t => (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) volume 0 1 := by
    have hf' := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)).contDiff.comp_contDiffOn
      (hF_cd.fderiv_of_isOpen hW_open (m := 0) (by simp))
    exact (hf'.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => hUW ⟨⟨hr, hs_mem⟩, ht⟩)).intervalIntegrable_of_Icc zero_le_one
  have hinner : ∀ t ∈ Icc (0 : ℝ) 1,
      (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (0, 1) =
      t * p2 (p2 (p2 g)) r (t * s) := by
    intro t ht
    have hts : t * s ∈ Ioo (-δ_s) (sMax + δ_s) :=
      mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hs_mem ht
    have hmem : ((r, s), t) ∈ W := ⟨hr, hts⟩
    have h1 : HasDerivAt (fun y => p2 (p2 g) r (t * y)) (p2 (p2 (p2 g)) r (t * s) * t) s := by
      have ha := hasDerivAt_p2 hU hg_ss ⟨hr, hts⟩
      have hb : HasDerivAt (fun y => t * y) t s := by simpa using (hasDerivAt_id s).const_mul t
      exact ha.comp s hb
    have h2 : HasDerivAt (fun y => p2 (p2 g) r (t * y))
        ((fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (0, 1)) s := by
      have hdF : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2))
          (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t))
          ((r, s), t) :=
        ((hF_cd.contDiffAt (hW_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      exact (hdF.comp (r, s) ((hasFDerivAt_id (r, s)).prodMk (hasFDerivAt_const t (r, s)))).comp_hasDerivAt
        s hcurve
    linarith [h2.unique h1]
  have hftc3 : ∀ t ∈ Icc (0 : ℝ) 1,
      p2 (p2 (p2 g)) r (t * s) = (t * s) * ∫ v in (0 : ℝ)..1, p2 (p2 (p2 (p2 g))) r (v * t * s) := by
    intro t ht
    by_cases hts0 : t * s = 0
    · rw [hts0, zero_mul, even_p2_cubed_zero hδs hδ_sub hg heven hr]
    · have hts_mem : t * s ∈ Ioo (-δ_s) (sMax + δ_s) :=
        mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hs_mem ht
      have hsub : uIcc 0 (t * s) ⊆ Ioo (-δ_s) (sMax + δ_s) :=
        uIcc_zero_subset_Ioo (neg_lt_zero.mpr hδs) (by linarith) hts_mem
      have hderiv : ∀ u ∈ uIcc 0 (t * s),
          HasDerivAt (fun x => p2 (p2 (p2 g)) r x) (p2 (p2 (p2 (p2 g))) r u) u :=
        fun u hu => hasDerivAt_p2 hU hg_sss ⟨hr, hsub hu⟩
      have hint4 : IntervalIntegrable (fun u => p2 (p2 (p2 (p2 g))) r u) volume 0 (t * s) :=
        (hg_ssss.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          (fun u hu => ⟨hr, hsub hu⟩)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint4
      rw [even_p2_cubed_zero hδs hδ_sub hg heven hr, sub_zero] at hftc
      have hcomp := intervalIntegral.integral_comp_mul_right
        (fun u => p2 (p2 (p2 (p2 g))) r u) hts0 (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul, ← mul_assoc] at hcomp
      rw [hcomp, hftc, mul_inv_cancel_left₀ hts0]
  have hcongr : ∫ t in (0 : ℝ)..1,
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) (0, 1) =
      s * ∫ t in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        t ^ 2 * p2 (p2 (p2 (p2 g))) r (v * t * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [hinner t ht, hftc3 t ht, intervalIntegral.integral_const_mul]
    ring
  have hval : (1 / 2 : ℝ) *
      (∫ t in (0 : ℝ)..1,
        (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) ((r, s), t)).comp
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) (0, 1) =
      2 * s * evenLiftIuu g r s := by
    rw [ContinuousLinearMap.intervalIntegral_apply hint, hcongr]
    unfold evenLiftIuu
    ring
  change HasDerivAt (fun y => evenLiftIu g r y) _ s at hd
  rwa [hval] at hd

lemma evenLift_Iu_contDiffOn {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => evenLiftIu g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)) := by
  let U : Set (ℝ × ℝ) := Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hg_ss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 g) p.1 p.2) U :=
    contDiffOn_p2 hU (contDiffOn_p2 hU hg)
  let W : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2 * q.1.2) ∈ U}
  have hW_open : IsOpen W :=
    hU.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst)))
  have hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W := fun ⟨⟨r, s⟩, t⟩ ⟨⟨hr, hs⟩, ht⟩ =>
    ⟨hr, mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hs ht⟩
  have hF_ss : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 g) q.1.1 (q.2 * q.1.2)) W :=
    hg_ss.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq)
  exact contDiffOn_const.mul (contDiffOn_unitInterval_integral hU hW_open hUW hF_ss)

lemma evenLift_Iru_contDiffOn {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => evenLiftIru g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)) := by
  let U : Set (ℝ × ℝ) := Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hg_rss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p1 (p2 (p2 g)) p.1 p.2) U :=
    contDiffOn_p1 hU (contDiffOn_p2 hU (contDiffOn_p2 hU hg))
  let W : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2 * q.1.2) ∈ U}
  have hW_open : IsOpen W :=
    hU.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst)))
  have hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W := fun ⟨⟨r, s⟩, t⟩ ⟨⟨hr, hs⟩, ht⟩ =>
    ⟨hr, mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hs ht⟩
  have hF_rss : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => p1 (p2 (p2 g)) q.1.1 (q.2 * q.1.2)) W :=
    hg_rss.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq)
  exact contDiffOn_const.mul (contDiffOn_unitInterval_integral hU hW_open hUW hF_rss)

lemma evenLift_Iuu_contDiffOn {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => evenLiftIuu g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)) := by
  let U : Set (ℝ × ℝ) := Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hg_ssss : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p2 (p2 (p2 (p2 g))) p.1 p.2) U :=
    contDiffOn_p2 hU (contDiffOn_p2 hU (contDiffOn_p2 hU (contDiffOn_p2 hU hg)))
  let W : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.1, q.2 * q.1.2) ∈ U}
  have hW_open : IsOpen W :=
    hU.preimage ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst)))
  have hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W := fun ⟨⟨r, s⟩, t⟩ ⟨⟨hr, hs⟩, ht⟩ =>
    ⟨hr, mul_mem_Ioo_of_zero_mem (neg_lt_zero.mpr hδs) (by linarith) hs ht⟩
  have hF_ssss : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => p2 (p2 (p2 (p2 g))) q.1.1 (q.2 * q.1.2)) W :=
    hg_ssss.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq)
  let J (r w : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, p2 (p2 (p2 (p2 g))) r (v * w)
  have hJ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => J p.1 p.2) U :=
    contDiffOn_unitInterval_integral hU hW_open hUW hF_ssss
  have hFJ_cd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => q.2 ^ 2 * J q.1.1 (q.2 * q.1.2)) W :=
    (contDiff_snd.pow 2).contDiffOn.mul
      (hJ_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
        (contDiff_snd.mul (contDiff_snd.comp contDiff_fst))).contDiffOn (fun _ hq => hq))
  have hEq : (fun p : ℝ × ℝ => evenLiftIuu g p.1 p.2) =
      fun p : ℝ × ℝ => (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ 2 * J p.1 (t * p.2) := by
    funext ⟨r, s⟩
    dsimp only [evenLiftIuu, J]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hEq]
  exact contDiffOn_const.mul (contDiffOn_unitInterval_integral hU hW_open hUW hFJ_cd)

lemma sqrt_rect_mapsTo {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax) (hδr : 0 < δ_r)
    (hδs : 0 < δ_s) :
    MapsTo (fun p : ℝ × ℝ => (p.1, Real.sqrt p.2)) (Icc 0 r₀ ×ˢ Icc 0 (sMax ^ 2))
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)) := fun p hp =>
  ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
   ⟨by linarith [Real.sqrt_nonneg p.2],
    by have := (Real.sqrt_le_sqrt hp.2.2).trans_eq (Real.sqrt_sq hsMax.le); linarith⟩⟩

lemma continuousOn_comp_sqrt_rect {r₀ sMax δ_r δ_s : ℝ} (hsMax : 0 < sMax)
    (hδr : 0 < δ_r) (hδs : 0 < δ_s) {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s))) :
    ContinuousOn (fun p : ℝ × ℝ => h p.1 (Real.sqrt p.2)) (Icc 0 r₀ ×ˢ Icc 0 (sMax ^ 2)) :=
  hh.comp (continuousOn_fst.prodMk (Real.continuous_sqrt.comp_continuousOn continuousOn_snd))
    (sqrt_rect_mapsTo hsMax hδr hδs)

lemma mem_Ioo_of_Ioo_r {r₀ δ_r r : ℝ} (hδr : 0 < δ_r) (hr : r ∈ Ioo 0 r₀) :
    r ∈ Ioo (-δ_r) (r₀ + δ_r) :=
  ⟨by linarith [hr.1], by linarith [hr.2]⟩

lemma mem_Ioo_of_Icc_r {r₀ δ_r r : ℝ} (hδr : 0 < δ_r) (hr : r ∈ Icc 0 r₀) :
    r ∈ Ioo (-δ_r) (r₀ + δ_r) :=
  ⟨by linarith [hr.1], by linarith [hr.2]⟩

lemma sqrt_mem_Ioo_s {sMax δ_s u : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    (hu : u ∈ Icc 0 (sMax ^ 2)) : Real.sqrt u ∈ Ioo (-δ_s) (sMax + δ_s) :=
  ⟨by linarith [Real.sqrt_nonneg u],
   by have := (Real.sqrt_le_sqrt hu.2).trans_eq (Real.sqrt_sq hsMax.le); linarith⟩

lemma sqrt_mem_Ioo_pos_s {sMax δ_s u : ℝ} (hsMax : 0 < sMax) (hδs : 0 < δ_s)
    (hu : u ∈ Ioo 0 (sMax ^ 2)) : Real.sqrt u ∈ Ioo 0 (sMax + δ_s) :=
  ⟨Real.sqrt_pos.mpr hu.1,
   by have := (Real.sqrt_le_sqrt hu.2.le).trans_eq (Real.sqrt_sq hsMax.le); linarith⟩

/-- **Even square-coordinate lift**: if `g(r, s)` is `C^∞` on an open rectangle enclosing
`[0, r₀] × [0, sMax]` and even in `s` near `0`, then `G(r, u) = g(r, √u)` is `C²` on
`[0, r₀] × [0, sMax²]` with explicit continuous partials. -/
def evenSquareLift {r₀ sMax δ_r δ_s : ℝ} (_hr₀ : 0 < r₀) (hsMax : 0 < sMax)
    (hδr : 0 < δ_r) (hδs : 0 < δ_s) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)
      (Ioo (-δ_r) (r₀ + δ_r) ×ˢ Ioo (-δ_s) (sMax + δ_s)))
    (heven : ∀ r ∈ Ioo (-δ_r) (r₀ + δ_r), ∀ s ∈ Ioo (-δ_s) δ_s, g r (-s) = g r s) :
    C2Rect r₀ (sMax ^ 2) (fun r u => g r (Real.sqrt u)) where
  Gr := fun r u => p1 g r (Real.sqrt u)
  Gu := fun r u => evenLiftIu g r (Real.sqrt u)
  Grr := fun r u => p1 (p1 g) r (Real.sqrt u)
  Gru := fun r u => evenLiftIru g r (Real.sqrt u)
  Guu := fun r u => evenLiftIuu g r (Real.sqrt u)
  G_cont := continuousOn_comp_sqrt_rect hsMax hδr hδs hg.continuousOn
  Gr_cont := continuousOn_comp_sqrt_rect hsMax hδr hδs
    (contDiffOn_p1 (isOpen_Ioo.prod isOpen_Ioo) hg).continuousOn
  Gu_cont := continuousOn_comp_sqrt_rect hsMax hδr hδs
    (evenLift_Iu_contDiffOn hsMax hδs hg).continuousOn
  Grr_cont := continuousOn_comp_sqrt_rect hsMax hδr hδs
    (contDiffOn_p1 (isOpen_Ioo.prod isOpen_Ioo)
      (contDiffOn_p1 (isOpen_Ioo.prod isOpen_Ioo) hg)).continuousOn
  Gru_cont := continuousOn_comp_sqrt_rect hsMax hδr hδs
    (evenLift_Iru_contDiffOn hsMax hδs hg).continuousOn
  Guu_cont := continuousOn_comp_sqrt_rect hsMax hδr hδs
    (evenLift_Iuu_contDiffOn hsMax hδs hg).continuousOn
  G_dr := fun r hr u hu =>
    hasDerivAt_p1 (isOpen_Ioo.prod isOpen_Ioo) hg
      ⟨mem_Ioo_of_Ioo_r hδr hr, sqrt_mem_Ioo_s hsMax hδs hu⟩
  G_du := fun r hr u hu => by
    have h1 := hasDerivAt_p2 (isOpen_Ioo.prod isOpen_Ioo) hg
      ⟨mem_Ioo_of_Icc_r hδr hr, sqrt_mem_Ioo_s hsMax hδs (Ioo_subset_Icc_self hu)⟩
    have h2 := Real.hasDerivAt_sqrt hu.1.ne'
    rw [one_div] at h2
    rw [← evenLift_gs_div hsMax hδs hg heven (mem_Ioo_of_Icc_r hδr hr)
      (sqrt_mem_Ioo_pos_s hsMax hδs hu), div_eq_mul_inv]
    exact h1.comp u h2
  Gr_dr := fun r hr u hu =>
    hasDerivAt_p1 (isOpen_Ioo.prod isOpen_Ioo) (contDiffOn_p1 (isOpen_Ioo.prod isOpen_Ioo) hg)
      ⟨mem_Ioo_of_Ioo_r hδr hr, sqrt_mem_Ioo_s hsMax hδs (Ioo_subset_Icc_self hu)⟩
  Gr_du := fun r hr u hu => by
    have h1 := hasDerivAt_p2 (isOpen_Ioo.prod isOpen_Ioo)
      (contDiffOn_p1 (isOpen_Ioo.prod isOpen_Ioo) hg)
      ⟨mem_Ioo_of_Ioo_r hδr hr, sqrt_mem_Ioo_s hsMax hδs (Ioo_subset_Icc_self hu)⟩
    have h2 := Real.hasDerivAt_sqrt hu.1.ne'
    rw [one_div] at h2
    rw [← evenLift_grs_div hsMax hδs hg heven (mem_Ioo_of_Ioo_r hδr hr)
      (sqrt_mem_Ioo_pos_s hsMax hδs hu), div_eq_mul_inv]
    exact h1.comp u h2
  Gu_dr := fun r hr u hu =>
    evenLift_Iu_deriv_r hsMax hδs hg
      (mem_Ioo_of_Ioo_r hδr hr) (sqrt_mem_Ioo_s hsMax hδs (Ioo_subset_Icc_self hu))
  Gu_du := fun r hr u hu => by
    have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have h1 := evenLift_Iu_deriv_s hsMax hδs hg heven (mem_Ioo_of_Ioo_r hδr hr)
      (sqrt_mem_Ioo_pos_s hsMax hδs hu)
    have h2 := Real.hasDerivAt_sqrt hu.1.ne'
    rw [one_div] at h2
    have hmul : (2 * Real.sqrt u * evenLiftIuu g r (Real.sqrt u)) * (2 * Real.sqrt u)⁻¹ =
        evenLiftIuu g r (Real.sqrt u) := by
      rw [mul_comm (2 * Real.sqrt u), mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero hsq_pos.ne'), mul_one]
    rw [← hmul]
    exact h1.comp u h2

lemma continuousOn_unit_integral_rect {r₀ uMax : ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    (hK : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => K q.1.1 q.1.2 q.2)
      ((Icc 0 r₀ ×ˢ Icc 0 uMax) ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..1, K p.1 p.2 t)
      (Icc 0 r₀ ×ˢ Icc 0 uMax) := by
  have huc := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).uniformContinuousOn_of_continuous hK
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ⟨r, u⟩ ⟨hr, hu⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun ⟨r', u'⟩ hdist ⟨hr', hu'⟩ => ?_⟩
  have hint1 : IntervalIntegrable (fun t => K r' u' t) volume 0 1 :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨hr', hu'⟩, ht⟩)).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun t => K r u t) volume 0 1 :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨hr, hu⟩, ht⟩)).intervalIntegrable_of_Icc zero_le_one
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
  have hle : |∫ t in (0 : ℝ)..1, (K r' u' t - K r u t)| ≤ (ε / 2) * |(1 : ℝ) - 0| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => K r' u' t - K r u t) (C := ε / 2) (a := (0 : ℝ)) (b := 1)
      fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        have ht_cc := Ioc_subset_Icc_self ht
        have hd : dist ((r', u'), t) ((r, u), t) < δ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hdist hδ_pos
        simpa [Real.dist_eq, Real.norm_eq_abs] using
          (hδ ((r', u'), t) ⟨⟨hr', hu'⟩, ht_cc⟩ ((r, u), t) ⟨⟨hr, hu⟩, ht_cc⟩ hd).le
  simp only [sub_zero, abs_one, mul_one] at hle
  linarith

/-- Smooth FTC division by the first coordinate: for any `C2Rect r₀ uMax G`,
`G1(r, u) = ∫₀¹ Gr(t r, u) dt` is `C¹` on `[0, r₀] × [0, uMax]` and satisfies
`G r u - G 0 u = r * G1 r u`. -/
def divByFirstSub {r₀ uMax : ℝ} (_hr₀ : 0 < r₀) (_huMax : 0 < uMax)
    {G : ℝ → ℝ → ℝ} (h : C2Rect r₀ uMax G) :
    { _c : C1Rect r₀ uMax (fun r u => ∫ t in (0 : ℝ)..1, h.Gr (t * r) u) //
      ∀ r ∈ Icc 0 r₀, ∀ u ∈ Icc 0 uMax,
        G r u - G 0 u = r * ∫ t in (0 : ℝ)..1, h.Gr (t * r) u } := by
  let G1 (r u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, h.Gr (t * r) u
  let G1r (r u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t * h.Grr (t * r) u
  let G1u (r u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, h.Gru (t * r) u
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ => (q.2 * q.1.1, q.1.2))
      ((Icc 0 r₀ ×ˢ Icc 0 uMax) ×ˢ Icc (0 : ℝ) 1) (Icc 0 r₀ ×ˢ Icc 0 uMax) := by
    rintro ⟨⟨r, u⟩, t⟩ ⟨⟨hr, hu⟩, ht⟩
    exact ⟨⟨mul_nonneg ht.1 hr.1, by nlinarith [ht.1, ht.2, hr.1, hr.2]⟩, hu⟩
  have hmap_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (q.2 * q.1.1, q.1.2))
      ((Icc 0 r₀ ×ˢ Icc 0 uMax) ×ˢ Icc (0 : ℝ) 1) :=
    ((continuous_snd.mul (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).continuousOn
  have hG1_cont : ContinuousOn (fun p : ℝ × ℝ => G1 p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    continuousOn_unit_integral_rect (K := fun r u t => h.Gr (t * r) u)
      (h.Gr_cont.comp hmap_cont hmaps)
  have hG1r_cont : ContinuousOn (fun p : ℝ × ℝ => G1r p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    continuousOn_unit_integral_rect (K := fun r u t => t * h.Grr (t * r) u)
      (continuousOn_snd.mul (h.Grr_cont.comp hmap_cont hmaps))
  have hG1u_cont : ContinuousOn (fun p : ℝ × ℝ => G1u p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    continuousOn_unit_integral_rect (K := fun r u t => h.Gru (t * r) u)
      (h.Gru_cont.comp hmap_cont hmaps)
  have hG1_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => G1 x u) (G1r r u) r := by
    obtain ⟨Mrr, hMrr⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h.Grr_cont
    intro r hr u hu
    have hnhds : Ioo 0 r₀ ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hline : ∀ x ∈ Ioo 0 r₀, ContinuousOn (fun t : ℝ => (t * x, u)) (Icc (0 : ℝ) 1) := fun x _ =>
      (continuous_id.mul continuous_const).prodMk continuous_const |>.continuousOn
    have hline_maps : ∀ x ∈ Ioo 0 r₀, MapsTo (fun t : ℝ => (t * x, u)) (Icc (0 : ℝ) 1)
        (Icc 0 r₀ ×ˢ Icc 0 uMax) := fun x hx t ht =>
      ⟨⟨mul_nonneg ht.1 hx.1.le, by nlinarith [ht.1, ht.2, hx.1, hx.2]⟩, Ioo_subset_Icc_self hu⟩
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun x t => t * h.Grr (t * x) u) (bound := fun _ => max Mrr 0)
      hnhds ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := max Mrr 0)) ?_).2
    · filter_upwards [hnhds] with x hx
      have hc : ContinuousOn (fun t => h.Gr (t * x) u) (Icc (0 : ℝ) 1) :=
        h.Gr_cont.comp (hline x hx) (hline_maps x hx)
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact (h.Gr_cont.comp (hline r hr) (hline_maps r hr)).intervalIntegrable_of_Icc zero_le_one
    · have hc : ContinuousOn (fun t => t * h.Grr (t * r) u) (Icc (0 : ℝ) 1) :=
        continuousOn_id.mul (h.Grr_cont.comp (hline r hr) (hline_maps r hr))
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht x hx => ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos ht.1]
      have h1 : ‖h.Grr (t * x) u‖ ≤ max Mrr 0 :=
        (hMrr (t * x, u) (hline_maps x hx (Ioc_subset_Icc_self ht))).trans (le_max_left _ _)
      nlinarith [ht.1, ht.2, norm_nonneg (h.Grr (t * x) u)]
    · have hae : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with t htne ht x hx
      rw [uIoc_of_le zero_le_one] at ht
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 htne
      have htx : t * x ∈ Ioo 0 r₀ := ⟨mul_pos ht.1 hx.1, by nlinarith [ht.1, ht1, hx.1, hx.2]⟩
      have hd1 := h.Gr_dr (t * x) htx u hu
      have hd2 : HasDerivAt (fun y => t * y) t x := by simpa using (hasDerivAt_id x).const_mul t
      have hcomp : HasDerivAt (fun y => h.Gr (t * y) u) (t * h.Grr (t * x) u) x := by
        simpa [Function.comp_def, mul_comm] using hd1.comp x hd2
      exact hcomp
  have hG1_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => G1 r y) (G1u r u) u := by
    obtain ⟨Mru, hMru⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h.Gru_cont
    intro r hr u hu
    have hnhds : Ioo 0 uMax ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
    have hline : ∀ y ∈ Ioo 0 uMax, ContinuousOn (fun t : ℝ => (t * r, y)) (Icc (0 : ℝ) 1) := fun y _ =>
      (continuous_id.mul continuous_const).prodMk continuous_const |>.continuousOn
    have hline_maps : ∀ y ∈ Ioo 0 uMax, MapsTo (fun t : ℝ => (t * r, y)) (Icc (0 : ℝ) 1)
        (Icc 0 r₀ ×ˢ Icc 0 uMax) := fun y hy t ht =>
      ⟨⟨mul_nonneg ht.1 hr.1.le, by nlinarith [ht.1, ht.2, hr.1, hr.2]⟩, Ioo_subset_Icc_self hy⟩
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun y t => h.Gru (t * r) y) (bound := fun _ => max Mru 0)
      hnhds ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := max Mru 0)) ?_).2
    · filter_upwards [hnhds] with y hy
      have hc : ContinuousOn (fun t => h.Gr (t * r) y) (Icc (0 : ℝ) 1) :=
        h.Gr_cont.comp (hline y hy) (hline_maps y hy)
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact (h.Gr_cont.comp (hline u hu) (hline_maps u hu)).intervalIntegrable_of_Icc zero_le_one
    · have hc : ContinuousOn (fun t => h.Gru (t * r) u) (Icc (0 : ℝ) 1) :=
        h.Gru_cont.comp (hline u hu) (hline_maps u hu)
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht y hy => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact (hMru (t * r, y) (hline_maps y hy (Ioc_subset_Icc_self ht))).trans (le_max_left _ _)
    · have hae : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with t htne ht y hy
      rw [uIoc_of_le zero_le_one] at ht
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 htne
      have htr : t * r ∈ Ioo 0 r₀ := ⟨mul_pos ht.1 hr.1, by nlinarith [ht.1, ht1, hr.1, hr.2]⟩
      exact h.Gr_du (t * r) htr y hy
  have heq : ∀ r ∈ Icc 0 r₀, ∀ u ∈ Icc 0 uMax, G r u - G 0 u = r * G1 r u := by
    intro r hr u hu
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · simp
    · have hcomp := intervalIntegral.integral_comp_mul_right (fun x => h.Gr x u) hr_pos.ne'
        (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
      have hcont_G : ContinuousOn (fun x => G x u) (Icc 0 r) :=
        h.G_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨⟨hx.1, hx.2.trans hr.2⟩, hu⟩)
      have hint_Gr : IntervalIntegrable (fun x => h.Gr x u) volume 0 r :=
        (h.Gr_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun x hx => ⟨⟨hx.1, hx.2.trans hr.2⟩, hu⟩)).intervalIntegrable_of_Icc hr_pos.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr_pos.le hcont_G
        (fun x hx => h.G_dr x ⟨hx.1, hx.2.trans_le hr.2⟩ u hu) hint_Gr
      dsimp only [G1]
      rw [hcomp, hftc]
      field_simp [hr_pos.ne']
  exact ⟨⟨G1r, G1u, hG1_cont, hG1r_cont, hG1u_cont, hG1_dr, hG1_du⟩, heq⟩

/-- Smooth FTC division by the second coordinate: for any `C2Rect r₀ uMax G` vanishing at `u = 0`,
`A(r, u) = ∫₀¹ Gu(r, t u) dt` is `C¹` on `[0, r₀] × [0, uMax]` and satisfies
`G r u = u * A r u`. -/
def divBySecond {r₀ uMax : ℝ} (_hr₀ : 0 < r₀) (_huMax : 0 < uMax)
    {G : ℝ → ℝ → ℝ} (h : C2Rect r₀ uMax G) (hzero : ∀ r ∈ Icc 0 r₀, G r 0 = 0) :
    { _c : C1Rect r₀ uMax (fun r u => ∫ t in (0 : ℝ)..1, h.Gu r (t * u)) //
      ∀ r ∈ Icc 0 r₀, ∀ u ∈ Icc 0 uMax,
        G r u = u * ∫ t in (0 : ℝ)..1, h.Gu r (t * u) } := by
  let A (r u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, h.Gu r (t * u)
  let Ar (r u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, h.Gru r (t * u)
  let Au (r u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t * h.Guu r (t * u)
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2 * q.1.2))
      ((Icc 0 r₀ ×ˢ Icc 0 uMax) ×ˢ Icc (0 : ℝ) 1) (Icc 0 r₀ ×ˢ Icc 0 uMax) := by
    rintro ⟨⟨r, u⟩, t⟩ ⟨⟨hr, hu⟩, ht⟩
    exact ⟨hr, ⟨mul_nonneg ht.1 hu.1, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩⟩
  have hmap_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2 * q.1.2))
      ((Icc 0 r₀ ×ˢ Icc 0 uMax) ×ˢ Icc (0 : ℝ) 1) :=
    ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.mul (continuous_snd.comp continuous_fst))).continuousOn
  have hA_cont : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    continuousOn_unit_integral_rect (K := fun r u t => h.Gu r (t * u))
      (h.Gu_cont.comp hmap_cont hmaps)
  have hAr_cont : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    continuousOn_unit_integral_rect (K := fun r u t => h.Gru r (t * u))
      (h.Gru_cont.comp hmap_cont hmaps)
  have hAu_cont : ContinuousOn (fun p : ℝ × ℝ => Au p.1 p.2) (Icc 0 r₀ ×ˢ Icc 0 uMax) :=
    continuousOn_unit_integral_rect (K := fun r u t => t * h.Guu r (t * u))
      (continuousOn_snd.mul (h.Guu_cont.comp hmap_cont hmaps))
  have hA_dr : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun x => A x u) (Ar r u) r := by
    obtain ⟨Mru, hMru⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h.Gru_cont
    intro r hr u hu
    have hnhds : Ioo 0 r₀ ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
    have hline : ∀ x ∈ Ioo 0 r₀, ContinuousOn (fun t : ℝ => (x, t * u)) (Icc (0 : ℝ) 1) := fun x _ =>
      (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
    have hline_maps : ∀ x ∈ Ioo 0 r₀, MapsTo (fun t : ℝ => (x, t * u)) (Icc (0 : ℝ) 1)
        (Icc 0 r₀ ×ˢ Icc 0 uMax) := fun x hx t ht =>
      ⟨Ioo_subset_Icc_self hx, ⟨mul_nonneg ht.1 hu.1.le, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩⟩
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun x t => h.Gru x (t * u)) (bound := fun _ => max Mru 0)
      hnhds ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := max Mru 0)) ?_).2
    · filter_upwards [hnhds] with x hx
      have hc : ContinuousOn (fun t => h.Gu x (t * u)) (Icc (0 : ℝ) 1) :=
        h.Gu_cont.comp (hline x hx) (hline_maps x hx)
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact (h.Gu_cont.comp (hline r hr) (hline_maps r hr)).intervalIntegrable_of_Icc zero_le_one
    · have hc : ContinuousOn (fun t => h.Gru r (t * u)) (Icc (0 : ℝ) 1) :=
        h.Gru_cont.comp (hline r hr) (hline_maps r hr)
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht x hx => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact (hMru (x, t * u) (hline_maps x hx (Ioc_subset_Icc_self ht))).trans (le_max_left _ _)
    · have hae : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with t htne ht x hx
      rw [uIoc_of_le zero_le_one] at ht
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 htne
      have htu : t * u ∈ Ioo 0 uMax := ⟨mul_pos ht.1 hu.1, by nlinarith [ht.1, ht1, hu.1, hu.2]⟩
      exact h.Gu_dr x hx (t * u) htu
  have hA_du : ∀ r ∈ Ioo 0 r₀, ∀ u ∈ Ioo 0 uMax, HasDerivAt (fun y => A r y) (Au r u) u := by
    obtain ⟨Muu, hMuu⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h.Guu_cont
    intro r hr u hu
    have hnhds : Ioo 0 uMax ∈ 𝓝 u := isOpen_Ioo.mem_nhds hu
    have hline : ∀ y ∈ Ioo 0 uMax, ContinuousOn (fun t : ℝ => (r, t * y)) (Icc (0 : ℝ) 1) := fun y _ =>
      (continuous_const.prodMk (continuous_id.mul continuous_const)).continuousOn
    have hline_maps : ∀ y ∈ Ioo 0 uMax, MapsTo (fun t : ℝ => (r, t * y)) (Icc (0 : ℝ) 1)
        (Icc 0 r₀ ×ˢ Icc 0 uMax) := fun y hy t ht =>
      ⟨Ioo_subset_Icc_self hr, ⟨mul_nonneg ht.1 hy.1.le, by nlinarith [ht.1, ht.2, hy.1, hy.2]⟩⟩
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun y t => t * h.Guu r (t * y)) (bound := fun _ => max Muu 0)
      hnhds ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := max Muu 0)) ?_).2
    · filter_upwards [hnhds] with y hy
      have hc : ContinuousOn (fun t => h.Gu r (t * y)) (Icc (0 : ℝ) 1) :=
        h.Gu_cont.comp (hline y hy) (hline_maps y hy)
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact (h.Gu_cont.comp (hline u hu) (hline_maps u hu)).intervalIntegrable_of_Icc zero_le_one
    · have hc : ContinuousOn (fun t => t * h.Guu r (t * u)) (Icc (0 : ℝ) 1) :=
        continuousOn_id.mul (h.Guu_cont.comp (hline u hu) (hline_maps u hu))
      rw [uIoc_of_le zero_le_one]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Filter.Eventually.of_forall fun t ht y hy => ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos ht.1]
      have h1 : ‖h.Guu r (t * y)‖ ≤ max Muu 0 :=
        (hMuu (r, t * y) (hline_maps y hy (Ioc_subset_Icc_self ht))).trans (le_max_left _ _)
      nlinarith [ht.1, ht.2, norm_nonneg (h.Guu r (t * y))]
    · have hae : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [hae] with t htne ht y hy
      rw [uIoc_of_le zero_le_one] at ht
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 htne
      have hty : t * y ∈ Ioo 0 uMax := ⟨mul_pos ht.1 hy.1, by nlinarith [ht.1, ht1, hy.1, hy.2]⟩
      have hd1 := h.Gu_du r hr (t * y) hty
      have hd2 : HasDerivAt (fun z => t * z) t y := by simpa using (hasDerivAt_id y).const_mul t
      have hcomp : HasDerivAt (fun z => h.Gu r (t * z)) (t * h.Guu r (t * y)) y := by
        simpa [Function.comp_def, mul_comm] using hd1.comp y hd2
      exact hcomp
  have heq : ∀ r ∈ Icc 0 r₀, ∀ u ∈ Icc 0 uMax, G r u = u * A r u := by
    intro r hr u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp [hzero r hr]
    · have hcomp := intervalIntegral.integral_comp_mul_right (fun y => h.Gu r y) hu_pos.ne'
        (a := (0 : ℝ)) (b := 1)
      simp only [zero_mul, one_mul, smul_eq_mul] at hcomp
      have hcont_G : ContinuousOn (fun y => G r y) (Icc 0 u) :=
        h.G_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun y hy => ⟨hr, ⟨hy.1, hy.2.trans hu.2⟩⟩)
      have hint_Gu : IntervalIntegrable (fun y => h.Gu r y) volume 0 u :=
        (h.Gu_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun y hy => ⟨hr, ⟨hy.1, hy.2.trans hu.2⟩⟩)).intervalIntegrable_of_Icc hu_pos.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu_pos.le hcont_G
        (fun y hy => h.G_du r hr y ⟨hy.1, hy.2.trans_le hu.2⟩) hint_Gu
      rw [hzero r hr, sub_zero] at hftc
      dsimp only [A]
      rw [hcomp, hftc]
      field_simp [hu_pos.ne']
  exact ⟨⟨Ar, Au, hA_cont, hAr_cont, hAu_cont, hA_dr, hA_du⟩, heq⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.DegenerateHorizonBridge
