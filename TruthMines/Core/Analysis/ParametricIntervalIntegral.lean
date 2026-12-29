/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.Linarith

/-!
# Smooth local parameter dependence of a fixed real interval integral

For a finite-dimensional real normed parameter space, a jointly smooth
real-valued integrand on an open product strip containing a fixed
ordered interval has a smooth interval integral. The positive strip
margin supplies open neighborhoods at both endpoints; no global
smoothness of the integrand outside that strip is needed.

The local strip hypothesis is distinct from global vector-valued
interval averaging and from integration lemmas requiring separately
dominated jets. The pinned Mathlib revision 56a005855ea1 provides the
first-order dominated differentiation and interval-integral evaluation
used here. A later Mathlib revision (8c9d7de22f76) has the stronger
`ContDiffOn.parametric_intervalIntegral`; replace this local proof by
that API when that revision is available in the project pin.
-/

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace TruthMines.Core.Analysis

/-- First Fréchet derivative under a fixed real interval integral, assuming only
joint `C¹` regularity on an open strip containing the entire interval. The
derivative is the interval integral of the partial continuous linear maps. -/
theorem hasFDerivAt_intervalIntegral_local
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {U : Set H} (hOpen : IsOpen U) {a b ε_s : ℝ} (hab : a ≤ b) (hε_s : 0 < ε_s)
    {F : H × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (U ×ˢ Ioo (a - ε_s) (b + ε_s)))
    {x₀ : H} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (fun x => ∫ s in a..b, F (x, s))
      (∫ s in a..b, (fderiv ℝ F (x₀, s)).comp (ContinuousLinearMap.inl ℝ H ℝ)) x₀ ∧
      ∀ v : H, fderiv ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ v =
        ∫ s in a..b, fderiv ℝ F (x₀, s) (v, 0) := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  have hOpenP : IsOpen (U ×ˢ Ioo (a - ε_s) (b + ε_s)) := hOpen.prod isOpen_Ioo
  have hIcc_sub : Icc a b ⊆ Ioo (a - ε_s) (b + ε_s) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases Metric.isOpen_iff.mp hOpen x₀ hx₀ with ⟨r_U, hr_U, hball_U⟩
  let δ : ℝ := r_U / 2
  have hδ_pos : 0 < δ := half_pos hr_U
  let B : Set H := Metric.closedBall x₀ δ
  have hB_sub : B ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr_U)).trans hball_U
  have hB_nhds : B ∈ 𝓝 x₀ := Metric.closedBall_mem_nhds x₀ hδ_pos
  have hB_comp : IsCompact B := isCompact_closedBall x₀ δ
  let F' : H → ℝ → H →L[ℝ] ℝ :=
    fun x s => (fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ H ℝ)
  let inlComp : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ H (H × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ H ℝ)
  have hF'_cont : ContinuousOn (fun p : H × ℝ => F' p.1 p.2) (U ×ˢ Ioo (a - ε_s) (b + ε_s)) := by
    have hc0 := inlComp.continuous.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hOpenP le_rfl)
    exact hc0.congr fun p _ => rfl
  obtain ⟨M, hM⟩ := (hB_comp.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hB_sub hIcc_sub))
  have hF_meas : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (fun s => F (x, s)) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hOpen.mem_nhds hx₀] with x hx
    rw [Set.uIoc_of_le hab]
    have hc : ContinuousOn (fun s => F (x, s)) (Icc a b) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hx, hIcc_sub hs⟩
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_int : IntervalIntegrable (fun s => F (x₀, s)) volume a b := by
    have hc : ContinuousOn (fun s => F (x₀, s)) (Icc a b) :=
      hF.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hx₀, hIcc_sub hs⟩
    exact hc.intervalIntegrable_of_Icc hab
  have hF'_int : IntervalIntegrable (F' x₀) volume a b := by
    have hc : ContinuousOn (F' x₀) (Icc a b) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨hx₀, hIcc_sub hs⟩
    exact hc.intervalIntegrable_of_Icc hab
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc a b)) :=
    hF'_int.aestronglyMeasurable_restrict_uIoc
  have h_bound : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ x ∈ B, ‖F' x s‖ ≤ M := by
    filter_upwards with s hs x hx
    rw [Set.uIoc_of_le hab] at hs
    exact hM (x, s) ⟨hx, ⟨hs.1.le, hs.2⟩⟩
  have h_diff : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → ∀ x ∈ B,
      HasFDerivAt (fun y => F (y, s)) (F' x s) x := by
    filter_upwards with s hs x hx
    rw [Set.uIoc_of_le hab] at hs
    have hp : (x, s) ∈ U ×ˢ Ioo (a - ε_s) (b + ε_s) := ⟨hB_sub hx, hIcc_sub ⟨hs.1.le, hs.2⟩⟩
    have hd : DifferentiableAt ℝ F (x, s) :=
      (hF.contDiffAt (hOpenP.mem_nhds hp)).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) hB_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff
  refine ⟨hfd, fun v => ?_⟩
  rw [hfd.fderiv]
  exact ContinuousLinearMap.intervalIntegral_apply hF'_int v

/-- Directional derivative under a fixed real interval integral.
A positive open strip margin permits taking the full Fréchet
derivative of the integrand at every point of the compact interval. -/
theorem fderiv_intervalIntegral_eval {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {U : Set H} (hOpen : IsOpen U) {a b ε_s : ℝ} (hab : a≤b) (hε_s : 0<ε_s)
    {F : H×ℝ→ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U×ˢ Ioo (a-ε_s) (b+ε_s)))
    {x₀ : H} (hx₀ : x₀∈U) (v : H) :
    fderiv ℝ (fun x => ∫ s in a..b,F (x,s)) x₀ v =
      ∫ s in a..b, fderiv ℝ F (x₀,s) (v,0) :=
  (hasFDerivAt_intervalIntegral_local hOpen hab hε_s (hF.of_le (by simp)) hx₀).2 v

/-- Smoothness (`ContDiffOn ℝ (⊤ : ℕ∞)`) of `x ↦ ∫ s in a..b, F (x, s)` on any open subset `U`
of a finite-dimensional real normed space `H`. -/
theorem contDiffOn_intervalIntegral_finiteDim
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {U : Set H} (hOpen : IsOpen U) {a b ε_s : ℝ} (hab : a ≤ b) (hε_s : 0 < ε_s) :
    ∀ {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - ε_s) (b + ε_s)) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ s in a..b, F (x, s)) U := by
  have hOpenP : IsOpen (U ×ˢ Ioo (a - ε_s) (b + ε_s)) := hOpen.prod isOpen_Ioo
  have hdiff_eval : ∀ {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - ε_s) (b + ε_s)) →
      ∀ x₀ ∈ U, DifferentiableAt ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ ∧
        ∀ v : H, fderiv ℝ (fun x => ∫ s in a..b, F (x, s)) x₀ v =
          ∫ s in a..b, fderiv ℝ F (x₀, s) (v, 0) :=
    fun hF _ hx₀ =>
      let h := hasFDerivAt_intervalIntegral_local hOpen hab hε_s (hF.of_le (by simp)) hx₀
      ⟨h.1.differentiableAt, h.2⟩
  have hind : ∀ (n : ℕ) {F : H × ℝ → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ Ioo (a - ε_s) (b + ε_s)) →
      ContDiffOn ℝ n (fun x => ∫ s in a..b, F (x, s)) U := by
    intro n
    induction n with
    | zero =>
        intro F hF
        change ContDiffOn ℝ (0 : WithTop ℕ∞) (fun x => ∫ s in a..b, F (x, s)) U
        rw [contDiffOn_zero]
        intro x₀ hx₀
        exact (hdiff_eval hF x₀ hx₀).1.continuousAt.continuousWithinAt
    | succ k ih =>
        intro F hF
        change ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fun x => ∫ s in a..b, F (x, s)) U
        refine contDiffOn_succ_of_fderiv_apply
          (fun x hx => (hdiff_eval hF x hx).1.differentiableWithinAt) (by simp) fun v => ?_
        let ev_v : ((H × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (v, 0)
        have hFv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : H × ℝ => fderiv ℝ F p (v, 0)) (U ×ˢ Ioo (a - ε_s) (b + ε_s)) :=
          ev_v.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hOpenP (by simp))
        refine (ih hFv_sm).congr fun x hx => ?_
        rw [fderivWithin_of_isOpen hOpen hx]
        exact (hdiff_eval hF x hx).2 v
  intro F hF
  rw [contDiffOn_infty]
  exact fun n => hind n hF

end TruthMines.Core.Analysis
