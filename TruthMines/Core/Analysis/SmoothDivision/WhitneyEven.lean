/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Group.EvenFunction
public import TruthMines.Core.Analysis.SmoothDivision.Hadamard
public import TruthMines.Core.Analysis.SmoothDivision.BorelExtension
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whitney's Smooth Even-Function Theorem

This module formalizes Hassler Whitney's 1943 smooth even-function theorem
(*Differentiable even functions*, Duke Math. J. 10 (1943), 159–160) and its
odd-function corollary, proved by combining Hadamard smooth division
(`Hadamard.lean`) with Borel's half-line smooth extension (`BorelExtension.lean`):

* `whitneyStep`: for an even `C^∞` function `f`, the operator
  `whitneyStep f x = (1 / 2) * hadamardQuotient (deriv f) 0 x` preserves
  `C^∞` smoothness and evenness, and satisfies `deriv f x = 2 * x * whitneyStep f x`.
* `contDiffOn_comp_sqrt_of_even`: for an even `C^∞` function `f`, the reduced
  function `y ↦ f (Real.sqrt y)` is `C^∞` on `Set.Ici 0`.
* `exists_contDiff_comp_sq_of_even`: for every even `C^∞` function `f : ℝ → ℝ`,
  there exists a globally `C^∞` function `g : ℝ → ℝ` with `∀ x, f x = g (x ^ 2)`.
* `eqOn_Ici_of_comp_sq_eq`: uniqueness of `g` on `Set.Ici 0`.
* `exists_contDiff_mul_comp_sq_of_odd`: for every odd `C^∞` function `f : ℝ → ℝ`,
  there exists a globally `C^∞` function `h : ℝ → ℝ` with `∀ x, f x = x * h (x ^ 2)`,
  unique among continuous functions on `Set.Ici 0`.
-/

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace TruthMines.Core.Analysis.SmoothDivision

/-! ### Parity of derivatives and the Whitney step operator -/

private lemma odd_deriv_of_even {f : ℝ → ℝ} (hf : Differentiable ℝ f) (heven : Function.Even f) :
    Function.Odd (deriv f) := by
  intro x
  have hcomp : HasDerivAt (fun t : ℝ => f (-t)) (deriv f (-x) * (-1)) x :=
    (hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have heq : (fun t : ℝ => f (-t)) = f := funext heven
  rw [heq] at hcomp
  have hd : deriv f x = deriv f (-x) * (-1) := hcomp.deriv
  linarith

private lemma even_deriv_of_odd {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hodd : Function.Odd f) :
    Function.Even (deriv f) := by
  intro x
  have hcomp : HasDerivAt (fun t : ℝ => f (-t)) (deriv f (-x) * (-1)) x :=
    (hf (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  have heq : (fun t : ℝ => f (-t)) = fun t => -f t := funext hodd
  rw [heq] at hcomp
  have hneg : HasDerivAt (fun t : ℝ => -f t) (-deriv f x) x :=
    (hf x).hasDerivAt.neg
  have huniq : deriv f (-x) * (-1) = -deriv f x := hcomp.unique hneg
  linarith

private lemma odd_apply_zero {f : ℝ → ℝ} (hodd : Function.Odd f) : f 0 = 0 := by
  have h := hodd 0
  rw [neg_zero] at h
  linarith

/-- The Whitney smooth step operator
`whitneyStep f x = (1 / 2) * hadamardQuotient (deriv f) 0 x`.
For an even `C^∞` function `f`, this operator produces an even `C^∞` function
satisfying `deriv f x = 2 * x * whitneyStep f x` and representing the first
derivative of `y ↦ f (Real.sqrt y)` via `(whitneyStep f) (Real.sqrt y)`. -/
def whitneyStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * hadamardQuotient (deriv f) 0 x

/-- `whitneyStep` preserves `C^∞` smoothness. -/
theorem contDiff_whitneyStep {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (whitneyStep f) := by
  have hderiv : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  exact contDiff_const.mul (contDiff_hadamardQuotient hderiv 0)

/-- `whitneyStep` preserves evenness for `C^∞` even functions. -/
theorem even_whitneyStep {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (heven : Function.Even f) :
    Function.Even (whitneyStep f) := by
  have hd_diff : Differentiable ℝ (deriv f) :=
    ((contDiff_infty_iff_deriv.mp hf).2).differentiable (by simp)
  have hd_odd : Function.Odd (deriv f) := odd_deriv_of_even (hf.differentiable (by simp)) heven
  have hd2_even : Function.Even (deriv (deriv f)) := even_deriv_of_odd hd_diff hd_odd
  intro x
  unfold whitneyStep hadamardQuotient
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have harg : (0 : ℝ) + t * (-x - 0) = -(0 + t * (x - 0)) := by ring
  rw [harg, hd2_even]

/-- Fundamental factorization of the derivative of an even `C^∞` function:
`deriv f x = 2 * x * whitneyStep f x`. -/
theorem deriv_eq_two_mul_whitneyStep {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : Function.Even f) (x : ℝ) :
    deriv f x = 2 * x * whitneyStep f x := by
  have hderiv : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hd0 : deriv f 0 = 0 := odd_apply_zero (odd_deriv_of_even (hf.differentiable (by simp)) heven)
  have hspec := hadamardQuotient_spec hderiv 0 x
  rw [hd0, zero_add, sub_zero] at hspec
  unfold whitneyStep
  linarith

/-! ### Half-line smoothness of `y ↦ f (Real.sqrt y)` -/

private lemma integral_two_mul (u : ℝ) :
    ∫ s in (0 : ℝ)..u, (2 : ℝ) * s = u ^ 2 := by
  have hdiff : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℝ) * s) s := by
    intro s _
    simpa using hasDerivAt_pow 2 s
  have hint : IntervalIntegrable (fun s : ℝ => (2 : ℝ) * s) volume 0 u :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 u
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint

private lemma hasDerivWithinAt_comp_sqrt_zero {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (heven : Function.Even f) :
    HasDerivWithinAt (fun y : ℝ => f (Real.sqrt y)) (whitneyStep f 0) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf1_cont : ContinuousAt (whitneyStep f) 0 :=
    (contDiff_whitneyStep hf).continuous.continuousAt
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hf1_cont (ε / 2) (half_pos hε)
  have hδ_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ_pos),
    self_mem_nhdsWithin] with y hy_ball hy_ici
  have hy0 : 0 ≤ y := mem_Ici.mp hy_ici
  rw [Real.dist_eq, sub_zero]
  by_cases hyz : y = 0
  · subst hyz
    simpa using hε
  · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    have hy_lt : y < η ^ 2 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hy_ball
      exact hy_ball
    let u : ℝ := Real.sqrt y
    have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg y
    have hu_sq : u ^ 2 = y := Real.sq_sqrt hy0
    have hu_lt : u < η := by
      have hsq : u ^ 2 < η ^ 2 := hu_sq.symm ▸ hy_lt
      nlinarith
    have hftc : f u - f 0 = ∫ s in (0 : ℝ)..u, (2 : ℝ) * s * whitneyStep f s := by
      have hdiff : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt f ((2 : ℝ) * s * whitneyStep f s) s := by
        intro s _
        rw [← deriv_eq_two_mul_whitneyStep hf heven s]
        exact (hf.differentiable (by simp) s).hasDerivAt
      have hint : IntervalIntegrable (fun s : ℝ => (2 : ℝ) * s * whitneyStep f s) volume 0 u :=
        ((continuous_const.mul continuous_id).mul (contDiff_whitneyStep hf).continuous).intervalIntegrable 0 u
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint).symm
    have hconst : y * whitneyStep f 0 = ∫ s in (0 : ℝ)..u, (2 : ℝ) * s * whitneyStep f 0 := by
      rw [intervalIntegral.integral_mul_const, integral_two_mul, hu_sq]
    have hsub_int :
        f u - f 0 - y * whitneyStep f 0 =
          ∫ s in (0 : ℝ)..u, (2 : ℝ) * s * (whitneyStep f s - whitneyStep f 0) := by
      have hint1 : IntervalIntegrable (fun s : ℝ => (2 : ℝ) * s * whitneyStep f s) volume 0 u :=
        ((continuous_const.mul continuous_id).mul (contDiff_whitneyStep hf).continuous).intervalIntegrable 0 u
      have hint2 : IntervalIntegrable (fun s : ℝ => (2 : ℝ) * s * whitneyStep f 0) volume 0 u :=
        ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 u
      rw [hftc, hconst, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    have hnorm_le :
        ‖f u - f 0 - y * whitneyStep f 0‖ ≤ (ε / 2) * y := by
      rw [hsub_int]
      have hbound_int : IntervalIntegrable (fun s : ℝ => (2 : ℝ) * s * (ε / 2)) volume 0 u :=
        ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 u
      have hpt : ∀ s ∈ Ioc (0 : ℝ) u,
          ‖(2 : ℝ) * s * (whitneyStep f s - whitneyStep f 0)‖ ≤ (2 : ℝ) * s * (ε / 2) := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1.le
        have hs_dist : dist s 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
          exact lt_of_le_of_lt hs.2 hu_lt
        have hstep : ‖whitneyStep f s - whitneyStep f 0‖ ≤ ε / 2 := by
          have := hη hs_dist
          rw [Real.dist_eq] at this
          simpa [Real.norm_eq_abs] using this.le
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * s)]
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
      have hle := intervalIntegral.norm_integral_le_of_norm_le hu_nonneg
        (Filter.Eventually.of_forall hpt) hbound_int
      rw [intervalIntegral.integral_mul_const, integral_two_mul, hu_sq] at hle
      linarith
    have hquot : ‖y - 0‖⁻¹ * ‖f (Real.sqrt y) - f (Real.sqrt 0) - (y - 0) • whitneyStep f 0‖ ≤ ε / 2 := by
      simp only [sub_zero, Real.sqrt_zero, smul_eq_mul, Real.norm_of_nonneg hy0]
      rw [inv_mul_le_iff₀ hy_pos]
      simpa [u, mul_comm] using hnorm_le
    have hnonneg : 0 ≤ ‖y - 0‖⁻¹ * ‖f (Real.sqrt y) - f (Real.sqrt 0) - (y - 0) • whitneyStep f 0‖ := by
      positivity
    rw [abs_of_nonneg hnonneg]
    linarith

private lemma hasDerivWithinAt_comp_sqrt {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (heven : Function.Even f)
    {y : ℝ} (hy : y ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ => f (Real.sqrt t)) (whitneyStep f (Real.sqrt y)) (Ici 0) y := by
  have hy0 : 0 ≤ y := mem_Ici.mp hy
  by_cases hyz : y = 0
  · subst hyz
    simpa [Real.sqrt_zero] using hasDerivWithinAt_comp_sqrt_zero hf heven
  · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y :=
      Real.hasDerivAt_sqrt hy_pos.ne'
    have hf_at : HasDerivAt f (deriv f (Real.sqrt y)) (Real.sqrt y) :=
      (hf.differentiable (by simp) (Real.sqrt y)).hasDerivAt
    have hcomp := hf_at.comp y hsqrt
    have hval : deriv f (Real.sqrt y) * (1 / (2 * Real.sqrt y)) = whitneyStep f (Real.sqrt y) := by
      rw [deriv_eq_two_mul_whitneyStep hf heven (Real.sqrt y)]
      have hsq_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
      field_simp [hsq_ne]
    rw [hval] at hcomp
    exact hcomp.hasDerivWithinAt

/-- For an even `C^∞` function `f : ℝ → ℝ`, the reduced function
`y ↦ f (Real.sqrt y)` is `C^∞` on the closed half-line `Set.Ici 0`. -/
theorem contDiffOn_comp_sqrt_of_even {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (heven : Function.Even f) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y : ℝ => f (Real.sqrt y)) (Ici 0) := by
  have hind : ∀ (n : ℕ) {u : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) u → Function.Even u →
      ContDiffOn ℝ n (fun y : ℝ => u (Real.sqrt y)) (Ici 0) := by
    intro n
    induction n with
    | zero =>
      intro u hu _
      change ContDiffOn ℝ (0 : WithTop ℕ∞) (fun y : ℝ => u (Real.sqrt y)) (Ici 0)
      rw [contDiffOn_zero]
      exact (hu.continuous.comp Real.continuous_sqrt).continuousOn
    | succ m ih =>
      intro u hu hu_even
      change ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (fun y : ℝ => u (Real.sqrt y)) (Ici 0)
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun y hy => (hasDerivWithinAt_comp_sqrt hu hu_even hy).differentiableWithinAt, fun h => by simp at h, ?_⟩
      have hih := ih (contDiff_whitneyStep hu) (even_whitneyStep hu hu_even)
      refine hih.congr fun y hy => ?_
      exact (hasDerivWithinAt_comp_sqrt hu hu_even hy).derivWithin (uniqueDiffOn_Ici 0 y hy)
  rw [contDiffOn_infty]
  exact fun n => hind n hf heven

/-! ### Whitney's Smooth Even-Function Theorem and Odd-Function Corollary -/

/-- **Whitney's Smooth Even-Function Theorem** (H. Whitney, *Differentiable
even functions*, Duke Math. J. 10 (1943), 159–160): every even `C^∞` function
`f : ℝ → ℝ` can be written as `f x = g (x ^ 2)` for a globally `C^∞` function
`g : ℝ → ℝ`. -/
theorem exists_contDiff_comp_sq_of_even {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (heven : Function.Even f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x : ℝ, f x = g (x ^ 2) := by
  obtain ⟨g, hg, hg_eq⟩ := exists_contDiff_eqOn_Ici (contDiffOn_comp_sqrt_of_even hf heven)
  refine ⟨g, hg, fun x => ?_⟩
  have hx2 : x ^ 2 ∈ Ici (0 : ℝ) := sq_nonneg x
  have h : g (x ^ 2) = f (Real.sqrt (x ^ 2)) := hg_eq hx2
  rw [Real.sqrt_sq_eq_abs] at h
  rw [h]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, heven x]

/-- Uniqueness on `Set.Ici 0` in Whitney's even-function representation:
any two functions `g₁, g₂` with `∀ x, g₁ (x ^ 2) = g₂ (x ^ 2)` agree on `[0, ∞)`. -/
theorem eqOn_Ici_of_comp_sq_eq {g₁ g₂ : ℝ → ℝ}
    (h : ∀ x : ℝ, g₁ (x ^ 2) = g₂ (x ^ 2)) :
    Set.EqOn g₁ g₂ (Ici 0) := by
  intro y hy
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (mem_Ici.mp hy)
  simpa [hsq] using h (Real.sqrt y)

/-- **Smooth Odd-Function Corollary**: every odd `C^∞` function `f : ℝ → ℝ`
can be written as `f x = x * h (x ^ 2)` for a globally `C^∞` function
`h : ℝ → ℝ`. -/
theorem exists_contDiff_mul_comp_sq_of_odd {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hodd : Function.Odd f) :
    ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ x : ℝ, f x = x * h (x ^ 2) := by
  have hf0 : f 0 = 0 := odd_apply_zero hodd
  let q : ℝ → ℝ := hadamardQuotient f 0
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_hadamardQuotient hf 0
  have hq_spec : ∀ x : ℝ, f x = x * q x := fun x => by
    have h := hadamardQuotient_spec hf 0 x
    rw [hf0, zero_add, sub_zero] at h
    exact h
  have hq_even : Function.Even q := by
    have hd_even : Function.Even (deriv f) := even_deriv_of_odd (hf.differentiable (by simp)) hodd
    intro x
    unfold q hadamardQuotient
    refine intervalIntegral.integral_congr fun t _ => ?_
    have harg : (0 : ℝ) + t * (-x - 0) = -(0 + t * (x - 0)) := by ring
    rw [harg, hd_even]
  obtain ⟨h, hh, hh_eq⟩ := exists_contDiff_comp_sq_of_even hq_smooth hq_even
  refine ⟨h, hh, fun x => ?_⟩
  rw [hq_spec x, hh_eq x]

/-- Uniqueness on `Set.Ici 0` for the smooth odd-function representation
among continuous functions. -/
theorem eqOn_Ici_of_mul_comp_sq_eq {h₁ h₂ : ℝ → ℝ}
    (hh₁ : ContinuousAt h₁ 0) (hh₂ : ContinuousAt h₂ 0)
    (h : ∀ x : ℝ, x * h₁ (x ^ 2) = x * h₂ (x ^ 2)) :
    Set.EqOn h₁ h₂ (Ici 0) := by
  have hpos : ∀ y : ℝ, 0 < y → h₁ y = h₂ y := by
    intro y hy
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
    have hne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hmul := h (Real.sqrt y)
    rw [hsq] at hmul
    exact mul_left_cancel₀ hne hmul
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    have hev : h₁ =ᶠ[𝓝[>] (0 : ℝ)] h₂ := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hpos z hz
    exact tendsto_nhds_unique
      (hh₁.continuousWithinAt.tendsto.congr' hev)
      hh₂.continuousWithinAt.tendsto
  · exact hpos y (lt_of_le_of_ne (mem_Ici.mp hy) (Ne.symm hy0))

end TruthMines.Core.Analysis.SmoothDivision
