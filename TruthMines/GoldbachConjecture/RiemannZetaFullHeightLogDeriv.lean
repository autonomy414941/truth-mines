/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.ExceptionalMarginAndErrorBudget
public import TruthMines.GoldbachConjecture.CesaroAPBridgeAndPrimePowerRemoval
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.Floor

/-!
# Page's Non-Real & Two-Character Zero Repulsion, Full-Height Riemann Zeta Strip Bounds, and Uniform Non-Exceptional `L'/L` Control

This twentieth module of the `GoldbachConjecture` flagship campaign closes the real-axis /
quadratic-character gap in the critical-strip logarithmic-derivative bounds of
`LogarithmicDerivativeAndExplicitFormula.lean`, establishing full-height (`∀ s.im ∈ ℝ`)
polynomial-logarithmic bounds both for the pole-subtracted Riemann zeta logarithmic derivative
`-ζ'(s)/ζ(s) - (s - 1)⁻¹` ($q = 1$) and for `-L'(s, χ)/L(s, χ)` across **every** non-exceptional
nontrivial character $\chi \pmod{q}$ ($1 \le q \le Q_*$):

1. **Entire Two-Zero Repulsion Lemma (`two_zeros_repulsion_on_ball`, `dslope_zero_of_mul_zeros`)**:
   - Uses iterated `dslope` and the Maximum Modulus Principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`)
     to prove that any entire `G : ℂ → ℂ` bounded by `M` on `closedBall s₀ R` with two zeros
     (distinct or repeated) `ρ₁, ρ₂ ∈ closedBall s₀ (R / 4)` satisfies
     `‖G s₀‖ ≤ ‖s₀ - ρ₁‖ * ‖s₀ - ρ₂‖ * (8 * M / R ^ 2)`.
2. **Full-Height Zero-Free Strip & Pole-Subtracted `-ζ'/ζ` Bound for `riemannZeta`**:
   - Proves the fractional-part Mellin continuation
     `riemannZeta₁ s = s * (1 + (1 - s) * zetaFracRemainder 1 s)` on `0 < s.re`, the telescoping
     Euler–Maclaurin formula for `riemannZeta s` at arbitrary cutoff `U ≥ 1`, local non-vanishing
     and `-ζ'(s)/ζ(s) - (s - 1)⁻¹ = -ζ₁'(s)/ζ₁(s)` control on `‖s - 1‖ ≤ 1 / 6`, and the $3$–$4$–$1$
     zero-free strip + Landau Borel–Carathéodory bound for `|s.im| ≥ 1 / 24`, combining them into
     `riemannZeta_ne_zero_of_polylog_strip` and
     `norm_neg_logDeriv_riemannZeta_sub_pole_le_polylog_of_strip` across **all** `s.im ∈ ℝ`.
3. **Page's Theorem & Uniform Non-Exceptional `L'/L` Strip Bound Across `1 ≤ q ≤ Q_*`**:
   - Combines conjugate symmetry `LFunction_conj_of_quadratic` with `two_zeros_repulsion_on_ball`
     on `riemannZeta₁ * LFunction χ` and $3$–$4$–$1$ to prove
     `LFunction_ne_zero_of_polylog_strip_quadratic_nonreal` (**every** zero of a quadratic
     `L(s, χ)` in the strip `1 - 10⁻²² / ℒ¹¹ ≤ s.re` is strictly real).
   - Applies `two_zeros_repulsion_on_ball` to the four-factor entire product
     `riemannZeta₁ * L(·, χ₁) * L(·, χ₂) * L(·, χ̃₁ χ̃₂)` to prove Landau's two-character real-zero
     repulsion (`landau_two_quadratic_real_zero_repulsion`) and packages Page's theorem across all
     moduli `1 ≤ q ≤ Q_*` (`exists_exceptionalCharacter_uniform_logDeriv_strip`).
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology

/-! ## 1. Entire Two-Zero Repulsion via Iterated `dslope` & Maximum Modulus -/

/-- If `G : ℂ → ℂ` is entire, then `dslope G ρ` is also entire for every `ρ : ℂ`. -/
theorem differentiable_dslope_of_differentiable {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) (ρ : ℂ) :
    Differentiable ℂ (dslope G ρ) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hG.differentiableOn

/-- If `A` and `B` are entire with `A ρ₁ = 0` and `B ρ₂ = 0`, then `G z = A z * B z` vanishes at
`ρ₁` and satisfies `dslope G ρ₁ ρ₂ = 0` whether `ρ₁ ≠ ρ₂` (distinct zeros) or `ρ₁ = ρ₂`
(double zero). -/
theorem dslope_zero_of_mul_zeros {A B : ℂ → ℂ}
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B)
    {ρ₁ ρ₂ : ℂ} (hA0 : A ρ₁ = 0) (hB0 : B ρ₂ = 0) :
    (fun z => A z * B z) ρ₁ = 0 ∧ dslope (fun z => A z * B z) ρ₁ ρ₂ = 0 := by
  refine ⟨by simp [hA0], ?_⟩
  by_cases hne : ρ₂ = ρ₁
  · subst hne
    rw [dslope_same]
    have hd : deriv (fun z => A z * B z) ρ₂ = deriv A ρ₂ * B ρ₂ + A ρ₂ * deriv B ρ₂ :=
      deriv_fun_mul (hA ρ₂) (hB ρ₂)
    rw [hd, hA0, hB0]
    ring
  · rw [dslope_of_ne _ hne, slope_def_field]
    simp [hA0, hB0]

/-- **Holomorphic Two-Zero Repulsion on Disks**:
if `G : ℂ → ℂ` is entire with `‖G z‖ ≤ M` on `closedBall s₀ R` (`0 < R`, `0 ≤ M`), and
`ρ₁, ρ₂ ∈ closedBall s₀ (R / 4)` satisfy `G ρ₁ = 0` and `dslope G ρ₁ ρ₂ = 0`, then
`‖G s₀‖ ≤ ‖s₀ - ρ₁‖ * ‖s₀ - ρ₂‖ * (8 * M / R ^ 2)`. -/
theorem two_zeros_repulsion_on_ball {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    {s₀ ρ₁ ρ₂ : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ closedBall s₀ R, ‖G z‖ ≤ M)
    (hρ₁ : ρ₁ ∈ closedBall s₀ (R / 4)) (hρ₂ : ρ₂ ∈ closedBall s₀ (R / 4))
    (h0₁ : G ρ₁ = 0) (h0₂ : dslope G ρ₁ ρ₂ = 0) :
    ‖G s₀‖ ≤ ‖s₀ - ρ₁‖ * ‖s₀ - ρ₂‖ * (8 * M / R ^ 2) := by
  let g₁ : ℂ → ℂ := dslope G ρ₁
  have hg₁_diff : Differentiable ℂ g₁ := differentiable_dslope_of_differentiable hG ρ₁
  let g₂ : ℂ → ℂ := dslope g₁ ρ₂
  have hg₂_diff : Differentiable ℂ g₂ := differentiable_dslope_of_differentiable hg₁_diff ρ₂
  have hρ₁_dist : ‖ρ₁ - s₀‖ ≤ R / 4 := by simpa [mem_closedBall, dist_eq_norm] using hρ₁
  have hρ₂_dist : ‖ρ₂ - s₀‖ ≤ R / 4 := by simpa [mem_closedBall, dist_eq_norm] using hρ₂
  -- Step 1: Bound `g₁` by `2 * M / R` on `closedBall s₀ ((3 / 4) * R)`.
  have hR34 : 0 < (3 / 4 : ℝ) * R := by positivity
  have hg₁_ball : ∀ z ∈ closedBall s₀ ((3 / 4 : ℝ) * R), ‖g₁ z‖ ≤ 2 * M / R := by
    have hcl : closure (ball s₀ ((3 / 4 : ℝ) * R)) = closedBall s₀ ((3 / 4 : ℝ) * R) :=
      closure_ball s₀ hR34.ne'
    intro w hw
    rw [← hcl] at hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg₁_diff.differentiableOn.diffContOnCl (fun z hz => ?_) hw
    rw [frontier_ball s₀ hR34.ne', mem_sphere, dist_eq_norm] at hz
    have hz_in_R : z ∈ closedBall s₀ R := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hz_sub_ρ₁ : R / 2 ≤ ‖z - ρ₁‖ := by
      have htri : ‖z - s₀‖ ≤ ‖z - ρ₁‖ + ‖ρ₁ - s₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - ρ₁) (ρ₁ - s₀)
      linarith
    have hz_ne : z ≠ ρ₁ := by
      intro heq; subst heq; simp at hz_sub_ρ₁; linarith
    have hg₁_eq : g₁ z = G z / (z - ρ₁) := by
      dsimp [g₁]; rw [dslope_of_ne _ hz_ne, slope_def_field, h0₁, sub_zero]
    rw [hg₁_eq, norm_div]
    calc
      ‖G z‖ / ‖z - ρ₁‖
          ≤ M / (R / 2) := div_le_div₀ hM (hbound z hz_in_R) (by positivity) hz_sub_ρ₁
      _ = 2 * M / R := by field_simp [hR.ne']
  -- Step 2: Bound `g₂` by `8 * M / R ^ 2` on `closedBall s₀ ((1 / 2) * R)`.
  have hR12 : 0 < (1 / 2 : ℝ) * R := by positivity
  have hg₂_ball : ∀ z ∈ closedBall s₀ ((1 / 2 : ℝ) * R), ‖g₂ z‖ ≤ 8 * M / R ^ 2 := by
    have hcl : closure (ball s₀ ((1 / 2 : ℝ) * R)) = closedBall s₀ ((1 / 2 : ℝ) * R) :=
      closure_ball s₀ hR12.ne'
    intro w hw
    rw [← hcl] at hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg₂_diff.differentiableOn.diffContOnCl (fun z hz => ?_) hw
    rw [frontier_ball s₀ hR12.ne', mem_sphere, dist_eq_norm] at hz
    have hz_in_34 : z ∈ closedBall s₀ ((3 / 4 : ℝ) * R) := by
      rw [mem_closedBall, dist_eq_norm]; linarith
    have hz_sub_ρ₂ : R / 4 ≤ ‖z - ρ₂‖ := by
      have htri : ‖z - s₀‖ ≤ ‖z - ρ₂‖ + ‖ρ₂ - s₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - ρ₂) (ρ₂ - s₀)
      linarith
    have hz_ne : z ≠ ρ₂ := by
      intro heq; subst heq; simp at hz_sub_ρ₂; linarith
    have hg₂_eq : g₂ z = g₁ z / (z - ρ₂) := by
      have hg₁_ρ₂ : g₁ ρ₂ = 0 := h0₂
      dsimp [g₂]; rw [dslope_of_ne _ hz_ne, slope_def_field, hg₁_ρ₂, sub_zero]
    rw [hg₂_eq, norm_div]
    calc
      ‖g₁ z‖ / ‖z - ρ₂‖
          ≤ (2 * M / R) / (R / 4) :=
            div_le_div₀ (by positivity) (hg₁_ball z hz_in_34) (by positivity) hz_sub_ρ₂
      _ = 8 * M / R ^ 2 := by field_simp [hR.ne']; ring
  -- Step 3: Reconstruct `G s₀ = (s₀ - ρ₁) * ((s₀ - ρ₂) * g₂ s₀)`.
  have hrec₁ : G s₀ = (s₀ - ρ₁) * g₁ s₀ := by
    simpa [smul_eq_mul, g₁] using (sub_smul_dslope_of_zero h0₁ s₀).symm
  have hrec₂ : g₁ s₀ = (s₀ - ρ₂) * g₂ s₀ := by
    simpa [smul_eq_mul, g₂] using (sub_smul_dslope_of_zero h0₂ s₀).symm
  rw [hrec₁, hrec₂, norm_mul, norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg₂_ball s₀ (mem_closedBall_self hR12.le)) (by positivity)

/-! ## 2. Fractional-Part Continuation & Full-Height Critical-Strip Bounds for `riemannZeta` -/

/-- Fractional-part Mellin tail `∫_{U}^{∞} {t} t^{-s - 1} dt` (`U ≥ 1`), analytic across `0 < s.re`. -/
def zetaFracRemainder (U : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (U : ℝ), (t : ℂ) ^ (-s - 1) * ((t : ℂ) - (Nat.floor t : ℂ))

private lemma zetaFracRemainder_regularity_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((t : ℂ) - (Nat.floor t : ℂ))) (Set.Ioi 1) ∧
      DifferentiableAt ℂ (zetaFracRemainder 1) s := by
  let f : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator (fun t => (t : ℂ) - (Nat.floor t : ℂ))
  have hbound : ∀ t : ℝ, ‖f t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · have h0 : 0 ≤ t - (Nat.floor t : ℝ) :=
        sub_nonneg.mpr (Nat.floor_le (zero_le_one.trans ht.le))
      dsimp [f]
      rw [Set.indicator_of_mem ht, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_of_nonneg h0]
      linarith [Nat.lt_floor_add_one t]
    · simp [f, ht]
  have hloc : LocallyIntegrableOn f (Set.Ioi 0) volume := by
    have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
    exact ((locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using hbound t)).locallyIntegrableOn _
  have htop : f =O[atTop] fun t => t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => by simpa using hbound t)
  obtain ⟨b, hb⟩ := exists_lt (-s).re
  have hbot : f =O[𝓝[>] 0] fun t => t ^ (-b) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with t ht
    simp [f, ht.not_gt]
  have hi : ∀ z : ℂ, (fun t : ℝ => (t : ℂ) ^ (-z - 1) • f t) =
      (Set.Ioi (1 : ℝ)).indicator (fun t => (t : ℂ) ^ (-z - 1) * ((t : ℂ) - (Nat.floor t : ℂ))) := by
    intro z; funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;> simp [f, ht]
  constructor
  · have hm := mellinConvergent_of_isBigO_rpow hloc htop (by simpa) hbot hb
    rw [MellinConvergent, hi, integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet] at hm
    simpa using hm
  · have heq : zetaFracRemainder 1 = fun z => mellin f (-z) := by
      funext z
      rw [mellin, hi, setIntegral_indicator measurableSet_Ioi]
      simp [zetaFracRemainder]
    rw [heq]
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop
      (by simpa) hbot hb).comp s differentiableAt_id.neg

private lemma integrableOn_zetaFracIntegrand {U : ℕ} (hU : 1 ≤ U) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((t : ℂ) - (Nat.floor t : ℂ)))
      (Set.Ioi (U : ℝ)) :=
  (zetaFracRemainder_regularity_one hs).1.mono_set
    (Set.Ioi_subset_Ioi (Nat.one_le_cast.mpr hU))

/-- Exact fractional-part Mellin representation of the entire pole-removed zeta function
`riemannZeta₁ s = s * (1 + (1 - s) * zetaFracRemainder 1 s)` across `0 < s.re`. -/
theorem riemannZeta₁_eq_fracRemainder_one {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * zetaFracRemainder 1 s) := by
  have hright : ∀ {z : ℂ}, 1 < z.re →
      riemannZeta₁ z = z * (1 + (1 - z) * zetaFracRemainder 1 z) := by
    intro z hz
    have h : (-z).re < -1 := by simpa using hz
    have hsum : riemannZeta z =
        z * ∫ t in Set.Ioi (1 : ℝ),
          ((t : ℂ) ^ (-z) - (t : ℂ) ^ (-z - 1) * ((t : ℂ) - (Nat.floor t : ℂ))) := by
      rw [← LSeries_one_eq_riemannZeta hz, LSeries_eq_mul_integral' 1 zero_le_one hz]
      · refine congrArg (z * ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
        have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        have ht'' : (t : ℂ) ^ (-z) = (t : ℂ) ^ (-z - 1) * (t : ℂ) := by
          rw [Complex.cpow_sub _ _ ht', Complex.cpow_one, div_mul_cancel₀ _ ht']
        have hexp_z : -(z + 1) = -z - 1 := by ring
        rw [hexp_z, ht'', mul_sub, sub_sub_cancel]
        have hsum1 : ∑ k ∈ Icc 1 (Nat.floor t), (1 : ℕ → ℂ) k = (Nat.floor t : ℂ) := by
          simp
        rw [hsum1, mul_comm]
      · simpa using Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    rw [MeasureTheory.integral_sub (integrableOn_Ioi_cpow_of_lt h zero_lt_one)
      (zetaFracRemainder_regularity_one (zero_lt_one.trans hz)).1,
      integral_Ioi_cpow_of_lt h zero_lt_one, Complex.ofReal_one, Complex.one_cpow,
      show -z + 1 = -(z - 1) by ring, neg_div_neg_eq,
      riemannZeta_eq_inv_sub_mul hz1, inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hz1)] at hsum
    rw [hsum]; unfold zetaFracRemainder; push_cast
    field_simp [sub_ne_zero.mpr hz1]
    ring
  have ha : AnalyticOnNhd ℂ (fun z => z * (1 + (1 - z) * zetaFracRemainder 1 z))
      {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    have hd := (zetaFracRemainder_regularity_one hz).2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  have hev : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
    Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => differentiable_riemannZeta₁.analyticAt z) ha
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num)
    (hev.mono fun _ hz => hright hz) hs

/-- Explicit decay bound `‖zetaFracRemainder U s‖ ≤ (U : ℝ) ^ (-s.re) / s.re` for `1 ≤ U` and
`0 < s.re`. -/
theorem norm_zetaFracRemainder_le {U : ℕ} (hU : 1 ≤ U) {s : ℂ} (hs : 0 < s.re) :
    ‖zetaFracRemainder U s‖ ≤ (U : ℝ) ^ (-s.re) / s.re := by
  have hUR_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_rpow : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Set.Ioi (U : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hUR_pos
  have hdom : ∀ t ∈ Set.Ioi (U : ℝ),
      ‖(t : ℂ) ^ (-s - 1) * ((t : ℂ) - (Nat.floor t : ℂ))‖ ≤ t ^ (-s.re - 1) := by
    intro t ht
    have ht_pos : 0 < t := hUR_pos.trans ht
    have hfrac_nn : 0 ≤ t - (Nat.floor t : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le ht_pos.le)
    have hfrac_le : t - (Nat.floor t : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
      show (-s - 1).re = -s.re - 1 by simp,
      ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hfrac_nn]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) hfrac_le
  calc
    ‖zetaFracRemainder U s‖
        ≤ ∫ t in Set.Ioi (U : ℝ), t ^ (-s.re - 1) := by
          unfold zetaFracRemainder
          refine MeasureTheory.norm_integral_le_of_norm_le hint_rpow ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hdom t ht
    _ = (U : ℝ) ^ (-s.re) / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) hUR_pos]
          have hexp : -s.re - 1 + 1 = -s.re := by ring
          rw [hexp]; ring

/-- Local bounds on `riemannZeta₁` across `(1 / 2 : ℝ) ≤ s.re`:
`‖riemannZeta₁ s‖ ≤ ‖s‖ * (1 + 2 * ‖1 - s‖)`, and on `closedBall 1 (1 / 6)`,
`4 / 9 ≤ ‖riemannZeta₁ s‖` and `‖riemannZeta₁ s‖ ≤ 14 / 9`. -/
theorem riemannZeta₁_bounds_near_one {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ ‖s‖ * (1 + 2 * ‖1 - s‖) := by
  have hs_pos : 0 < s.re := by linarith
  rw [riemannZeta₁_eq_fracRemainder_one hs_pos, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hrem : ‖zetaFracRemainder 1 s‖ ≤ 2 := by
    have h1 := norm_zetaFracRemainder_le (U := 1) le_rfl hs_pos
    rw [Nat.cast_one, Real.one_rpow] at h1
    exact h1.trans ((one_div_le_one_div hs_pos (by norm_num)).mpr hs |>.trans_eq (by norm_num))
  calc
    ‖1 + (1 - s) * zetaFracRemainder 1 s‖
        ≤ ‖(1 : ℂ)‖ + ‖(1 - s) * zetaFracRemainder 1 s‖ := norm_add_le _ _
    _ = 1 + ‖1 - s‖ * ‖zetaFracRemainder 1 s‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + ‖1 - s‖ * 2 := by linarith [mul_le_mul_of_nonneg_left hrem (norm_nonneg (1 - s))]
    _ = 1 + 2 * ‖1 - s‖ := by ring

/-- On `closedBall 1 (1 / 6)`, `4 / 9 ≤ ‖riemannZeta₁ s‖` (in particular `riemannZeta₁ s ≠ 0`, and
`riemannZeta s ≠ 0` whenever `s ≠ 1`) and `‖riemannZeta₁ s‖ ≤ 14 / 9`. -/
theorem riemannZeta₁_lower_upper_on_ball {s : ℂ} (hs : s ∈ closedBall (1 : ℂ) (1 / 6)) :
    (4 / 9 : ℝ) ≤ ‖riemannZeta₁ s‖ ∧ ‖riemannZeta₁ s‖ ≤ 14 / 9 := by
  rw [mem_closedBall, dist_eq_norm] at hs
  have hs_re : (1 / 2 : ℝ) ≤ s.re := by
    have h1 : |s.re - 1| ≤ ‖s - 1‖ := by simpa using Complex.abs_re_le_norm (s - 1)
    linarith [(abs_le.mp (h1.trans hs)).1]
  have hs_pos : 0 < s.re := by linarith
  have hs_norm : ‖s‖ ≤ 7 / 6 := by
    have h1 : ‖s‖ ≤ ‖(1 : ℂ)‖ + ‖s - 1‖ := by
      simpa only [add_sub_cancel] using norm_add_le (1 : ℂ) (s - 1)
    rw [norm_one] at h1; linarith
  have hrem : ‖zetaFracRemainder 1 s‖ ≤ 2 := by
    have h1 := norm_zetaFracRemainder_le (U := 1) le_rfl hs_pos
    rw [Nat.cast_one, Real.one_rpow] at h1
    exact h1.trans ((one_div_le_one_div hs_pos (by norm_num)).mpr hs_re |>.trans_eq (by norm_num))
  have hdiff_eq : riemannZeta₁ s - 1 = (s - 1) * (1 - s * zetaFracRemainder 1 s) := by
    rw [riemannZeta₁_eq_fracRemainder_one hs_pos]; ring
  have hdiff_le : ‖riemannZeta₁ s - 1‖ ≤ 5 / 9 := by
    rw [hdiff_eq, norm_mul]
    have h2 : ‖1 - s * zetaFracRemainder 1 s‖ ≤ 10 / 3 := by
      calc
        ‖1 - s * zetaFracRemainder 1 s‖
            ≤ ‖(1 : ℂ)‖ + ‖s‖ * ‖zetaFracRemainder 1 s‖ := by
              rw [← norm_mul]; exact norm_sub_le _ _
        _ ≤ 1 + (7 / 6) * 2 := by
              rw [norm_one]; linarith [mul_le_mul hs_norm hrem (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 7 / 6)]
        _ = 10 / 3 := by norm_num
    calc
      ‖s - 1‖ * ‖1 - s * zetaFracRemainder 1 s‖
          ≤ (1 / 6) * (10 / 3) := mul_le_mul hs h2 (norm_nonneg _) (by norm_num)
      _ = 5 / 9 := by norm_num
  constructor
  · have htri : ‖(1 : ℂ)‖ ≤ ‖riemannZeta₁ s‖ + ‖1 - riemannZeta₁ s‖ := by
      simpa only [add_sub_cancel] using norm_add_le (riemannZeta₁ s) (1 - riemannZeta₁ s)
    rw [norm_one, norm_sub_rev] at htri; linarith
  · have htri : ‖riemannZeta₁ s‖ ≤ ‖(1 : ℂ)‖ + ‖riemannZeta₁ s - 1‖ := by
      simpa only [add_sub_cancel] using norm_add_le (1 : ℂ) (riemannZeta₁ s - 1)
    rw [norm_one] at htri; linarith

/-- Local pole-subtracted logarithmic-derivative bound on `closedBall 1 (1 / 12)` (`s ≠ 1`):
`‖(-deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤ 42`. -/
theorem norm_neg_logDeriv_riemannZeta_sub_pole_le_near_one {s : ℂ}
    (hs : s ∈ closedBall (1 : ℂ) (1 / 12)) (hne : s ≠ 1) :
    ‖(-deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤ 42 := by
  have hs6 : s ∈ closedBall (1 : ℂ) (1 / 6) :=
    closedBall_subset_closedBall (by norm_num) hs
  have hlo := (riemannZeta₁_lower_upper_on_ball hs6).1
  have hz1_ne : riemannZeta₁ s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hlo; norm_num at hlo
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hid : (-deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹ =
      -(deriv riemannZeta₁ s / riemannZeta₁ s) := by
    rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hne, riemannZeta_eq_inv_sub_mul hne]
    field_simp [hsub_ne, hz1_ne]
    ring
  rw [hid, norm_neg, norm_div]
  have hd_le : ‖deriv riemannZeta₁ s‖ ≤ (14 / 9 : ℝ) / (1 / 12 : ℝ) := by
    refine norm_deriv_le_of_closedBall_bound (by norm_num : (0 : ℝ) < 1 / 12)
      differentiable_riemannZeta₁.differentiableOn fun u hu => ?_
    have hu6 : u ∈ closedBall (1 : ℂ) (1 / 6) := by
      rw [mem_sphere, dist_eq_norm] at hu
      rw [mem_closedBall, dist_eq_norm] at hs ⊢
      have htri : ‖u - 1‖ ≤ ‖u - s‖ + ‖s - 1‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (u - s) (s - 1)
      linarith
    exact (riemannZeta₁_lower_upper_on_ball hu6).2
  calc
    ‖deriv riemannZeta₁ s‖ / ‖riemannZeta₁ s‖
        ≤ ((14 / 9 : ℝ) / (1 / 12 : ℝ)) / (4 / 9 : ℝ) :=
          div_le_div₀ (by norm_num) hd_le (by norm_num) hlo
    _ = 42 := by norm_num

/-- **Euler–Maclaurin Telescoping Representation of `riemannZeta s` Across `0 < s.re`, `s ≠ 1`**:
for every `U ≥ 1` and every `s : ℂ` with `0 < s.re` and `s ≠ 1`,
`riemannZeta s = (∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)) + (U : ℂ) ^ (1 - s) / (s - 1) -
  s * zetaFracRemainder U s`. -/
theorem riemannZeta_eq_sum_Icc_add_pole_sub_tail {U : ℕ} (hU : 1 ≤ U)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)) + (U : ℂ) ^ (1 - s) / (s - 1) -
        s * zetaFracRemainder U s := by
  have hs0 : s ≠ 0 := by intro h0; subst h0; simp at hs
  have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hU
  induction k with
  | zero =>
    have hsum1 : ∑ n ∈ Icc (1 : ℕ) (1 + 0), (n : ℂ) ^ (-s) = 1 := by simp
    rw [hsum1, Nat.add_zero, Nat.cast_one, Complex.one_cpow,
      riemannZeta_eq_inv_sub_mul hs1, riemannZeta₁_eq_fracRemainder_one hs]
    field_simp [hsub1]
    ring
  | succ k ih =>
    have hk1 : 1 ≤ 1 + k := by omega
    rw [ih hk1]
    set m : ℕ := 1 + k
    have hm1 : 1 ≤ m := hk1
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1R_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1C_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    -- Split `zetaFracRemainder m s = ∫_{Ioc m (m+1)} + zetaFracRemainder (m + 1) s`.
    have hunion : Set.Ioi (m : ℝ) =
        Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) ∪ Set.Ioi ((m + 1 : ℕ) : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (Nat.cast_le.mpr (Nat.le_succ m))).symm
    have hrem_split :
        zetaFracRemainder m s =
          (∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
            (t : ℂ) ^ (-s - 1) * ((t : ℂ) - (Nat.floor t : ℂ))) +
          zetaFracRemainder (m + 1) s := by
      unfold zetaFracRemainder
      conv_lhs => rw [hunion]
      exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_zetaFracIntegrand hm1 hs).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_zetaFracIntegrand (by omega) hs)
    -- Evaluate `∫_{Ioc m (m+1)}` via `Ioo_ae_eq_Ioc` and `integral_cpow`.
    have hstep_int :
        ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
            (t : ℂ) ^ (-s - 1) * ((t : ℂ) - (Nat.floor t : ℂ)) =
          ((((m + 1 : ℕ) : ℂ) ^ (1 - s) - (m : ℂ) ^ (1 - s)) / (1 - s)) -
            (m : ℂ) * ((((m + 1 : ℕ) : ℂ) ^ (-s) - (m : ℂ) ^ (-s)) / (-s)) := by
      have hae :
          ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
              (t : ℂ) ^ (-s - 1) * ((t : ℂ) - (Nat.floor t : ℂ)) =
            ∫ t in Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
              ((t : ℂ) ^ (-s) - (m : ℂ) * (t : ℂ) ^ (-s - 1)) := by
        rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rcases ht with ⟨htm_gt, htm_lt⟩
        have hfl : Nat.floor t = m :=
          Nat.floor_eq_iff (hmR_pos.trans htm_gt).le |>.mpr
            ⟨htm_gt.le, by simpa [Nat.cast_add, Nat.cast_one] using htm_lt⟩
        have htC_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hmR_pos.trans htm_gt).ne'
        have hpow : (t : ℂ) ^ (-s - 1) * (t : ℂ) = (t : ℂ) ^ (-s) := by
          rw [Complex.cpow_sub _ _ htC_ne, Complex.cpow_one, div_mul_cancel₀ _ htC_ne]
        rw [hfl, mul_sub, hpow, mul_comm ((t : ℂ) ^ (-s - 1)) (m : ℂ)]
      rw [hae, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (Nat.cast_le.mpr (Nat.le_succ m))]
      have h0_not : (0 : ℝ) ∉ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
        rw [Set.uIcc_of_le (Nat.cast_le.mpr (Nat.le_succ m))]
        intro h0; linarith [h0.1]
      have hns_ne : (-s : ℂ) ≠ -1 := fun h => hs1 (neg_inj.mp h)
      have hns1_ne : (-s - 1 : ℂ) ≠ -1 := by
        intro h; apply hs0
        have : -s = 0 := by linear_combination h
        exact neg_eq_zero.mp this
      have hcont_cpow : ∀ w : ℂ, ContinuousOn (fun t : ℝ => (t : ℂ) ^ w)
          (Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        intro w t ht
        rw [Set.uIcc_of_le (Nat.cast_le.mpr (Nat.le_succ m))] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hmR_pos ht.1
        exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
          (Or.inl (by simp [ht_pos]))).continuousWithinAt
      have hint1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s)) volume
          (m : ℝ) ((m + 1 : ℕ) : ℝ) := (hcont_cpow (-s)).intervalIntegrable
      have hint2 : IntervalIntegrable (fun t : ℝ => (m : ℂ) * (t : ℂ) ^ (-s - 1)) volume
          (m : ℝ) ((m + 1 : ℕ) : ℝ) := ((hcont_cpow (-s - 1)).const_mul (m : ℂ)).intervalIntegrable
      rw [intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul,
        integral_cpow (Or.inr ⟨hns_ne, h0_not⟩),
        integral_cpow (Or.inr ⟨hns1_ne, h0_not⟩)]
      simp only [Complex.ofReal_natCast]
      have he1 : -s + 1 = 1 - s := by ring
      have he2 : -s - 1 + 1 = -s := by ring
      rw [he1, he2]
    have hsum_succ :
        ∑ n ∈ Icc 1 (m + 1), (n : ℂ) ^ (-s) =
          (∑ n ∈ Icc 1 m, (n : ℂ) ^ (-s)) + ((m + 1 : ℕ) : ℂ) ^ (-s) := by
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext n; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp [mem_Icc]), add_comm]
    have hgoal_m : 1 + (k + 1) = m + 1 := by dsimp [m]; omega
    rw [hgoal_m, hsum_succ, hrem_split, hstep_int]
    set A : ℂ := ((m + 1 : ℕ) : ℂ) ^ (-s)
    set B : ℂ := (m : ℂ) ^ (-s)
    have hA1 : ((m + 1 : ℕ) : ℂ) ^ (1 - s) = ((m + 1 : ℕ) : ℂ) * A := by
      dsimp [A]; rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hm1C_ne,
        Complex.cpow_one]
    have hB1 : (m : ℂ) ^ (1 - s) = (m : ℂ) * B := by
      dsimp [B]; rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hmC_ne,
        Complex.cpow_one]
    rw [hA1, hB1]
    have h1s : (1 - s : ℂ) ≠ 0 := fun h => hs1 (sub_eq_zero.mp h).symm
    have hns : (-s : ℂ) ≠ 0 := neg_ne_zero.mpr hs0
    field_simp [hsub1, h1s, hns]
    push_cast
    ring

/-- Critical-strip growth bound on `riemannZeta s` away from `s = 1`:
whenever `(1 / 2 : ℝ) ≤ s.re`, `(1 / 48 : ℝ) ≤ |s.im|`, and
`1 - 1 / (1 + Real.log ((Nat.ceil ‖s‖ + 8 : ℕ) : ℝ)) ≤ s.re`,
`‖riemannZeta s‖ ≤ 150 * (1 + Real.log ((Nat.ceil ‖s‖ + 8 : ℕ) : ℝ))`. -/
theorem norm_riemannZeta_le_of_strip_away_one {s : ℂ}
    (hs_half : (1 / 2 : ℝ) ≤ s.re) (hsim : (1 / 48 : ℝ) ≤ |s.im|)
    (hs_strip :
      let U : ℕ := Nat.ceil ‖s‖ + 8
      1 - 1 / (1 + Real.log (U : ℝ)) ≤ s.re) :
    let U : ℕ := Nat.ceil ‖s‖ + 8
    ‖riemannZeta s‖ ≤ 153 * (1 + Real.log (U : ℝ)) := by
  set U : ℕ := Nat.ceil ‖s‖ + 8
  have hU1 : 1 ≤ U := by dsimp [U]; omega
  have hUR_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUR1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU1
  have hLU_ge1 : 1 ≤ 1 + Real.log (U : ℝ) := by linarith [Real.log_nonneg hUR1]
  have hs_pos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h1; subst h1; simp at hsim; linarith
  rw [riemannZeta_eq_sum_Icc_add_pole_sub_tail hU1 hs_pos hs1]
  -- 1. `n^(-s.re) ≤ exp 1 * n^(-1) ≤ 3 / n` for `1 ≤ n ≤ U` since `1 - s.re ≤ 1 / (1 + log U)`.
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hrpow_le : ∀ n : ℕ, 1 ≤ n → n ≤ U → (n : ℝ) ^ (-s.re) ≤ 3 * (n : ℝ)⁻¹ := by
    intro n hn1 hnU
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hlog_le : Real.log (n : ℝ) ≤ 1 + Real.log (U : ℝ) := by
      have hl := Real.log_le_log hnR_pos (Nat.cast_le.mpr hnU)
      linarith
    have h1_sub : 1 - s.re ≤ 1 / (1 + Real.log (U : ℝ)) := by
      change 1 - 1 / (1 + Real.log (U : ℝ)) ≤ s.re at hs_strip; linarith
    have hprod_le1 : (1 - s.re) * Real.log (n : ℝ) ≤ 1 := by
      by_cases hle : 1 - s.re ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.log_nonneg hnR1)).trans zero_le_one
      · push Not at hle
        calc
          (1 - s.re) * Real.log (n : ℝ)
              ≤ (1 / (1 + Real.log (U : ℝ))) * (1 + Real.log (U : ℝ)) :=
                mul_le_mul h1_sub hlog_le (Real.log_nonneg hnR1) (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
    have hsplit : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnR_pos]
      congr 1; ring
    rw [hsplit]
    have hexp_bound : (n : ℝ) ^ (1 - s.re) ≤ 3 := by
      rw [Real.rpow_def_of_pos hnR_pos, mul_comm]
      exact (Real.exp_le_exp.mpr hprod_le1).trans hexp1_le3
    exact mul_le_mul_of_nonneg_right hexp_bound (inv_nonneg.mpr hnR_pos.le)
  have hsum_le : ‖∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)‖ ≤ 3 * (1 + Real.log (U : ℝ)) := by
    calc
      ‖∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)‖
          ≤ ∑ n ∈ Icc 1 U, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Icc 1 U, 3 * (n : ℝ)⁻¹ := by
            refine sum_le_sum fun n hn => ?_
            rcases mem_Icc.mp hn with ⟨hn1, hnU⟩
            have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR_pos,
              Complex.neg_re]
            exact hrpow_le n hn1 hnU
      _ = 3 * ∑ n ∈ Icc 1 U, (n : ℝ)⁻¹ := by rw [← mul_sum]
      _ ≤ 3 * (1 + Real.log (U : ℝ)) :=
            mul_le_mul_of_nonneg_left (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log U hU1)
              (by norm_num)
  -- 2. Pole term `‖U^(1 - s) / (s - 1)‖ ≤ 3 * 48 = 144`.
  have hpole_le : ‖(U : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 144 := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hUR_pos]
    have hre1 : (1 - s).re = 1 - s.re := by simp
    rw [hre1]
    have hU_1s : (U : ℝ) ^ (1 - s.re) ≤ 3 := by
      have h := hrpow_le U hU1 le_rfl
      have hsplit : (U : ℝ) ^ (-s.re) = (U : ℝ) ^ (1 - s.re) * (U : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (U : ℝ), ← Real.rpow_add hUR_pos]; congr 1; ring
      rw [hsplit] at h
      have hm := mul_le_mul_of_nonneg_right h hUR_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hUR_pos.ne', mul_one,
        mul_assoc, inv_mul_cancel₀ hUR_pos.ne', mul_one] at hm
    have hdenom : (1 / 48 : ℝ) ≤ ‖s - 1‖ :=
      hsim.trans (by simpa using Complex.abs_im_le_norm (s - 1))
    calc
      (U : ℝ) ^ (1 - s.re) / ‖s - 1‖
          ≤ 3 / (1 / 48 : ℝ) := div_le_div₀ (by norm_num) hU_1s (by norm_num) hdenom
      _ = 144 := by norm_num
  -- 3. Tail `‖s * zetaFracRemainder U s‖ ≤ 6`.
  have htail_le : ‖s * zetaFracRemainder U s‖ ≤ 6 := by
    rw [norm_mul]
    have hs_le_U : ‖s‖ ≤ (U : ℝ) := by
      have hc : ‖s‖ ≤ (Nat.ceil ‖s‖ : ℝ) := Nat.le_ceil ‖s‖
      dsimp [U]; push_cast; linarith
    have hrem := norm_zetaFracRemainder_le hU1 hs_pos
    have hU_neg : (U : ℝ) ^ (-s.re) ≤ 3 * (U : ℝ)⁻¹ := hrpow_le U hU1 le_rfl
    calc
      ‖s‖ * ‖zetaFracRemainder U s‖
          ≤ (U : ℝ) * ((U : ℝ) ^ (-s.re) / s.re) :=
            mul_le_mul hs_le_U hrem (norm_nonneg _) hUR_pos.le
      _ ≤ (U : ℝ) * ((3 * (U : ℝ)⁻¹) / (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div₀ (by positivity) hU_neg (by norm_num) hs_half) hUR_pos.le
      _ = 6 := by field_simp [hUR_pos.ne']; ring
  have htri1 := norm_sub_le
    ((∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s)) + (U : ℂ) ^ (1 - s) / (s - 1))
    (s * zetaFracRemainder U s)
  have htri2 := norm_add_le
    (∑ n ∈ Icc 1 U, (n : ℂ) ^ (-s))
    ((U : ℂ) ^ (1 - s) / (s - 1))
  have h150 : 3 * (1 + Real.log (U : ℝ)) + 144 + 6 ≤ 153 * (1 + Real.log (U : ℝ)) := by
    linarith
  linarith

/-- Critical-strip Cauchy derivative bound for `riemannZeta s` away from `s = 1`:
whenever `(3 / 4 : ℝ) ≤ s.re`, `s.re ≤ 2`, `(1 / 24 : ℝ) ≤ |s.im|`, and
`1 - 1 / (2 * (1 + Real.log ((Nat.ceil |s.im| + 12 : ℕ) : ℝ))) ≤ s.re`,
`‖deriv riemannZeta s‖ ≤ 15000 * (1 + Real.log ((Nat.ceil |s.im| + 12 : ℕ) : ℝ)) ^ 2`. -/
theorem norm_deriv_riemannZeta_le_of_strip_away_one {s : ℂ}
    (hs_lo : (3 / 4 : ℝ) ≤ s.re) (hs_hi : s.re ≤ 2) (hsim : (1 / 24 : ℝ) ≤ |s.im|)
    (hs_strip :
      let ℒ : ℝ := 1 + Real.log ((Nat.ceil |s.im| + 12 : ℕ) : ℝ)
      1 - 1 / (2 * ℒ) ≤ s.re) :
    let ℒ : ℝ := 1 + Real.log ((Nat.ceil |s.im| + 12 : ℕ) : ℝ)
    ‖deriv riemannZeta s‖ ≤ 15000 * ℒ ^ 2 := by
  set V : ℕ := Nat.ceil |s.im| + 12
  set ℒ : ℝ := 1 + Real.log (V : ℝ)
  have hV1 : (1 : ℝ) ≤ (V : ℝ) := by dsimp [V]; exact_mod_cast (by omega : 1 ≤ Nat.ceil |s.im| + 12)
  have hℒ_ge1 : 1 ≤ ℒ := by dsimp [ℒ]; linarith [Real.log_nonneg hV1]
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le zero_lt_one hℒ_ge1
  set r : ℝ := 1 / (48 * ℒ)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le48 : r ≤ 1 / 48 := by
    dsimp [r]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hdiff_ball : DifferentiableOn ℂ riemannZeta (closedBall s r) := by
    intro u hu
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    intro hu1; subst hu1
    rw [mem_closedBall, dist_eq_norm] at hu
    have him : |s.im| ≤ ‖(1 : ℂ) - s‖ := by simpa using Complex.abs_im_le_norm ((1 : ℂ) - s)
    linarith
  have hbound_sphere : ∀ u ∈ sphere s r, ‖riemannZeta u‖ ≤ 306 * ℒ := by
    intro u hu
    rw [mem_sphere, dist_eq_norm] at hu
    have hu_re_diff : |u.re - s.re| ≤ r := (Complex.abs_re_le_norm (u - s)).trans_eq hu
    have hu_im_diff : |u.im - s.im| ≤ r := (Complex.abs_im_le_norm (u - s)).trans_eq hu
    have hu_half : (1 / 2 : ℝ) ≤ u.re := by linarith [(abs_le.mp hu_re_diff).1]
    have hu_im : (1 / 48 : ℝ) ≤ |u.im| := by
      have htri : |s.im| ≤ |u.im| + |u.im - s.im| := by
        simpa only [add_sub_cancel, abs_sub_comm] using abs_add_le u.im (s.im - u.im)
      linarith
    have hu_norm : ‖u‖ ≤ |s.im| + 3 := by
      have h1 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      have h2 : |u.re| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hu_re_diff).2]⟩
      have h3 : |u.im| ≤ |s.im| + 1 / 2 := by
        have htri := abs_add_le s.im (u.im - s.im)
        simp only [add_sub_cancel] at htri; linarith
      linarith
    set U_u : ℕ := Nat.ceil ‖u‖ + 8
    have hUu_le_V : U_u ≤ V := by
      dsimp [U_u, V]
      have hc : Nat.ceil ‖u‖ ≤ Nat.ceil |s.im| + 3 :=
        Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil |s.im|])
      omega
    have hUu1 : 1 ≤ U_u := by dsimp [U_u]; omega
    have hLU_ge1 : 1 ≤ 1 + Real.log (U_u : ℝ) :=
      by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hUu1)]
    have hLU_le : 1 + Real.log (U_u : ℝ) ≤ ℒ := by
      dsimp [ℒ]
      linarith [Real.log_le_log (Nat.cast_pos.mpr hUu1) (Nat.cast_le.mpr hUu_le_V)]
    have hu_strip : 1 - 1 / (1 + Real.log (U_u : ℝ)) ≤ u.re := by
      change 1 - 1 / (2 * ℒ) ≤ s.re at hs_strip
      have h1 : 1 / (2 * ℒ) + r ≤ 1 / ℒ := by
        dsimp [r]; field_simp [hℒ_pos.ne']; norm_num
      have h2 : 1 / ℒ ≤ 1 / (1 + Real.log (U_u : ℝ)) :=
        one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one hLU_ge1) hLU_le
      linarith [(abs_le.mp hu_re_diff).1]
    have hz := norm_riemannZeta_le_of_strip_away_one hu_half hu_im hu_strip
    change ‖riemannZeta u‖ ≤ 153 * (1 + Real.log (U_u : ℝ)) at hz
    linarith [mul_le_mul_of_nonneg_left hLU_le (by norm_num : (0 : ℝ) ≤ 153)]
  have hca := norm_deriv_le_of_closedBall_bound hr_pos hdiff_ball hbound_sphere
  refine hca.trans ?_
  dsimp [r]
  have hrew : (306 * ℒ) / (1 / (48 * ℒ)) = 14688 * ℒ ^ 2 := by
    field_simp [hℒ_pos.ne']; ring
  exact hrew.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ℒ))

/-- **Full-Height Unconditional Polynomial-Log Zero-Free Region for `riemannZeta`** (`s ≠ 1`):
for **every** `s : ℂ` (at **all** heights `s.im ∈ ℝ`, including `s.im = 0`) with `s ≠ 1` and
`1 - (1 / 10^20) / (1 + Real.log ((Nat.ceil |s.im| + 12 : ℕ) : ℝ)) ^ 9 ≤ s.re`,
`riemannZeta s ≠ 0`. -/
theorem riemannZeta_ne_zero_of_polylog_strip {s : ℂ} (hs1 : s ≠ 1)
    (hs_strip :
      1 - (1 / (10 ^ 20 : ℝ)) /
          (1 + Real.log ((Nat.ceil |s.im| + 12 : ℕ) : ℝ)) ^ 9 ≤ s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hs_ge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs_ge1
  push Not at hs_ge1
  set V : ℕ := Nat.ceil |s.im| + 12
  set ℒ : ℝ := 1 + Real.log (V : ℝ)
  have hV_ge12 : 12 ≤ V := by dsimp [V]; omega
  have hℒ_ge2 : 2 ≤ ℒ := by
    have he : Real.exp 1 ≤ (V : ℝ) := by
      have h12 : (12 : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr hV_ge12
      linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hl; dsimp [ℒ]; linarith
  have hℒ_pos : 0 < ℒ := by linarith
  have hℒ9_ge1 : 1 ≤ ℒ ^ 9 := one_le_pow₀ (by linarith)
  set δ : ℝ := 1 - s.re
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_le : δ ≤ (1 / (10 ^ 20 : ℝ)) / ℒ ^ 9 := by
    change 1 - (1 / (10 ^ 20 : ℝ)) / ℒ ^ 9 ≤ s.re at hs_strip
    dsimp [δ]; linarith
  have hδ_tiny : δ ≤ 1 / (10 ^ 20 : ℝ) := hδ_le.trans (div_le_self (by norm_num) hℒ9_ge1)
  by_cases hsim_small : |s.im| ≤ 1 / 12
  · -- Near `s = 1`: `‖s - 1‖ ≤ 1 / 6`, so `riemannZeta₁ s ≠ 0`.
    have hs_ball : s ∈ closedBall (1 : ℂ) (1 / 6) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hre : |(s - 1).re| = δ := by simp [δ, abs_of_neg (by linarith : s.re - 1 < 0)]
      have him : |(s - 1).im| = |s.im| := by simp
      linarith
    have hlo := (riemannZeta₁_lower_upper_on_ball hs_ball).1
    have hz1_ne : riemannZeta₁ s ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hlo; norm_num at hlo
    rw [riemannZeta_eq_inv_sub_mul hs1]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hs1)) hz1_ne
  · -- Away from the real axis (`|s.im| > 1 / 12`): `3`–`4`–`1` inequality on `riemannZeta`.
    push Not at hsim_small
    intro hzero
    set y : ℝ := s.im
    set x : ℝ := 4 * δ
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_le1 : x ≤ 1 := by dsimp [x]; linarith
    -- Horizontal MVT on `[s.re, 1 + x]` at height `y`.
    set z₁ : ℂ := (s.re : ℂ) + Complex.I * (y : ℂ)
    set z₂ : ℂ := ((1 + x : ℝ) : ℂ) + Complex.I * (y : ℂ)
    have hz₁_eq : z₁ = s := by dsimp [z₁, y]; rw [mul_comm Complex.I, Complex.re_add_im]
    have hseg_diff : ∀ z ∈ segment ℝ z₁ z₂, DifferentiableAt ℂ riemannZeta z := by
      intro z hz
      refine differentiableAt_riemannZeta fun h1 => ?_
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, _, hθeq⟩
      have him : z.im = y := by
        rw [← hθeq]; simp [z₁, z₂, Complex.real_smul, Complex.add_im, Complex.mul_im]; ring
      rw [h1] at him; simp at him; rw [← him] at hsim_small; norm_num at hsim_small
    have hseg_deriv : ∀ z ∈ segment ℝ z₁ z₂, ‖deriv riemannZeta z‖ ≤ 15000 * ℒ ^ 2 := by
      intro z hz
      rw [segment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      set w : ℂ := (1 - θ) • z₁ + θ • z₂
      have hw_re : w.re = (1 - θ) * s.re + θ * (1 + x) := by
        simp [w, z₁, z₂, Complex.real_smul, Complex.add_re, Complex.mul_re]; ring
      have hw_im : w.im = y := by
        simp [w, z₁, z₂, Complex.real_smul, Complex.add_im, Complex.mul_im]; ring
      have hw_lo : (3 / 4 : ℝ) ≤ w.re := by rw [hw_re]; dsimp [x, δ] at *; nlinarith
      have hw_hi : w.re ≤ 2 := by rw [hw_re]; nlinarith
      have hw_im24 : (1 / 24 : ℝ) ≤ |w.im| := by rw [hw_im]; dsimp [y] at *; linarith
      have hw_strip : 1 - 1 / (2 * (1 + Real.log ((Nat.ceil |w.im| + 12 : ℕ) : ℝ))) ≤ w.re := by
        rw [hw_im]
        change 1 - 1 / (2 * ℒ) ≤ w.re
        have h1 : δ ≤ 1 / (2 * ℒ) := by
          have h2 : 2 * ℒ ≤ ℒ ^ 9 := by
            calc
              2 * ℒ ≤ ℒ * ℒ := mul_le_mul_of_nonneg_right hℒ_ge2 hℒ_pos.le
              _ = ℒ ^ 2 := (sq ℒ).symm
              _ ≤ ℒ ^ 9 := pow_le_pow_right₀ (by linarith) (by decide)
          have h3 : (1 / (10 ^ 20 : ℝ)) / ℒ ^ 9 ≤ 1 / (2 * ℒ) := by
            rw [div_le_div_iff₀ (pow_pos hℒ_pos 9) (by positivity)]
            linarith
          exact hδ_le.trans h3
        rw [hw_re]; dsimp [δ] at h1; nlinarith
      have hd := norm_deriv_riemannZeta_le_of_strip_away_one hw_lo hw_hi hw_im24 hw_strip
      change ‖deriv riemannZeta w‖ ≤ 15000 * (1 + Real.log ((Nat.ceil |w.im| + 12 : ℕ) : ℝ)) ^ 2 at hd
      rw [hw_im] at hd
      exact hd
    have hmvt := (convex_segment z₁ z₂).norm_image_sub_le_of_norm_deriv_le
      hseg_diff hseg_deriv (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
    rw [hz₁_eq, hzero, sub_zero] at hmvt
    have hdist : ‖z₂ - s‖ = 5 * δ := by
      rw [← hz₁_eq]
      have hsub : z₂ - z₁ = ((5 * δ : ℝ) : ℂ) := by
        dsimp [z₁, z₂, x, δ]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hdist] at hmvt
    have hmid_le : ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ≤ 75000 * δ * ℒ ^ 2 := by
      have hz₂_eq : z₂ = 1 + (x : ℂ) + Complex.I * (y : ℂ) := by dsimp [z₂]; push_cast; ring
      rw [← hz₂_eq]; linarith
    have hfirst_le : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 2 / x := by
      have h1 := norm_riemannZeta_one_add_le hx_pos
      have h2 : 1 ≤ 1 / x := (one_le_div hx_pos).mpr hx_le1
      linarith [show 1 / x + 1 / x = 2 / x by ring]
    set z₃ : ℂ := 1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)
    have hz₃_re : 1 < z₃.re := by dsimp [z₃]; simp [hx_pos]
    have hz₃_im_val : z₃.im = 2 * y := by dsimp [z₃]; simp
    have hz₃_im_ne : z₃.im ≠ 0 := by
      rw [hz₃_im_val]; intro h0; have : y = 0 := by linarith
      linarith [abs_nonpos_iff.mpr this, hsim_small]
    have hthird_raw := norm_riemannZeta_le_of_one_lt_re_im_ne_zero hz₃_re hz₃_im_ne
    have hthird_le : ‖riemannZeta z₃‖ ≤ 20 * ℒ := by
      set U₃ : ℕ := Nat.ceil ‖z₃‖ + 4
      change ‖riemannZeta z₃‖ ≤ 4 + Real.log (U₃ : ℝ) + 2 / |z₃.im| at hthird_raw
      have h2im : 2 / |z₃.im| ≤ 12 := by
        rw [hz₃_im_val, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hgt : (1 / 6 : ℝ) ≤ 2 * |y| := by dsimp [y]; linarith
        calc
          2 / (2 * |y|) ≤ 2 / (1 / 6 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgt
          _ = 12 := by norm_num
      have hz₃_norm : ‖z₃‖ ≤ 2 * |y| + 2 := by
        have h1 : ‖z₃‖ ≤ |z₃.re| + |z₃.im| := Complex.norm_le_abs_re_add_abs_im z₃
        have h2 : z₃.re = 1 + x := by dsimp [z₃]; simp
        rw [h2, hz₃_im_val, abs_of_pos (by linarith), abs_mul, abs_of_pos (by norm_num)] at h1
        linarith
      have hU₃_le : (U₃ : ℝ) ≤ 2 * (V : ℝ) := by
        have hc : Nat.ceil ‖z₃‖ ≤ 2 * Nat.ceil |y| + 2 :=
          Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil |y|])
        dsimp [U₃, V]; exact_mod_cast (by omega : Nat.ceil ‖z₃‖ + 4 ≤ 2 * (Nat.ceil |y| + 12))
      have hU₃_pos : (0 : ℝ) < (U₃ : ℝ) := by dsimp [U₃]; exact_mod_cast (by omega : 0 < Nat.ceil ‖z₃‖ + 4)
      have hlog_U₃ : Real.log (U₃ : ℝ) ≤ 1 + Real.log (V : ℝ) := by
        have hl := Real.log_le_log hU₃_pos hU₃_le
        rw [Real.log_mul (by norm_num) (by positivity)] at hl
        have hl2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      dsimp [ℒ] at hℒ_ge2 ⊢
      linarith
    -- Combine via `3`–`4`–`1` (`norm_riemannZeta_product_ge_one_of_quadratic` at `q = 1, χ = 1`).
    have h341 := norm_riemannZeta_product_ge_one_of_quadratic
      (q := 1) (χ := (1 : DirichletCharacter ℂ 1)) (by simp) hx_pos y
    rw [DirichletCharacter.LFunction_modOne_eq] at h341
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at h341
    have hprod_le :
        ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
            ‖riemannZeta (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 *
            ‖riemannZeta z₃‖ ≤
          (2 / x) ^ 3 * (75000 * δ * ℒ ^ 2) ^ 4 * (20 * ℒ) := by
      refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfirst_le 3)
        (pow_le_pow_left₀ (norm_nonneg _) hmid_le 4) (by positivity) (by positivity))
        hthird_le (norm_nonneg _) (by positivity)
    have hsimp :
        (2 / x) ^ 3 * (75000 * δ * ℒ ^ 2) ^ 4 * (20 * ℒ) =
          ((75000 ^ 4 * 20 / 8 : ℝ)) * (δ * ℒ ^ 9) := by
      dsimp [x]; field_simp [hδ_pos.ne']; ring
    have hδL : δ * ℒ ^ 9 ≤ 1 / (10 ^ 20 : ℝ) :=
      (le_div_iff₀ (pow_pos hℒ_pos 9)).mp hδ_le
    have hlt1 : ((75000 ^ 4 * 20 / 8 : ℝ)) * (δ * ℒ ^ 9) < 1 := by
      calc
        ((75000 ^ 4 * 20 / 8 : ℝ)) * (δ * ℒ ^ 9)
            ≤ ((75000 ^ 4 * 20 / 8 : ℝ)) * (1 / (10 ^ 20 : ℝ)) :=
              mul_le_mul_of_nonneg_left hδL (by norm_num)
        _ < 1 := by norm_num
    linarith [h341.trans (hprod_le.trans_eq hsimp)]

/-- **Full-Height Pole-Subtracted Logarithmic-Derivative Bound for `riemannZeta`** (`s ≠ 1`):
for **every** `s : ℂ` (at **all** heights `s.im ∈ ℝ`) with `s ≠ 1` and
`1 - (1 / (4 * 10^20)) / (1 + Real.log ((Nat.ceil |s.im| + 14 : ℕ) : ℝ)) ^ 9 ≤ s.re`,
`‖(-deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤
  10 ^ 25 * (1 + Real.log ((Nat.ceil |s.im| + 14 : ℕ) : ℝ)) ^ 10`. -/
theorem norm_neg_logDeriv_riemannZeta_sub_pole_le_polylog_of_strip {s : ℂ} (hs1 : s ≠ 1)
    (hs_strip :
      1 - (1 / (4 * (10 ^ 20 : ℝ))) /
          (1 + Real.log ((Nat.ceil |s.im| + 14 : ℕ) : ℝ)) ^ 9 ≤ s.re) :
    ‖(-deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤
      (10 ^ 25 : ℝ) *
        (1 + Real.log ((Nat.ceil |s.im| + 14 : ℕ) : ℝ)) ^ 10 := by
  set V : ℕ := Nat.ceil |s.im| + 14
  set ℒ : ℝ := 1 + Real.log (V : ℝ)
  have hV1 : (1 : ℝ) ≤ (V : ℝ) := by dsimp [V]; exact_mod_cast (by omega : 1 ≤ Nat.ceil |s.im| + 14)
  have hℒ_ge1 : 1 ≤ ℒ := by dsimp [ℒ]; linarith [Real.log_nonneg hV1]
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le zero_lt_one hℒ_ge1
  have hℒ10_ge1 : 1 ≤ ℒ ^ 10 := one_le_pow₀ hℒ_ge1
  -- Case 1: Far right `1 + 1 / 24 < s.re` — Euler product gives O(1) directly.
  by_cases hs_right : 1 + (1 / 24 : ℝ) < s.re
  · have hs_gt1 : 1 < s.re := by linarith
    have hlogD := norm_logDeriv_LFunction_le_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs_gt1
    rw [DirichletCharacter.LFunction_modOne_eq] at hlogD
    have hlogD_47 : ‖deriv riemannZeta s / riemannZeta s‖ ≤ 47 := by
      have h1 : 1 / (s.re - 1) ≤ 24 :=
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 24) (by linarith)).trans_eq (by norm_num)
      linarith
    have hpole_24 : ‖(s - 1)⁻¹‖ ≤ 24 := by
      rw [norm_inv]
      have hre : (1 / 24 : ℝ) ≤ ‖s - 1‖ := by
        have h1 : |s.re - 1| ≤ ‖s - 1‖ := by simpa using Complex.abs_re_le_norm (s - 1)
        linarith [le_abs_self (s.re - 1)]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr hre |>.trans_eq (by norm_num)
    have htri : ‖(-deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤
        ‖deriv riemannZeta s / riemannZeta s‖ + ‖(s - 1)⁻¹‖ := by
      simpa only [neg_div, norm_neg] using norm_sub_le (-(deriv riemannZeta s / riemannZeta s)) (s - 1)⁻¹
    have h71 : (71 : ℝ) ≤ (10 ^ 25 : ℝ) * ℒ ^ 10 := by nlinarith
    linarith
  push Not at hs_right
  -- Case 2: Low height `|s.im| ≤ 1 / 24` and `s.re ≤ 1 + 1 / 24` — inside `closedBall 1 (1 / 12)`.
  by_cases hsim_low : |s.im| ≤ 1 / 24
  · have hs_ball12 : s ∈ closedBall (1 : ℂ) (1 / 12) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im (s - 1)
      have hℒ9_ge1 : 1 ≤ ℒ ^ 9 := one_le_pow₀ hℒ_ge1
      have hre_lo : 1 - (1 / 24 : ℝ) ≤ s.re := by
        change 1 - (1 / (4 * (10 ^ 20 : ℝ))) / ℒ ^ 9 ≤ s.re at hs_strip
        have htiny : (1 / (4 * (10 ^ 20 : ℝ))) / ℒ ^ 9 ≤ 1 / 24 :=
          (div_le_self (by norm_num) hℒ9_ge1).trans (by norm_num)
        linarith
      have hre_abs : |(s - 1).re| ≤ 1 / 24 := by
        simp only [Complex.sub_re, Complex.one_re]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have him_abs : |(s - 1).im| ≤ 1 / 24 := by simpa using hsim_low
      linarith
    have h42 := norm_neg_logDeriv_riemannZeta_sub_pole_le_near_one hs_ball12 hs1
    have h42_le : (42 : ℝ) ≤ (10 ^ 25 : ℝ) * ℒ ^ 10 := by nlinarith
    exact h42.trans h42_le
  -- Case 3: `1 / 24 < |s.im|` and `1 - δ / 4 ≤ s.re ≤ 1 + 1 / 24` — Landau Borel–Carathéodory on `ball s₀ R`.
  push Not at hsim_low
  set δ : ℝ := (1 / (10 ^ 20 : ℝ)) / ℒ ^ 9
  have hℒ9_ge1 : 1 ≤ ℒ ^ 9 := one_le_pow₀ hℒ_ge1
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_tiny : δ ≤ 1 / (10 ^ 20 : ℝ) := div_le_self (by norm_num) hℒ9_ge1
  set R : ℝ := (3 / 4 : ℝ) * δ
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set s₀ : ℂ := ((1 + (1 / 4 : ℝ) * δ : ℝ) : ℂ) + Complex.I * (s.im : ℂ)
  have hs₀_re : s₀.re = 1 + (1 / 4 : ℝ) * δ := by simp [s₀]
  have hs₀_im : s₀.im = s.im := by simp [s₀]
  -- If `s₀.re ≤ s.re`, shift is trivial only when `s ∈ closedBall s₀ ((3/4)*R)`:
  -- check whether `s.re ≤ 1 + (1 / 4) * δ` or `1 + (1 / 4) * δ < s.re`!
  have hmain_zeta_logD :
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ 9 * (10 ^ 24 : ℝ) * ℒ ^ 10 := by
    by_cases hs_gt_s₀ : 1 + (1 / 4 : ℝ) * δ < s.re
    · have hs_gt1 : 1 < s.re := by linarith
      have h1 := norm_logDeriv_LFunction_le_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs_gt1
      rw [DirichletCharacter.LFunction_modOne_eq] at h1
      have hdiv : 1 / (s.re - 1) ≤ 4 * (10 ^ 20 : ℝ) * ℒ ^ 9 := by
        have h2 : 1 / (s.re - 1) ≤ 1 / ((1 / 4 : ℝ) * δ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h3 : 1 / ((1 / 4 : ℝ) * δ) = 4 * (10 ^ 20 : ℝ) * ℒ ^ 9 := by
          dsimp [δ]; field_simp [(pow_pos hℒ_pos 9).ne']
        exact h2.trans_eq h3
      have hℒ9_le10 : ℒ ^ 9 ≤ ℒ ^ 10 := pow_le_pow_right₀ hℒ_ge1 (by decide)
      nlinarith
    push Not at hs_gt_s₀
    have hs_mem : s ∈ closedBall s₀ ((3 / 4 : ℝ) * R) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : s - s₀ = ((s.re - (1 + (1 / 4 : ℝ) * δ) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₀]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith : s.re - (1 + (1 / 4 : ℝ) * δ) ≤ 0)]
      have hs_strip' : 1 - (1 / 4 : ℝ) * δ ≤ s.re := by
        have heq_δ : (1 / 4 : ℝ) * δ = (1 / (4 * (10 ^ 20 : ℝ))) / ℒ ^ 9 := by dsimp [δ]; ring
        rw [heq_δ]; exact hs_strip
      dsimp [R]; linarith
    have hdiff_ball : DifferentiableOn ℂ riemannZeta (ball s₀ R) := by
      intro u hu
      refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
      intro hu1; subst hu1
      rw [mem_ball, dist_eq_norm] at hu
      have him : |s.im| ≤ ‖(1 : ℂ) - s₀‖ := by simpa [hs₀_im] using Complex.abs_im_le_norm ((1 : ℂ) - s₀)
      dsimp [R] at hu; linarith
    have hnz_ball : ∀ u ∈ ball s₀ R, riemannZeta u ≠ 0 := by
      intro u hu
      rw [mem_ball, dist_eq_norm] at hu
      have hu_re_diff : |u.re - s₀.re| < R :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - s₀)) hu
      have hu_im_diff : |u.im - s.im| < R :=
        lt_of_le_of_lt (by simpa [hs₀_im] using Complex.abs_im_le_norm (u - s₀)) hu
      have hu1 : u ≠ 1 := by
        intro h1; subst h1
        have : |s.im| < R := by simpa using hu_im_diff
        dsimp [R] at this; linarith
      have hu_ceil : Nat.ceil |u.im| + 12 ≤ V := by
        dsimp [V]
        have hc : Nat.ceil |u.im| ≤ Nat.ceil |s.im| + 1 :=
          Nat.ceil_le.mpr (by
            have htri := abs_add_le s.im (u.im - s.im)
            simp only [add_sub_cancel] at htri
            dsimp [R] at hu_im_diff
            push_cast; linarith [Nat.le_ceil |s.im|])
        omega
      set ℒ_u : ℝ := 1 + Real.log ((Nat.ceil |u.im| + 12 : ℕ) : ℝ)
      have hℒu_pos : 0 < ℒ_u := by
        dsimp [ℒ_u]
        have h1 : (1 : ℝ) ≤ ((Nat.ceil |u.im| + 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.ceil |u.im| + 12)
        linarith [Real.log_nonneg h1]
      have hℒu_le : ℒ_u ≤ ℒ := by
        dsimp [ℒ_u, ℒ]
        have hpos : (0 : ℝ) < ((Nat.ceil |u.im| + 12 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Nat.ceil |u.im| + 12)
        linarith [Real.log_le_log hpos (Nat.cast_le.mpr hu_ceil)]
      have hu_strip : 1 - (1 / (10 ^ 20 : ℝ)) / ℒ_u ^ 9 ≤ u.re := by
        have h1 : δ ≤ (1 / (10 ^ 20 : ℝ)) / ℒ_u ^ 9 := by
          dsimp [δ]
          exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hℒu_pos 9)
            (pow_le_pow_left₀ hℒu_pos.le hℒu_le 9)
        have hre_lo := (abs_lt.mp hu_re_diff).1
        rw [hs₀_re] at hre_lo; dsimp [R] at hre_lo; linarith
      exact riemannZeta_ne_zero_of_polylog_strip hu1 hu_strip
    have hs₀_inv : ‖(riemannZeta s₀)⁻¹‖ ≤ 5 * (10 ^ 20 : ℝ) * ℒ ^ 9 := by
      have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; linarith
      have h1 := norm_inv_LFunction_le_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs₀_gt1
      rw [DirichletCharacter.LFunction_modOne_eq] at h1
      have hsub : s₀.re - 1 = (1 / 4 : ℝ) * δ := by rw [hs₀_re]; ring
      rw [hsub] at h1
      have hdiv : 1 / ((1 / 4 : ℝ) * δ) = 4 * (10 ^ 20 : ℝ) * ℒ ^ 9 := by
        dsimp [δ]; field_simp [(pow_pos hℒ_pos 9).ne']
      rw [hdiv] at h1
      nlinarith
    set M : ℝ := 80 + 10 * Real.log ℒ
    have hM_pos : 0 < M := by dsimp [M]; linarith [Real.log_nonneg hℒ_ge1]
    have hgrowth : ∀ u ∈ ball s₀ R, ‖riemannZeta u / riemannZeta s₀‖ ≤ Real.exp M := by
      intro u hu
      rw [mem_ball, dist_eq_norm] at hu
      have hu_re_diff : |u.re - s₀.re| < R :=
        lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - s₀)) hu
      have hu_im_diff : |u.im - s.im| < R :=
        lt_of_le_of_lt (by simpa [hs₀_im] using Complex.abs_im_le_norm (u - s₀)) hu
      have hu_half : (1 / 2 : ℝ) ≤ u.re := by
        have h1 := (abs_lt.mp hu_re_diff).1; rw [hs₀_re] at h1; dsimp [R] at h1; linarith
      have hu_im48 : (1 / 48 : ℝ) ≤ |u.im| := by
        have htri : |s.im| ≤ |u.im| + |u.im - s.im| := by
          simpa only [add_sub_cancel, abs_sub_comm] using abs_add_le u.im (s.im - u.im)
        dsimp [R] at hu_im_diff; linarith
      have hu_norm : ‖u‖ ≤ |s.im| + 3 := by
        have h1 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
        have h2 : |u.re| ≤ 2 := abs_le.mpr
          ⟨by have := (abs_lt.mp hu_re_diff).1; rw [hs₀_re] at this; dsimp [R] at this; linarith,
           by have := (abs_lt.mp hu_re_diff).2; rw [hs₀_re] at this; dsimp [R] at this; linarith⟩
        have h3 : |u.im| ≤ |s.im| + 1 := by
          have htri := abs_add_le s.im (u.im - s.im)
          simp only [add_sub_cancel] at htri; dsimp [R] at hu_im_diff; linarith
        linarith
      set U_u : ℕ := Nat.ceil ‖u‖ + 8
      have hUu_le : U_u ≤ V := by
        dsimp [U_u, V]
        have hc : Nat.ceil ‖u‖ ≤ Nat.ceil |s.im| + 3 :=
          Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil |s.im|])
        omega
      have hUu1 : 1 ≤ U_u := by dsimp [U_u]; omega
      have hLU_ge1 : 1 ≤ 1 + Real.log (U_u : ℝ) :=
        by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hUu1)]
      have hLU_le : 1 + Real.log (U_u : ℝ) ≤ ℒ := by
        dsimp [ℒ]; linarith [Real.log_le_log (Nat.cast_pos.mpr hUu1) (Nat.cast_le.mpr hUu_le)]
      have hu_strip_U : 1 - 1 / (1 + Real.log (U_u : ℝ)) ≤ u.re := by
        have h1 : (1 / 2 : ℝ) * δ ≤ 1 / (1 + Real.log (U_u : ℝ)) := by
          have hle9 : 1 + Real.log (U_u : ℝ) ≤ ℒ ^ 9 :=
            hLU_le.trans (by nth_rw 1 [← pow_one ℒ]; exact pow_le_pow_right₀ hℒ_ge1 (by decide))
          dsimp [δ]
          rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hℒ_pos 9) (lt_of_lt_of_le zero_lt_one hLU_ge1)]
          nlinarith
        have hre_lo := (abs_lt.mp hu_re_diff).1
        rw [hs₀_re] at hre_lo; dsimp [R] at hre_lo; linarith
      have hzu : ‖riemannZeta u‖ ≤ 153 * ℒ :=
        (norm_riemannZeta_le_of_strip_away_one hu_half hu_im48 hu_strip_U).trans
          (mul_le_mul_of_nonneg_left hLU_le (by norm_num))
      have hexp_M : 765 * (10 ^ 20 : ℝ) * ℒ ^ 10 ≤ Real.exp M := by
        dsimp [M]
        rw [Real.exp_add, show (10 : ℝ) * Real.log ℒ = ((10 : ℕ) : ℝ) * Real.log ℒ by norm_num,
          Real.exp_nat_mul, Real.exp_log hℒ_pos]
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexp80 : (2 : ℝ) ^ 80 ≤ Real.exp 80 := by
          rw [show (80 : ℝ) = ((80 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) hexp1 80
        have hnum : (765 * (10 ^ 20 : ℝ)) ≤ (2 : ℝ) ^ 80 := by norm_num
        exact mul_le_mul_of_nonneg_right (hnum.trans hexp80) (pow_nonneg hℒ_pos.le 10)
      rw [div_eq_mul_inv, norm_mul]
      calc
        ‖riemannZeta u‖ * ‖(riemannZeta s₀)⁻¹‖
            ≤ (153 * ℒ) * (5 * (10 ^ 20 : ℝ) * ℒ ^ 9) :=
              mul_le_mul hzu hs₀_inv (norm_nonneg _) (by positivity)
        _ = 765 * (10 ^ 20 : ℝ) * ℒ ^ 10 := by
              rw [show (153 * ℒ) * (5 * (10 ^ 20 : ℝ) * ℒ ^ 9) =
                765 * (10 ^ 20 : ℝ) * (ℒ ^ 9 * ℒ) by ring, ← pow_succ]
        _ ≤ Real.exp M := hexp_M
    obtain ⟨_, hlogD⟩ := landau_logDeriv_and_inv_bound_on_ball hR_pos hM_pos
      hdiff_ball hnz_ball hgrowth s hs_mem
    have hM_le : M ≤ 90 * ℒ := by
      dsimp [M]; linarith [Real.log_le_sub_one_of_pos hℒ_pos]
    have h1 : 112 * M / R ≤ 112 * (90 * ℒ) / R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hR_pos.le
    have h2 : 112 * (90 * ℒ) / R = ((112 * 90 * 4 / 3 : ℝ) * (10 ^ 20 : ℝ)) * ℒ ^ 10 := by
      dsimp [R, δ]; field_simp [(pow_pos hℒ_pos 9).ne']
    have h3 : ((112 * 90 * 4 / 3 : ℝ) * (10 ^ 20 : ℝ)) ≤ 9 * (10 ^ 24 : ℝ) := by norm_num
    exact hlogD.trans (h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (pow_nonneg hℒ_pos.le 10))))
  have hpole_24 : ‖(s - 1)⁻¹‖ ≤ 24 := by
    rw [norm_inv]
    have him : (1 / 24 : ℝ) ≤ ‖s - 1‖ :=
      hsim_low.le.trans (by simpa using Complex.abs_im_le_norm (s - 1))
    exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr him |>.trans_eq (by norm_num)
  have htri : ‖(-deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹‖ ≤
      ‖deriv riemannZeta s / riemannZeta s‖ + ‖(s - 1)⁻¹‖ := by
    simpa only [neg_div, norm_neg] using norm_sub_le (-(deriv riemannZeta s / riemannZeta s)) (s - 1)⁻¹
  have hfin : 9 * (10 ^ 24 : ℝ) * ℒ ^ 10 + 24 ≤ (10 ^ 25 : ℝ) * ℒ ^ 10 := by nlinarith
  linarith


end TruthMines.GoldbachConjecture

end
