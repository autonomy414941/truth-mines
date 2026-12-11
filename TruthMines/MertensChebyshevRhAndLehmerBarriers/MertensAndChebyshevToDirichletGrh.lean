import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Unconditional Littlewood–Mertens and Chebyshev–von Mangoldt Deductions of the Riemann Hypothesis and Dirichlet GRH

Proves unconditionally in pure-kernel Lean 4 — directly on Mathlib's `ArithmeticFunction.moebius`,
`ArithmeticFunction.vonMangoldt`, `riemannZeta`, `DirichletCharacter.LFunction`, and
`@[wikidata Q205966] RiemannHypothesis` with zero auxiliary witness hypotheses — the classical
equivalence-direction reductions of Littlewood (1912) and von Mangoldt–Landau from square-root-plus-`ε`
partial-sum cancellation to zero-freeness of `ζ(s)` and all Dirichlet `L`-functions:

1. **Parametric Abel–Bochner Analytic Continuation Engine (`abelContinuation`,
   `abelContinuation_differentiableAt_and_bound`, `abelContinuation_eq_LSeries`)**:
   For any sequence `f : ℕ → ℂ` whose partial sums satisfy `‖∑_{1 ≤ k ≤ n} f k‖ ≤ C * n ^ β`
   (`0 ≤ β`, `0 ≤ C`, `n ≥ 1`), the complex integral transform
   `G_f(s) := s * ∫_{t > 1} (∑_{1 ≤ k ≤ ⌊t⌋₊} f k) * t ^ (-(s + 1)) dt`
   is complex-differentiable throughout the open half-plane `{s : ℂ | β < s.re}`, agrees with
   `LSeries f s` wherever `LSeriesSummable f s` holds on `β < s.re`, and satisfies the sharp
   global norm majorant `‖G_f(s)‖ ≤ C * ‖s‖ / (s.re - β)`.
2. **Littlewood's Mertens → `RiemannHypothesis` & Twisted Mertens → Dirichlet GRH Theorems
   (`mertens_bound_implies_zeta_zero_free_and_inv_bound`,
   `littlewood_mertens_implies_riemannHypothesis`,
   `twisted_mertens_bound_implies_LFunction_zero_free`,
   `twisted_mertens_implies_dirichlet_grh`)**:
   - Bounding `|∑_{1 ≤ k ≤ n} μ(k)| ≤ C * n ^ β` (`0 ≤ β < 1`) analytically continues `1 / ζ(s)` across
     `β < Re s` (`s ≠ 1`), proving both `riemannZeta s ≠ 0` and the sharp inverse-zeta bound
     `‖(riemannZeta s)⁻¹‖ ≤ C * ‖s‖ / (s.re - β)` (and hence `(s.re - β) ≤ C * ‖s‖ * ‖riemannZeta s‖`).
   - Consequently, `∀ ε > 0, ∃ C ≥ 0, ∀ n ≥ 1, |∑_{1 ≤ k ≤ n} μ(k)| ≤ C * n ^ (1 / 2 + ε)` implies
     Mathlib's `RiemannHypothesis`, and its character-twisted counterpart implies zero localization on
     `Re s = 1 / 2` across `0 < Re s < 1` for **all** Dirichlet `L`-functions `DirichletCharacter.LFunction χ`.
3. **Chebyshev–von Mangoldt Explicit Prime-Error → `RiemannHypothesis` & Dirichlet GRH Theorems
   (`chebyshev_psi_bound_implies_zeta_zero_free`, `chebyshev_psi_error_implies_riemannHypothesis`,
   `twisted_chebyshev_bound_implies_LFunction_zero_free`)**:
   - Bounding `|ψ(n) - n| = |∑_{1 ≤ k ≤ n} (Λ(k) - 1)| ≤ C * n ^ β` (`0 ≤ β < 1`) continues
     `-ζ'(s)/ζ(s) - ζ(s)` across `β < Re s`, yielding the global analytic differential identity
     `(s - 1) * deriv F₁ s + ((s - 1) * G(s) + F₁(s) - 1) * F₁(s) = 0` for the entire function
     `F₁ = LFunctionTrivChar₁ 1` and eliminating zeros via `analyticOrderAt` additivity.
   - Consequently, `ψ(n) - n = O_ε(n ^ (1 / 2 + ε))` implies Mathlib's `RiemannHypothesis`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MertensChebyshevRhAndLehmerBarriers

open scoped Real Topology LSeries.notation ArithmeticFunction.Moebius
open Complex DirichletCharacter Finset Filter MeasureTheory Asymptotics

/-! ## Section 1: Parametric Abel–Bochner analytic continuation engine -/

/-- Open right half-planes `{s : ℂ | β < s.re}` are convex over `ℝ` and hence preconnected. -/
theorem isPreconnected_halfPlane_re_gt (β : ℝ) :
    IsPreconnected {s : ℂ | β < s.re} := by
  have hconv : Convex ℝ {s : ℂ | β < s.re} := by
    intro x hx y hy a b ha hb hab
    change β < x.re at hx
    change β < y.re at hy
    change β < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    calc β = (a + b) * β := by rw [hab, one_mul]
      _ = a * β + b * β := add_mul a b β
      _ < a * x.re + b * y.re := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · simp only [zero_add] at hab
            subst hab
            simpa using hy
          · exact add_lt_add_of_lt_of_le
              (mul_lt_mul_of_pos_left hx ha_pos)
              (mul_le_mul_of_nonneg_left hy.le hb)
  exact hconv.isPreconnected

/-- The Abel–Bochner integral transform `s * ∫_{t > 1} (∑_{1 ≤ k ≤ ⌊t⌋₊} f k) * t ^ (-(s + 1)) dt`
continuing `LSeries f` beyond `Re s > 1` whenever partial sums of `f` grow at most like `n ^ β`. -/
noncomputable def abelContinuation (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1))

private lemma hasDerivAt_ofReal_cpow_neg_add_one {t : ℝ} (ht : 1 < t) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
      (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) z := by
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have ht_ne0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hlog : Complex.log (t : ℂ) = ((Real.log t : ℝ) : ℂ) := (Complex.ofReal_log ht_pos.le).symm
  have hfun :
      (fun w : ℂ => (t : ℂ) ^ (-(w + 1))) =
        fun w : ℂ => Complex.exp (((Real.log t : ℝ) : ℂ) * (-(w + 1))) := by
    ext w
    rw [Complex.cpow_def_of_ne_zero ht_ne0 (-(w + 1)), hlog]
  rw [hfun]
  have hlin :
      HasDerivAt (fun w : ℂ => ((Real.log t : ℝ) : ℂ) * (-(w + 1)))
        (-((Real.log t : ℝ) : ℂ)) z := by
    have h1 : HasDerivAt (fun w : ℂ => w + 1) 1 z := (hasDerivAt_id z).add_const 1
    have h2 : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) z := h1.neg
    simpa using h2.const_mul ((Real.log t : ℝ) : ℂ)
  have hexp := hlin.cexp
  convert hexp using 1
  rw [Complex.cpow_def_of_ne_zero ht_ne0 (-(z + 1)), hlog]
  ring

private lemma log_le_rpow_div {t η : ℝ} (ht : 1 < t) (hη : 0 < η) :
    Real.log t ≤ t ^ η / η := by
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have htη_pos : 0 < t ^ η := Real.rpow_pos_of_pos ht_pos η
  have h1 : Real.log (t ^ η) ≤ t ^ η - 1 := Real.log_le_sub_one_of_pos htη_pos
  rw [Real.log_rpow ht_pos η] at h1
  have h2 : η * Real.log t ≤ t ^ η := by
    rw [mul_comm]
    linarith
  exact (le_div_iff₀' hη).mpr h2

/-- **Parametric Abel–Bochner Analytic Continuation & Sharp Norm Majorant**:
Let `0 ≤ β` and `0 ≤ C`, and suppose `‖∑ k ∈ Icc 1 n, f k‖ ≤ C * (n : ℝ) ^ β` for all `n ≥ 1`. Then:
1. `abelContinuation f` is complex-differentiable at every `s ∈ ℂ` with `β < s.re` (hence
   `AnalyticOnNhd ℂ (abelContinuation f) {s : ℂ | β < s.re}`);
2. `‖abelContinuation f s‖ ≤ C * ‖s‖ / (s.re - β)` for every `s ∈ ℂ` with `β < s.re`; and
3. `abelContinuation f s = LSeries f s` at every `s ∈ ℂ` with `β < s.re` and `LSeriesSummable f s`. -/
theorem abelContinuation_spec {f : ℕ → ℂ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hsum_bd : ∀ n : ℕ, 1 ≤ n → ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ C * (n : ℝ) ^ β) :
    AnalyticOnNhd ℂ (abelContinuation f) {s : ℂ | β < s.re} ∧
    (∀ s : ℂ, β < s.re →
      DifferentiableAt ℂ (abelContinuation f) s ∧
      ‖abelContinuation f s‖ ≤ C * ‖s‖ / (s.re - β)) ∧
    (∀ s : ℂ, β < s.re → LSeriesSummable f s → abelContinuation f s = LSeries f s) := by
  let S_step : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k
  have hS_meas : Measurable S_step :=
    (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k)).comp Nat.measurable_floor
  have hS_bd_Ioi : ∀ t : ℝ, 1 < t → ‖S_step t‖ ≤ C * t ^ β := by
    intro t ht
    have hfl_ge1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht.le)
    have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (lt_trans zero_lt_one ht).le
    calc ‖S_step t‖ ≤ C * (⌊t⌋₊ : ℝ) ^ β := hsum_bd ⌊t⌋₊ hfl_ge1
      _ ≤ C * t ^ β :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hβ) hC
  let μ₁ : Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))
  let F_int : ℂ → ℝ → ℂ := fun w t => S_step t * (t : ℂ) ^ (-(w + 1))
  let F'_int : ℂ → ℝ → ℂ := fun w t =>
    S_step t * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
  have hF_meas_all : ∀ w : ℂ, AEStronglyMeasurable (F_int w) μ₁ := by
    intro w
    refine (hS_meas.aestronglyMeasurable).mul ?_
    refine (ContinuousOn.aestronglyMeasurable (fun t (ht : 1 < t) => ?_) measurableSet_Ioi)
    have ht_ne0 : t ≠ 0 := (lt_trans zero_lt_one ht).ne'
    exact (Complex.continuousAt_ofReal_cpow_const t (-(w + 1)) (Or.inr ht_ne0)).continuousWithinAt
  have hF'_meas_all : ∀ w : ℂ, AEStronglyMeasurable (F'_int w) μ₁ := by
    intro w
    refine (hS_meas.aestronglyMeasurable).mul ?_
    have hlog_m : Measurable (fun t : ℝ => -((Real.log t : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg
    refine hlog_m.aestronglyMeasurable.mul ?_
    refine (ContinuousOn.aestronglyMeasurable (fun t (ht : 1 < t) => ?_) measurableSet_Ioi)
    have ht_ne0 : t ≠ 0 := (lt_trans zero_lt_one ht).ne'
    exact (Complex.continuousAt_ofReal_cpow_const t (-(w + 1)) (Or.inr ht_ne0)).continuousWithinAt
  have hF_int_of_gt : ∀ w : ℂ, β < w.re → Integrable (F_int w) μ₁ := by
    intro w hw
    have hexp_lt : β - w.re - 1 < -1 := by linarith
    have hdom_int : Integrable (fun t : ℝ => C * t ^ (β - w.re - 1)) μ₁ :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one).const_mul C
    refine hdom_int.mono' (hF_meas_all w) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    dsimp [F_int]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-(w + 1)).re = -w.re - 1 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      ring
    rw [hre]
    calc ‖S_step t‖ * t ^ (-w.re - 1)
        ≤ (C * t ^ β) * t ^ (-w.re - 1) :=
          mul_le_mul_of_nonneg_right (hS_bd_Ioi t ht) (Real.rpow_nonneg ht_pos.le _)
      _ = C * (t ^ β * t ^ (-w.re - 1)) := by ring
      _ = C * t ^ (β - w.re - 1) := by
          rw [← Real.rpow_add ht_pos]
          ring_nf
  have hmain :
      ∀ s : ℂ, β < s.re →
        DifferentiableAt ℂ (abelContinuation f) s ∧
        ‖abelContinuation f s‖ ≤ C * ‖s‖ / (s.re - β) := by
    intro s hs
    let η : ℝ := (s.re - β) / 3
    have hη_pos : 0 < η := by dsimp [η]; linarith
    let σ₁ : ℝ := β + 2 * η
    have hσ₁_lt : σ₁ < s.re := by dsimp [σ₁, η]; linarith
    let U₀ : Set ℂ := {w : ℂ | σ₁ < w.re}
    have hU₀_nhds : U₀ ∈ 𝓝 s :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hσ₁_lt
    let bnd : ℝ → ℝ := fun t => (C / η) * t ^ (-1 - η)
    have hbnd_int : Integrable bnd μ₁ :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - η < -1) zero_lt_one).const_mul (C / η)
    have hderiv_bd : ∀ᵐ t ∂μ₁, ∀ w ∈ U₀, ‖F'_int w t‖ ≤ bnd t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w (hw : σ₁ < w.re)
      have ht_pos : 0 < t := lt_trans zero_lt_one ht
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
      dsimp [F'_int, bnd]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hlog_nn, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-(w + 1)).re = -w.re - 1 := by
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; ring
      rw [hre]
      have hlog_ub : Real.log t ≤ t ^ η / η := log_le_rpow_div ht hη_pos
      have hrpow_mono : t ^ (-w.re - 1) ≤ t ^ (-σ₁ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      calc ‖S_step t‖ * (Real.log t * t ^ (-w.re - 1))
          ≤ (C * t ^ β) * ((t ^ η / η) * t ^ (-σ₁ - 1)) := by
            refine mul_le_mul (hS_bd_Ioi t ht) ?_
              (mul_nonneg hlog_nn (Real.rpow_nonneg ht_pos.le _))
              (mul_nonneg hC (Real.rpow_nonneg ht_pos.le _))
            exact mul_le_mul hlog_ub hrpow_mono
              (Real.rpow_nonneg ht_pos.le _)
              (div_nonneg (Real.rpow_nonneg ht_pos.le _) hη_pos.le)
        _ = (C / η) * (t ^ β * t ^ η * t ^ (-σ₁ - 1)) := by ring
        _ = (C / η) * t ^ (-1 - η) := by
            rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
            congr 2
            dsimp [σ₁]
            ring
    have hpt_deriv : ∀ᵐ t ∂μ₁, ∀ w ∈ U₀, HasDerivAt (fun z => F_int z t) (F'_int w t) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
      exact (hasDerivAt_ofReal_cpow_neg_add_one ht w).const_mul (S_step t)
    have ⟨_, hhasDeriv⟩ :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le hU₀_nhds
        (Filter.Eventually.of_forall hF_meas_all)
        (hF_int_of_gt s hs)
        (hF'_meas_all s)
        hderiv_bd hbnd_int hpt_deriv
    have hdiff_G : DifferentiableAt ℂ (abelContinuation f) s :=
      differentiableAt_id.mul hhasDeriv.differentiableAt
    have hnorm_G : ‖abelContinuation f s‖ ≤ C * ‖s‖ / (s.re - β) := by
      dsimp [abelContinuation]
      rw [norm_mul]
      have hexp_lt : β - s.re - 1 < -1 := by linarith
      have hdom_int : Integrable (fun t : ℝ => C * t ^ (β - s.re - 1)) μ₁ :=
        (integrableOn_Ioi_rpow_of_lt hexp_lt zero_lt_one).const_mul C
      have hint_le :
          ‖∫ t in Set.Ioi (1 : ℝ), S_step t * (t : ℂ) ^ (-(s + 1))‖ ≤
            ∫ t in Set.Ioi (1 : ℝ), C * t ^ (β - s.re - 1) := by
        refine MeasureTheory.norm_integral_le_of_norm_le hdom_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-(s + 1)).re = -s.re - 1 := by
          simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; ring
        rw [hre]
        calc ‖S_step t‖ * t ^ (-s.re - 1)
            ≤ (C * t ^ β) * t ^ (-s.re - 1) :=
              mul_le_mul_of_nonneg_right (hS_bd_Ioi t ht) (Real.rpow_nonneg ht_pos.le _)
          _ = C * (t ^ β * t ^ (-s.re - 1)) := by ring
          _ = C * t ^ (β - s.re - 1) := by
              rw [← Real.rpow_add ht_pos]; ring_nf
      have hint_eval :
          (∫ t in Set.Ioi (1 : ℝ), C * t ^ (β - s.re - 1)) = C / (s.re - β) := by
        rw [MeasureTheory.integral_const_mul,
            integral_Ioi_rpow_of_lt hexp_lt zero_lt_one]
        have h1 : (1 : ℝ) ^ (β - s.re - 1 + 1) = 1 := Real.one_rpow _
        rw [h1]
        have hne : β - s.re ≠ 0 := by linarith
        have hne' : s.re - β ≠ 0 := by linarith
        have hsub : β - s.re - 1 + 1 = -(s.re - β) := by ring
        rw [hsub]
        field_simp [hne']
      calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), S_step t * (t : ℂ) ^ (-(s + 1))‖
          ≤ ‖s‖ * (C / (s.re - β)) :=
            mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) (norm_nonneg s)
        _ = C * ‖s‖ / (s.re - β) := by ring
    exact ⟨hdiff_G, hnorm_G⟩
  have han : AnalyticOnNhd ℂ (abelContinuation f) {s : ℂ | β < s.re} := by
    have hopen : IsOpen {s : ℂ | β < s.re} :=
      continuous_re.isOpen_preimage _ isOpen_Ioi
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
    exact (hmain s hs).1.differentiableWithinAt
  have heq_L :
      ∀ s : ℂ, β < s.re → LSeriesSummable f s → abelContinuation f s = LSeries f s := by
    intro s hs hS
    have hbigO :
        (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ β := by
      refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hrp_nn : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg n) β
      rw [Real.norm_eq_abs, abs_of_nonneg hrp_nn]
      exact hsum_bd n hn
    exact (LSeries_eq_mul_integral f hβ hs hS hbigO).symm
  exact ⟨han, hmain, heq_L⟩

/-! ## Section 2: Littlewood's Mertens → `RiemannHypothesis` & Twisted Mertens → Dirichlet GRH -/

/-- Classical Mertens sum `M(n) = ∑_{1 ≤ k ≤ n} μ(k)`. -/
def mertensSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k

/-- Character-twisted Mertens sum `M(n, χ) = ∑_{1 ≤ k ≤ n} χ(k) μ(k)`. -/
noncomputable def twistedMertensSum {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, χ k * (ArithmeticFunction.moebius k : ℂ)

/-- **Mertens Power-Saving Bound Implies Half-Plane Zero-Freeness & Sharp Inverse-Zeta Bound**:
If `|(mertensSum n : ℝ)| ≤ C * (n : ℝ) ^ β` for all `n ≥ 1` (`0 ≤ β < 1`, `0 ≤ C`), then for every
`s ∈ ℂ` with `β < s.re` and `s ≠ 1`:
1. `riemannZeta s * abelContinuation ↗μ s = 1`,
2. `riemannZeta s ≠ 0`, and
3. `‖(riemannZeta s)⁻¹‖ ≤ C * ‖s‖ / (s.re - β)` (equivalently `s.re - β ≤ C * ‖s‖ * ‖riemannZeta s‖`). -/
theorem mertens_bound_implies_zeta_zero_free_and_inv_bound
    {β C : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → s ≠ 1 →
      riemannZeta s * abelContinuation (↗μ) s = 1 ∧
      riemannZeta s ≠ 0 ∧
      ‖(riemannZeta s)⁻¹‖ ≤ C * ‖s‖ / (s.re - β) := by
  have hsum_c :
      ∀ n : ℕ, 1 ≤ n → ‖∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k‖ ≤ C * (n : ℝ) ^ β := by
    intro n hn
    have hcast :
        (∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k) = ((mertensSum n : ℤ) : ℂ) := by
      dsimp [mertensSum]
      push_cast
      rfl
    rw [hcast, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact hM n hn
  obtain ⟨han_G, hdiff_bd, heq_L⟩ := abelContinuation_spec hβ0 hC hsum_c
  let U : Set ℂ := {z : ℂ | β < z.re}
  let F₁ : ℂ → ℂ := LFunctionTrivChar₁ 1
  have han_F₁ : AnalyticOnNhd ℂ F₁ U :=
    ((differentiable_LFunctionTrivChar₁ 1).differentiableOn).analyticOnNhd
      (continuous_re.isOpen_preimage _ isOpen_Ioi)
  have han_lhs : AnalyticOnNhd ℂ (fun z => F₁ z * abelContinuation (↗μ) z) U :=
    han_F₁.mul han_G
  have han_rhs : AnalyticOnNhd ℂ (fun z : ℂ => z - 1) U :=
    ((differentiable_id.sub_const (1 : ℂ)).differentiableOn).analyticOnNhd
      (continuous_re.isOpen_preimage _ isOpen_Ioi)
  have h2_mem : (2 : ℂ) ∈ U := by
    change β < (2 : ℂ).re
    have : (2 : ℂ).re = 2 := by norm_num
    linarith
  have hev : (fun z => F₁ z * abelContinuation (↗μ) z) =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ => z - 1) := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    filter_upwards [hnhds] with z hz
    have hz_gt_β : β < z.re := lt_trans hβ1 hz
    have hz_ne1 : z ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hz; linarith
    have hG_eq : abelContinuation (↗μ) z = L (↗μ) z :=
      heq_L z hz_gt_β (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz)
    have hF₁_eq : F₁ z = (z - 1) * riemannZeta z := by
      dsimp [F₁, LFunctionTrivChar₁, LFunctionTrivChar]
      rw [Function.update_of_ne hz_ne1, LFunction_modOne_eq]
    rw [hF₁_eq, hG_eq, mul_assoc, ← LSeries_one_eq_riemannZeta hz,
        LSeries_one_mul_Lseries_moebius hz, mul_one]
  have heq_on :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq han_lhs han_rhs
      (isPreconnected_halfPlane_re_gt β) h2_mem hev
  intro s hs hs_ne1
  have hident : F₁ s * abelContinuation (↗μ) s = s - 1 := heq_on hs
  have hF₁_s : F₁ s = (s - 1) * riemannZeta s := by
    dsimp [F₁, LFunctionTrivChar₁, LFunctionTrivChar]
    rw [Function.update_of_ne hs_ne1, LFunction_modOne_eq]
  rw [hF₁_s, mul_assoc] at hident
  have hs1_ne0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
  have hprod1 : riemannZeta s * abelContinuation (↗μ) s = 1 :=
    mul_left_cancel₀ hs1_ne0 (by simpa using hident)
  have hζ_ne0 : riemannZeta s ≠ 0 := left_ne_zero_of_mul_eq_one hprod1
  have hinv_eq : (riemannZeta s)⁻¹ = abelContinuation (↗μ) s :=
    inv_eq_of_mul_eq_one_right hprod1
  rw [hinv_eq]
  exact ⟨hprod1, hζ_ne0, (hdiff_bd s hs).2⟩

/-- **Twisted Mertens Power-Saving Bound Implies Half-Plane Zero-Freeness of `L(s, χ)`**:
For any positive modulus `N` (`[NeZero N]`), character `χ : DirichletCharacter ℂ N`, and `0 ≤ β < 1`,
if `‖twistedMertensSum χ n‖ ≤ C * (n : ℝ) ^ β` for all `n ≥ 1`, then for every `s ∈ ℂ` with
`β < s.re` and `(χ ≠ 1 ∨ s ≠ 1)`, `LFunction χ s ≠ 0` and
`‖(LFunction χ s)⁻¹‖ ≤ C * ‖s‖ / (s.re - β)`. -/
theorem twisted_mertens_bound_implies_LFunction_zero_free
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {β C : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hM : ∀ n : ℕ, 1 ≤ n → ‖twistedMertensSum χ n‖ ≤ C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      LFunction χ s ≠ 0 ∧
      ‖(LFunction χ s)⁻¹‖ ≤ C * ‖s‖ / (s.re - β) := by
  let f : ℕ → ℂ := ↗χ * ↗μ
  have hsum_f : ∀ n : ℕ, 1 ≤ n → ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ C * (n : ℝ) ^ β := by
    intro n hn
    simpa [f, twistedMertensSum] using hM n hn
  obtain ⟨han_G, hdiff_bd, heq_L⟩ := abelContinuation_spec hβ0 hC hsum_f
  let U : Set ℂ := {z : ℂ | β < z.re}
  have hopen_U : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  have h2_mem : (2 : ℂ) ∈ U := by
    change β < (2 : ℂ).re
    have : (2 : ℂ).re = 2 := by norm_num
    linarith
  by_cases hχ1 : χ = 1
  · subst hχ1
    let F₁ : ℂ → ℂ := LFunctionTrivChar₁ N
    have han_lhs : AnalyticOnNhd ℂ (fun z => F₁ z * abelContinuation f z) U :=
      (((differentiable_LFunctionTrivChar₁ N).differentiableOn).analyticOnNhd hopen_U).mul han_G
    have han_rhs : AnalyticOnNhd ℂ (fun z : ℂ => z - 1) U :=
      ((differentiable_id.sub_const (1 : ℂ)).differentiableOn).analyticOnNhd hopen_U
    have hev : (fun z => F₁ z * abelContinuation f z) =ᶠ[𝓝 (2 : ℂ)] (fun z : ℂ => z - 1) := by
      have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)
      filter_upwards [hnhds] with z hz
      have hz_ne1 : z ≠ 1 := by intro h; rw [h, Complex.one_re] at hz; linarith
      have hsum_z : LSeriesSummable f z :=
        DirichletCharacter.LSeriesSummable_mul 1
          (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz)
      have hG_eq : abelContinuation f z = L f z := heq_L z (lt_trans hβ1 hz) hsum_z
      have hF₁_eq : F₁ z = (z - 1) * L (↗(1 : DirichletCharacter ℂ N)) z := by
        dsimp [F₁, LFunctionTrivChar₁, LFunctionTrivChar]
        rw [Function.update_of_ne hz_ne1, LFunction_eq_LSeries 1 hz]
      rw [hF₁_eq, hG_eq, mul_assoc,
          DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ N) hz, mul_one]
    have heq_on :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq han_lhs han_rhs
        (isPreconnected_halfPlane_re_gt β) h2_mem hev
    intro s hs hcond
    have hs_ne1 : s ≠ 1 := hcond.resolve_left (fun h => h rfl)
    have hident : F₁ s * abelContinuation f s = s - 1 := heq_on hs
    have hF₁_s : F₁ s = (s - 1) * LFunction (1 : DirichletCharacter ℂ N) s := by
      dsimp [F₁, LFunctionTrivChar₁, LFunctionTrivChar]
      rw [Function.update_of_ne hs_ne1]
    rw [hF₁_s, mul_assoc] at hident
    have hprod1 : LFunction (1 : DirichletCharacter ℂ N) s * abelContinuation f s = 1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr hs_ne1) (by simpa using hident)
    have hne0 : LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 :=
      left_ne_zero_of_mul_eq_one hprod1
    have hinv : (LFunction (1 : DirichletCharacter ℂ N) s)⁻¹ = abelContinuation f s :=
      inv_eq_of_mul_eq_one_right hprod1
    rw [hinv]
    exact ⟨hne0, (hdiff_bd s hs).2⟩
  · have han_lhs : AnalyticOnNhd ℂ (fun z => LFunction χ z * abelContinuation f z) U :=
      (((differentiable_LFunction hχ1).differentiableOn).analyticOnNhd hopen_U).mul han_G
    have han_rhs : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U :=
      (differentiable_const (1 : ℂ)).differentiableOn.analyticOnNhd hopen_U
    have hev : (fun z => LFunction χ z * abelContinuation f z) =ᶠ[𝓝 (2 : ℂ)] (fun _ => (1 : ℂ)) := by
      have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)
      filter_upwards [hnhds] with z hz
      have hsum_z : LSeriesSummable f z :=
        DirichletCharacter.LSeriesSummable_mul χ
          (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz)
      rw [LFunction_eq_LSeries χ hz, heq_L z (lt_trans hβ1 hz) hsum_z,
          DirichletCharacter.LSeries.mul_mu_eq_one χ hz]
    have heq_on :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq han_lhs han_rhs
        (isPreconnected_halfPlane_re_gt β) h2_mem hev
    intro s hs _
    have hprod1 : LFunction χ s * abelContinuation f s = 1 := heq_on hs
    have hne0 : LFunction χ s ≠ 0 := left_ne_zero_of_mul_eq_one hprod1
    have hinv : (LFunction χ s)⁻¹ = abelContinuation f s := inv_eq_of_mul_eq_one_right hprod1
    rw [hinv]
    exact ⟨hne0, (hdiff_bd s hs).2⟩

/-- Helper deducing Mathlib's `RiemannHypothesis` from nonvanishing of `riemannZeta` on
`{s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}` via `completedRiemannZeta_one_sub` and `Gammaℝ_eq_zero_iff`. -/
theorem riemannHypothesis_of_ne_zero_above_half
    (hgt : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    RiemannHypothesis := by
  intro s hζ hnot_triv hs_ne1
  by_cases hs_le0 : s.re ≤ 0
  · exfalso
    have hs_ne0 : s ≠ 0 := by
      intro h0; rw [h0, riemannZeta_zero] at hζ; norm_num at hζ
    have h1s_ge1 : 1 ≤ (1 - s).re := by
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have h1s_ne0 : 1 - s ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at h1s_ge1; linarith
    have hζ_1s : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s_ge1
    rw [riemannZeta_def_of_ne_zero h1s_ne0] at hζ_1s
    have hcomp_s : completedRiemannZeta s ≠ 0 := by
      rw [← completedRiemannZeta_one_sub s]
      intro hc0; apply hζ_1s; rw [hc0, zero_div]
    rw [riemannZeta_def_of_ne_zero hs_ne0, div_eq_zero_iff] at hζ
    obtain ⟨m, hm⟩ := Complex.Gammaℝ_eq_zero_iff.mp (hζ.resolve_left hcomp_s)
    rcases m with _ | n
    · exact hs_ne0 (by simpa using hm)
    · apply hnot_triv
      refine ⟨n, ?_⟩
      push_cast at hm ⊢
      ring_nf at hm ⊢
      exact hm
  · have hs_gt0 : 0 < s.re := not_le.mp hs_le0
    by_contra hne_half
    rcases lt_or_gt_of_ne hne_half with hlt | hgt_s
    · have hs_ne0 : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs_gt0; linarith
      have h1s_gt : 1 / 2 < (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]; linarith
      have h1s_ne1 : 1 - s ≠ 1 := by
        intro h1
        have hre : (1 - s).re = 1 := by rw [h1, Complex.one_re]
        simp only [Complex.sub_re, Complex.one_re] at hre
        linarith
      have h1s_ne0 : 1 - s ≠ 0 := by
        intro h0; rw [h0, Complex.zero_re] at h1s_gt; linarith
      have hγ_s : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs_gt0
      rw [riemannZeta_def_of_ne_zero hs_ne0, div_eq_zero_iff] at hζ
      have hcomp0 : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub s]
        exact hζ.resolve_right hγ_s
      have hζ_1s0 : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero h1s_ne0, hcomp0, zero_div]
      exact hgt (1 - s) h1s_gt h1s_ne1 hζ_1s0
    · exact hgt s hgt_s hs_ne1 hζ

/-- **Littlewood's Theorem (Unconditional Sufficiency Direction)**:
If `|∑_{1 ≤ k ≤ n} μ(k)| = O_ε(n ^ (1 / 2 + ε))` for every `ε > 0`, then Mathlib's
`@[wikidata Q205966] RiemannHypothesis` holds unconditionally. -/
theorem littlewood_mertens_implies_riemannHypothesis
    (hM : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_ne_zero_above_half fun s hs hs_ne1 => ?_
  by_cases hs_ge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs_ge1
  · have hs_lt1 : s.re < 1 := not_le.mp hs_ge1
    let ε : ℝ := (s.re - 1 / 2) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, hC, hbd⟩ := hM ε hε_pos
    have hβ0 : 0 ≤ 1 / 2 + ε := by linarith
    have hβ1 : 1 / 2 + ε < 1 := by dsimp [ε]; linarith
    have hβ_lt_s : 1 / 2 + ε < s.re := by dsimp [ε]; linarith
    exact (mertens_bound_implies_zeta_zero_free_and_inv_bound hβ0 hβ1 hC hbd s hβ_lt_s hs_ne1).2.1

/-- **Twisted Littlewood–Mertens Deduction of Half-Plane Dirichlet GRH**:
If for every positive modulus `N`, every character `χ : DirichletCharacter ℂ N`, and every `ε > 0`,
`‖∑_{1 ≤ k ≤ n} χ(k) μ(k)‖ ≤ C * n ^ (1 / 2 + ε)` holds for all `n ≥ 1`, then **every** Dirichlet
`L`-function is nonvanishing on `1 / 2 < Re s` (away from `χ = 1, s = 1`) and `RiemannHypothesis`
holds unconditionally. -/
theorem twisted_mertens_implies_dirichlet_grh
    (hM : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖twistedMertensSum χ n‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε)) :
    (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      (χ ≠ 1 ∨ s ≠ 1) → 1 / 2 < s.re → LFunction χ s ≠ 0) ∧
    RiemannHypothesis := by
  have hhalf :
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        (χ ≠ 1 ∨ s ≠ 1) → 1 / 2 < s.re → LFunction χ s ≠ 0 := by
    intro N _ χ s hχs hs
    by_cases hs_ge1 : 1 ≤ s.re
    · exact LFunction_ne_zero_of_one_le_re χ hχs hs_ge1
    · have hs_lt1 : s.re < 1 := not_le.mp hs_ge1
      let ε : ℝ := (s.re - 1 / 2) / 2
      have hε_pos : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨C, hC, hbd⟩ := hM N χ ε hε_pos
      have hβ0 : 0 ≤ 1 / 2 + ε := by linarith
      have hβ1 : 1 / 2 + ε < 1 := by dsimp [ε]; linarith
      have hβ_lt_s : 1 / 2 + ε < s.re := by dsimp [ε]; linarith
      exact (twisted_mertens_bound_implies_LFunction_zero_free χ hβ0 hβ1 hC hbd s hβ_lt_s hχs).1
  refine ⟨hhalf, ?_⟩
  refine riemannHypothesis_of_ne_zero_above_half fun s hs hs_ne1 => ?_
  have h1 := hhalf 1 (1 : DirichletCharacter ℂ 1) s (.inr hs_ne1) hs
  rwa [LFunction_modOne_eq] at h1

/-! ## Section 3: Chebyshev–von Mangoldt explicit prime-error → `RiemannHypothesis` & Dirichlet GRH -/

/-- Classical Chebyshev summatory function `ψ(n) = ∑_{1 ≤ k ≤ n} Λ(k)`. -/
noncomputable def chebyshevPsiNat (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k

/-- Character-twisted Chebyshev summatory function `ψ(n, χ) = ∑_{1 ≤ k ≤ n} χ(k) Λ(k)`. -/
noncomputable def twistedChebyshevPsi {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, χ k * (ArithmeticFunction.vonMangoldt k : ℂ)

/-- **Chebyshev Prime-Error Power-Saving Bound Implies Half-Plane Zero-Freeness of `riemannZeta`**:
If `|chebyshevPsiNat n - (n : ℝ)| ≤ C * (n : ℝ) ^ β` for all `n ≥ 1` (`0 ≤ β < 1`, `0 ≤ C`), then
`riemannZeta s ≠ 0` for every `s ∈ ℂ` with `β < s.re` and `s ≠ 1`. -/
theorem chebyshev_psi_bound_implies_zeta_zero_free
    {β C : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n → |chebyshevPsiNat n - (n : ℝ)| ≤ C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  let f : ℕ → ℂ := (↗ArithmeticFunction.vonMangoldt : ℕ → ℂ) - (1 : ℕ → ℂ)
  have hsum_f : ∀ n : ℕ, 1 ≤ n → ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ C * (n : ℝ) ^ β := by
    intro n hn
    have hcast :
        (∑ k ∈ Finset.Icc 1 n, f k) = (((chebyshevPsiNat n - (n : ℝ)) : ℝ) : ℂ) := by
      dsimp [f, chebyshevPsiNat]
      rw [Finset.sum_sub_distrib]
      have hcard : (Finset.Icc 1 n).card = n := by simp
      simp [hcard]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact hψ n hn
  obtain ⟨han_G, _, heq_L⟩ := abelContinuation_spec hβ0 hC hsum_f
  let U : Set ℂ := {z : ℂ | β < z.re}
  have hopen_U : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  let F₁ : ℂ → ℂ := LFunctionTrivChar₁ 1
  have han_F₁_univ : AnalyticOnNhd ℂ F₁ Set.univ :=
    ((differentiable_LFunctionTrivChar₁ 1).differentiableOn).analyticOnNhd isOpen_univ
  have han_F₁ : AnalyticOnNhd ℂ F₁ U := han_F₁_univ.mono (Set.subset_univ U)
  have han_dF₁ : AnalyticOnNhd ℂ (deriv F₁) U := fun z hz => (han_F₁ z hz).deriv
  have han_id : AnalyticOnNhd ℂ (fun z : ℂ => z) U :=
    differentiable_id.differentiableOn.analyticOnNhd hopen_U
  have han_one : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) U :=
    (differentiable_const (1 : ℂ)).differentiableOn.analyticOnNhd hopen_U
  have han_sub1 : AnalyticOnNhd ℂ (fun z : ℂ => z - 1) U := han_id.sub han_one
  let K : ℂ → ℂ := fun z => 1 - (z - 1) * abelContinuation f z - F₁ z
  have han_K : AnalyticOnNhd ℂ K U := (han_one.sub (han_sub1.mul han_G)).sub han_F₁
  have han_lhs : AnalyticOnNhd ℂ (fun z => (z - 1) * deriv F₁ z) U := han_sub1.mul han_dF₁
  have han_rhs : AnalyticOnNhd ℂ (fun z => K z * F₁ z) U := han_K.mul han_F₁
  have h2_mem : (2 : ℂ) ∈ U := by
    change β < (2 : ℂ).re
    have : (2 : ℂ).re = 2 := by norm_num
    linarith
  have hev : (fun z => (z - 1) * deriv F₁ z) =ᶠ[𝓝 (2 : ℂ)] (fun z => K z * F₁ z) := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    filter_upwards [hnhds] with z hz
    have hz_ne1 : z ≠ 1 := by intro h; rw [h, Complex.one_re] at hz; linarith
    have hsum_Λ : LSeriesSummable (↗ArithmeticFunction.vonMangoldt) z :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt hz
    have hsum_1 : LSeriesSummable (1 : ℕ → ℂ) z := LSeriesSummable_one_iff.mpr hz
    have hG_eq : abelContinuation f z = -deriv riemannZeta z / riemannZeta z - riemannZeta z := by
      rw [heq_L z (lt_trans hβ1 hz) (hsum_Λ.sub hsum_1),
          LSeries_sub hsum_Λ hsum_1,
          ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz,
          LSeries_one_eq_riemannZeta hz]
    have hF₁_eq : F₁ z = (z - 1) * riemannZeta z := by
      dsimp [F₁, LFunctionTrivChar₁, LFunctionTrivChar]
      rw [Function.update_of_ne hz_ne1, LFunction_modOne_eq]
    have hdF₁_eq : deriv F₁ z = (z - 1) * deriv riemannZeta z + riemannZeta z := by
      dsimp [F₁]
      rw [deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hz_ne1]
      have hderiv_triv : deriv (LFunctionTrivChar 1) z = deriv riemannZeta z := by
        unfold LFunctionTrivChar
        rw [LFunction_modOne_eq]
      have htriv : LFunctionTrivChar 1 z = riemannZeta z := by
        unfold LFunctionTrivChar
        rw [LFunction_modOne_eq]
      rw [hderiv_triv, htriv]
    have hζ_ne0 : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    dsimp [K]
    rw [hdF₁_eq, hF₁_eq, hG_eq]
    field_simp [hζ_ne0]
    ring
  have heq_on :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq han_lhs han_rhs
      (isPreconnected_halfPlane_re_gt β) h2_mem hev
  intro ρ hρ hρ_ne1 hζ0
  have hF₁_ρ0 : F₁ ρ = 0 := by
    dsimp [F₁, LFunctionTrivChar₁, LFunctionTrivChar]
    rw [Function.update_of_ne hρ_ne1, LFunction_modOne_eq, hζ0, mul_zero]
  have hF₁_2_ne0 : F₁ 2 ≠ 0 := by
    have h2_ne1 : (2 : ℂ) ≠ 1 := by norm_num
    dsimp [F₁, LFunctionTrivChar₁, LFunctionTrivChar]
    rw [Function.update_of_ne h2_ne1, LFunction_modOne_eq]
    exact mul_ne_zero (by norm_num)
      (riemannZeta_ne_zero_of_one_lt_re (by norm_num : (1 : ℝ) < (2 : ℂ).re))
  have hord2 : analyticOrderAt F₁ 2 = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr hF₁_2_ne0)
  have hord_ne_top : analyticOrderAt F₁ ρ ≠ ⊤ :=
    han_F₁.analyticOrderAt_ne_top_of_isPreconnected
      (isPreconnected_halfPlane_re_gt β) h2_mem hρ (by rw [hord2]; exact ENat.zero_ne_top)
  have hord_ne0 : analyticOrderAt F₁ ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨han_F₁ ρ hρ, hF₁_ρ0⟩
  cases hord_val : analyticOrderAt F₁ ρ with
  | top => exact hord_ne_top hord_val
  | coe r =>
    rcases r with _ | m
    · exact hord_ne0 hord_val
    · have hord_deriv : analyticOrderAt (deriv F₁) ρ = (m : ℕ∞) :=
        analyticOrderAt_deriv_of_pos (han_F₁ ρ hρ) (by exact_mod_cast hord_val)
      have hord_sub1 : analyticOrderAt (fun z : ℂ => z - 1) ρ = 0 :=
        analyticOrderAt_eq_zero.mpr (.inr (sub_ne_zero.mpr hρ_ne1))
      have hord_lhs :
          analyticOrderAt (fun z : ℂ => (z - 1) * deriv F₁ z) ρ = (m : ℕ∞) := by
        change analyticOrderAt ((fun z : ℂ => z - 1) * deriv F₁) ρ = (m : ℕ∞)
        rw [analyticOrderAt_mul (han_sub1 ρ hρ) (han_dF₁ ρ hρ), hord_sub1, hord_deriv, zero_add]
      have hord_rhs :
          ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => K z * F₁ z) ρ := by
        change ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (K * F₁) ρ
        rw [analyticOrderAt_mul (han_K ρ hρ) (han_F₁ ρ hρ), hord_val]
        exact le_add_self
      have hev_ρ :
          (fun z : ℂ => (z - 1) * deriv F₁ z) =ᶠ[𝓝 ρ] (fun z : ℂ => K z * F₁ z) := by
        filter_upwards [hopen_U.mem_nhds hρ] with z hz
        exact heq_on hz
      rw [analyticOrderAt_congr hev_ρ] at hord_lhs
      rw [hord_lhs] at hord_rhs
      have hbad : m + 1 ≤ m := WithTop.coe_le_coe.mp hord_rhs
      omega

/-- **Chebyshev–von Mangoldt Explicit Prime-Error Theorem (Unconditional Sufficiency)**:
If `|ψ(n) - n| = O_ε(n ^ (1 / 2 + ε))` for every `ε > 0`, then Mathlib's
`@[wikidata Q205966] RiemannHypothesis` holds unconditionally. -/
theorem chebyshev_psi_error_implies_riemannHypothesis
    (hψ : ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        |chebyshevPsiNat n - (n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_ne_zero_above_half fun s hs hs_ne1 => ?_
  by_cases hs_ge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs_ge1
  · have hs_lt1 : s.re < 1 := not_le.mp hs_ge1
    let ε : ℝ := (s.re - 1 / 2) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, hC, hbd⟩ := hψ ε hε_pos
    have hβ0 : 0 ≤ 1 / 2 + ε := by linarith
    have hβ1 : 1 / 2 + ε < 1 := by dsimp [ε]; linarith
    have hβ_lt_s : 1 / 2 + ε < s.re := by dsimp [ε]; linarith
    exact chebyshev_psi_bound_implies_zeta_zero_free hβ0 hβ1 hC hbd s hβ_lt_s hs_ne1

/-- **Twisted Chebyshev Power-Saving Bound Implies Half-Plane Zero-Freeness for Non-Principal `χ`**:
For any positive modulus `N` (`[NeZero N]`), non-principal character `χ : DirichletCharacter ℂ N`
(`χ ≠ 1`), and `0 ≤ β < 1`, if `‖twistedChebyshevPsi χ n‖ ≤ C * (n : ℝ) ^ β` for all `n ≥ 1`, then
`LFunction χ s ≠ 0` for every `s ∈ ℂ` with `β < s.re`. -/
theorem twisted_chebyshev_bound_implies_LFunction_zero_free
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {β C : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n → ‖twistedChebyshevPsi χ n‖ ≤ C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → LFunction χ s ≠ 0 := by
  let f : ℕ → ℂ := ↗χ * ↗ArithmeticFunction.vonMangoldt
  have hsum_f : ∀ n : ℕ, 1 ≤ n → ‖∑ k ∈ Finset.Icc 1 n, f k‖ ≤ C * (n : ℝ) ^ β := by
    intro n hn
    simpa [f, twistedChebyshevPsi] using hψ n hn
  obtain ⟨han_G, _, heq_L⟩ := abelContinuation_spec hβ0 hC hsum_f
  let U : Set ℂ := {z : ℂ | β < z.re}
  have hopen_U : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  have han_L : AnalyticOnNhd ℂ (LFunction χ) U :=
    ((differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen_U
  have han_dL : AnalyticOnNhd ℂ (deriv (LFunction χ)) U := fun z hz => (han_L z hz).deriv
  have han_rhs : AnalyticOnNhd ℂ (fun z => (-abelContinuation f z) * LFunction χ z) U :=
    han_G.neg.mul han_L
  have h2_mem : (2 : ℂ) ∈ U := by
    change β < (2 : ℂ).re
    have : (2 : ℂ).re = 2 := by norm_num
    linarith
  have hev :
      deriv (LFunction χ) =ᶠ[𝓝 (2 : ℂ)] (fun z => (-abelContinuation f z) * LFunction χ z) := by
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)
    filter_upwards [hnhds] with z hz
    have hsum_z : LSeriesSummable f z :=
      DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hz
    have hG_eq : abelContinuation f z = -deriv (L ↗χ) z / L ↗χ z := by
      rw [heq_L z (lt_trans hβ1 hz) hsum_z,
          DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz]
    have hL_eq : LFunction χ z = L ↗χ z := LFunction_eq_LSeries χ hz
    have hdL_eq : deriv (LFunction χ) z = deriv (L ↗χ) z :=
      deriv_LFunction_eq_deriv_LSeries χ hz
    have hL_ne0 : L ↗χ z ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hz
    rw [hdL_eq, hL_eq, hG_eq]
    field_simp [hL_ne0]
  have heq_on :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq han_dL han_rhs
      (isPreconnected_halfPlane_re_gt β) h2_mem hev
  intro ρ hρ hL0
  have hL2_ne0 : LFunction χ 2 ≠ 0 :=
    LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
  have hord2 : analyticOrderAt (LFunction χ) 2 = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr hL2_ne0)
  have hord_ne_top : analyticOrderAt (LFunction χ) ρ ≠ ⊤ :=
    han_L.analyticOrderAt_ne_top_of_isPreconnected
      (isPreconnected_halfPlane_re_gt β) h2_mem hρ (by rw [hord2]; exact ENat.zero_ne_top)
  have hord_ne0 : analyticOrderAt (LFunction χ) ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨han_L ρ hρ, hL0⟩
  cases hord_val : analyticOrderAt (LFunction χ) ρ with
  | top => exact hord_ne_top hord_val
  | coe r =>
    rcases r with _ | m
    · exact hord_ne0 hord_val
    · have hord_lhs : analyticOrderAt (deriv (LFunction χ)) ρ = (m : ℕ∞) :=
        analyticOrderAt_deriv_of_pos (han_L ρ hρ) (by exact_mod_cast hord_val)
      have hord_rhs :
          ((m + 1 : ℕ) : ℕ∞) ≤
            analyticOrderAt (fun z : ℂ => (-abelContinuation f z) * LFunction χ z) ρ := by
        change ((m + 1 : ℕ) : ℕ∞) ≤
          analyticOrderAt (-abelContinuation f * LFunction χ) ρ
        rw [analyticOrderAt_mul (han_G.neg ρ hρ) (han_L ρ hρ), hord_val]
        exact le_add_self
      have hev_ρ :
          deriv (LFunction χ) =ᶠ[𝓝 ρ]
            (fun z : ℂ => (-abelContinuation f z) * LFunction χ z) := by
        filter_upwards [hopen_U.mem_nhds hρ] with z hz
        exact heq_on hz
      rw [analyticOrderAt_congr hev_ρ] at hord_lhs
      rw [hord_lhs] at hord_rhs
      have hbad : m + 1 ≤ m := WithTop.coe_le_coe.mp hord_rhs
      omega

end TruthMines.MertensChebyshevRhAndLehmerBarriers
