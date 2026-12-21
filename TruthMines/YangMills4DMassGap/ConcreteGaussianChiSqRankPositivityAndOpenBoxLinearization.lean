module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TruthMines.YangMills4DMassGap.RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge

/-!
# Concrete Multivariate Gaussian / Correlated `χ²_{D_c}` Smoothed-Rank Positivity, Fourth-Order `SU(N)` Plaquette Defect Expansion, and Unified Continuum Mass-Gap Bridge

This module discharges the latent-factor Gaussian / correlated `χ²_{D_c}` smoothed-rank positivity
obligations of `RescaledTwoBoxRankStabilityAndSweepFreeBoundaryBridge` unconditionally from
Mathlib's concrete standard normal distribution `ProbabilityTheory.gaussianReal 0 1`, proves the
exact non-asymptotic fourth-order Lie-exponential plaquette-defect quadratic expansion and trivial-
vacuum `𝔰𝔲(N)` linearization of `openBoxLieFlow`, and unifies them with the additive-loss-free
3D-interface `(J)` enclosure into a concrete two-scale continuum OS mass-gap master theorem:

1. **Concrete Standard Normal Moments (`n ≤ 8`), Centered `χ²_1` Cumulants, & Orthogonal
   Reflection Invariance (`stdNormalMeasure`, `stdNormalVecMeasure`)**:
   - Evaluates all raw moments `∫ x^n ∂(gaussianReal 0 1)` for `1 ≤ n ≤ 8` (`0, 1, 0, 3, 0, 15,
     0, 105`) and centered quadratic moments `∫ (x^2 - 1)^k` (`0, 2, 8, 60` for `k = 1..4`) via
     exact MGF differentiation (`hasDerivAt_integral_pow_mul_exp_real`).
   - Proves 2D orthogonal reflection invariance `measurePreserving_orthoReflect2D` of
     `stdNormalMeasure.prod stdNormalMeasure` via `HasGaussianLaw` + zero-covariance Gaussian
     independence, and lifts it coordinatewise to `D`-dimensional product Gaussian space
     `measurePreserving_orthoReflectVec` (plus sign-flip invariance
     `measurePreserving_neg_stdNormalVecMeasure`).

2. **Unconditional Correlated `χ²_D` Two-Box Smoothed-Rank Positivity for All `D ≥ 1` &
   `ρ ∈ [-1, 1]` (`163334Z` §3)**:
   - Constructs concrete `D`-component correlated standard Gaussian vectors
     `correlatedGaussianMinus D ρ` and `correlatedGaussianPlus D ρ` on `stdNormalTripleMeasure D`
     satisfying exact coordinatewise covariance `𝔼[G_{-,a} G_{+,b}] = ρ δ_{a,b}` across both
     positive and negative correlations `ρ ∈ [-1, 1]`, together with their `χ²_D` norms
     `chiSqCorrelatedMinus D ρ` and `chiSqCorrelatedPlus D ρ`.
   - Proves exact sign-symmetry `twoBoxSmoothedRankFunctional_chiSqCorrelated_eq_latent`,
     inductive `D`-component moments `𝔼[W²] = 2 D` and `𝔼[(Φ - Φ')⁴] = 48 D (D + 2)`, the
     universal two-step Cauchy–Schwarz `L²–L¹–L⁴` inequality
     `cube_integral_sq_le_sq_integral_abs_mul_pow_four`, the closed-form `χ²_D` Gini mean
     difference lower bound `2 D / √(3 (D + 2)) ≤ 𝔼|Φ - Φ'|`, and the exact conditional Gaussian
     regression identity `chiSqLatentPhi_conditional_regression_eq` via 2D orthogonal reflection
     invariance + Fubini (requiring zero differentiability of `smoothedRankScore`).
   - Discharges every hypothesis of `twoBoxSmoothedRankFunctional_latentFactor_ge_regression_sq`
     unconditionally in `twoBoxSmoothedRankFunctional_chiSqCorrelated_ge`, certifying
     `canonicalChiSqRankLowerBound D ρ = (D / (8 (D + 2))) * ρ² > 0` for all `D ≥ 1`, `ρ ≠ 0`,
     and `0 < ε₀ ≤ canonicalChiSqRankWidth D`, and couples directly to `osCorrelator` in
     `osCorrelator_smoothedMarginalRankWitness_ge_of_chiSqGaussian_coupling`.

3. **Non-Asymptotic Fourth-Order Quadratic Expansion of `SU(N)` Plaquette Defect & Trivial-Vacuum
   Linearization of `openBoxLieFlow` (`163334Z` §§3–4)**:
   - Proves real-linearity of `suForceProj`, exact identity action `suForceProj (I • F) = F` on
     traceless Hermitian `F ∈ 𝔰𝔲(N)`, vanishing on real multiples of `1`, and exact trivial-vacuum
     stationarity `openBoxLieFlow_one_eq_one` / `openBoxFlowPlaquetteDefect_one_eq_zero`.
   - Proves the non-asymptotic fourth-order Taylor remainder bound
     `abs_unitaryExp_plaquetteDefect_sub_quadratic_le`:
     `|(1 - Re Tr(exp(i s F)) / N) - (s² / (2 N)) ‖F‖_HS²| ≤ (s⁴ / (24 N)) ‖F‖_HS⁴` for every
     Hermitian `F ∈ M_N(ℂ)` and `s ∈ ℝ`, yielding explicit `‖F‖_HS⁴ / (12 β)` weak-coupling
     quadratic convergence of `2 N β * Y` at `s = β^{-1/2}`.

4. **Unified `(J) + (U)` Continuum OS Mass-Gap Master Bridge via Concrete Correlated
   `χ²_{N²-1}` Two-Box Coupling**:
   - `exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling`:
     combines additive-loss-free 3D finite-anchor `(J)` coercivity with rescaled `L¹` coupling of
     `openBoxFlowPlaquetteDefect` to `chiSqCorrelatedMinus/Plus (N² - 1) (ρ_k)` (`0 < ρ₀ ≤ |ρ_k|`),
     automatically certifying `c_uv = ((N² - 1) / (16 (N² + 1))) * ρ₀² ∈ (0, 1]` and constructing
     the continuum OS Hilbert space with two-sided mass gap.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory ProbabilityTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

noncomputable abbrev stdNormalMeasure : Measure ℝ :=
  gaussianReal 0 1

theorem integrable_pow_stdNormalMeasure (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) stdNormalMeasure := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hlp : MemLp (id : ℝ → ℝ) (n : NNReal) stdNormalMeasure :=
      memLp_id_gaussianReal (n : NNReal)
    have hnorm := hlp.integrable_norm_pow (by exact_mod_cast hn.ne')
    refine hnorm.mono (measurable_id.pow_const n).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    simp [norm_pow]

theorem integrable_id_stdNormalMeasure :
    Integrable (fun x : ℝ => x) stdNormalMeasure := by
  simpa using integrable_pow_stdNormalMeasure 1

private theorem stdNormal_all_mem_interior (t : ℝ) :
    t ∈ interior (integrableExpSet (id : ℝ → ℝ) stdNormalMeasure) := by
  rw [integrableExpSet_id_gaussianReal, interior_univ]
  trivial

private theorem stdNormal_mgf_eq (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x) ∂stdNormalMeasure) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))) t
  simpa [mgf] using h

private theorem hasDerivAt_exp_half_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
    ring
  convert h1.exp using 1
  ring

private theorem stdNormal_moment_gen_step (n : ℕ) {P P' : ℝ → ℝ}
    (h_prev : ∀ s : ℝ,
      (∫ x : ℝ, x ^ n * Real.exp (s * x) ∂stdNormalMeasure) = P s * Real.exp (s ^ 2 / 2))
    (hP : ∀ s : ℝ, HasDerivAt P (P' s) s) (t : ℝ) :
    (∫ x : ℝ, x ^ (n + 1) * Real.exp (t * x) ∂stdNormalMeasure) =
      (P' t + t * P t) * Real.exp (t ^ 2 / 2) := by
  have hd_int := hasDerivAt_integral_pow_mul_exp_real (stdNormal_all_mem_interior t) n
  simp only [id_eq] at hd_int
  have hfn :
      (fun s : ℝ => ∫ x : ℝ, x ^ n * Real.exp (s * x) ∂stdNormalMeasure) =
        fun s : ℝ => P s * Real.exp (s ^ 2 / 2) :=
    funext h_prev
  rw [hfn] at hd_int
  have hd_rhs :
      HasDerivAt (fun s : ℝ => P s * Real.exp (s ^ 2 / 2))
        ((P' t + t * P t) * Real.exp (t ^ 2 / 2)) t := by
    convert (hP t).mul (hasDerivAt_exp_half_sq t) using 1
    ring
  exact hd_int.unique hd_rhs

private theorem stdNormal_moment_eval_zero (n : ℕ) {P : ℝ → ℝ}
    (h_gen : ∀ s : ℝ,
      (∫ x : ℝ, x ^ n * Real.exp (s * x) ∂stdNormalMeasure) = P s * Real.exp (s ^ 2 / 2)) :
    (∫ x : ℝ, x ^ n ∂stdNormalMeasure) = P 0 := by
  have h0 := h_gen 0
  simp only [zero_mul, Real.exp_zero, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  exact h0

private theorem stdNormal_gen_0 (s : ℝ) :
    (∫ x : ℝ, x ^ 0 * Real.exp (s * x) ∂stdNormalMeasure) =
      (1 : ℝ) * Real.exp (s ^ 2 / 2) := by
  simp only [pow_zero, one_mul]
  exact stdNormal_mgf_eq s

private theorem stdNormal_gen_1 (s : ℝ) :
    (∫ x : ℝ, x ^ 1 * Real.exp (s * x) ∂stdNormalMeasure) =
      s * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 0 stdNormal_gen_0 (fun u => hasDerivAt_const u (1 : ℝ)) s
  exact h.trans (by ring)

private theorem stdNormal_gen_2 (s : ℝ) :
    (∫ x : ℝ, x ^ 2 * Real.exp (s * x) ∂stdNormalMeasure) =
      (1 + s ^ 2) * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 1 stdNormal_gen_1 (fun u => hasDerivAt_id u) s
  exact h.trans (by ring)

private theorem stdNormal_gen_3 (s : ℝ) :
    (∫ x : ℝ, x ^ 3 * Real.exp (s * x) ∂stdNormalMeasure) =
      (3 * s + s ^ 3) * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 2 stdNormal_gen_2
    (fun u => (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)) s
  exact h.trans (by ring)

private theorem stdNormal_gen_4 (s : ℝ) :
    (∫ x : ℝ, x ^ 4 * Real.exp (s * x) ∂stdNormalMeasure) =
      (3 + 6 * s ^ 2 + s ^ 4) * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 3 stdNormal_gen_3
    (fun u => ((hasDerivAt_id' u).const_mul (3 : ℝ)).fun_add (hasDerivAt_pow 3 u)) s
  exact h.trans (by ring)

private theorem stdNormal_gen_5 (s : ℝ) :
    (∫ x : ℝ, x ^ 5 * Real.exp (s * x) ∂stdNormalMeasure) =
      (15 * s + 10 * s ^ 3 + s ^ 5) * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 4 stdNormal_gen_4
    (fun u => ((hasDerivAt_const u (3 : ℝ)).fun_add
      ((hasDerivAt_pow 2 u).const_mul (6 : ℝ))).fun_add (hasDerivAt_pow 4 u)) s
  exact h.trans (by ring)

private theorem stdNormal_gen_6 (s : ℝ) :
    (∫ x : ℝ, x ^ 6 * Real.exp (s * x) ∂stdNormalMeasure) =
      (15 + 45 * s ^ 2 + 15 * s ^ 4 + s ^ 6) * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 5 stdNormal_gen_5
    (fun u => (((hasDerivAt_id' u).const_mul (15 : ℝ)).fun_add
      ((hasDerivAt_pow 3 u).const_mul (10 : ℝ))).fun_add (hasDerivAt_pow 5 u)) s
  exact h.trans (by ring)

private theorem stdNormal_gen_7 (s : ℝ) :
    (∫ x : ℝ, x ^ 7 * Real.exp (s * x) ∂stdNormalMeasure) =
      (105 * s + 105 * s ^ 3 + 21 * s ^ 5 + s ^ 7) * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 6 stdNormal_gen_6
    (fun u => (((hasDerivAt_const u (15 : ℝ)).fun_add
      ((hasDerivAt_pow 2 u).const_mul (45 : ℝ))).fun_add
      ((hasDerivAt_pow 4 u).const_mul (15 : ℝ))).fun_add (hasDerivAt_pow 6 u)) s
  exact h.trans (by ring)

private theorem stdNormal_gen_8 (s : ℝ) :
    (∫ x : ℝ, x ^ 8 * Real.exp (s * x) ∂stdNormalMeasure) =
      (105 + 420 * s ^ 2 + 210 * s ^ 4 + 28 * s ^ 6 + s ^ 8) * Real.exp (s ^ 2 / 2) := by
  have h := stdNormal_moment_gen_step 7 stdNormal_gen_7
    (fun u => ((((hasDerivAt_id' u).const_mul (105 : ℝ)).fun_add
      ((hasDerivAt_pow 3 u).const_mul (105 : ℝ))).fun_add
      ((hasDerivAt_pow 5 u).const_mul (21 : ℝ))).fun_add (hasDerivAt_pow 7 u)) s
  exact h.trans (by ring)

theorem integral_stdNormal_id : (∫ x : ℝ, x ∂stdNormalMeasure) = 0 := by
  have h := stdNormal_moment_eval_zero 1 stdNormal_gen_1
  simpa only [pow_one] using h

theorem integral_stdNormal_pow_two : (∫ x : ℝ, x ^ 2 ∂stdNormalMeasure) = 1 := by
  have h := stdNormal_moment_eval_zero 2 stdNormal_gen_2
  norm_num at h
  exact h

theorem integral_stdNormal_pow_three : (∫ x : ℝ, x ^ 3 ∂stdNormalMeasure) = 0 := by
  have h := stdNormal_moment_eval_zero 3 stdNormal_gen_3
  norm_num at h
  exact h

theorem integral_stdNormal_pow_four : (∫ x : ℝ, x ^ 4 ∂stdNormalMeasure) = 3 := by
  have h := stdNormal_moment_eval_zero 4 stdNormal_gen_4
  norm_num at h
  exact h

theorem integral_stdNormal_pow_five : (∫ x : ℝ, x ^ 5 ∂stdNormalMeasure) = 0 := by
  have h := stdNormal_moment_eval_zero 5 stdNormal_gen_5
  norm_num at h
  exact h

theorem integral_stdNormal_pow_six : (∫ x : ℝ, x ^ 6 ∂stdNormalMeasure) = 15 := by
  have h := stdNormal_moment_eval_zero 6 stdNormal_gen_6
  norm_num at h
  exact h

theorem integral_stdNormal_pow_seven : (∫ x : ℝ, x ^ 7 ∂stdNormalMeasure) = 0 := by
  have h := stdNormal_moment_eval_zero 7 stdNormal_gen_7
  norm_num at h
  exact h

theorem integral_stdNormal_pow_eight : (∫ x : ℝ, x ^ 8 ∂stdNormalMeasure) = 105 := by
  have h := stdNormal_moment_eval_zero 8 stdNormal_gen_8
  norm_num at h
  exact h

theorem integral_stdNormal_sq_sub_one :
    (∫ x : ℝ, (x ^ 2 - 1) ∂stdNormalMeasure) = 0 := by
  rw [integral_sub (integrable_pow_stdNormalMeasure 2) (integrable_const 1),
    integral_stdNormal_pow_two, integral_const]
  simp

theorem integral_stdNormal_sq_sub_one_sq :
    (∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂stdNormalMeasure) = 2 := by
  have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 2) =
      fun x => (x ^ 4 - (2 : ℝ) * x ^ 2) + (1 : ℝ) := by
    funext x; ring
  have hi4 : Integrable (fun x : ℝ => x ^ 4) stdNormalMeasure := integrable_pow_stdNormalMeasure 4
  have hi2 : Integrable (fun x : ℝ => (2 : ℝ) * x ^ 2) stdNormalMeasure :=
    (integrable_pow_stdNormalMeasure 2).const_mul (2 : ℝ)
  have hi42 : Integrable (fun x : ℝ => x ^ 4 - (2 : ℝ) * x ^ 2) stdNormalMeasure := hi4.sub hi2
  rw [hexp, integral_add hi42 (integrable_const (1 : ℝ)),
    integral_sub hi4 hi2, integral_const_mul,
    integral_stdNormal_pow_four, integral_stdNormal_pow_two, integral_const]
  simp
  norm_num

theorem integral_stdNormal_sq_sub_one_cube :
    (∫ x : ℝ, (x ^ 2 - 1) ^ 3 ∂stdNormalMeasure) = 8 := by
  have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 3) =
      fun x => ((x ^ 6 - (3 : ℝ) * x ^ 4) + (3 : ℝ) * x ^ 2) - (1 : ℝ) := by
    funext x; ring
  have hi6 : Integrable (fun x : ℝ => x ^ 6) stdNormalMeasure := integrable_pow_stdNormalMeasure 6
  have hi4 : Integrable (fun x : ℝ => (3 : ℝ) * x ^ 4) stdNormalMeasure :=
    (integrable_pow_stdNormalMeasure 4).const_mul (3 : ℝ)
  have hi2 : Integrable (fun x : ℝ => (3 : ℝ) * x ^ 2) stdNormalMeasure :=
    (integrable_pow_stdNormalMeasure 2).const_mul (3 : ℝ)
  have h1 : Integrable (fun x : ℝ => x ^ 6 - (3 : ℝ) * x ^ 4) stdNormalMeasure := hi6.sub hi4
  have h2 : Integrable (fun x : ℝ => (x ^ 6 - (3 : ℝ) * x ^ 4) + (3 : ℝ) * x ^ 2) stdNormalMeasure :=
    h1.add hi2
  rw [hexp, integral_sub h2 (integrable_const (1 : ℝ)),
    integral_add h1 hi2, integral_sub hi6 hi4,
    integral_const_mul, integral_const_mul,
    integral_stdNormal_pow_six, integral_stdNormal_pow_four, integral_stdNormal_pow_two,
    integral_const]
  simp
  norm_num

theorem integral_stdNormal_sq_sub_one_pow_four :
    (∫ x : ℝ, (x ^ 2 - 1) ^ 4 ∂stdNormalMeasure) = 60 := by
  have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 4) =
      fun x => (((x ^ 8 - (4 : ℝ) * x ^ 6) + (6 : ℝ) * x ^ 4) - (4 : ℝ) * x ^ 2) + (1 : ℝ) := by
    funext x; ring
  have hi8 : Integrable (fun x : ℝ => x ^ 8) stdNormalMeasure := integrable_pow_stdNormalMeasure 8
  have hi6 : Integrable (fun x : ℝ => (4 : ℝ) * x ^ 6) stdNormalMeasure :=
    (integrable_pow_stdNormalMeasure 6).const_mul (4 : ℝ)
  have hi4 : Integrable (fun x : ℝ => (6 : ℝ) * x ^ 4) stdNormalMeasure :=
    (integrable_pow_stdNormalMeasure 4).const_mul (6 : ℝ)
  have hi2 : Integrable (fun x : ℝ => (4 : ℝ) * x ^ 2) stdNormalMeasure :=
    (integrable_pow_stdNormalMeasure 2).const_mul (4 : ℝ)
  have h1 : Integrable (fun x : ℝ => x ^ 8 - (4 : ℝ) * x ^ 6) stdNormalMeasure := hi8.sub hi6
  have h2 : Integrable (fun x : ℝ => (x ^ 8 - (4 : ℝ) * x ^ 6) + (6 : ℝ) * x ^ 4) stdNormalMeasure :=
    h1.add hi4
  have h3 : Integrable (fun x : ℝ => ((x ^ 8 - (4 : ℝ) * x ^ 6) + (6 : ℝ) * x ^ 4) - (4 : ℝ) * x ^ 2)
      stdNormalMeasure := h2.sub hi2
  rw [hexp, integral_add h3 (integrable_const (1 : ℝ)),
    integral_sub h2 hi2, integral_add h1 hi4, integral_sub hi8 hi6,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_stdNormal_pow_eight, integral_stdNormal_pow_six,
    integral_stdNormal_pow_four, integral_stdNormal_pow_two, integral_const]
  simp
  norm_num

def orthoReflect2D (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c * p.1 + s * p.2, s * p.1 - c * p.2)

theorem orthoReflect2D_involutive {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p : ℝ × ℝ) :
    orthoReflect2D c s (orthoReflect2D c s p) = p := by
  ext <;> dsimp [orthoReflect2D]
  · calc c * (c * p.1 + s * p.2) + s * (s * p.1 - c * p.2)
        = (c ^ 2 + s ^ 2) * p.1 := by ring
      _ = p.1 := by rw [hcs, one_mul]
  · calc s * (c * p.1 + s * p.2) - c * (s * p.1 - c * p.2)
        = (c ^ 2 + s ^ 2) * p.2 := by ring
      _ = p.2 := by rw [hcs, one_mul]

theorem measurePreserving_orthoReflect2D {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (orthoReflect2D c s)
      (stdNormalMeasure.prod stdNormalMeasure) (stdNormalMeasure.prod stdNormalMeasure) := by
  set γ := stdNormalMeasure
  set γ₂ := γ.prod γ
  have hm_fst : Measure.map Prod.fst γ₂ = γ := by simp [γ₂, γ]
  have hm_snd : Measure.map Prod.snd γ₂ = γ := by simp [γ₂, γ]
  have hindep : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[γ₂] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [hm_fst, hm_snd, γ₂]
  have hlaw_fst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) γ₂ :=
    ⟨measurable_fst.aemeasurable, hm_fst⟩
  have hlaw_snd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) γ₂ :=
    ⟨measurable_snd.aemeasurable, hm_snd⟩
  have hg_fst : HasGaussianLaw (Prod.fst : ℝ × ℝ → ℝ) γ₂ := hlaw_fst.hasGaussianLaw
  have hg_snd : HasGaussianLaw (Prod.snd : ℝ × ℝ → ℝ) γ₂ := hlaw_snd.hasGaussianLaw
  have hg_pair : HasGaussianLaw (fun p : ℝ × ℝ => (p.1, p.2)) γ₂ :=
    hindep.hasGaussianLaw hg_fst hg_snd
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + s • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s • ContinuousLinearMap.fst ℝ ℝ ℝ - c • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_eq : (fun p : ℝ × ℝ => L (p.1, p.2)) = orthoReflect2D c s := by
    funext p
    simp [L, orthoReflect2D, sub_eq_add_neg]
  have hg_rot : HasGaussianLaw (orthoReflect2D c s) γ₂ := by
    rw [← hL_eq]
    exact hg_pair.map_fun L
  set U : ℝ × ℝ → ℝ := fun p => c * p.1 + s * p.2
  set V : ℝ × ℝ → ℝ := fun p => s * p.1 - c * p.2
  have hUV : orthoReflect2D c s = fun p => (U p, V p) := rfl
  have hlp_fst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 γ₂ := hg_fst.memLp_two
  have hlp_snd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 γ₂ := hg_snd.memLp_two
  have hvar_fst : Var[Prod.fst; γ₂] = 1 := by
    rw [hlaw_fst.variance_eq, variance_id_gaussianReal]
    norm_num
  have hvar_snd : Var[Prod.snd; γ₂] = 1 := by
    rw [hlaw_snd.variance_eq, variance_id_gaussianReal]
    norm_num
  have hcov0 : cov[Prod.fst, Prod.snd; γ₂] = 0 := hindep.covariance_eq_zero hlp_fst hlp_snd
  have hcov_UV : cov[U, V; γ₂] = 0 := by
    have hU_add : U = (fun p => c * p.1) + (fun p => s * p.2) := rfl
    have hV_add : V = (fun p => s * p.1) + (fun p => (-c) * p.2) := by
      funext p; dsimp [V]; ring
    rw [hU_add, hV_add,
      covariance_add_left (hlp_fst.const_mul c) (hlp_snd.const_mul s)
        ((hlp_fst.const_mul s).add (hlp_snd.const_mul (-c))),
      covariance_add_right (hlp_fst.const_mul c) (hlp_fst.const_mul s) (hlp_snd.const_mul (-c)),
      covariance_add_right (hlp_snd.const_mul s) (hlp_fst.const_mul s) (hlp_snd.const_mul (-c)),
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_self measurable_fst.aemeasurable,
      covariance_self measurable_snd.aemeasurable,
      covariance_comm Prod.snd Prod.fst, hcov0, hvar_fst, hvar_snd]
    ring
  have hindep_UV : U ⟂ᵢ[γ₂] V := hg_rot.indepFun_of_covariance_eq_zero hcov_UV
  have hmap_U : Measure.map U γ₂ = γ := by
    have h1 := gaussianReal_add_gaussianReal_of_indepFun
      (X := fun p : ℝ × ℝ => c * p.1) (Y := fun p : ℝ × ℝ => s * p.2)
      (hindep.comp (measurable_const_mul c) (measurable_const_mul s))
      (gaussianReal_const_mul hlaw_fst c) (gaussianReal_const_mul hlaw_snd s)
    have hU_eq : ((fun p : ℝ × ℝ => c * p.1) + (fun p : ℝ × ℝ => s * p.2)) = U := rfl
    rw [hU_eq] at h1
    rw [h1]
    congr 1
    · ring
    · ext; push_cast; simpa [sq] using hcs
  have hmap_V : Measure.map V γ₂ = γ := by
    have h1 := gaussianReal_add_gaussianReal_of_indepFun
      (X := fun p : ℝ × ℝ => s * p.1) (Y := fun p : ℝ × ℝ => (-c) * p.2)
      (hindep.comp (measurable_const_mul s) (measurable_const_mul (-c)))
      (gaussianReal_const_mul hlaw_fst s) (gaussianReal_const_mul hlaw_snd (-c))
    have hV_eq : ((fun p : ℝ × ℝ => s * p.1) + (fun p : ℝ × ℝ => (-c) * p.2)) = V := by
      funext p; dsimp [V]; ring
    rw [hV_eq] at h1
    rw [h1]
    congr 1
    · ring
    · ext; push_cast; nlinarith [hcs]
  have hmU : Measurable U :=
    (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  have hmV : Measurable V :=
    (measurable_const.mul measurable_fst).sub (measurable_const.mul measurable_snd)
  refine ⟨hmU.prodMk hmV, ?_⟩
  rw [hUV, hindep_UV.map_prod_eq_prod_map_map hmU.aemeasurable hmV.aemeasurable, hmap_U, hmap_V]

noncomputable def stdNormalVecMeasure (D : ℕ) : Measure (Fin D → ℝ) :=
  Measure.pi (fun _ : Fin D => stdNormalMeasure)

instance instIsProbabilityMeasureStdNormalVecMeasure (D : ℕ) :
    IsProbabilityMeasure (stdNormalVecMeasure D) := by
  unfold stdNormalVecMeasure
  infer_instance

theorem measurePreserving_neg_stdNormalVecMeasure (D : ℕ) :
    MeasurePreserving (fun v : Fin D → ℝ => -v)
      (stdNormalVecMeasure D) (stdNormalVecMeasure D) := by
  have hneg1 : MeasurePreserving (fun x : ℝ => -x) stdNormalMeasure stdNormalMeasure := by
    refine ⟨measurable_neg, ?_⟩
    simpa [stdNormalMeasure] using (gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal)))
  exact measurePreserving_pi _ _ (fun _ : Fin D => hneg1)

def orthoReflectVec (D : ℕ) (c s : ℝ)
    (p : (Fin D → ℝ) × (Fin D → ℝ)) : (Fin D → ℝ) × (Fin D → ℝ) :=
  (fun a => c * p.1 a + s * p.2 a, fun a => s * p.1 a - c * p.2 a)

theorem orthoReflectVec_involutive (D : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (p : (Fin D → ℝ) × (Fin D → ℝ)) :
    orthoReflectVec D c s (orthoReflectVec D c s p) = p := by
  ext a
  · exact congrArg Prod.fst (orthoReflect2D_involutive hcs (p.1 a, p.2 a))
  · exact congrArg Prod.snd (orthoReflect2D_involutive hcs (p.1 a, p.2 a))

theorem measurePreserving_orthoReflectVec (D : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (orthoReflectVec D c s)
      ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D))
      ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin D)
  have hmp_e : MeasurePreserving e
      (Measure.pi (fun _ : Fin D => stdNormalMeasure.prod stdNormalMeasure))
      ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin D)
      (fun _ => stdNormalMeasure) (fun _ => stdNormalMeasure)
  have hmp_pi :
      MeasurePreserving (fun w : Fin D → ℝ × ℝ => fun a => orthoReflect2D c s (w a))
        (Measure.pi (fun _ : Fin D => stdNormalMeasure.prod stdNormalMeasure))
        (Measure.pi (fun _ : Fin D => stdNormalMeasure.prod stdNormalMeasure)) :=
    measurePreserving_pi _ _ (fun _ : Fin D => measurePreserving_orthoReflect2D hcs)
  have hcomp := hmp_e.comp (hmp_pi.comp (hmp_e.symm e))
  have hfn_eq :
      (e ∘ (fun w : Fin D → ℝ × ℝ => fun a => orthoReflect2D c s (w a)) ∘ e.symm) =
        orthoReflectVec D c s := by
    funext p
    rfl
  rwa [hfn_eq] at hcomp

theorem integrable_eval_pow_stdNormalVecMeasure (D : ℕ) (a : Fin D) (n : ℕ) :
    Integrable (fun z : Fin D → ℝ => (z a) ^ n) (stdNormalVecMeasure D) := by
  have hmp : MeasurePreserving (Function.eval a) (stdNormalVecMeasure D) stdNormalMeasure :=
    measurePreserving_eval (fun _ : Fin D => stdNormalMeasure) a
  exact (hmp.integrable_comp_of_integrable (integrable_pow_stdNormalMeasure n))


/-! ## Section 2: Unconditional Correlated `χ²_D` Two-Box Smoothed-Rank Positivity for All
`D ≥ 1` and `ρ ∈ [-1, 1]` (`163334Z` §3) -/

private theorem measurePreserving_integral_comp
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.aemeasurable hg.aestronglyMeasurable]

private theorem measurePreserving_fst_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    MeasurePreserving Prod.fst (μ.prod ν) μ :=
  ⟨measurable_fst, by simp⟩

private theorem measurePreserving_snd_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SigmaFinite ν] :
    MeasurePreserving Prod.snd (μ.prod ν) ν :=
  ⟨measurable_snd, by simp⟩

private theorem integrable_fst_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : α × β => f p.1) (μ.prod ν) :=
  (measurePreserving_fst_prod μ ν).integrable_comp_of_integrable hf

private theorem integrable_snd_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {ν : Measure β} [IsProbabilityMeasure μ] [SigmaFinite ν]
    {g : β → ℝ} (hg : Integrable g ν) :
    Integrable (fun p : α × β => g p.2) (μ.prod ν) :=
  (measurePreserving_snd_prod μ ν).integrable_comp_of_integrable hg

private theorem integral_fst_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) :
    (∫ p : α × β, f p.1 ∂(μ.prod ν)) = ∫ x, f x ∂μ :=
  measurePreserving_integral_comp (measurePreserving_fst_prod μ ν) hf

private theorem integral_snd_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {ν : Measure β} [IsProbabilityMeasure μ] [SigmaFinite ν]
    {g : β → ℝ} (hg : Measurable g) :
    (∫ p : α × β, g p.2 ∂(μ.prod ν)) = ∫ y, g y ∂ν :=
  measurePreserving_integral_comp (measurePreserving_snd_prod μ ν) hg

private theorem integral_add3
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ x, (f₁ x + f₂ x) + f₃ x ∂μ) =
      (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) := by
  have h₁₂ : Integrable (fun x => f₁ x + f₂ x) μ := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private theorem integral_add4
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + f₂ x) + (f₃ x + f₄ x) ∂μ) =
      ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) + ((∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ)) := by
  have h₁₂ : Integrable (fun x => f₁ x + f₂ x) μ := h₁.add h₂
  have h₃₄ : Integrable (fun x => f₃ x + f₄ x) μ := h₃.add h₄
  rw [integral_add h₁₂ h₃₄, integral_add h₁ h₂, integral_add h₃ h₄]

private theorem integral_add5
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) :
    (∫ x, (((f₁ x + f₂ x) + f₃ x) + f₄ x) + f₅ x ∂μ) =
      ((((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) + (∫ x, f₃ x ∂μ)) + (∫ x, f₄ x ∂μ)) +
        (∫ x, f₅ x ∂μ) := by
  have h₁₂ : Integrable (fun x => f₁ x + f₂ x) μ := h₁.add h₂
  have h₁₂₃ : Integrable (fun x => (f₁ x + f₂ x) + f₃ x) μ := h₁₂.add h₃
  have h₁₂₃₄ : Integrable (fun x => ((f₁ x + f₂ x) + f₃ x) + f₄ x) μ := h₁₂₃.add h₄
  rw [integral_add h₁₂₃₄ h₅, integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

/-- Three-vector product sample space `(z, (ξ_-, ξ_+))` for `D`-component correlated standard
Gaussian pairs `(G_-, G_+)`. -/
abbrev stdNormalTripleSpace (D : ℕ) : Type :=
  (Fin D → ℝ) × ((Fin D → ℝ) × (Fin D → ℝ))

/-- Product Gaussian probability measure `𝒩(0, I_D) ⊗ (𝒩(0, I_D) ⊗ 𝒩(0, I_D))` on
`stdNormalTripleSpace D`. -/
noncomputable def stdNormalTripleMeasure (D : ℕ) : Measure (stdNormalTripleSpace D) :=
  (stdNormalVecMeasure D).prod ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D))

instance instIsProbabilityMeasureStdNormalTripleMeasure (D : ℕ) :
    IsProbabilityMeasure (stdNormalTripleMeasure D) := by
  unfold stdNormalTripleMeasure
  infer_instance

/-- Unit sign `corrSign ρ ∈ {1, -1}` satisfying `corrSign ρ * |ρ| = ρ` and `(corrSign ρ)² = 1`. -/
noncomputable def corrSign (ρ : ℝ) : ℝ :=
  if 0 ≤ ρ then 1 else -1

theorem corrSign_sq (ρ : ℝ) : (corrSign ρ) ^ 2 = 1 := by
  unfold corrSign
  by_cases h : 0 ≤ ρ <;> simp [h]

theorem corrSign_mul_abs (ρ : ℝ) : corrSign ρ * |ρ| = ρ := by
  unfold corrSign
  by_cases h : 0 ≤ ρ
  · simp [h, abs_of_nonneg h]
  · have hlt : ρ < 0 := lt_of_not_ge h
    simp [h, abs_of_neg hlt]

/-- First `D`-component standard Gaussian vector
`G_{-,a}(z, ξ_-, ξ_+) = √|ρ| z_a + √(1 - |ρ|) ξ_{-,a}`. -/
noncomputable def correlatedGaussianMinus (D : ℕ) (ρ : ℝ)
    (q : stdNormalTripleSpace D) (a : Fin D) : ℝ :=
  Real.sqrt |ρ| * q.1 a + Real.sqrt (1 - |ρ|) * q.2.1 a

/-- Second `D`-component standard Gaussian vector
`G_{+,a}(z, ξ_-, ξ_+) = corrSign(ρ) √|ρ| z_a + √(1 - |ρ|) ξ_{+,a}`, achieving exact coordinatewise
covariance `𝔼[G_{-,a} G_{+,b}] = ρ δ_{a,b}` for all `ρ ∈ [-1, 1]`. -/
noncomputable def correlatedGaussianPlus (D : ℕ) (ρ : ℝ)
    (q : stdNormalTripleSpace D) (a : Fin D) : ℝ :=
  corrSign ρ * Real.sqrt |ρ| * q.1 a + Real.sqrt (1 - |ρ|) * q.2.2 a

/-- Correlated `χ²_D` norm `‖G_-‖₂² = ∑_a G_{-,a}²` on `stdNormalTripleSpace D`. -/
noncomputable def chiSqCorrelatedMinus (D : ℕ) (ρ : ℝ) (q : stdNormalTripleSpace D) : ℝ :=
  ∑ a : Fin D, (correlatedGaussianMinus D ρ q a) ^ 2

/-- Correlated `χ²_D` norm `‖G_+‖₂² = ∑_a G_{+,a}²` on `stdNormalTripleSpace D`. -/
noncomputable def chiSqCorrelatedPlus (D : ℕ) (ρ : ℝ) (q : stdNormalTripleSpace D) : ℝ :=
  ∑ a : Fin D, (correlatedGaussianPlus D ρ q a) ^ 2

/-- Latent-factor `χ²_D` kernel `Φ_{D,r}(z, ξ) = ∑_a (√r z_a + √(1 - r) ξ_a)²` (`r ≥ 0`). -/
noncomputable def chiSqLatentPhi (D : ℕ) (r : ℝ)
    (p : (Fin D → ℝ) × (Fin D → ℝ)) : ℝ :=
  ∑ a : Fin D, (Real.sqrt r * p.1 a + Real.sqrt (1 - r) * p.2 a) ^ 2

/-- Centered `D`-component quadratic regressor `W_D(z) = ∑_a (z_a² - 1)`. -/
def chiSqLatentW (D : ℕ) (z : Fin D → ℝ) : ℝ :=
  ∑ a : Fin D, ((z a) ^ 2 - 1)

/-- Standard unrotated `χ²_D` sum `∑_a u_a²`. -/
def stdChiSqSum (D : ℕ) (u : Fin D → ℝ) : ℝ :=
  ∑ a : Fin D, (u a) ^ 2

theorem stdChiSqSum_eq_chiSqLatentW_add (D : ℕ) (u : Fin D → ℝ) :
    stdChiSqSum D u = chiSqLatentW D u + (D : ℝ) := by
  unfold stdChiSqSum chiSqLatentW
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  ring

theorem integral_eval_stdNormalVecMeasure_eq_zero (D : ℕ) (a : Fin D) :
    (∫ z : Fin D → ℝ, z a ∂(stdNormalVecMeasure D)) = 0 := by
  have hmp : MeasurePreserving (Function.eval a) (stdNormalVecMeasure D) stdNormalMeasure :=
    measurePreserving_eval (fun _ : Fin D => stdNormalMeasure) a
  exact (measurePreserving_integral_comp hmp measurable_id).trans integral_stdNormal_id

theorem integral_eval_sq_stdNormalVecMeasure_eq_one (D : ℕ) (a : Fin D) :
    (∫ z : Fin D → ℝ, (z a) ^ 2 ∂(stdNormalVecMeasure D)) = 1 := by
  have hmp : MeasurePreserving (Function.eval a) (stdNormalVecMeasure D) stdNormalMeasure :=
    measurePreserving_eval (fun _ : Fin D => stdNormalMeasure) a
  exact (measurePreserving_integral_comp hmp (measurable_id.pow_const 2)).trans
    integral_stdNormal_pow_two

theorem integral_eval_mul_stdNormalVecMeasure_eq (D : ℕ) (a b : Fin D) :
    (∫ z : Fin D → ℝ, z a * z b ∂(stdNormalVecMeasure D)) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, ← sq]
    exact integral_eval_sq_stdNormalVecMeasure_eq_one D a
  · simp only [hab, ↓reduceIte]
    have hindep_all : iIndepFun (fun (i : Fin D) (z : Fin D → ℝ) => z i) (stdNormalVecMeasure D) :=
      iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    have hindep : (fun z : Fin D → ℝ => z a) ⟂ᵢ[stdNormalVecMeasure D] (fun z => z b) :=
      hindep_all.indepFun hab
    have hma : Measurable (fun z : Fin D → ℝ => z a) := measurable_pi_apply a
    have hmb : Measurable (fun z : Fin D → ℝ => z b) := measurable_pi_apply b
    have hmp_pair :
        MeasurePreserving (fun z : Fin D → ℝ => (z a, z b))
          (stdNormalVecMeasure D) (stdNormalMeasure.prod stdNormalMeasure) := by
      refine ⟨hma.prodMk hmb, ?_⟩
      have hma_eq : Measure.map (fun z : Fin D → ℝ => z a) (stdNormalVecMeasure D) = stdNormalMeasure :=
        (measurePreserving_eval (fun _ : Fin D => stdNormalMeasure) a).map_eq
      have hmb_eq : Measure.map (fun z : Fin D → ℝ => z b) (stdNormalVecMeasure D) = stdNormalMeasure :=
        (measurePreserving_eval (fun _ : Fin D => stdNormalMeasure) b).map_eq
      rw [hindep.map_prod_eq_prod_map_map hma.aemeasurable hmb.aemeasurable, hma_eq, hmb_eq]
    have hcomp := measurePreserving_integral_comp hmp_pair
      (g := fun p : ℝ × ℝ => p.1 * p.2) (measurable_fst.mul measurable_snd)
    rw [hcomp, integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y),
      integral_stdNormal_id, zero_mul]

/-- **Exact Coordinatewise Cross-Covariance of `(correlatedGaussianMinus, correlatedGaussianPlus)`**:
For all `ρ ∈ ℝ` and `a, b : Fin D`,
`∫ G_{-,a} G_{+,b} dP_all = ρ` if `a = b` and `0` otherwise. -/
theorem integral_correlatedGaussianMinus_mul_Plus_eq (D : ℕ) (ρ : ℝ) (a b : Fin D) :
    (∫ q : stdNormalTripleSpace D,
      correlatedGaussianMinus D ρ q a * correlatedGaussianPlus D ρ q b
      ∂(stdNormalTripleMeasure D)) = if a = b then ρ else 0 := by
  set P := stdNormalVecMeasure D
  set c := Real.sqrt |ρ|
  set s := Real.sqrt (1 - |ρ|)
  have hexp :
      (fun q : stdNormalTripleSpace D =>
        correlatedGaussianMinus D ρ q a * correlatedGaussianPlus D ρ q b) =
      fun q =>
        ((corrSign ρ * c ^ 2) * (q.1 a * q.1 b) + (c * s) * (q.1 a * q.2.2 b)) +
          ((corrSign ρ * c * s) * (q.2.1 a * q.1 b) + (s ^ 2) * (q.2.1 a * q.2.2 b)) := by
    funext q
    unfold correlatedGaussianMinus correlatedGaussianPlus
    dsimp [c, s]
    ring
  have hi_z1 : Integrable (fun z : Fin D → ℝ => z a) P := by
    simpa using integrable_eval_pow_stdNormalVecMeasure D a 1
  have hi_z2 : Integrable (fun z : Fin D → ℝ => z b) P := by
    simpa using integrable_eval_pow_stdNormalVecMeasure D b 1
  have hi_zz : Integrable (fun z : Fin D → ℝ => z a * z b) P := by
    have hsum : Integrable (fun z : Fin D → ℝ => (z a) ^ 2 + (z b) ^ 2) P :=
      (integrable_eval_pow_stdNormalVecMeasure D a 2).add
        (integrable_eval_pow_stdNormalVecMeasure D b 2)
    refine hsum.mono ((measurable_pi_apply a).mul (measurable_pi_apply b)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change |z a * z b| ≤ |(z a) ^ 2 + (z b) ^ 2|
    rw [abs_of_nonneg (a := (z a) ^ 2 + (z b) ^ 2) (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have h1 : 0 ≤ (|z a| - |z b|) ^ 2 := sq_nonneg _
    have h2 : |z a * z b| = |z a| * |z b| := abs_mul _ _
    have h3 : |z a| ^ 2 = (z a) ^ 2 := sq_abs _
    have h4 : |z b| ^ 2 = (z b) ^ 2 := sq_abs _
    nlinarith
  have ht1 : Integrable (fun q : stdNormalTripleSpace D =>
      (corrSign ρ * c ^ 2) * (q.1 a * q.1 b)) (P.prod (P.prod P)) :=
    (integrable_fst_prod (P.prod P) hi_zz).const_mul (corrSign ρ * c ^ 2)
  have ht2 : Integrable (fun q : stdNormalTripleSpace D =>
      (c * s) * (q.1 a * q.2.2 b)) (P.prod (P.prod P)) :=
    (hi_z1.mul_prod (integrable_snd_prod P hi_z2)).const_mul (c * s)
  have ht3 : Integrable (fun q : stdNormalTripleSpace D =>
      (corrSign ρ * c * s) * (q.2.1 a * q.1 b)) (P.prod (P.prod P)) := by
    have h := (hi_z2.mul_prod (integrable_fst_prod P hi_z1)).const_mul (corrSign ρ * c * s)
    exact h.congr (Filter.Eventually.of_forall fun q => by dsimp; ring)
  have ht4 : Integrable (fun q : stdNormalTripleSpace D =>
      (s ^ 2) * (q.2.1 a * q.2.2 b)) (P.prod (P.prod P)) :=
    (integrable_snd_prod P (hi_z1.mul_prod hi_z2)).const_mul (s ^ 2)
  unfold stdNormalTripleMeasure
  change (∫ q, _ ∂(P.prod (P.prod P))) = _
  rw [hexp, integral_add4 ht1 ht2 ht3 ht4,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hev1 : (∫ q : stdNormalTripleSpace D, q.1 a * q.1 b ∂(P.prod (P.prod P))) =
      if a = b then 1 else 0 := by
    rw [integral_fst_prod (f := fun z : Fin D → ℝ => z a * z b) (P.prod P) ((measurable_pi_apply a).mul (measurable_pi_apply b)),
      integral_eval_mul_stdNormalVecMeasure_eq D a b]
  have hev2 : (∫ q : stdNormalTripleSpace D, q.1 a * q.2.2 b ∂(P.prod (P.prod P))) = 0 := by
    rw [integral_prod_mul (f := fun z : Fin D → ℝ => z a)
      (g := fun p : (Fin D → ℝ) × (Fin D → ℝ) => p.2 b),
      integral_eval_stdNormalVecMeasure_eq_zero D a, zero_mul]
  have hev3 : (∫ q : stdNormalTripleSpace D, q.2.1 a * q.1 b ∂(P.prod (P.prod P))) = 0 := by
    have hrew : (fun q : stdNormalTripleSpace D => q.2.1 a * q.1 b) =
        fun q => q.1 b * q.2.1 a := by funext q; ring
    rw [hrew, integral_prod_mul (f := fun z : Fin D → ℝ => z b)
      (g := fun p : (Fin D → ℝ) × (Fin D → ℝ) => p.1 a),
      integral_eval_stdNormalVecMeasure_eq_zero D b, zero_mul]
  have hev4 : (∫ q : stdNormalTripleSpace D, q.2.1 a * q.2.2 b ∂(P.prod (P.prod P))) = 0 := by
    rw [integral_snd_prod (g := fun p : (Fin D → ℝ) × (Fin D → ℝ) => p.1 a * p.2 b) P
        (((measurable_pi_apply a).comp measurable_fst).mul
          ((measurable_pi_apply b).comp measurable_snd)),
      integral_prod_mul (f := fun z : Fin D → ℝ => z a) (g := fun z : Fin D → ℝ => z b),
      integral_eval_stdNormalVecMeasure_eq_zero D a, zero_mul]
  rw [hev1, hev2, hev3, hev4]
  have hc2 : c ^ 2 = |ρ| := Real.sq_sqrt (abs_nonneg ρ)
  rw [hc2, corrSign_mul_abs ρ]
  by_cases hab : a = b <;> simp [hab]

theorem measurable_chiSqLatentPhi (D : ℕ) (r : ℝ) :
    Measurable (chiSqLatentPhi D r) := by
  unfold chiSqLatentPhi
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (((measurable_const.mul ((measurable_pi_apply a).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply a).comp measurable_snd))).pow_const 2)

theorem measurable_chiSqCorrelatedMinus (D : ℕ) (ρ : ℝ) :
    Measurable (chiSqCorrelatedMinus D ρ) := by
  unfold chiSqCorrelatedMinus correlatedGaussianMinus
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (((measurable_const.mul ((measurable_pi_apply a).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply a).comp
      (measurable_fst.comp measurable_snd)))).pow_const 2)

theorem measurable_chiSqCorrelatedPlus (D : ℕ) (ρ : ℝ) :
    Measurable (chiSqCorrelatedPlus D ρ) := by
  unfold chiSqCorrelatedPlus correlatedGaussianPlus
  refine Finset.measurable_sum _ fun a _ => ?_
  exact (((measurable_const.mul ((measurable_pi_apply a).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply a).comp
      (measurable_snd.comp measurable_snd)))).pow_const 2)

private theorem measurable_smoothRankKernel_integral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε₀ : ℝ) {X : Ω → ℝ} (hX : Measurable X) :
    Measurable (fun t : ℝ => ∫ ω : Ω, smoothRankKernel ε₀ (t - X ω) ∂P) := by
  by_cases hε : 0 < ε₀
  · refine Continuous.measurable ?_
    refine Metric.continuous_iff.mpr fun t δ hδ =>
      ⟨δ * ε₀, mul_pos hδ hε, fun t' htt' => ?_⟩
    rw [Real.dist_eq] at htt' ⊢
    have hi : ∀ u : ℝ, Integrable (fun ω => smoothRankKernel ε₀ (u - X ω)) P := fun u =>
      Integrable.of_bound
        (((continuous_smoothRankKernel_pair ε₀).measurable.comp
          (measurable_const.prodMk hX))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact abs_smoothRankKernel_le_one _ _)
    rw [← integral_sub (hi t') (hi t), ← Real.norm_eq_abs]
    calc ‖∫ ω, (smoothRankKernel ε₀ (t' - X ω) - smoothRankKernel ε₀ (t - X ω)) ∂P‖
        ≤ ∫ ω, ‖smoothRankKernel ε₀ (t' - X ω) - smoothRankKernel ε₀ (t - X ω)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, (|t' - t| / ε₀) ∂P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
          change |smoothRankKernel ε₀ (t' - X ω) - smoothRankKernel ε₀ (t - X ω)| ≤ |t' - t| / ε₀
          have h1 := abs_smoothRankKernel_sub_le (a := t' - X ω) (b := t - X ω) hε
          have heq : (t' - X ω) - (t - X ω) = t' - t := by ring
          rwa [heq] at h1
      _ = |t' - t| / ε₀ := by rw [integral_const]; simp
      _ < (δ * ε₀) / ε₀ := div_lt_div_of_pos_right htt' hε
      _ = δ := mul_div_cancel_right₀ δ (ne_of_gt hε)
  · by_cases hε0 : ε₀ = 0
    · subst hε0
      have hconst : (fun t : ℝ => ∫ ω : Ω, smoothRankKernel 0 (t - X ω) ∂P) = fun _ => 0 := by
        funext t
        have hz : ∀ ω : Ω, smoothRankKernel 0 (t - X ω) = 0 := fun ω => by
          simp [smoothRankKernel]
        simp [hz]
      rw [hconst]
      exact measurable_const
    · have hneg : ε₀ < 0 := lt_of_le_of_ne (le_of_not_gt hε) hε0
      have hswap : ∀ z : ℝ, smoothRankKernel ε₀ z = -smoothRankKernel (-ε₀) z := by
        intro z
        have h1 : z / ε₀ = (-z) / (-ε₀) := by
          field_simp [hε0, neg_ne_zero.mpr hε0]
        have h2 : smoothRankKernel ε₀ z = smoothRankKernel (-ε₀) (-z) := by
          unfold smoothRankKernel
          rw [h1]
        rw [h2, smoothRankKernel_neg]
      have hfn : (fun t : ℝ => ∫ ω : Ω, smoothRankKernel ε₀ (t - X ω) ∂P) =
          fun t => -(∫ ω : Ω, smoothRankKernel (-ε₀) (t - X ω) ∂P) := by
        funext t
        simp_rw [hswap]
        exact integral_neg _
      rw [hfn]
      refine Measurable.neg ?_
      -- Apply the `0 < -ε₀` case
      have hp : 0 < -ε₀ := neg_pos.mpr hneg
      refine Continuous.measurable (Metric.continuous_iff.mpr fun t δ hδ =>
        ⟨δ * (-ε₀), mul_pos hδ hp, fun t' htt' => ?_⟩)
      rw [Real.dist_eq] at htt' ⊢
      have hi : ∀ u : ℝ, Integrable (fun ω => smoothRankKernel (-ε₀) (u - X ω)) P := fun u =>
        Integrable.of_bound
          (((continuous_smoothRankKernel_pair (-ε₀)).measurable.comp
            (measurable_const.prodMk hX))).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]; exact abs_smoothRankKernel_le_one _ _)
      rw [← integral_sub (hi t') (hi t), ← Real.norm_eq_abs]
      calc ‖∫ ω, (smoothRankKernel (-ε₀) (t' - X ω) - smoothRankKernel (-ε₀) (t - X ω)) ∂P‖
          ≤ ∫ ω, ‖smoothRankKernel (-ε₀) (t' - X ω) - smoothRankKernel (-ε₀) (t - X ω)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ω, (|t' - t| / (-ε₀)) ∂P := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
            change |smoothRankKernel (-ε₀) (t' - X ω) - smoothRankKernel (-ε₀) (t - X ω)| ≤ |t' - t| / (-ε₀)
            have h1 := abs_smoothRankKernel_sub_le (a := t' - X ω) (b := t - X ω) hp
            have heq : (t' - X ω) - (t - X ω) = t' - t := by ring
            rwa [heq] at h1
        _ = |t' - t| / (-ε₀) := by rw [integral_const]; simp
        _ < (δ * (-ε₀)) / (-ε₀) := div_lt_div_of_pos_right htt' hp
        _ = δ := mul_div_cancel_right₀ δ (ne_of_gt hp)

theorem twoBoxSmoothedRankFunctional_comp_measurePreserving
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {π : Ω₁ → Ω₂} (hπ : MeasurePreserving π P₁ P₂) (ε₀ : ℝ)
    {X_minus X_plus X_marg : Ω₂ → ℝ}
    (hm_minus : Measurable X_minus) (hm_plus : Measurable X_plus) (hm_marg : Measurable X_marg) :
    twoBoxSmoothedRankFunctional P₁ ε₀ (X_minus ∘ π) (X_plus ∘ π) (X_marg ∘ π) =
      twoBoxSmoothedRankFunctional P₂ ε₀ X_minus X_plus X_marg := by
  unfold twoBoxSmoothedRankFunctional
  congr 1
  have h1 : ∀ ω : Ω₁,
      (∫ ω₁ : Ω₁, smoothRankKernel ε₀ (X_minus (π ω) - X_marg (π ω₁)) ∂P₁) =
        ∫ q₁ : Ω₂, smoothRankKernel ε₀ (X_minus (π ω) - X_marg q₁) ∂P₂ := fun ω =>
    measurePreserving_integral_comp hπ
      (((continuous_smoothRankKernel_pair ε₀).measurable).comp
        (measurable_const.prodMk hm_marg))
  have h2 : ∀ ω : Ω₁,
      (∫ ω₂ : Ω₁, smoothRankKernel ε₀ (X_plus (π ω) - X_marg (π ω₂)) ∂P₁) =
        ∫ q₂ : Ω₂, smoothRankKernel ε₀ (X_plus (π ω) - X_marg q₂) ∂P₂ := fun ω =>
    measurePreserving_integral_comp hπ
      (((continuous_smoothRankKernel_pair ε₀).measurable).comp
        (measurable_const.prodMk hm_marg))
  dsimp only [Function.comp_apply]
  simp_rw [h1, h2]
  have hm_int : Measurable (fun t : ℝ => ∫ q : Ω₂, smoothRankKernel ε₀ (t - X_marg q) ∂P₂) :=
    measurable_smoothRankKernel_integral P₂ ε₀ hm_marg
  exact measurePreserving_integral_comp hπ
    ((hm_int.comp hm_minus).mul (hm_int.comp hm_plus))

/-- **Sign-Invariance of Correlated `χ²_D` Two-Box Smoothed-Rank Functional**:
For every `ρ ∈ ℝ` (both `ρ ≥ 0` and `ρ < 0`) and `ε₀ ∈ ℝ`, the two-box smoothed-rank functional of
`(chiSqCorrelatedMinus D ρ, chiSqCorrelatedPlus D ρ)` coincides identically with the non-negative
latent-factor functional of `chiSqLatentPhi D |ρ|`. -/
theorem twoBoxSmoothedRankFunctional_chiSqCorrelated_eq_latent
    (D : ℕ) (ρ ε₀ : ℝ) :
    twoBoxSmoothedRankFunctional (stdNormalTripleMeasure D) ε₀
      (chiSqCorrelatedMinus D ρ) (chiSqCorrelatedPlus D ρ) (chiSqCorrelatedMinus D ρ) =
    twoBoxSmoothedRankFunctional (stdNormalTripleMeasure D) ε₀
      (fun q => chiSqLatentPhi D |ρ| (q.1, q.2.1))
      (fun q => chiSqLatentPhi D |ρ| (q.1, q.2.2))
      (fun q => chiSqLatentPhi D |ρ| (q.1, q.2.1)) := by
  have hminus : chiSqCorrelatedMinus D ρ = fun q => chiSqLatentPhi D |ρ| (q.1, q.2.1) := rfl
  by_cases hρ : 0 ≤ ρ
  · have hplus : chiSqCorrelatedPlus D ρ = fun q => chiSqLatentPhi D |ρ| (q.1, q.2.2) := by
      funext q
      unfold chiSqCorrelatedPlus chiSqLatentPhi correlatedGaussianPlus corrSign
      simp only [hρ, ↓reduceIte, one_mul]
    rw [hminus, hplus]
  · let flip : stdNormalTripleSpace D → stdNormalTripleSpace D :=
      fun q => (q.1, (q.2.1, -q.2.2))
    have hmp_flip :
        MeasurePreserving flip (stdNormalTripleMeasure D) (stdNormalTripleMeasure D) :=
      (MeasurePreserving.id (stdNormalVecMeasure D)).prod
        ((MeasurePreserving.id (stdNormalVecMeasure D)).prod
          (measurePreserving_neg_stdNormalVecMeasure D))
    have hm_lat1 : Measurable (fun q : stdNormalTripleSpace D => chiSqLatentPhi D |ρ| (q.1, q.2.1)) :=
      (measurable_chiSqLatentPhi D |ρ|).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hm_lat2 : Measurable (fun q : stdNormalTripleSpace D => chiSqLatentPhi D |ρ| (q.1, q.2.2)) :=
      (measurable_chiSqLatentPhi D |ρ|).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hcomp_minus :
        ((fun q : stdNormalTripleSpace D => chiSqLatentPhi D |ρ| (q.1, q.2.1)) ∘ flip) =
          chiSqCorrelatedMinus D ρ := rfl
    have hcomp_plus :
        ((fun q : stdNormalTripleSpace D => chiSqLatentPhi D |ρ| (q.1, q.2.2)) ∘ flip) =
          chiSqCorrelatedPlus D ρ := by
      funext q
      dsimp only [Function.comp_apply, flip]
      unfold chiSqCorrelatedPlus chiSqLatentPhi correlatedGaussianPlus corrSign
      simp only [hρ, ↓reduceIte, Pi.neg_apply]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [← twoBoxSmoothedRankFunctional_comp_measurePreserving hmp_flip ε₀
      hm_lat1 hm_lat2 hm_lat1, hcomp_minus, hcomp_plus]

/-- Simultaneous inductive integrability and moments (`m ≤ 4`) of `chiSqLatentW D` on
`stdNormalVecMeasure D`. -/
theorem chiSqLatentW_moments_and_integrable (D : ℕ) :
    Integrable (chiSqLatentW D) (stdNormalVecMeasure D) ∧
    Integrable (fun z => (chiSqLatentW D z) ^ 2) (stdNormalVecMeasure D) ∧
    Integrable (fun z => (chiSqLatentW D z) ^ 3) (stdNormalVecMeasure D) ∧
    Integrable (fun z => (chiSqLatentW D z) ^ 4) (stdNormalVecMeasure D) ∧
    (∫ z, chiSqLatentW D z ∂(stdNormalVecMeasure D)) = 0 ∧
    (∫ z, (chiSqLatentW D z) ^ 2 ∂(stdNormalVecMeasure D)) = 2 * (D : ℝ) ∧
    (∫ z, (chiSqLatentW D z) ^ 4 ∂(stdNormalVecMeasure D)) =
      12 * (D : ℝ) ^ 2 + 48 * (D : ℝ) := by
  induction D with
  | zero =>
      have hzero : chiSqLatentW 0 = fun _ => (0 : ℝ) := by
        funext z
        unfold chiSqLatentW
        simp
      simp [hzero]
  | succ d ih =>
      rcases ih with ⟨hi1, hi2, hi3, hi4, hm1, hm2, hm4⟩
      let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      let e := e₀.symm
      have hmp :
          MeasurePreserving e
            (stdNormalMeasure.prod (stdNormalVecMeasure d))
            (stdNormalVecMeasure (d + 1)) :=
        (measurePreserving_piFinSuccAbove
          (fun _ : Fin (d + 1) => stdNormalMeasure) 0).symm e₀
      let η : ℝ → ℝ := fun x => x ^ 2 - 1
      have hmη : Measurable η := (measurable_id.pow_const 2).sub measurable_const
      have hmeasWd : Measurable (chiSqLatentW d) := by
        unfold chiSqLatentW
        exact Finset.measurable_sum _ fun a _ =>
          ((measurable_pi_apply a).pow_const 2).sub measurable_const
      have hW_split : ∀ p : ℝ × (Fin d → ℝ),
          chiSqLatentW (d + 1) (e p) = η p.1 + chiSqLatentW d p.2 := by
        intro p
        unfold chiSqLatentW
        rw [Fin.sum_univ_succ]
        dsimp [e, e₀, η]
        simp
      have hη1 : Integrable η stdNormalMeasure :=
        (integrable_pow_stdNormalMeasure 2).sub (integrable_const 1)
      have hη2 : Integrable (fun x => (η x) ^ 2) stdNormalMeasure := by
        have h : (fun x => (η x) ^ 2) = fun x => (x ^ 4 - (2 : ℝ) * x ^ 2) + 1 := by
          funext x; dsimp [η]; ring
        rw [h]
        exact ((integrable_pow_stdNormalMeasure 4).sub
          ((integrable_pow_stdNormalMeasure 2).const_mul 2)).add (integrable_const 1)
      have hη3 : Integrable (fun x => (η x) ^ 3) stdNormalMeasure := by
        have h : (fun x => (η x) ^ 3) =
            fun x => ((x ^ 6 - (3 : ℝ) * x ^ 4) + (3 : ℝ) * x ^ 2) - 1 := by
          funext x; dsimp [η]; ring
        rw [h]
        exact (((integrable_pow_stdNormalMeasure 6).sub
          ((integrable_pow_stdNormalMeasure 4).const_mul 3)).add
          ((integrable_pow_stdNormalMeasure 2).const_mul 3)).sub (integrable_const 1)
      have hη4 : Integrable (fun x => (η x) ^ 4) stdNormalMeasure := by
        have h : (fun x => (η x) ^ 4) =
            fun x => (((x ^ 8 - (4 : ℝ) * x ^ 6) + (6 : ℝ) * x ^ 4) - (4 : ℝ) * x ^ 2) + 1 := by
          funext x; dsimp [η]; ring
        rw [h]
        exact ((((integrable_pow_stdNormalMeasure 8).sub
          ((integrable_pow_stdNormalMeasure 6).const_mul 4)).add
          ((integrable_pow_stdNormalMeasure 4).const_mul 6)).sub
          ((integrable_pow_stdNormalMeasure 2).const_mul 4)).add (integrable_const 1)
      set μ := stdNormalMeasure
      set ν := stdNormalVecMeasure d
      have hp1 : Integrable (fun p : ℝ × (Fin d → ℝ) => η p.1 + chiSqLatentW d p.2) (μ.prod ν) :=
        (integrable_fst_prod ν hη1).add (integrable_snd_prod μ hi1)
      have hp2 :
          Integrable (fun p : ℝ × (Fin d → ℝ) => (η p.1 + chiSqLatentW d p.2) ^ 2) (μ.prod ν) := by
        have ha := integrable_fst_prod ν hη2
        have hb := (hη1.mul_prod hi1).const_mul (2 : ℝ)
        have hc := integrable_snd_prod μ hi2
        exact ((ha.add hb).add hc).congr (Filter.Eventually.of_forall fun p => by dsimp; ring)
      have hp3 :
          Integrable (fun p : ℝ × (Fin d → ℝ) => (η p.1 + chiSqLatentW d p.2) ^ 3) (μ.prod ν) := by
        have ha := integrable_fst_prod ν hη3
        have hb := (hη2.mul_prod hi1).const_mul (3 : ℝ)
        have hc := (hη1.mul_prod hi2).const_mul (3 : ℝ)
        have hd := integrable_snd_prod μ hi3
        exact (((ha.add hb).add hc).add hd).congr
          (Filter.Eventually.of_forall fun p => by dsimp; ring)
      have hp4 :
          Integrable (fun p : ℝ × (Fin d → ℝ) => (η p.1 + chiSqLatentW d p.2) ^ 4) (μ.prod ν) := by
        have t0 := integrable_fst_prod ν hη4
        have t1 := (hη3.mul_prod hi1).const_mul (4 : ℝ)
        have t2 := (hη2.mul_prod hi2).const_mul (6 : ℝ)
        have t3 := (hη1.mul_prod hi3).const_mul (4 : ℝ)
        have t4 := integrable_snd_prod μ hi4
        exact ((((t0.add t1).add t2).add t3).add t4).congr
          (Filter.Eventually.of_forall fun p => by dsimp; ring)
      have hmeasW : Measurable (chiSqLatentW (d + 1)) := by
        unfold chiSqLatentW
        exact Finset.measurable_sum _ fun a _ =>
          ((measurable_pi_apply a).pow_const 2).sub measurable_const
      have hI1 : Integrable (chiSqLatentW (d + 1)) (stdNormalVecMeasure (d + 1)) := by
        rw [← hmp.integrable_comp hmeasW.aestronglyMeasurable]
        exact hp1.congr (Filter.Eventually.of_forall fun p => (hW_split p).symm)
      have hI2 : Integrable (fun z => (chiSqLatentW (d + 1) z) ^ 2)
          (stdNormalVecMeasure (d + 1)) := by
        rw [← hmp.integrable_comp (hmeasW.pow_const 2).aestronglyMeasurable]
        exact hp2.congr (Filter.Eventually.of_forall fun p => by
          dsimp; rw [hW_split p])
      have hI3 : Integrable (fun z => (chiSqLatentW (d + 1) z) ^ 3)
          (stdNormalVecMeasure (d + 1)) := by
        rw [← hmp.integrable_comp (hmeasW.pow_const 3).aestronglyMeasurable]
        exact hp3.congr (Filter.Eventually.of_forall fun p => by
          dsimp; rw [hW_split p])
      have hI4 : Integrable (fun z => (chiSqLatentW (d + 1) z) ^ 4)
          (stdNormalVecMeasure (d + 1)) := by
        rw [← hmp.integrable_comp (hmeasW.pow_const 4).aestronglyMeasurable]
        exact hp4.congr (Filter.Eventually.of_forall fun p => by
          dsimp; rw [hW_split p])
      have hM1 : (∫ z, chiSqLatentW (d + 1) z ∂(stdNormalVecMeasure (d + 1))) = 0 := by
        rw [← measurePreserving_integral_comp hmp hmeasW]
        have hfn : (fun p : ℝ × (Fin d → ℝ) => chiSqLatentW (d + 1) (e p)) =
            fun p => η p.1 + chiSqLatentW d p.2 := funext hW_split
        rw [hfn, integral_add (integrable_fst_prod ν hη1) (integrable_snd_prod μ hi1),
          integral_fst_prod ν hmη, integral_snd_prod μ hmeasWd,
          integral_stdNormal_sq_sub_one, hm1, add_zero]
      have hM2 : (∫ z, (chiSqLatentW (d + 1) z) ^ 2 ∂(stdNormalVecMeasure (d + 1))) =
          2 * ((d + 1 : ℕ) : ℝ) := by
        rw [← measurePreserving_integral_comp hmp (hmeasW.pow_const 2)]
        have hfn : (fun p : ℝ × (Fin d → ℝ) => (chiSqLatentW (d + 1) (e p)) ^ 2) =
            fun p => ((η p.1) ^ 2 + (2 : ℝ) * (η p.1 * chiSqLatentW d p.2)) +
              (chiSqLatentW d p.2) ^ 2 := by
          funext p; rw [hW_split p]; ring
        rw [hfn,
          integral_add3 (integrable_fst_prod ν hη2) ((hη1.mul_prod hi1).const_mul (2 : ℝ))
            (integrable_snd_prod μ hi2),
          integral_const_mul,
          integral_fst_prod ν (hmη.pow_const 2),
          integral_prod_mul (f := η) (g := chiSqLatentW d),
          integral_snd_prod μ (hmeasWd.pow_const 2),
          integral_stdNormal_sq_sub_one_sq, hm1, hm2]
        push_cast
        ring
      have hM4 : (∫ z, (chiSqLatentW (d + 1) z) ^ 4 ∂(stdNormalVecMeasure (d + 1))) =
          12 * ((d + 1 : ℕ) : ℝ) ^ 2 + 48 * ((d + 1 : ℕ) : ℝ) := by
        rw [← measurePreserving_integral_comp hmp (hmeasW.pow_const 4)]
        have hfn : (fun p : ℝ × (Fin d → ℝ) => (chiSqLatentW (d + 1) (e p)) ^ 4) =
            fun p =>
              ((((η p.1) ^ 4 + (4 : ℝ) * ((η p.1) ^ 3 * chiSqLatentW d p.2)) +
                (6 : ℝ) * ((η p.1) ^ 2 * (chiSqLatentW d p.2) ^ 2)) +
                (4 : ℝ) * (η p.1 * (chiSqLatentW d p.2) ^ 3)) +
              (chiSqLatentW d p.2) ^ 4 := by
          funext p; rw [hW_split p]; ring
        rw [hfn,
          integral_add5
            (integrable_fst_prod ν hη4)
            ((hη3.mul_prod hi1).const_mul (4 : ℝ))
            ((hη2.mul_prod hi2).const_mul (6 : ℝ))
            ((hη1.mul_prod hi3).const_mul (4 : ℝ))
            (integrable_snd_prod μ hi4),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_fst_prod ν (hmη.pow_const 4),
          integral_prod_mul (f := fun x => (η x) ^ 3) (g := chiSqLatentW d),
          integral_prod_mul (f := fun x => (η x) ^ 2) (g := fun z => (chiSqLatentW d z) ^ 2),
          integral_prod_mul (f := η) (g := fun z => (chiSqLatentW d z) ^ 3),
          integral_snd_prod μ (hmeasWd.pow_const 4),
          integral_stdNormal_sq_sub_one_pow_four,
          integral_stdNormal_sq_sub_one_sq,
          integral_stdNormal_sq_sub_one,
          hm1, hm2, hm4]
        push_cast
        ring
      exact ⟨hI1, hI2, hI3, hI4, hM1, hM2, hM4⟩

/-- **Universal Two-Step Cauchy–Schwarz `L²–L¹–L⁴` Moment Inequality**:
For any measurable `Y : Ω → ℝ` on a probability space with `Integrable (Y ^ 4) P`,
`(∫ Y² dP)³ ≤ (∫ |Y| dP)² * (∫ Y⁴ dP)`. -/
theorem cube_integral_sq_le_sq_integral_abs_mul_pow_four
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY1 : Integrable (fun ω => |Y ω|) P)
    (hY2 : Integrable (fun ω => (Y ω) ^ 2) P)
    (hY3 : Integrable (fun ω => |Y ω| ^ 3) P)
    (hY4 : Integrable (fun ω => (Y ω) ^ 4) P) :
    (∫ ω, (Y ω) ^ 2 ∂P) ^ 3 ≤
      (∫ ω, |Y ω| ∂P) ^ 2 * (∫ ω, (Y ω) ^ 4 ∂P) := by
  have hcs : ∀ {A B : Ω → ℝ},
      Integrable (fun ω => (A ω) ^ 2) P →
      Integrable (fun ω => (B ω) ^ 2) P →
      Integrable (fun ω => A ω * B ω) P →
      (∫ ω, A ω * B ω ∂P) ^ 2 ≤ (∫ ω, (A ω) ^ 2 ∂P) * (∫ ω, (B ω) ^ 2 ∂P) := by
    intro A B hA2 hB2 hAB
    set a := ∫ ω, (A ω) ^ 2 ∂P
    set b := ∫ ω, A ω * B ω ∂P
    set c := ∫ ω, (B ω) ^ 2 ∂P
    have ha_nn : 0 ≤ a := integral_nonneg fun ω => sq_nonneg _
    have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
      intro t
      have hnn : 0 ≤ ∫ ω, (t * A ω + B ω) ^ 2 ∂P :=
        integral_nonneg fun ω => sq_nonneg _
      have hexp : (fun ω => (t * A ω + B ω) ^ 2) =
          fun ω => (t ^ 2 * (A ω) ^ 2 + (2 * t) * (A ω * B ω)) + (B ω) ^ 2 := by
        funext ω; ring
      rw [hexp, integral_add3 (hA2.const_mul (t ^ 2)) (hAB.const_mul (2 * t)) hB2,
        integral_const_mul, integral_const_mul] at hnn
      dsimp [a, b, c]
      linarith
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have hb0 : b = 0 := by
        by_contra hne
        have hlin := hquad (-(c + 1) / (2 * b))
        rw [← ha0, zero_mul, zero_add] at hlin
        have hmul : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by
          field_simp [hne]
        linarith
      rw [hb0, ← ha0]
      norm_num
    · have hval := hquad (-b / a)
      have hne : a ≠ 0 := ne_of_gt ha_pos
      have hmul : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) = a * c - b ^ 2 := by
        field_simp [hne]
        ring
      have hprod_nn : 0 ≤ a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) :=
        mul_nonneg (le_of_lt ha_pos) hval
      linarith
  let A₁ : Ω → ℝ := fun ω => Real.sqrt |Y ω|
  let B₁ : Ω → ℝ := fun ω => |Y ω| * Real.sqrt |Y ω|
  have hA₁_sq : (fun ω => (A₁ ω) ^ 2) = fun ω => |Y ω| := by
    funext ω; exact Real.sq_sqrt (abs_nonneg _)
  have hB₁_sq : (fun ω => (B₁ ω) ^ 2) = fun ω => |Y ω| ^ 3 := by
    funext ω
    dsimp [B₁]
    calc (|Y ω| * Real.sqrt |Y ω|) ^ 2
        = |Y ω| ^ 2 * (Real.sqrt |Y ω|) ^ 2 := by ring
      _ = |Y ω| ^ 2 * |Y ω| := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = |Y ω| ^ 3 := by ring
  have hAB₁ : (fun ω => A₁ ω * B₁ ω) = fun ω => (Y ω) ^ 2 := by
    funext ω
    dsimp [A₁, B₁]
    calc Real.sqrt |Y ω| * (|Y ω| * Real.sqrt |Y ω|)
        = |Y ω| * (Real.sqrt |Y ω|) ^ 2 := by ring
      _ = |Y ω| * |Y ω| := by rw [Real.sq_sqrt (abs_nonneg _)]
      _ = (Y ω) ^ 2 := by rw [← sq, sq_abs]
  have hcs1 : (∫ ω, (Y ω) ^ 2 ∂P) ^ 2 ≤ (∫ ω, |Y ω| ∂P) * (∫ ω, |Y ω| ^ 3 ∂P) := by
    have h := hcs (A := A₁) (B := B₁)
      (by rwa [hA₁_sq]) (by rwa [hB₁_sq]) (by rwa [hAB₁])
    rwa [hA₁_sq, hB₁_sq, hAB₁] at h
  let A₂ : Ω → ℝ := fun ω => |Y ω|
  let B₂ : Ω → ℝ := fun ω => (Y ω) ^ 2
  have hA₂_sq : (fun ω => (A₂ ω) ^ 2) = fun ω => (Y ω) ^ 2 := by
    funext ω; exact sq_abs _
  have hB₂_sq : (fun ω => (B₂ ω) ^ 2) = fun ω => (Y ω) ^ 4 := by
    funext ω; dsimp [B₂]; ring
  have hAB₂ : (fun ω => A₂ ω * B₂ ω) = fun ω => |Y ω| ^ 3 := by
    funext ω
    dsimp [A₂, B₂]
    rw [← sq_abs (Y ω)]
    ring
  have hcs2 : (∫ ω, |Y ω| ^ 3 ∂P) ^ 2 ≤ (∫ ω, (Y ω) ^ 2 ∂P) * (∫ ω, (Y ω) ^ 4 ∂P) := by
    have h := hcs (A := A₂) (B := B₂)
      (by rwa [hA₂_sq]) (by rwa [hB₂_sq]) (by rwa [hAB₂])
    rwa [hA₂_sq, hB₂_sq, hAB₂] at h
  let _ := hY_meas
  set I1 := ∫ ω, |Y ω| ∂P
  set I2 := ∫ ω, (Y ω) ^ 2 ∂P
  set I3 := ∫ ω, |Y ω| ^ 3 ∂P
  set I4 := ∫ ω, (Y ω) ^ 4 ∂P
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun ω => sq_nonneg _
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun ω => by positivity
  rcases eq_or_lt_of_le hI2_nn with h0 | hpos
  · rw [← h0]
    have h0pow : (0 : ℝ) ^ 3 = 0 := by norm_num
    rw [h0pow]
    exact mul_nonneg (sq_nonneg I1) hI4_nn
  · have hsq1 : I2 ^ 4 ≤ I1 ^ 2 * I3 ^ 2 := by
      have h1 : (I2 ^ 2) ^ 2 ≤ (I1 * I3) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg I2) hcs1 2
      nlinarith
    have hcomb : I2 ^ 4 ≤ I2 * (I1 ^ 2 * I4) := by
      calc I2 ^ 4 ≤ I1 ^ 2 * I3 ^ 2 := hsq1
        _ ≤ I1 ^ 2 * (I2 * I4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg I1)
        _ = I2 * (I1 ^ 2 * I4) := by ring
    have hmul : I2 * I2 ^ 3 ≤ I2 * (I1 ^ 2 * I4) := by
      calc I2 * I2 ^ 3 = I2 ^ 4 := by ring
        _ ≤ I2 * (I1 ^ 2 * I4) := hcomb
    exact le_of_mul_le_mul_left hmul hpos

theorem chiSqLatentPhi_comp_orthoReflectVec
    (D : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (p : (Fin D → ℝ) × (Fin D → ℝ)) :
    chiSqLatentPhi D r (orthoReflectVec D (Real.sqrt r) (Real.sqrt (1 - r)) p) =
      stdChiSqSum D p.1 := by
  have hcs : (Real.sqrt r) ^ 2 + (Real.sqrt (1 - r)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1)]
    ring
  unfold chiSqLatentPhi stdChiSqSum orthoReflectVec
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcoord :
      Real.sqrt r * (Real.sqrt r * p.1 a + Real.sqrt (1 - r) * p.2 a) +
        Real.sqrt (1 - r) * (Real.sqrt (1 - r) * p.1 a - Real.sqrt r * p.2 a) = p.1 a := by
    calc Real.sqrt r * (Real.sqrt r * p.1 a + Real.sqrt (1 - r) * p.2 a) +
          Real.sqrt (1 - r) * (Real.sqrt (1 - r) * p.1 a - Real.sqrt r * p.2 a)
        = ((Real.sqrt r) ^ 2 + (Real.sqrt (1 - r)) ^ 2) * p.1 a := by ring
      _ = p.1 a := by rw [hcs, one_mul]
  rw [hcoord]

theorem integrable_chiSqLatentPhi (D : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Integrable (chiSqLatentPhi D r)
      ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D)) := by
  have hcs : (Real.sqrt r) ^ 2 + (Real.sqrt (1 - r)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1)]
    ring
  have hmp := measurePreserving_orthoReflectVec D hcs
  rw [← hmp.integrable_comp (measurable_chiSqLatentPhi D r).aestronglyMeasurable]
  have hW := (chiSqLatentW_moments_and_integrable D).1
  have h1 : Integrable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
      chiSqLatentW D p.1 + (D : ℝ))
      ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D)) :=
    integrable_fst_prod (stdNormalVecMeasure D) (hW.add (integrable_const (D : ℝ)))
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [Function.comp_apply]
  rw [chiSqLatentPhi_comp_orthoReflectVec D hr0 hr1 p, stdChiSqSum_eq_chiSqLatentW_add]

theorem integral_chiSqLatentPhi_eq (D : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ p, chiSqLatentPhi D r p ∂((stdNormalVecMeasure D).prod (stdNormalVecMeasure D))) =
      (D : ℝ) := by
  have hcs : (Real.sqrt r) ^ 2 + (Real.sqrt (1 - r)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1)]
    ring
  have hmp := measurePreserving_orthoReflectVec D hcs
  rw [← measurePreserving_integral_comp hmp (measurable_chiSqLatentPhi D r)]
  have hmeasW : Measurable (chiSqLatentW D) := by
    unfold chiSqLatentW
    exact Finset.measurable_sum _ fun a _ =>
      ((measurable_pi_apply a).pow_const 2).sub measurable_const
  have hrew :
      (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
        chiSqLatentPhi D r (orthoReflectVec D (Real.sqrt r) (Real.sqrt (1 - r)) p)) =
      fun p => chiSqLatentW D p.1 + (D : ℝ) := by
    funext p
    rw [chiSqLatentPhi_comp_orthoReflectVec D hr0 hr1 p, stdChiSqSum_eq_chiSqLatentW_add]
  rcases chiSqLatentW_moments_and_integrable D with ⟨hW1, _, _, _, hm1, _, _⟩
  rw [hrew, integral_fst_prod (f := fun z : Fin D → ℝ => chiSqLatentW D z + (D : ℝ)) (stdNormalVecMeasure D) (hmeasW.add measurable_const),
    integral_add hW1 (integrable_const (D : ℝ)), hm1, integral_const]
  simp

/-- **Closed-Form `χ²_D` Gini Mean Difference Lower Bound (`163334Z` §3)**:
For every `D ≥ 1` and `r ∈ [0, 1]`,
`2 D / √(3 (D + 2)) ≤ ∫ ∫ |Φ_{D,r}(p) - Φ_{D,r}(q)| dP(q) dP(p)`. -/
theorem chiSqLatentPhi_giniDiff_ge (D : ℕ) (hD : 1 ≤ D)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let P_Zξ := (stdNormalVecMeasure D).prod (stdNormalVecMeasure D)
    (2 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2)) ≤
      ∫ p, ∫ q, |chiSqLatentPhi D r p - chiSqLatentPhi D r q| ∂P_Zξ ∂P_Zξ := by
  intro P_Zξ
  set P_Z := stdNormalVecMeasure D
  have hcs : (Real.sqrt r) ^ 2 + (Real.sqrt (1 - r)) ^ 2 = 1 := by
    rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1)]
    ring
  have hmpT := measurePreserving_orthoReflectVec D hcs
  have hmpTT := hmpT.prod hmpT
  rcases chiSqLatentW_moments_and_integrable D with ⟨hW1, hW2, hW3, hW4, hm1, hm2, hm4⟩
  let ΔW : (Fin D → ℝ) × (Fin D → ℝ) → ℝ := fun uv => chiSqLatentW D uv.1 - chiSqLatentW D uv.2
  have hmeasW : Measurable (chiSqLatentW D) := by
    unfold chiSqLatentW
    exact Finset.measurable_sum _ fun a _ =>
      ((measurable_pi_apply a).pow_const 2).sub measurable_const
  have hmeasΔ : Measurable ΔW := (hmeasW.comp measurable_fst).sub (hmeasW.comp measurable_snd)
  have hΔ2_int : Integrable (fun uv => (ΔW uv) ^ 2) (P_Z.prod P_Z) := by
    have t0 := integrable_fst_prod P_Z hW2
    have t1 := (hW1.mul_prod hW1).const_mul (-2 : ℝ)
    have t2 := integrable_snd_prod P_Z hW2
    exact ((t0.add t1).add t2).congr (Filter.Eventually.of_forall fun uv => by dsimp [ΔW]; ring)
  have hΔ4_int : Integrable (fun uv => (ΔW uv) ^ 4) (P_Z.prod P_Z) := by
    have t0 := integrable_fst_prod P_Z hW4
    have t1 := (hW3.mul_prod hW1).const_mul (-4 : ℝ)
    have t2 := (hW2.mul_prod hW2).const_mul (6 : ℝ)
    have t3 := (hW1.mul_prod hW3).const_mul (-4 : ℝ)
    have t4 := integrable_snd_prod P_Z hW4
    exact ((((t0.add t1).add t2).add t3).add t4).congr
      (Filter.Eventually.of_forall fun uv => by dsimp [ΔW]; ring)
  have hΔ1_int : Integrable (fun uv => |ΔW uv|) (P_Z.prod P_Z) := by
    have hdom : Integrable (fun uv => (ΔW uv) ^ 2 + (1 : ℝ)) (P_Z.prod P_Z) :=
      hΔ2_int.add (integrable_const (1 : ℝ))
    refine hdom.mono (continuous_abs.measurable.comp hmeasΔ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun uv => ?_)
    change |(|ΔW uv|)| ≤ |(ΔW uv) ^ 2 + (1 : ℝ)|
    rw [abs_abs, abs_of_nonneg (a := (ΔW uv) ^ 2 + 1) (add_nonneg (sq_nonneg _) zero_le_one)]
    have hsq : 0 ≤ (|ΔW uv| - 1) ^ 2 := sq_nonneg _
    have habs2 : |ΔW uv| ^ 2 = (ΔW uv) ^ 2 := sq_abs _
    nlinarith
  have hΔ3_int : Integrable (fun uv => |ΔW uv| ^ 3) (P_Z.prod P_Z) := by
    have hdom : Integrable (fun uv => (ΔW uv) ^ 4 + (1 : ℝ)) (P_Z.prod P_Z) :=
      hΔ4_int.add (integrable_const (1 : ℝ))
    refine hdom.mono (((continuous_abs.measurable.comp hmeasΔ).pow_const 3)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun uv => ?_)
    have hnn4 : 0 ≤ (ΔW uv) ^ 4 := by positivity
    change |(|ΔW uv| ^ 3)| ≤ |(ΔW uv) ^ 4 + (1 : ℝ)|
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 3),
      abs_of_nonneg (add_nonneg hnn4 zero_le_one)]
    set x := |ΔW uv|
    have hx : 0 ≤ x := abs_nonneg _
    have hx4 : x ^ 4 = (ΔW uv) ^ 4 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = ((ΔW uv) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (ΔW uv) ^ 4 := by ring
    by_cases hx1 : x ≤ 1
    · have hle1 : x ^ 3 ≤ 1 := pow_le_one₀ hx hx1
      linarith
    · have hgt : 1 ≤ x := le_of_not_ge hx1
      have hle4 : x ^ 3 ≤ x ^ 4 := by
        calc x ^ 3 = x ^ 3 * 1 := by ring
          _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hgt (pow_nonneg hx 3)
          _ = x ^ 4 := by ring
      linarith
  have hΔ2_eval : (∫ uv, (ΔW uv) ^ 2 ∂(P_Z.prod P_Z)) = 4 * (D : ℝ) := by
    have hexp : (fun uv => (ΔW uv) ^ 2) =
        fun uv => (chiSqLatentW D uv.1 ^ 2 +
          (-2 : ℝ) * (chiSqLatentW D uv.1 * chiSqLatentW D uv.2)) +
          chiSqLatentW D uv.2 ^ 2 := by
      funext uv; dsimp [ΔW]; ring
    rw [hexp,
      integral_add3 (integrable_fst_prod P_Z hW2) ((hW1.mul_prod hW1).const_mul (-2 : ℝ))
        (integrable_snd_prod P_Z hW2),
      integral_const_mul,
      integral_fst_prod P_Z (hmeasW.pow_const 2),
      integral_prod_mul (f := chiSqLatentW D) (g := chiSqLatentW D),
      integral_snd_prod P_Z (hmeasW.pow_const 2),
      hm2, hm1]
    ring
  have hΔ4_eval :
      (∫ uv, (ΔW uv) ^ 4 ∂(P_Z.prod P_Z)) = 48 * (D : ℝ) * ((D : ℝ) + 2) := by
    have hexp : (fun uv => (ΔW uv) ^ 4) =
        fun uv =>
          (((chiSqLatentW D uv.1 ^ 4 +
              (-4 : ℝ) * (chiSqLatentW D uv.1 ^ 3 * chiSqLatentW D uv.2)) +
              (6 : ℝ) * (chiSqLatentW D uv.1 ^ 2 * chiSqLatentW D uv.2 ^ 2)) +
              (-4 : ℝ) * (chiSqLatentW D uv.1 * chiSqLatentW D uv.2 ^ 3)) +
            chiSqLatentW D uv.2 ^ 4 := by
      funext uv; dsimp [ΔW]; ring
    rw [hexp,
      integral_add5
        (integrable_fst_prod P_Z hW4)
        ((hW3.mul_prod hW1).const_mul (-4 : ℝ))
        ((hW2.mul_prod hW2).const_mul (6 : ℝ))
        ((hW1.mul_prod hW3).const_mul (-4 : ℝ))
        (integrable_snd_prod P_Z hW4),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_fst_prod P_Z (hmeasW.pow_const 4),
      integral_prod_mul (f := fun z => (chiSqLatentW D z) ^ 3) (g := chiSqLatentW D),
      integral_prod_mul (f := fun z => (chiSqLatentW D z) ^ 2)
        (g := fun z => (chiSqLatentW D z) ^ 2),
      integral_prod_mul (f := chiSqLatentW D) (g := fun z => (chiSqLatentW D z) ^ 3),
      integral_snd_prod P_Z (hmeasW.pow_const 4),
      hm4, hm2, hm1]
    ring
  have hPhi_int := integrable_chiSqLatentPhi D hr0 hr1
  have hm_diff :
      Measurable (fun pq : ((Fin D → ℝ) × (Fin D → ℝ)) × ((Fin D → ℝ) × (Fin D → ℝ)) =>
        |chiSqLatentPhi D r pq.1 - chiSqLatentPhi D r pq.2|) :=
    continuous_abs.measurable.comp
      (((measurable_chiSqLatentPhi D r).comp measurable_fst).sub
        ((measurable_chiSqLatentPhi D r).comp measurable_snd))
  have hdiff_int : Integrable (fun pq : ((Fin D → ℝ) × (Fin D → ℝ)) ×
      ((Fin D → ℝ) × (Fin D → ℝ)) =>
      |chiSqLatentPhi D r pq.1 - chiSqLatentPhi D r pq.2|) (P_Zξ.prod P_Zξ) := by
    have hsub : Integrable (fun pq : ((Fin D → ℝ) × (Fin D → ℝ)) ×
        ((Fin D → ℝ) × (Fin D → ℝ)) =>
        chiSqLatentPhi D r pq.1 - chiSqLatentPhi D r pq.2) (P_Zξ.prod P_Zξ) :=
      (integrable_fst_prod P_Zξ hPhi_int).sub (integrable_snd_prod P_Zξ hPhi_int)
    exact hsub.abs
  have hgini_eq :
      (∫ p, ∫ q, |chiSqLatentPhi D r p - chiSqLatentPhi D r q| ∂P_Zξ ∂P_Zξ) =
        ∫ uv, |ΔW uv| ∂(P_Z.prod P_Z) := by
    rw [← integral_prod _ hdiff_int,
      ← measurePreserving_integral_comp hmpTT hm_diff]
    have hproj :
        MeasurePreserving
          (fun pq : ((Fin D → ℝ) × (Fin D → ℝ)) × ((Fin D → ℝ) × (Fin D → ℝ)) =>
            (pq.1.1, pq.2.1))
          (P_Zξ.prod P_Zξ) (P_Z.prod P_Z) :=
      (measurePreserving_fst_prod P_Z P_Z).prod (measurePreserving_fst_prod P_Z P_Z)
    have hcomp_eq :
        (fun pq : ((Fin D → ℝ) × (Fin D → ℝ)) × ((Fin D → ℝ) × (Fin D → ℝ)) =>
          |chiSqLatentPhi D r
              ((Prod.map (orthoReflectVec D (Real.sqrt r) (Real.sqrt (1 - r)))
                (orthoReflectVec D (Real.sqrt r) (Real.sqrt (1 - r))) pq).1) -
            chiSqLatentPhi D r
              ((Prod.map (orthoReflectVec D (Real.sqrt r) (Real.sqrt (1 - r)))
                (orthoReflectVec D (Real.sqrt r) (Real.sqrt (1 - r))) pq).2)|) =
        fun pq => |ΔW (pq.1.1, pq.2.1)| := by
      funext pq
      dsimp only [Prod.map, ΔW]
      rw [chiSqLatentPhi_comp_orthoReflectVec D hr0 hr1 pq.1,
        chiSqLatentPhi_comp_orthoReflectVec D hr0 hr1 pq.2,
        stdChiSqSum_eq_chiSqLatentW_add, stdChiSqSum_eq_chiSqLatentW_add]
      ring_nf
    rw [hcomp_eq]
    exact measurePreserving_integral_comp hproj (continuous_abs.measurable.comp hmeasΔ)
  rw [hgini_eq]
  have hholder :=
    cube_integral_sq_le_sq_integral_abs_mul_pow_four hmeasΔ hΔ1_int hΔ2_int hΔ3_int hΔ4_int
  rw [hΔ2_eval, hΔ4_eval] at hholder
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < 3 * ((D : ℝ) + 2) := by positivity
  set G := ∫ uv, |ΔW uv| ∂(P_Z.prod P_Z)
  have hG_nn : 0 ≤ G := integral_nonneg fun _ => abs_nonneg _
  have hsq_le : ((2 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2))) ^ 2 ≤ G ^ 2 := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hden_pos), div_le_iff₀ hden_pos]
    have h48 : (0 : ℝ) < 16 * (D : ℝ) := by positivity
    have h1 : (16 * (D : ℝ)) * ((2 * (D : ℝ)) ^ 2) ≤
        (16 * (D : ℝ)) * (G ^ 2 * (3 * ((D : ℝ) + 2))) := by
      calc (16 * (D : ℝ)) * ((2 * (D : ℝ)) ^ 2)
          = (4 * (D : ℝ)) ^ 3 := by ring
        _ ≤ G ^ 2 * (48 * (D : ℝ) * ((D : ℝ) + 2)) := hholder
        _ = (16 * (D : ℝ)) * (G ^ 2 * (3 * ((D : ℝ) + 2))) := by ring
    exact le_of_mul_le_mul_left h1 h48
  exact nonneg_le_nonneg_of_sq_le_sq hG_nn (by nlinarith)

/-- **Exact Conditional Gaussian Regression Identity (`163334Z` §3)**:
For every `D : ℕ`, `r ∈ [0, 1]`, and `ε₀ > 0`,
`∫ (∫ g_{ε₀}(Φ(z, ξ)) dP_ξ) W(z) dP_Z = r * ∫ g_{ε₀}(Φ(p)) (Φ(p) - ∫ Φ) d(P_Z ⊗ P_ξ)`,
proved purely via `D`-dimensional orthogonal reflection invariance and Fubini without any
differentiability assumption on `smoothedRankScore`. -/
theorem chiSqLatentPhi_conditional_regression_eq (D : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let P_Z := stdNormalVecMeasure D
    let P_Zξ := P_Z.prod P_Z
    let Φ := chiSqLatentPhi D r
    (∫ z, (∫ ξ, smoothedRankScore P_Zξ ε₀ Φ (Φ (z, ξ)) ∂P_Z) * chiSqLatentW D z ∂P_Z) =
      r * ∫ p, smoothedRankScore P_Zξ ε₀ Φ (Φ p) * (Φ p - ∫ q, Φ q ∂P_Zξ) ∂P_Zξ := by
  intro P_Z P_Zξ Φ
  let _ := hε₀
  set c := Real.sqrt r
  set s := Real.sqrt (1 - r)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1)]
    ring
  have hc2 : c ^ 2 = r := Real.sq_sqrt hr0
  have hmpT := measurePreserving_orthoReflectVec D hcs
  let g : ℝ → ℝ := smoothedRankScore P_Zξ ε₀ Φ
  have hg_meas : Measurable g :=
    measurable_const.mul
      (measurable_smoothRankKernel_integral P_Zξ ε₀ (measurable_chiSqLatentPhi D r))
  have hg_bd : ∀ t : ℝ, |g t| ≤ Real.sqrt 3 := by
    intro t
    unfold g smoothedRankScore
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    calc Real.sqrt 3 * |∫ q, smoothRankKernel ε₀ (t - Φ q) ∂P_Zξ|
        ≤ Real.sqrt 3 * ∫ q, |smoothRankKernel ε₀ (t - Φ q)| ∂P_Zξ :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 3 * ∫ _q, (1 : ℝ) ∂P_Zξ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const 1) (Filter.Eventually.of_forall fun q =>
              abs_smoothRankKernel_le_one _ _)
      _ = Real.sqrt 3 := by rw [integral_const]; simp
  rcases chiSqLatentW_moments_and_integrable D with ⟨hW1, _, _, _, hm1, _, _⟩
  have hmeasW : Measurable (chiSqLatentW D) := by
    unfold chiSqLatentW
    exact Finset.measurable_sum _ fun a _ =>
      ((measurable_pi_apply a).pow_const 2).sub measurable_const
  have hm_gW : Measurable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
      g (Φ p) * chiSqLatentW D p.1) :=
    (hg_meas.comp (measurable_chiSqLatentPhi D r)).mul (hmeasW.comp measurable_fst)
  have hprod_int : Integrable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
      g (Φ p) * chiSqLatentW D p.1) P_Zξ := by
    have hdom : Integrable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
        Real.sqrt 3 * |chiSqLatentW D p.1|) P_Zξ :=
      (integrable_fst_prod P_Z hW1.abs).const_mul (Real.sqrt 3)
    refine hdom.mono hm_gW.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    change abs (g (Φ p) * chiSqLatentW D p.1) ≤ abs (Real.sqrt 3 * abs (chiSqLatentW D p.1))
    rw [abs_of_nonneg (a := Real.sqrt 3 * |chiSqLatentW D p.1|) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), abs_mul]
    exact mul_le_mul_of_nonneg_right (hg_bd (Φ p)) (abs_nonneg _)
  have hlhs_prod :
      (∫ z, (∫ ξ, g (Φ (z, ξ)) ∂P_Z) * chiSqLatentW D z ∂P_Z) =
        ∫ p, g (Φ p) * chiSqLatentW D p.1 ∂P_Zξ := by
    have hpull : ∀ z : Fin D → ℝ,
        (∫ ξ, g (Φ (z, ξ)) ∂P_Z) * chiSqLatentW D z =
          ∫ ξ, g (Φ (z, ξ)) * chiSqLatentW D z ∂P_Z :=
      fun z => (integral_mul_const (chiSqLatentW D z) (fun ξ => g (Φ (z, ξ)))).symm
    simp_rw [hpull]
    exact (integral_prod (fun p => g (Φ p) * chiSqLatentW D p.1) hprod_int).symm
  rw [hlhs_prod, ← measurePreserving_integral_comp hmpT hm_gW]
  have hW_rot : ∀ p : (Fin D → ℝ) × (Fin D → ℝ),
      chiSqLatentW D ((orthoReflectVec D c s p).1) =
        c ^ 2 * chiSqLatentW D p.1 +
          (2 * c * s) * (∑ a : Fin D, p.1 a * p.2 a) +
          s ^ 2 * chiSqLatentW D p.2 := by
    intro p
    unfold chiSqLatentW orthoReflectVec
    have h1 : ∀ a : Fin D,
        (c * p.1 a + s * p.2 a) ^ 2 - 1 =
          (c * p.1 a + s * p.2 a) ^ 2 - (c ^ 2 + s ^ 2) := by
      intro a; rw [hcs]
    simp_rw [h1]
    have h2 : ∀ a : Fin D,
        (c * p.1 a + s * p.2 a) ^ 2 - (c ^ 2 + s ^ 2) =
          (c ^ 2 * ((p.1 a) ^ 2 - 1) + (2 * c * s) * (p.1 a * p.2 a)) +
            s ^ 2 * ((p.2 a) ^ 2 - 1) := by
      intro a; ring
    simp_rw [h2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hfn_rot :
      (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
        g (Φ (orthoReflectVec D c s p)) * chiSqLatentW D ((orthoReflectVec D c s p).1)) =
      fun p =>
        ((c ^ 2 * (g (stdChiSqSum D p.1) * chiSqLatentW D p.1)) +
          ∑ a : Fin D, ((2 * c * s) * (g (stdChiSqSum D p.1) * p.1 a)) * p.2 a) +
        (s ^ 2 * g (stdChiSqSum D p.1)) * chiSqLatentW D p.2 := by
    funext p
    dsimp only [Φ, c, s] at hW_rot ⊢
    rw [chiSqLatentPhi_comp_orthoReflectVec D hr0 hr1 p, hW_rot p]
    have hsum_pull :
        g (stdChiSqSum D p.1) * ((2 * c * s) * ∑ a : Fin D, p.1 a * p.2 a) =
          ∑ a : Fin D, ((2 * c * s) * (g (stdChiSqSum D p.1) * p.1 a)) * p.2 a := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    calc g (stdChiSqSum D p.1) *
          (c ^ 2 * chiSqLatentW D p.1 + (2 * c * s) * ∑ a : Fin D, p.1 a * p.2 a +
            s ^ 2 * chiSqLatentW D p.2)
        = (c ^ 2 * (g (stdChiSqSum D p.1) * chiSqLatentW D p.1)) +
            g (stdChiSqSum D p.1) * ((2 * c * s) * ∑ a : Fin D, p.1 a * p.2 a) +
            (s ^ 2 * g (stdChiSqSum D p.1)) * chiSqLatentW D p.2 := by ring
      _ = _ := by rw [hsum_pull]
  have hmeas_std : Measurable (stdChiSqSum D) := by
    unfold stdChiSqSum
    exact Finset.measurable_sum _ fun a _ => (measurable_pi_apply a).pow_const 2
  have hg_std_int : Integrable (fun u : Fin D → ℝ => g (stdChiSqSum D u)) P_Z :=
    Integrable.of_bound (hg_meas.comp hmeas_std).aestronglyMeasurable (Real.sqrt 3)
      (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hg_bd _)
  have hgW_int : Integrable (fun u : Fin D → ℝ => g (stdChiSqSum D u) * chiSqLatentW D u) P_Z := by
    refine (hW1.abs.const_mul (Real.sqrt 3)).mono
      ((hg_meas.comp hmeas_std).mul hmeasW).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    change abs (g (stdChiSqSum D u) * chiSqLatentW D u) ≤ abs (Real.sqrt 3 * abs (chiSqLatentW D u))
    rw [abs_of_nonneg (a := Real.sqrt 3 * |chiSqLatentW D u|) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), abs_mul]
    exact mul_le_mul_of_nonneg_right (hg_bd _) (abs_nonneg _)
  have hga_int : ∀ a : Fin D,
      Integrable (fun u : Fin D → ℝ => (2 * c * s) * (g (stdChiSqSum D u) * u a)) P_Z := by
    intro a
    have hza : Integrable (fun u : Fin D → ℝ => u a) P_Z := by
      simpa using integrable_eval_pow_stdNormalVecMeasure D a 1
    refine ((hza.abs.const_mul (Real.sqrt 3)).mono
      ((hg_meas.comp hmeas_std).mul (measurable_pi_apply a)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        change abs (g (stdChiSqSum D u) * u a) ≤ abs (Real.sqrt 3 * abs (u a))
        rw [abs_of_nonneg (a := Real.sqrt 3 * |u a|) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)), abs_mul]
        exact mul_le_mul_of_nonneg_right (hg_bd _) (abs_nonneg _))).const_mul (2 * c * s)
  have htA : Integrable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
      c ^ 2 * (g (stdChiSqSum D p.1) * chiSqLatentW D p.1)) P_Zξ :=
    integrable_fst_prod P_Z (hgW_int.const_mul (c ^ 2))
  have htB_term : ∀ a : Fin D,
      Integrable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
        ((2 * c * s) * (g (stdChiSqSum D p.1) * p.1 a)) * p.2 a) P_Zξ := by
    intro a
    have hza : Integrable (fun v : Fin D → ℝ => v a) P_Z := by
      simpa using integrable_eval_pow_stdNormalVecMeasure D a 1
    exact (hga_int a).mul_prod hza
  have htB : Integrable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
      ∑ a : Fin D, ((2 * c * s) * (g (stdChiSqSum D p.1) * p.1 a)) * p.2 a) P_Zξ :=
    integrable_finsetSum _ fun a _ => htB_term a
  have htC : Integrable (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
      (s ^ 2 * g (stdChiSqSum D p.1)) * chiSqLatentW D p.2) P_Zξ :=
    (hg_std_int.const_mul (s ^ 2)).mul_prod hW1
  change (∫ p, _ ∂(P_Z.prod P_Z)) = _
  rw [hfn_rot, integral_add3 htA htB htC,
    integral_fst_prod (f := fun u : Fin D → ℝ => c ^ 2 * (g (stdChiSqSum D u) * chiSqLatentW D u)) P_Z
      (((hg_meas.comp hmeas_std).mul hmeasW).const_mul (c ^ 2)),
    integral_prod_mul (f := fun u => s ^ 2 * g (stdChiSqSum D u)) (g := chiSqLatentW D),
    hm1, mul_zero, add_zero,
    integral_finsetSum _ (fun a _ => htB_term a)]
  have hsum_zero :
      (∑ a : Fin D, ∫ p : (Fin D → ℝ) × (Fin D → ℝ),
        ((2 * c * s) * (g (stdChiSqSum D p.1) * p.1 a)) * p.2 a ∂P_Zξ) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_prod_mul (f := fun u => (2 * c * s) * (g (stdChiSqSum D u) * u a))
      (g := fun v : Fin D → ℝ => v a),
      integral_eval_stdNormalVecMeasure_eq_zero D a, mul_zero]
  rw [hsum_zero, add_zero, integral_const_mul, hc2]
  congr 1
  rw [integral_chiSqLatentPhi_eq D hr0 hr1]
  change _ = ∫ p, g (Φ p) * (Φ p - (D : ℝ)) ∂(P_Z.prod P_Z)
  rw [← measurePreserving_integral_comp hmpT
    (g := fun p : (Fin D → ℝ) × (Fin D → ℝ) => g (Φ p) * (Φ p - (D : ℝ)))
    ((hg_meas.comp (measurable_chiSqLatentPhi D r)).mul
      ((measurable_chiSqLatentPhi D r).sub measurable_const))]
  have hrhs_rot :
      (fun p : (Fin D → ℝ) × (Fin D → ℝ) =>
        g (Φ (orthoReflectVec D c s p)) * (Φ (orthoReflectVec D c s p) - (D : ℝ))) =
      fun p => g (stdChiSqSum D p.1) * chiSqLatentW D p.1 := by
    funext p
    dsimp only [Φ, c, s]
    rw [chiSqLatentPhi_comp_orthoReflectVec D hr0 hr1 p, stdChiSqSum_eq_chiSqLatentW_add]
    ring
  change _ = ∫ p, _ ∂(P_Z.prod P_Z)
  rw [hrhs_rot, integral_fst_prod (f := fun u : Fin D → ℝ => g (stdChiSqSum D u) * chiSqLatentW D u) P_Z ((hg_meas.comp hmeas_std).mul hmeasW)]

/-- **Unconditional Concrete Correlated `χ²_D` Two-Box Smoothed-Rank Positivity Theorem
(`163334Z` §3)**:
For every dimension `D ≥ 1`, every correlation `ρ ∈ [-1, 1]`, and every smoothing width
`0 < ε₀ ≤ 8 D / √(3 (D + 2))`,
`((3 ρ²) / (8 D)) * (2 D / √(3 (D + 2)) - ε₀ / 4)² ≤ C_{ε₀}(‖G_-‖₂², ‖G_+‖₂²; ‖G_-‖₂²)`
with **zero** latent-regression, variance, or Gini hypotheses left to the caller. -/
theorem twoBoxSmoothedRankFunctional_chiSqCorrelated_ge
    {D : ℕ} (hD : 1 ≤ D) {ρ ε₀ : ℝ} (hρ : |ρ| ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_le : ε₀ ≤ (8 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2))) :
    ((3 * ρ ^ 2) / (8 * (D : ℝ))) *
        ((2 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2)) - ε₀ / 4) ^ 2 ≤
      twoBoxSmoothedRankFunctional (stdNormalTripleMeasure D) ε₀
        (chiSqCorrelatedMinus D ρ) (chiSqCorrelatedPlus D ρ) (chiSqCorrelatedMinus D ρ) := by
  rw [twoBoxSmoothedRankFunctional_chiSqCorrelated_eq_latent D ρ ε₀]
  have hr0 : 0 ≤ |ρ| := abs_nonneg ρ
  have hr1 : |ρ| ≤ 1 := hρ
  rcases chiSqLatentW_moments_and_integrable D with ⟨hW1, hW2, _, _, _, hm2, _⟩
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW2_pos : 0 < ∫ z, (chiSqLatentW D z) ^ 2 ∂(stdNormalVecMeasure D) := by
    rw [hm2]; positivity
  have hgini := chiSqLatentPhi_giniDiff_ge D hD hr0 hr1
  have hε_quarter_le :
      ε₀ / 4 ≤ (2 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2)) := by
    have h1 : ε₀ / 4 ≤ ((8 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2))) / 4 :=
      div_le_div_of_nonneg_right hε₀_le (by norm_num)
    refine h1.trans (le_of_eq ?_)
    ring
  have hreg := chiSqLatentPhi_conditional_regression_eq D hr0 hr1 hε₀_pos
  have hlat :=
    twoBoxSmoothedRankFunctional_latentFactor_ge_regression_sq
      (P_Z := stdNormalVecMeasure D) (P_ξ := stdNormalVecMeasure D)
      (Φ := chiSqLatentPhi D |ρ|) (W := chiSqLatentW D)
      (ρ_reg := |ρ|) hε₀_pos (measurable_chiSqLatentPhi D |ρ|)
      (integrable_chiSqLatentPhi D hr0 hr1) hW1 hW2 hW2_pos hreg
      (hε_quarter_le.trans hgini)
  refine le_trans ?_ hlat
  rw [hm2, sq_abs]
  have hsub_nn : 0 ≤ (2 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2)) - ε₀ / 4 :=
    sub_nonneg.mpr hε_quarter_le
  have hsq_mono :
      ((2 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2)) - ε₀ / 4) ^ 2 ≤
        ((∫ p, ∫ q, |chiSqLatentPhi D |ρ| p - chiSqLatentPhi D |ρ| q|
          ∂((stdNormalVecMeasure D).prod (stdNormalVecMeasure D))
          ∂((stdNormalVecMeasure D).prod (stdNormalVecMeasure D))) - ε₀ / 4) ^ 2 :=
    pow_le_pow_left₀ hsub_nn (sub_le_sub_right hgini (ε₀ / 4)) 2
  have hcoef_eq : (3 * ρ ^ 2) / (8 * (D : ℝ)) = (3 * ρ ^ 2) / (4 * (2 * (D : ℝ))) := by ring
  rw [hcoef_eq]
  exact mul_le_mul_of_nonneg_left hsq_mono (by positivity)

/-- Canonical `O(1)` smoothing width `ε₀(D) = 4 D / √(3 (D + 2))` achieving half-Gini margin on
`χ²_D`. -/
noncomputable def canonicalChiSqRankWidth (D : ℕ) : ℝ :=
  (4 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2))

/-- Canonical strictly positive two-box smoothed-rank lower bound
`(D / (8 (D + 2))) * ρ²` for `D`-component correlated `χ²_D` variables at width
`0 < ε₀ ≤ canonicalChiSqRankWidth D`. -/
noncomputable def canonicalChiSqRankLowerBound (D : ℕ) (ρ : ℝ) : ℝ :=
  ((D : ℝ) / (8 * ((D : ℝ) + 2))) * ρ ^ 2

theorem canonicalChiSqRankWidth_pos {D : ℕ} (hD : 1 ≤ D) :
    0 < canonicalChiSqRankWidth D := by
  unfold canonicalChiSqRankWidth
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem canonicalChiSqRankLowerBound_pos {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : ρ ≠ 0) :
    0 < canonicalChiSqRankLowerBound D ρ := by
  unfold canonicalChiSqRankLowerBound
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ
  positivity

theorem canonicalChiSqRankLowerBound_le_one (D : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    canonicalChiSqRankLowerBound D ρ ≤ 1 := by
  unfold canonicalChiSqRankLowerBound
  have hDr_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hρ2_le : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  have hden_pos : (0 : ℝ) < 8 * ((D : ℝ) + 2) := by positivity
  have hfrac_le : (D : ℝ) / (8 * ((D : ℝ) + 2)) ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  calc ((D : ℝ) / (8 * ((D : ℝ) + 2))) * ρ ^ 2
      ≤ 1 * 1 := mul_le_mul hfrac_le hρ2_le (sq_nonneg ρ) zero_le_one
    _ = 1 := mul_one 1

theorem twoBoxSmoothedRankFunctional_chiSqCorrelated_canonical_ge
    {D : ℕ} (hD : 1 ≤ D) {ρ ε₀ : ℝ} (hρ : |ρ| ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_le : ε₀ ≤ canonicalChiSqRankWidth D) :
    canonicalChiSqRankLowerBound D ρ ≤
      twoBoxSmoothedRankFunctional (stdNormalTripleMeasure D) ε₀
        (chiSqCorrelatedMinus D ρ) (chiSqCorrelatedPlus D ρ) (chiSqCorrelatedMinus D ρ) := by
  have hden_pos : (0 : ℝ) < 3 * ((D : ℝ) + 2) := by positivity
  have hε₀_le8 : ε₀ ≤ (8 * (D : ℝ)) / Real.sqrt (3 * ((D : ℝ) + 2)) := by
    refine hε₀_le.trans ?_
    unfold canonicalChiSqRankWidth
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hDr : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    linarith
  refine le_trans ?_
    (twoBoxSmoothedRankFunctional_chiSqCorrelated_ge hD hρ hε₀_pos hε₀_le8)
  set S := Real.sqrt (3 * ((D : ℝ) + 2))
  have hmargin : (D : ℝ) / S ≤ (2 * (D : ℝ)) / S - ε₀ / 4 := by
    have h1 : ε₀ / 4 ≤ (D : ℝ) / S := by
      have hdiv := div_le_div_of_nonneg_right hε₀_le (by norm_num : (0 : ℝ) ≤ 4)
      refine hdiv.trans (le_of_eq ?_)
      unfold canonicalChiSqRankWidth
      dsimp [S]
      ring
    have hsplit : (2 * (D : ℝ)) / S = (D : ℝ) / S + (D : ℝ) / S := by ring
    linarith
  have hDr_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hsq : ((D : ℝ) / S) ^ 2 ≤ ((2 * (D : ℝ)) / S - ε₀ / 4) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hDr_nn hS_nn) hmargin 2
  have hid :
      canonicalChiSqRankLowerBound D ρ =
        ((3 * ρ ^ 2) / (8 * (D : ℝ))) * ((D : ℝ) / S) ^ 2 := by
    unfold canonicalChiSqRankLowerBound
    dsimp [S]
    have hDr_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : (3 * ((D : ℝ) + 2)) ≠ 0 := ne_of_gt hden_pos
    rw [div_pow, Real.sq_sqrt (le_of_lt hden_pos)]
    field_simp [hDr_ne, hden_ne]
  rw [hid]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem integrable_chiSqCorrelatedMinus (D : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Integrable (chiSqCorrelatedMinus D ρ) (stdNormalTripleMeasure D) := by
  have hphi := integrable_chiSqLatentPhi D (abs_nonneg ρ) hρ
  have hproj : MeasurePreserving
      (fun q : stdNormalTripleSpace D => (q.1, q.2.1))
      (stdNormalTripleMeasure D)
      ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D)) :=
    (MeasurePreserving.id (stdNormalVecMeasure D)).prod
      (measurePreserving_fst_prod (stdNormalVecMeasure D) (stdNormalVecMeasure D))
  exact hproj.integrable_comp_of_integrable hphi

theorem integrable_chiSqCorrelatedPlus (D : ℕ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Integrable (chiSqCorrelatedPlus D ρ) (stdNormalTripleMeasure D) := by
  have hphi := integrable_chiSqLatentPhi D (abs_nonneg ρ) hρ
  by_cases hρ0 : 0 ≤ ρ
  · have hproj : MeasurePreserving
        (fun q : stdNormalTripleSpace D => (q.1, q.2.2))
        (stdNormalTripleMeasure D)
        ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D)) :=
      (MeasurePreserving.id (stdNormalVecMeasure D)).prod
        (measurePreserving_snd_prod (stdNormalVecMeasure D) (stdNormalVecMeasure D))
    have heq : chiSqCorrelatedPlus D ρ =
        chiSqLatentPhi D |ρ| ∘ (fun q : stdNormalTripleSpace D => (q.1, q.2.2)) := by
      funext q
      unfold chiSqCorrelatedPlus chiSqLatentPhi correlatedGaussianPlus corrSign
      simp [hρ0]
    rw [heq]
    exact hproj.integrable_comp_of_integrable hphi
  · have hproj : MeasurePreserving
        (fun q : stdNormalTripleSpace D => (q.1, -q.2.2))
        (stdNormalTripleMeasure D)
        ((stdNormalVecMeasure D).prod (stdNormalVecMeasure D)) :=
      (MeasurePreserving.id (stdNormalVecMeasure D)).prod
        ((measurePreserving_neg_stdNormalVecMeasure D).comp
          (measurePreserving_snd_prod (stdNormalVecMeasure D) (stdNormalVecMeasure D)))
    have heq : chiSqCorrelatedPlus D ρ =
        chiSqLatentPhi D |ρ| ∘ (fun q : stdNormalTripleSpace D => (q.1, -q.2.2)) := by
      funext q
      unfold chiSqCorrelatedPlus chiSqLatentPhi correlatedGaussianPlus corrSign
      simp only [hρ0, ↓reduceIte, Function.comp_apply, Pi.neg_apply]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [heq]
    exact hproj.integrable_comp_of_integrable hphi

/-- **Unconditional Lattice `osCorrelator` Lower Bound via `L¹` Coupling to Correlated `χ²_D`
Gaussians**:
Whenever `(Ω, P)` couples `wilsonExpectation N L β` (`π_lat`) with a
`stdNormalTripleMeasure D`-distributed projection `π_gauss`, `osCorrelator` of the rescaled
smoothed marginal-rank witness `F_{ε₀/σ}(Y)` is bounded below unconditionally by
`canonicalChiSqRankLowerBound D ρ - (3 / ε₀) * (δ_- + δ_+ + 2 δ_0)`. -/
theorem osCorrelator_smoothedMarginalRankWitness_ge_of_chiSqGaussian_coupling
    {N D : ℕ} (hD : 1 ≤ D) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (β : ℝ) {ρ ε₀ σ : ℝ} (hρ : |ρ| ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_le : ε₀ ≤ canonicalChiSqRankWidth D) (hσ : 0 < σ) (μ₀ : ℝ)
    {Y : GaugeConfig N L → ℝ} (hY : Continuous Y) (τ : ℕ)
    {π_lat : Ω → GaugeConfig N L} (hπ_meas : AEMeasurable π_lat P)
    (hπ_law : ∀ g : GaugeConfig N L → ℝ, Continuous g →
      (∫ ω : Ω, g (π_lat ω) ∂P) = wilsonExpectation N L β g)
    {π_gauss : Ω → stdNormalTripleSpace D}
    (hπ_gauss : MeasurePreserving π_gauss P (stdNormalTripleMeasure D)) :
    canonicalChiSqRankLowerBound D ρ -
      (3 / ε₀) *
        ((∫ ω : Ω, |σ * Y (siteReflectConfig (π_lat ω)) + μ₀ -
            chiSqCorrelatedMinus D ρ (π_gauss ω)| ∂P) +
          (∫ ω : Ω, |σ * Y (timeShiftConfig (τ : ZMod (L 0)) (π_lat ω)) + μ₀ -
            chiSqCorrelatedPlus D ρ (π_gauss ω)| ∂P) +
          2 * (∫ ω : Ω, |σ * Y (π_lat ω) + μ₀ -
            chiSqCorrelatedMinus D ρ (π_gauss ω)| ∂P)) ≤
      osCorrelator N L β (smoothedMarginalRankWitness N L β (ε₀ / σ) Y) τ := by
  have hX_minus_int : Integrable (chiSqCorrelatedMinus D ρ ∘ π_gauss) P :=
    hπ_gauss.integrable_comp_of_integrable (integrable_chiSqCorrelatedMinus D hρ)
  have hX_plus_int : Integrable (chiSqCorrelatedPlus D ρ ∘ π_gauss) P :=
    hπ_gauss.integrable_comp_of_integrable (integrable_chiSqCorrelatedPlus D hρ)
  have hcoupl :=
    osCorrelator_smoothedMarginalRankWitness_ge_of_rescaled_coupling
      β hε₀_pos hσ μ₀ hY τ hπ_meas hπ_law hX_minus_int hX_plus_int hX_minus_int
  have hfunc :=
    twoBoxSmoothedRankFunctional_comp_measurePreserving hπ_gauss ε₀
      (measurable_chiSqCorrelatedMinus D ρ)
      (measurable_chiSqCorrelatedPlus D ρ)
      (measurable_chiSqCorrelatedMinus D ρ)
  have hlb :
      canonicalChiSqRankLowerBound D ρ ≤
        twoBoxSmoothedRankFunctional P ε₀
          (chiSqCorrelatedMinus D ρ ∘ π_gauss)
          (chiSqCorrelatedPlus D ρ ∘ π_gauss)
          (chiSqCorrelatedMinus D ρ ∘ π_gauss) := by
    rw [hfunc]
    exact twoBoxSmoothedRankFunctional_chiSqCorrelated_canonical_ge hD hρ hε₀_pos hε₀_le
  exact le_trans (sub_le_sub_right hlb _) hcoupl

/-! ## Section 3: Non-Asymptotic Fourth-Order Quadratic Expansion of `SU(N)` Plaquette Defect and
Trivial-Vacuum `𝔰𝔲(N)` Linearization of `openBoxLieFlow` (`163334Z` §§3–4) -/

theorem suHermImagPart_add {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    suHermImagPart (M₁ + M₂) = suHermImagPart M₁ + suHermImagPart M₂ := by
  ext i j
  simp only [suHermImagPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, smul_eq_mul, star_add]
  ring

theorem suHermImagPart_real_smul {N : ℕ} (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    suHermImagPart ((r : ℂ) • M) = (r : ℂ) • suHermImagPart M := by
  ext i j
  simp only [suHermImagPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Real-additivity of the traceless Hermitian `𝔰𝔲(N)` force projection `suForceProj`. -/
theorem suForceProj_add {N : ℕ} (M₁ M₂ : Matrix (Fin N) (Fin N) ℂ) :
    suForceProj (M₁ + M₂) = suForceProj M₁ + suForceProj M₂ := by
  unfold suForceProj
  rw [suHermImagPart_add]
  dsimp only
  rw [Matrix.trace_add, add_div, add_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply]
  ring

/-- Real-homogeneity of the traceless Hermitian `𝔰𝔲(N)` force projection `suForceProj`. -/
theorem suForceProj_real_smul {N : ℕ} (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) :
    suForceProj ((r : ℂ) • M) = (r : ℂ) • suForceProj M := by
  unfold suForceProj
  rw [suHermImagPart_real_smul]
  dsimp only
  rw [Matrix.trace_smul, smul_eq_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `suForceProj` vanishes identically on real multiples of the identity matrix `(r : ℂ) • 1`. -/
theorem suForceProj_real_smul_one {N : ℕ} (r : ℝ) :
    suForceProj ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
  have hH : suHermImagPart ((r : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
    ext i j
    simp only [suHermImagPart, Matrix.smul_apply, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, sub_self, smul_eq_mul,
      mul_zero, Matrix.zero_apply]
  unfold suForceProj
  rw [hH]
  dsimp only
  rw [Matrix.trace_zero, zero_div, zero_smul, sub_zero]

/-- **Exact Linearization of `suForceProj` on `i 𝔰𝔲(N)`**:
For every traceless Hermitian `F ∈ 𝔰𝔲(N)` (`F.IsHermitian`, `F.trace = 0`),
`suForceProj (Complex.I • F) = F`. -/
theorem suForceProj_I_smul_eq_self {N : ℕ} {F : Matrix (Fin N) (Fin N) ℂ}
    (hF : F.IsHermitian) (htr : F.trace = 0) :
    suForceProj (Complex.I • F) = F := by
  have hH : suHermImagPart (Complex.I • F) = F := by
    unfold suHermImagPart
    rw [Matrix.conjTranspose_smul, hF.eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]
    calc (-Complex.I / 2) * (Complex.I * F i j - (-Complex.I) * F i j)
        = (-(Complex.I ^ 2)) * F i j := by ring
      _ = F i j := by rw [Complex.I_sq, neg_neg, one_mul]
  unfold suForceProj
  rw [hH]
  dsimp only
  rw [htr, zero_div, zero_smul, sub_zero]

theorem rootedIncidentHolonomy_one {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) (p : Plaquette4D L) :
    rootedIncidentHolonomy (1 : GaugeConfig N L) e₀ p = 1 := by
  unfold rootedIncidentHolonomy
  split_ifs <;> simp

/-- **Exact Trivial-Vacuum Stationarity of `openBoxLieFlowStep`**:
The trivial vacuum configuration `1 : GaugeConfig N L` is an exact fixed point of every open-box
Lie-exponential Wilson-flow step for arbitrary `B_int`, `B_plaq`, and `dt : ℝ`. -/
theorem openBoxLieFlowStep_one_eq_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L)) (dt : ℝ) :
    openBoxLieFlowStep hN B_int B_plaq dt (1 : GaugeConfig N L) = 1 := by
  funext e
  unfold openBoxLieFlowStep
  by_cases he : e ∈ B_int
  · simp only [he, ↓reduceIte]
    set S_inc := B_plaq.filter (fun p => e ∈ boundaryFinset p)
    have hM : boxRootedHolonomySum B_plaq (1 : GaugeConfig N L) e =
        ((S_inc.card : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      unfold boxRootedHolonomySum
      change (∑ p ∈ S_inc, (rootedIncidentHolonomy (1 : GaugeConfig N L) e p).1) = _
      simp only [rootedIncidentHolonomy_one, OneMemClass.coe_one, Finset.sum_const]
      ext i j
      simp
    have hB : suForceProj (boxRootedHolonomySum B_plaq (1 : GaugeConfig N L) e) = 0 := by
      rw [hM]
      exact suForceProj_real_smul_one (S_inc.card : ℝ)
    have hexp1 :
        sunExp (suForceProj (boxRootedHolonomySum B_plaq (1 : GaugeConfig N L) e))
          (suForceProj_isHermitian _) (suForceProj_trace_eq_zero hN _) (-dt) = 1 := by
      apply Subtype.ext
      change TruthMines.Core.unitaryExp
        (suForceProj (boxRootedHolonomySum B_plaq (1 : GaugeConfig N L) e)) (-dt) = 1
      rw [hB]
      simp [TruthMines.Core.unitaryExp, NormedSpace.exp_zero]
    change sunExp (suForceProj (boxRootedHolonomySum B_plaq (1 : GaugeConfig N L) e))
        (suForceProj_isHermitian _) (suForceProj_trace_eq_zero hN _) (-dt) *
        (1 : GaugeConfig N L) e = (1 : SUN N)
    rw [hexp1, one_mul]
    rfl
  · simp only [he, ↓reduceIte]

/-- **All-Step Trivial-Vacuum Stationarity of `openBoxLieFlow`**:
`openBoxLieFlow hN B_int B_plaq dt S 1 = 1` for every `S : ℕ` and `dt : ℝ`. -/
theorem openBoxLieFlow_one_eq_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L)) (dt : ℝ) (S : ℕ) :
    openBoxLieFlow hN B_int B_plaq dt S (1 : GaugeConfig N L) = 1 := by
  induction S with
  | zero => rfl
  | succ s ih =>
      dsimp only [openBoxLieFlow]
      rw [ih]
      exact openBoxLieFlowStep_one_eq_one hN B_int B_plaq dt

theorem openBoxFlowPlaquetteDefect_one_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (B_int : Finset (Link4D L)) (B_plaq : Finset (Plaquette4D L))
    (dt : ℝ) (S : ℕ) (p₀ : Plaquette4D L) :
    openBoxFlowPlaquetteDefect hN B_int B_plaq dt S p₀ (1 : GaugeConfig N L) = 0 := by
  unfold openBoxFlowPlaquetteDefect
  rw [openBoxLieFlow_one_eq_one]
  have hp1 : plaquetteHolonomy (1 : GaugeConfig N L) p₀ = 1 := by
    unfold plaquetteHolonomy
    simp
  rw [hp1, OneMemClass.coe_one, Matrix.trace_one, Fintype.card_fin]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [div_self hNr]

/-- Entrywise Frobenius / Hilbert–Schmidt squared norm `‖F‖_HS² = ∑_{i, j} ‖F_{i j}‖²` on
`Matrix (Fin N) (Fin N) ℂ`. -/
noncomputable def matrixFrobSq {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖F i j‖ ^ 2

theorem matrixFrobSq_nonneg {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ matrixFrobSq F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matrixFrobSq_neg {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ) :
    matrixFrobSq (-F) = matrixFrobSq F := by
  unfold matrixFrobSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

theorem re_trace_mul_conjTranspose_eq_matrixFrobSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (M * Mᴴ).trace.re = matrixFrobSq M := by
  have h1 : (M * Mᴴ).trace.re = ∑ i : Fin N, ((M * Mᴴ) i i).re := by
    unfold Matrix.trace Matrix.diag
    exact map_sum Complex.reAddGroupHom (fun i : Fin N => (M * Mᴴ) i i) Finset.univ
  rw [h1]
  unfold matrixFrobSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  have h2 : (∑ j : Fin N, M i j * (Mᴴ) j i).re = ∑ j : Fin N, (M i j * (Mᴴ) j i).re :=
    map_sum Complex.reAddGroupHom (fun j : Fin N => M i j * (Mᴴ) j i) Finset.univ
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem re_trace_sq_eq_matrixFrobSq_of_isHermitian {N : ℕ} {F : Matrix (Fin N) (Fin N) ℂ}
    (hF : F.IsHermitian) :
    (F * F).trace.re = matrixFrobSq F := by
  have h := re_trace_mul_conjTranspose_eq_matrixFrobSq F
  rwa [hF.eq] at h

theorem matrixFrobSq_mul_unitary {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    matrixFrobSq (A * U) = matrixFrobSq A := by
  rw [← re_trace_mul_conjTranspose_eq_matrixFrobSq (A * U),
    ← re_trace_mul_conjTranspose_eq_matrixFrobSq A]
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hprod : (A * U) * (A * U)ᴴ = A * Aᴴ := by
    rw [Matrix.conjTranspose_mul]
    calc (A * U) * (Uᴴ * Aᴴ) = A * (U * Uᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hUU, Matrix.mul_one]
  rw [hprod]

theorem matrixFrobSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixFrobSq (A * B) ≤ matrixFrobSq A * matrixFrobSq B := by
  have hpt : ∀ i k : Fin N,
      ‖(A * B) i k‖ ^ 2 ≤ (∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2) := by
    intro i k
    have htri : ‖(A * B) i k‖ ≤ ∑ j : Fin N, ‖A i j‖ * ‖B j k‖ := by
      calc ‖∑ j : Fin N, A i j * B j k‖
          ≤ ∑ j : Fin N, ‖A i j * B j k‖ := norm_sum_le _ _
        _ = ∑ j : Fin N, ‖A i j‖ * ‖B j k‖ :=
          Finset.sum_congr rfl fun j _ => norm_mul _ _
    calc ‖(A * B) i k‖ ^ 2
        ≤ (∑ j : Fin N, ‖A i j‖ * ‖B j k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖B j k‖)
  unfold matrixFrobSq
  calc (∑ i : Fin N, ∑ k : Fin N, ‖(A * B) i k‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ k : Fin N,
          ((∑ j : Fin N, ‖A i j‖ ^ 2) * (∑ j : Fin N, ‖B j k‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) *
          (∑ k : Fin N, ∑ j : Fin N, ‖B j k‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) *
          (∑ j : Fin N, ∑ k : Fin N, ‖B j k‖ ^ 2) := by
        rw [Finset.sum_comm (f := fun k j => ‖B j k‖ ^ 2)]

private theorem abs_re_trace_mul_le_half_add_frobSq {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    |(X * Y).trace.re| ≤ (matrixFrobSq X + matrixFrobSq Y) / 2 := by
  have h1 : |(X * Y).trace.re| ≤ ‖(X * Y).trace‖ := Complex.abs_re_le_norm _
  have h2 : ‖(X * Y).trace‖ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖ := by
    unfold Matrix.trace Matrix.diag
    calc ‖∑ i : Fin N, ∑ j : Fin N, X i j * Y j i‖
        ≤ ∑ i : Fin N, ‖∑ j : Fin N, X i j * Y j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖X i j * Y j i‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖ :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => norm_mul _ _
  have h3 : (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖) ≤
      (matrixFrobSq X + matrixFrobSq Y) / 2 := by
    have hamgm : ∀ i j : Fin N, ‖X i j‖ * ‖Y j i‖ ≤ (‖X i j‖ ^ 2 + ‖Y j i‖ ^ 2) / 2 := by
      intro i j
      have hsq : 0 ≤ (‖X i j‖ - ‖Y j i‖) ^ 2 := sq_nonneg _
      linarith
    calc (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ * ‖Y j i‖)
        ≤ ∑ i : Fin N, ∑ j : Fin N, ((‖X i j‖ ^ 2 + ‖Y j i‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
      _ = ((∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2) +
            (∑ i : Fin N, ∑ j : Fin N, ‖Y j i‖ ^ 2)) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = (matrixFrobSq X + matrixFrobSq Y) / 2 := by
          unfold matrixFrobSq
          rw [Finset.sum_comm (f := fun i j => ‖Y j i‖ ^ 2)]
  exact h1.trans (h2.trans h3)

private theorem hasDerivAt_re_trace_mul_unitaryExp {N : ℕ}
    (A F : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (A * TruthMines.Core.unitaryExp F s).trace.re)
      (((Complex.I • (F * A)) * TruthMines.Core.unitaryExp F t).trace.re) t := by
  have hfn :
      (fun s : ℝ => (A * TruthMines.Core.unitaryExp F s).trace.re) =
        fun s => ∑ i : Fin N, (TruthMines.Core.unitaryExpCurve A F s i i).re := by
    funext s
    unfold TruthMines.Core.unitaryExpCurve Matrix.trace Matrix.diag
    exact map_sum Complex.reAddGroupHom _ _
  rw [hfn]
  have hd :
      HasDerivAt (fun s : ℝ => ∑ i : Fin N, (TruthMines.Core.unitaryExpCurve A F s i i).re)
        (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)) i i).re) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (TruthMines.Core.hasDerivAt_unitaryExpCurve_entry A F i i t)
  have htr_eq :
      (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)) i i).re) =
        (((Complex.I • (F * A)) * TruthMines.Core.unitaryExp F t).trace.re) := by
    have h1 :
        (∑ i : Fin N, ((TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)) i i).re) =
          (TruthMines.Core.unitaryExpCurve A F t * (Complex.I • F)).trace.re := by
      unfold Matrix.trace Matrix.diag
      exact (map_sum Complex.reAddGroupHom _ _).symm
    rw [h1]
    congr 1
    unfold TruthMines.Core.unitaryExpCurve
    rw [Matrix.trace_mul_comm, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  rwa [htr_eq] at hd

private theorem fourth_order_even_taylor_bound
    {g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ} {M : ℝ}
    (hd₀ : ∀ t, HasDerivAt g₀ (g₁ t) t)
    (hd₁ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (hd₂ : ∀ t, HasDerivAt g₂ (g₃ t) t)
    (hd₃ : ∀ t, HasDerivAt g₃ (g₄ t) t)
    (hg₁ : g₁ 0 = 0) (hg₃ : g₃ 0 = 0)
    (hM : ∀ t, |g₄ t| ≤ M)
    {s : ℝ} (hs : 0 ≤ s) :
    |g₀ s - g₀ 0 - (g₂ 0 / 2) * s ^ 2| ≤ (M / 24) * s ^ 4 := by
  have step : ∀ {f f' : ℝ → ℝ} {C : ℝ} {k : ℕ},
      (∀ t, HasDerivAt f (f' t) t) → f 0 = 0 →
      (∀ t, 0 ≤ t → |f' t| ≤ C * t ^ k) →
      ∀ t, 0 ≤ t → |f t| ≤ (C / ((k + 1 : ℕ) : ℝ)) * t ^ (k + 1) := by
    intro f f' C k hdf hf0 hbd t ht
    have hdiff_f : Differentiable ℝ f := fun u => (hdf u).differentiableAt
    have hd_poly : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ => (C / ((k + 1 : ℕ) : ℝ)) * x ^ (k + 1)) (C * u ^ k) u := by
      intro u
      have hp := (hasDerivAt_pow (k + 1) u).const_mul (C / ((k + 1 : ℕ) : ℝ))
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      convert hp using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    have hmono_pos : MonotoneOn (fun u => (C / ((k + 1 : ℕ) : ℝ)) * u ^ (k + 1) - f u) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuous_const.mul (continuous_pow (k + 1))).sub hdiff_f.continuous).continuousOn
        (((differentiable_pow (k + 1)).const_mul _).sub hdiff_f).differentiableOn ?_
      intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [((hd_poly u).fun_sub (hdf u)).deriv]
      linarith [(abs_le.mp (hbd u hu0)).2]
    have hmono_neg : MonotoneOn (fun u => (C / ((k + 1 : ℕ) : ℝ)) * u ^ (k + 1) + f u) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuous_const.mul (continuous_pow (k + 1))).add hdiff_f.continuous).continuousOn
        (((differentiable_pow (k + 1)).const_mul _).add hdiff_f).differentiableOn ?_
      intro u hu
      rw [interior_Ici] at hu
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [((hd_poly u).fun_add (hdf u)).deriv]
      linarith [(abs_le.mp (hbd u hu0)).1]
    have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have ht_mem : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht
    have h1 := hmono_pos h0_mem ht_mem ht
    have h2 := hmono_neg h0_mem ht_mem ht
    simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, hf0, sub_zero, add_zero] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : ∀ t, 0 ≤ t → |g₃ t| ≤ (M / ((0 + 1 : ℕ) : ℝ)) * t ^ 1 :=
    step hd₃ hg₃ (fun t _ => by simpa using hM t)
  have h2 : ∀ t, 0 ≤ t → |g₂ t - g₂ 0| ≤ ((M / 1) / ((1 + 1 : ℕ) : ℝ)) * t ^ 2 :=
    step (fun t => (hd₂ t).sub_const (g₂ 0)) (sub_self _)
      (fun t ht => by simpa using h3 t ht)
  have h1 : ∀ t, 0 ≤ t → |g₁ t - g₂ 0 * t| ≤ (((M / 1) / 2) / ((2 + 1 : ℕ) : ℝ)) * t ^ 3 :=
    step (fun t => (hd₁ t).fun_sub ((hasDerivAt_id t).const_mul (g₂ 0)))
      (by simp [hg₁])
      (fun t ht => by simpa using h2 t ht)
  have hd_quad : ∀ t, HasDerivAt (fun x : ℝ => (g₂ 0 / 2) * x ^ 2) (g₂ 0 * t) t := by
    intro t
    convert (hasDerivAt_pow 2 t).const_mul (g₂ 0 / 2) using 1
    ring
  have h0 : ∀ t, 0 ≤ t →
      |g₀ t - g₀ 0 - (g₂ 0 / 2) * t ^ 2| ≤ ((((M / 1) / 2) / 3) / ((3 + 1 : ℕ) : ℝ)) * t ^ 4 :=
    step
      (fun t => ((hd₀ t).sub_const (g₀ 0)).fun_sub (hd_quad t))
      (by simp)
      (fun t ht => by simpa using h1 t ht)
  have hfin := h0 s hs
  norm_num at hfin
  linarith

private theorem re_I_mul_trace_eq_zero_of_isHermitian {N : ℕ}
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    ((Complex.I • H).trace).re = 0 := by
  have hst : star H.trace = H.trace := by
    have h1 : star H.trace = (Hᴴ).trace := by
      unfold Matrix.trace Matrix.diag
      simp only [Complex.star_def, map_sum, Matrix.conjTranspose_apply]
    rw [h1, hH.eq]
  have him : H.trace.im = 0 := Complex.conj_eq_iff_im.mp hst
  rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
  linarith

private theorem abs_unitaryExp_trace_sub_quadratic_le_nonneg {N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℂ} (hF : F.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    |((TruthMines.Core.unitaryExp F s).trace.re) - (N : ℝ) +
        (matrixFrobSq F / 2) * s ^ 2| ≤ ((matrixFrobSq F) ^ 2 / 24) * s ^ 4 := by
  let A₀ : Matrix (Fin N) (Fin N) ℂ := 1
  let A₁ : Matrix (Fin N) (Fin N) ℂ := Complex.I • F
  let A₂ : Matrix (Fin N) (Fin N) ℂ := -(F * F)
  let A₃ : Matrix (Fin N) (Fin N) ℂ := -(Complex.I • (F * (F * F)))
  let A₄ : Matrix (Fin N) (Fin N) ℂ := (F * F) * (F * F)
  let g₀ : ℝ → ℝ := fun t => (A₀ * TruthMines.Core.unitaryExp F t).trace.re
  let g₁ : ℝ → ℝ := fun t => (A₁ * TruthMines.Core.unitaryExp F t).trace.re
  let g₂ : ℝ → ℝ := fun t => (A₂ * TruthMines.Core.unitaryExp F t).trace.re
  let g₃ : ℝ → ℝ := fun t => (A₃ * TruthMines.Core.unitaryExp F t).trace.re
  let g₄ : ℝ → ℝ := fun t => (A₄ * TruthMines.Core.unitaryExp F t).trace.re
  have hA₁ : Complex.I • (F * A₀) = A₁ := by
    dsimp [A₀, A₁]; rw [Matrix.mul_one]
  have hA₂ : Complex.I • (F * A₁) = A₂ := by
    dsimp [A₁, A₂]
    rw [Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hA₃ : Complex.I • (F * A₂) = A₃ := by
    dsimp [A₂, A₃]
    rw [Matrix.mul_neg, smul_neg]
  have hA₄ : Complex.I • (F * A₃) = A₄ := by
    dsimp [A₃, A₄]
    rw [Matrix.mul_neg, Matrix.mul_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, Matrix.mul_assoc]
  have hd₀ : ∀ t, HasDerivAt g₀ (g₁ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₀ F t
    rwa [hA₁] at h
  have hd₁ : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₁ F t
    rwa [hA₂] at h
  have hd₂ : ∀ t, HasDerivAt g₂ (g₃ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₂ F t
    rwa [hA₃] at h
  have hd₃ : ∀ t, HasDerivAt g₃ (g₄ t) t := fun t => by
    have h := hasDerivAt_re_trace_mul_unitaryExp A₃ F t
    rwa [hA₄] at h
  have hg₀_zero : g₀ 0 = (N : ℝ) := by
    dsimp [g₀, A₀]
    rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
    simp
  have hg₁_zero : g₁ 0 = 0 := by
    dsimp [g₁, A₁]
    rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one]
    exact re_I_mul_trace_eq_zero_of_isHermitian hF
  have hg₂_zero : g₂ 0 = -matrixFrobSq F := by
    dsimp [g₂, A₂]
    rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re,
      re_trace_sq_eq_matrixFrobSq_of_isHermitian hF]
  have hF3_herm : (F * (F * F)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hF.eq,
      Matrix.mul_assoc]
  have hg₃_zero : g₃ 0 = 0 := by
    dsimp [g₃, A₃]
    rw [TruthMines.Core.unitaryExp_zero, Matrix.mul_one, Matrix.trace_neg, Complex.neg_re,
      re_I_mul_trace_eq_zero_of_isHermitian hF3_herm, neg_zero]
  have hM : ∀ t : ℝ, |g₄ t| ≤ (matrixFrobSq F) ^ 2 := by
    intro t
    dsimp [g₄, A₄]
    rw [Matrix.mul_assoc]
    refine (abs_re_trace_mul_le_half_add_frobSq (F * F)
      ((F * F) * TruthMines.Core.unitaryExp F t)).trans ?_
    rw [matrixFrobSq_mul_unitary (F * F) (TruthMines.Core.unitaryExp_mem_unitaryGroup hF t)]
    have hsq : matrixFrobSq (F * F) ≤ (matrixFrobSq F) ^ 2 := by
      rw [sq]
      exact matrixFrobSq_mul_le F F
    linarith
  have htay := fourth_order_even_taylor_bound hd₀ hd₁ hd₂ hd₃ hg₁_zero hg₃_zero hM hs
  have hg₀_s : g₀ s = (TruthMines.Core.unitaryExp F s).trace.re := by
    dsimp [g₀, A₀]; rw [Matrix.one_mul]
  rw [hg₀_s, hg₀_zero, hg₂_zero] at htay
  have hrew :
      (TruthMines.Core.unitaryExp F s).trace.re - (N : ℝ) - (-matrixFrobSq F / 2) * s ^ 2 =
        (TruthMines.Core.unitaryExp F s).trace.re - (N : ℝ) + (matrixFrobSq F / 2) * s ^ 2 := by
    ring
  rwa [hrew] at htay

/-- **Non-Asymptotic Fourth-Order Quadratic Expansion of `SU(N)` Exponential Plaquette Defect**:
For every `N ≥ 1`, every Hermitian `F ∈ M_N(ℂ)`, and every real amplitude `s ∈ ℝ`,
`|(1 - Re Tr(exp(i s F)) / N) - (s² / (2 N)) ‖F‖_HS²| ≤ (s⁴ / (24 N)) ‖F‖_HS⁴`. -/
theorem abs_unitaryExp_plaquetteDefect_sub_quadratic_le
    {N : ℕ} (hN : 1 ≤ N) {F : Matrix (Fin N) (Fin N) ℂ} (hF : F.IsHermitian) (s : ℝ) :
    |(1 - ((TruthMines.Core.unitaryExp F s).trace.re) / (N : ℝ)) -
        (s ^ 2 / (2 * (N : ℝ))) * matrixFrobSq F| ≤
      (s ^ 4 / (24 * (N : ℝ))) * (matrixFrobSq F) ^ 2 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have htr_bd :
      |((TruthMines.Core.unitaryExp F s).trace.re) - (N : ℝ) +
          (matrixFrobSq F / 2) * s ^ 2| ≤ ((matrixFrobSq F) ^ 2 / 24) * s ^ 4 := by
    by_cases hs : 0 ≤ s
    · exact abs_unitaryExp_trace_sub_quadratic_le_nonneg hF hs
    · have hns : 0 ≤ -s := by linarith
      have hnegF : (-F).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hF.eq]
      have hexp_eq : TruthMines.Core.unitaryExp F s = TruthMines.Core.unitaryExp (-F) (-s) := by
        unfold TruthMines.Core.unitaryExp
        have harg : s • (Complex.I • F) = (-s) • (Complex.I • (-F)) := by
          rw [smul_neg, neg_smul, smul_neg, neg_neg]
        rw [harg]
      have h := abs_unitaryExp_trace_sub_quadratic_le_nonneg hnegF hns
      rw [← hexp_eq, matrixFrobSq_neg] at h
      have hs2 : (-s) ^ 2 = s ^ 2 := by ring
      have hs4 : (-s) ^ 4 = s ^ 4 := by ring
      rwa [hs2, hs4] at h
  have halg :
      (1 - ((TruthMines.Core.unitaryExp F s).trace.re) / (N : ℝ)) -
          (s ^ 2 / (2 * (N : ℝ))) * matrixFrobSq F =
        -((((TruthMines.Core.unitaryExp F s).trace.re) - (N : ℝ) +
            (matrixFrobSq F / 2) * s ^ 2) / (N : ℝ)) := by
    field_simp [hNr_ne]
    ring
  rw [halg, abs_neg, abs_div, abs_of_pos hNr_pos]
  calc |((TruthMines.Core.unitaryExp F s).trace.re) - (N : ℝ) + (matrixFrobSq F / 2) * s ^ 2| /
          (N : ℝ)
      ≤ (((matrixFrobSq F) ^ 2 / 24) * s ^ 4) / (N : ℝ) :=
        div_le_div_of_nonneg_right htr_bd (le_of_lt hNr_pos)
    _ = (s ^ 4 / (24 * (N : ℝ))) * (matrixFrobSq F) ^ 2 := by ring

/-- **Explicit `O(β⁻¹)` Weak-Coupling Rescaled `SU(N)` Plaquette Defect Convergence Bound**:
At physical coupling `β > 0` and Gaussian fluctuation scale `s = 1 / √β` (`σ = 2 N β`),
`|(2 N β) * (1 - Re Tr(sunExp F (1 / √β)) / N) - ‖F‖_HS²| ≤ ‖F‖_HS⁴ / (12 β)`. -/
theorem abs_two_mul_beta_sunExp_defect_sub_frobSq_le
    {N : ℕ} (hN : 1 ≤ N) {F : Matrix (Fin N) (Fin N) ℂ}
    (hF : F.IsHermitian) (htr : F.trace = 0) {β : ℝ} (hβ : 0 < β) :
    |(2 * (N : ℝ) * β) *
        (1 - ((sunExp F hF htr (1 / Real.sqrt β)).1.trace.re) / (N : ℝ)) -
        matrixFrobSq F| ≤
      (matrixFrobSq F) ^ 2 / (12 * β) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hcoe : (sunExp F hF htr (1 / Real.sqrt β)).1 =
      TruthMines.Core.unitaryExp F (1 / Real.sqrt β) := rfl
  rw [hcoe]
  have hs2 : (1 / Real.sqrt β) ^ 2 = 1 / β := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hβ)]
  have hs4 : (1 / Real.sqrt β) ^ 4 = 1 / β ^ 2 := by
    calc (1 / Real.sqrt β) ^ 4 = ((1 / Real.sqrt β) ^ 2) ^ 2 := by ring
      _ = (1 / β) ^ 2 := by rw [hs2]
      _ = 1 / β ^ 2 := by ring
  have hbase := abs_unitaryExp_plaquetteDefect_sub_quadratic_le hN hF (1 / Real.sqrt β)
  have hrew_lhs :
      (2 * (N : ℝ) * β) *
          (1 - ((TruthMines.Core.unitaryExp F (1 / Real.sqrt β)).trace.re) / (N : ℝ)) -
          matrixFrobSq F =
        (2 * (N : ℝ) * β) *
          ((1 - ((TruthMines.Core.unitaryExp F (1 / Real.sqrt β)).trace.re) / (N : ℝ)) -
            ((1 / Real.sqrt β) ^ 2 / (2 * (N : ℝ))) * matrixFrobSq F) := by
    rw [hs2]
    field_simp [hNr_ne, hβ_ne]
  rw [hrew_lhs, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) * β)]
  calc (2 * (N : ℝ) * β) *
          |(1 - ((TruthMines.Core.unitaryExp F (1 / Real.sqrt β)).trace.re) / (N : ℝ)) -
            ((1 / Real.sqrt β) ^ 2 / (2 * (N : ℝ))) * matrixFrobSq F|
      ≤ (2 * (N : ℝ) * β) *
          (((1 / Real.sqrt β) ^ 4 / (24 * (N : ℝ))) * (matrixFrobSq F) ^ 2) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (matrixFrobSq F) ^ 2 / (12 * β) := by
        rw [hs4]
        field_simp [hNr_ne, hβ_ne]
        ring


/-! ## Section 4: Unified `(J) + (U)` Continuum OS Mass-Gap Master Bridge via Concrete Correlated
`χ²_{N²-1}` Two-Box Coupling -/

/-- **Unified Two-Scale Continuum OS Hilbert-Space Mass-Gap Master Theorem via Sweep-Free 3D
Finite-Anchor `(J)` Enclosure and Concrete Correlated `χ²_{N²-1}` Two-Box `(U)` Coupling**:
For every non-Abelian `SU(N)` (`N ≥ 2`, `D_c = N² - 1 ≥ 3`), whenever:
1. `(J)_{d_blk}` holds at threshold `5712 / 100000` on the boundary-reduced finite-anchor 3D
   interface density `posTaylorAnchorInterfaceWeight` with `2 * κ_k ≤ 10⁻⁶`, and
2. `(U)_δ` couples the rescaled open-box flowed plaquette defect `σ_k * Y_k + μ_k` on `(Ω_k, P_k)`
   to a concrete correlated `χ²_{N²-1}` pair `(chiSqCorrelatedMinus (N²-1) (ρ_k),
   chiSqCorrelatedPlus (N²-1) (ρ_k))` with uniform correlation lower bound `0 < ρ₀ ≤ |ρ_k| ≤ 1`
   and `L¹` coupling error bounded by `(1 / 2) * canonicalChiSqRankLowerBound (N² - 1) ρ₀`,

then at canonical smoothing width `ε₀ = canonicalChiSqRankWidth (N² - 1)` and explicit positive UV
witness floor
`c_uv = (1 / 2) * canonicalChiSqRankLowerBound (N² - 1) ρ₀ = ((N² - 1) / (16 (N² + 1))) * ρ₀² ∈ (0, 1]`,
there exists a non-trivial continuum OS Hilbert space `OSQuotientSpace hΓ` with a strictly positive
two-sided mass gap `0 < (-log q_J) / d_blk ≤ m_gap ≤ (-log c_uv) / δ`. -/
theorem exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_chiSqGaussianCoupling
    {N : ℕ} (hN2 : 2 ≤ N)
    {Λ_L δ d_blk ρ₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd_blk : 0 < d_blk)
    (hρ₀_pos : 0 < ρ₀)
    {ι : Type*} [Fintype ι] (α₀ : ι)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (hL0 : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hvol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hm_phys : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (m_tay : ℕ → ℕ) (h_mesh_ret : ℕ → ℝ)
    (hfinite_J : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      let b_k : ℕ := Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) / 2
      0 ≤ βseq k ∧
      4 * Real.exp 1 * βseq k ≤ (m_tay k : ℝ) + 1 ∧
      0 < h_mesh_ret k ∧
      2 * (24 * βseq k * (N : ℝ) * (255982518000 * (b_k : ℝ) ^ 3) * h_mesh_ret k +
        (280900224 * (b_k : ℝ) ^ 4) * ((1 / 2 : ℝ) ^ (m_tay k))) ≤ (1 : ℝ) / 1000000 ∧
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        let kgrid := canonicalBlockGridCount b_k L'
        HasWeightedBoundaryReducedJointPatchShellCoercivity N L' kgrid
          (fun z => posTaylorAnchorInterfaceWeight
            (regionIncidentPlaquettes (patchShellLinks L' kgrid z))
            (patchRetainedBoundaryLinks L' kgrid z)
            (canonicalFiniteSUNAnchorNet N (h_mesh_ret k))
            (h_mesh_ret k) (βseq k) (m_tay k)) ((5712 : ℝ) / 100000))
    (B_int_seq : ∀ k, ι → Finset (Link4D (Lseq k)))
    (B_plaq_seq : ∀ k, ι → Finset (Plaquette4D (Lseq k)))
    (hB_plaq : ∀ k α, ∀ p ∈ B_plaq_seq k α, ∀ e ∈ boundaryFinset p,
      IsClosedPosHalfLink (2 * mseq k) e)
    (dtseq : ℕ → ι → ℝ) (Sseq : ℕ → ι → ℕ)
    (p₀_seq : ∀ k, ι → Plaquette4D (Lseq k))
    (hp₀ : ∀ k α, ∀ e ∈ boundaryFinset (p₀_seq k α), IsClosedPosHalfLink (2 * mseq k) e)
    (σseq : ℕ → ℝ) (hσ_pos : ∀ k, 0 < σseq k)
    (μseq : ℕ → ℝ) (ρseq : ℕ → ℝ)
    (ε_other : ℕ → ι → ℝ) (hε_other : ∀ k α, 0 < ε_other k α)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (π_lat_seq : ∀ k, Ω → GaugeConfig N (Lseq k))
    (π_gauss_seq : ℕ → Ω → stdNormalTripleSpace (N ^ 2 - 1))
    (hU_chiSq_coupling : ∀ᶠ k in atTop,
      have hN1 : 1 ≤ N := by omega
      let Y_k := openBoxFlowPlaquetteDefect hN1
        (B_int_seq k α₀) (B_plaq_seq k α₀) (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)
      AEMeasurable (π_lat_seq k) P ∧
      (∀ g : GaugeConfig N (Lseq k) → ℝ, Continuous g →
        (∫ ω : Ω, g (π_lat_seq k ω) ∂P) = wilsonExpectation N (Lseq k) (βseq k) g) ∧
      MeasurePreserving (π_gauss_seq k) P (stdNormalTripleMeasure (N ^ 2 - 1)) ∧
      ρ₀ ≤ |ρseq k| ∧ |ρseq k| ≤ 1 ∧
      (3 / canonicalChiSqRankWidth (N ^ 2 - 1)) *
        ((∫ ω : Ω,
            |(σseq k * Y_k (siteReflectConfig (π_lat_seq k ω)) + μseq k) -
              chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)| ∂P) +
          (∫ ω : Ω,
            |(σseq k * Y_k (timeShiftConfig (mseq k : ZMod (Lseq k 0)) (π_lat_seq k ω)) +
              μseq k) - chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)| ∂P) +
          2 * (∫ ω : Ω,
            |(σseq k * Y_k (π_lat_seq k ω) + μseq k) -
              chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)| ∂P)) ≤
        (1 / 2) * canonicalChiSqRankLowerBound (N ^ 2 - 1) ρ₀) :
    have hN1 : 1 ≤ N := by omega
    let ε₀ : ℝ := canonicalChiSqRankWidth (N ^ 2 - 1)
    let c_uv : ℝ := (1 / 2) * canonicalChiSqRankLowerBound (N ^ 2 - 1) ρ₀
    let q_J : ℝ := jointPatchShellTargetContraction
    let εseq : ℕ → ι → ℝ := fun k α => by
      classical
      exact if α = α₀ then ε₀ / σseq k else ε_other k α
    let Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ := fun k α =>
      smoothedMarginalRankWitness N (Lseq k) (βseq k) (εseq k α)
        (openBoxFlowPlaquetteDefect hN1
          (B_int_seq k α) (B_plaq_seq k α) (dtseq k α) (Sseq k α) (p₀_seq k α))
    let Fext : ∀ k, Option ι → GaugeConfig N (Lseq k) → ℝ := fun k o =>
      match o with
      | none => Fseq k α₀
      | some α => Fseq k α
    0 < c_uv ∧ c_uv ≤ 1 ∧
      ∃ (φ : ℕ → ℕ) (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ n : ℕ, |Γ o₁ o₂ n| ≤ B),
        StrictMono φ ∧
        0 < (-Real.log q_J) / d_blk ∧
        (∀ (o₁ o₂ : Option ι) (n : ℕ),
          Tendsto
            (fun j =>
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fext (φ j) o₁) (Fext (φ j) o₂) (n * mseq (φ j)))
            atTop (nhds (Γ o₁ o₂ n))) ∧
        c_uv ^ 2 ≤ Γ none none 0 ∧
        Γ none none 0 ≤ 1 ∧
        c_uv ≤ Γ none none 1 ∧
        osChannelClass hΓ none ≠ 0 ∧
        (∀ n : ℕ,
          osQuotientShift hΓ hbd n (osChannelClass hΓ none) ≠ 0 ∧
            c_uv ^ (2 * n + 2) ≤
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd n (osChannelClass hΓ none)) ∧
            c_uv ^ (n + 2) ≤ Γ none none n ∧
            Γ none none n ≤ Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∃ m_gap : ℝ,
          (-Real.log q_J) / d_blk ≤ m_gap ∧
            m_gap ≤ (-Real.log c_uv) / δ ∧
            Tendsto (continuumEffectiveMass δ (Γ none none)) atTop (nhds m_gap)) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
            Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
              Real.exp (-((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) ∧
        (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
            osQuotientNormSq hΓ Ψ *
              Real.exp (-2 * ((-Real.log q_J) / d_blk) * ((n : ℝ) * δ))) := by
  have hN1 : 1 ≤ N := by omega
  have hDc : 1 ≤ N ^ 2 - 1 := by
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    omega
  let ε₀ : ℝ := canonicalChiSqRankWidth (N ^ 2 - 1)
  let c_uv : ℝ := (1 / 2) * canonicalChiSqRankLowerBound (N ^ 2 - 1) ρ₀
  have hε₀_pos : 0 < ε₀ := canonicalChiSqRankWidth_pos hDc
  have hc_base_pos : 0 < canonicalChiSqRankLowerBound (N ^ 2 - 1) ρ₀ :=
    canonicalChiSqRankLowerBound_pos hDc (ne_of_gt hρ₀_pos)
  have hc_uv_pos : 0 < c_uv := by
    dsimp [c_uv]; linarith
  have hU_rescaled :
      ∀ᶠ k in atTop,
        AEMeasurable (π_lat_seq k) P ∧
        (∀ g : GaugeConfig N (Lseq k) → ℝ, Continuous g →
          (∫ ω : Ω, g (π_lat_seq k ω) ∂P) = wilsonExpectation N (Lseq k) (βseq k) g) ∧
        Integrable (fun ω => chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)) P ∧
        Integrable (fun ω => chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)) P ∧
        Integrable (fun ω => chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)) P ∧
        let Y_k := openBoxFlowPlaquetteDefect hN1
          (B_int_seq k α₀) (B_plaq_seq k α₀) (dtseq k α₀) (Sseq k α₀) (p₀_seq k α₀)
        c_uv + (3 / ε₀) *
          ((∫ ω : Ω,
              |(σseq k * Y_k (siteReflectConfig (π_lat_seq k ω)) + μseq k) -
                chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)| ∂P) +
            (∫ ω : Ω,
              |(σseq k * Y_k (timeShiftConfig (mseq k : ZMod (Lseq k 0)) (π_lat_seq k ω)) +
                μseq k) - chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)| ∂P) +
            2 * (∫ ω : Ω,
              |(σseq k * Y_k (π_lat_seq k ω) + μseq k) -
                chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)| ∂P)) ≤
          twoBoxSmoothedRankFunctional P ε₀
            (fun ω => chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω))
            (fun ω => chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω))
            (fun ω => chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω)) := by
    refine hU_chiSq_coupling.mono fun k hk => ?_
    rcases hk with ⟨hπ_m, hπ_l, hπ_g, hρ_lo, hρ_hi, herr⟩
    have hXm : Integrable (chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) ∘ π_gauss_seq k) P :=
      hπ_g.integrable_comp_of_integrable (integrable_chiSqCorrelatedMinus (N ^ 2 - 1) hρ_hi)
    have hXp : Integrable (chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k) ∘ π_gauss_seq k) P :=
      hπ_g.integrable_comp_of_integrable (integrable_chiSqCorrelatedPlus (N ^ 2 - 1) hρ_hi)
    refine ⟨hπ_m, hπ_l, hXm, hXp, hXm, ?_⟩
    have hfunc :=
      twoBoxSmoothedRankFunctional_comp_measurePreserving hπ_g ε₀
        (measurable_chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k))
        (measurable_chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k))
        (measurable_chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k))
    change _ ≤ twoBoxSmoothedRankFunctional P ε₀
      (chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) ∘ π_gauss_seq k)
      (chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k) ∘ π_gauss_seq k)
      (chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) ∘ π_gauss_seq k)
    rw [hfunc]
    have hlb_k :=
      twoBoxSmoothedRankFunctional_chiSqCorrelated_canonical_ge hDc hρ_hi hε₀_pos le_rfl
    have hmono_ρ :
        canonicalChiSqRankLowerBound (N ^ 2 - 1) ρ₀ ≤
          canonicalChiSqRankLowerBound (N ^ 2 - 1) (ρseq k) := by
      unfold canonicalChiSqRankLowerBound
      have hsq_le : ρ₀ ^ 2 ≤ (ρseq k) ^ 2 := by
        rw [← sq_abs (ρseq k)]
        exact pow_le_pow_left₀ (le_of_lt hρ₀_pos) hρ_lo 2
      have hDr_nn : (0 : ℝ) ≤ ((N ^ 2 - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h2c : c_uv + c_uv = canonicalChiSqRankLowerBound (N ^ 2 - 1) ρ₀ := by
      dsimp [c_uv]; ring
    dsimp [ε₀, c_uv] at herr h2c ⊢
    linarith
  have hmain :=
    exists_continuum_osQuotient_massGap_of_sweepFreeAnchorInterface_and_rescaledCoupling
      hN1 hΛ hδ hd_blk hc_uv_pos hε₀_pos α₀ Lseq Mseq hL0 βseq hβ_top hvol mseq hm_phys
      m_tay h_mesh_ret hfinite_J B_int_seq B_plaq_seq hB_plaq dtseq Sseq
      p₀_seq hp₀ σseq hσ_pos μseq ε_other hε_other P π_lat_seq
      (fun k ω => chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω))
      (fun k ω => chiSqCorrelatedPlus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω))
      (fun k ω => chiSqCorrelatedMinus (N ^ 2 - 1) (ρseq k) (π_gauss_seq k ω))
      hU_rescaled
  exact ⟨hc_uv_pos, hmain.1, hmain.2⟩

end TruthMines.YangMills4DMassGap
