import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import TruthMines.KrzyzUniformBound.CaratheodoryToeplitz
import TruthMines.KrzyzUniformBound.LogRepresentation
import TruthMines.KrzyzEighthExact.SimpleRootEntropy

/-!
# Extremizer Existence, Rational `2 / e` Bounds, and KKT First Variations (`n = 8`)

This module bridges arbitrary bounded nonvanishing holomorphic functions `f : 𝔻 → ℂ` to a
normalized finite-support extremal `AtomicConfig` (`1 ≤ N ≤ 8`) satisfying the Karush–Kuhn–Tucker
(KKT) boundary positivity and complementary-slackness equations (Xie Section 2.1):

* `exp_one_ge_rat`, `exp_one_le_rat`, `beta_lt_two_div_e`, `sqrt_bL2Sq_eight_lt_two_div_e`:
  purely elementary calculus bounds `163 / 60 ≤ e ≤ 45360 / 16687`, yielding
  `7357 / 10000 < 2 / e` and `√(bL2Sq 0 8 8) < 2 / e` (which excludes total mass `t ≥ 8`).
* `extremalEight`: the canonical eight-fold Krzyż function `F_8(z) = exp(-(1 - z^8)/(1 + z^8))`
  attaining `taylorCoeff extremalEight 8 = 2 / e`.
* `exists_extremal_atomicConfig_or_proved`: combining `exists_holomorphic_neg_log` and
  `exists_atomic_dominating_coeff` from `TruthMines.KrzyzUniformBound` with compactness of the
  finite-dimensional 8-slot configuration space `[0, 8]^8 × 𝕋^8`, either
  `KrzyzEighthCoefficientConjecture` holds immediately or there exists an `AtomicConfig`
  (`1 ≤ N ≤ 8`, `0 < t < 8`) attaining the global supremum `M_8 > 2 / e` and satisfying
  `Re P(w) ≥ 0` on `𝕋` with `Re P(α_j) = 0` at every support atom `α_j = e^{-i θ_j}`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.KrzyzEighthExact

open TruthMines.KrzyzUniformBound

/-! ## Elementary rational bounds on `Real.exp 1` and elimination of `t ≥ 8` -/

lemma exp_one_ge_rat : (163 / 60 : ℝ) ≤ Real.exp 1 := by
  let P : ℝ → ℝ := fun x =>
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120
  let g : ℝ → ℝ := fun x => P x * Real.exp (-x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-(x ^ 5 / 120) * Real.exp (-x)) x := by
    intro x
    have hP : HasDerivAt P (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) x := by
      dsimp [P]
      have h1 := hasDerivAt_id x
      have h2 := hasDerivAt_pow 2 x
      have h3 := hasDerivAt_pow 3 x
      have h4 := hasDerivAt_pow 4 x
      have h5 := hasDerivAt_pow 5 x
      exact ((((((hasDerivAt_const x (1 : ℝ)).add h1).add (h2.div_const 2)).add
        (h3.div_const 6)).add (h4.div_const 24)).add (h5.div_const 120)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x :=
      ((hasDerivAt_id x).neg.exp).congr_deriv (by simp)
    exact (hP.mul hexp).congr_deriv (by dsimp [P]; ring)
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (Differentiable.continuous fun x => (hg_deriv x).differentiableAt).continuousOn
    · intro x hx
      exact (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x).deriv]
      have hx0 : 0 ≤ x := hx.1.le
      have hpow : 0 ≤ x ^ 5 / 120 := by positivity
      have hexp_pos : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
      nlinarith
  have hle : g 1 ≤ g 0 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = 1 := by dsimp [g, P]; norm_num
  have hg1 : g 1 = (163 / 60 : ℝ) * Real.exp (-1) := by dsimp [g, P]; norm_num
  rw [hg0, hg1] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos 1).le
  have hcancel : (163 / 60 : ℝ) * Real.exp (-1) * Real.exp 1 = 163 / 60 := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

lemma exp_one_le_rat : Real.exp 1 ≤ (45360 / 16687 : ℝ) := by
  let Q : ℝ → ℝ := fun x =>
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
      x ^ 6 / 720 - x ^ 7 / 5040 + x ^ 8 / 40320 - x ^ 9 / 362880
  let g : ℝ → ℝ := fun x => Q x * Real.exp x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-(x ^ 9 / 362880) * Real.exp x) x := by
    intro x
    have hQ : HasDerivAt Q
        (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120 -
          x ^ 6 / 720 + x ^ 7 / 5040 - x ^ 8 / 40320) x := by
      dsimp [Q]
      have h1 := hasDerivAt_id x
      have h2 := hasDerivAt_pow 2 x
      have h3 := hasDerivAt_pow 3 x
      have h4 := hasDerivAt_pow 4 x
      have h5 := hasDerivAt_pow 5 x
      have h6 := hasDerivAt_pow 6 x
      have h7 := hasDerivAt_pow 7 x
      have h8 := hasDerivAt_pow 8 x
      have h9 := hasDerivAt_pow 9 x
      exact ((((((((((hasDerivAt_const x (1 : ℝ)).sub h1).add (h2.div_const 2)).sub
        (h3.div_const 6)).add (h4.div_const 24)).sub (h5.div_const 120)).add
        (h6.div_const 720)).sub (h7.div_const 5040)).add (h8.div_const 40320)).sub
        (h9.div_const 362880)).congr_deriv (by ring)
    exact (hQ.mul (Real.hasDerivAt_exp x)).congr_deriv (by dsimp [Q]; ring)
  have hg_anti : AntitoneOn g (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (Differentiable.continuous fun x => (hg_deriv x).differentiableAt).continuousOn
    · intro x hx
      exact (hg_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x).deriv]
      have hx0 : 0 ≤ x := hx.1.le
      have hpow : 0 ≤ x ^ 9 / 362880 := by positivity
      have hexp_pos : 0 ≤ Real.exp x := (Real.exp_pos _).le
      nlinarith
  have hle : g 1 ≤ g 0 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = 1 := by dsimp [g, Q]; norm_num
  have hg1 : g 1 = (16687 / 45360 : ℝ) * Real.exp 1 := by dsimp [g, Q]; norm_num
  rw [hg0, hg1] at hle
  linarith

/-- Strict margin `(7357 / 10000) < 2 / e` used by the `N ≤ 7` certificates. -/
theorem beta_lt_two_div_e : (7357 / 10000 : ℝ) < 2 / Real.exp 1 := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [lt_div_iff₀ he_pos]
  have he_le := exp_one_le_rat
  linarith

/-- Strict margin `(735 / 1000) < 2 / e`. -/
theorem beta735_lt_two_div_e : (735 / 1000 : ℝ) < 2 / Real.exp 1 := by
  linarith [beta_lt_two_div_e]

/-- Large-mass exclusion `√(bL2Sq 0 8 8) < 73 / 100 < 2 / e` at `t = 8`. -/
theorem sqrt_bL2Sq_eight_lt_two_div_e : Real.sqrt (bL2Sq 0 8 8) < 2 / Real.exp 1 := by
  have hsum :
      (∑ k ∈ Finset.range 9, (dPoly 0 k 8) ^ 2) = (51401061137 / 11025 : ℝ) := by
    have hd : ∀ k : ℕ, dPoly 0 k (8 : ℝ) = (pPolyRat k 8 : ℝ) := by
      intro k; simp [dPoly, pPolyRat_cast]
    simp_rw [hd]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [pPolyRat]
  have hb_eq : bL2Sq 0 8 8 = Real.exp (-16) * (51401061137 / 11025 : ℝ) := by
    unfold bL2Sq
    have hpull :
        (∑ k ∈ Finset.range 9, (Real.exp (-8) * dPoly 0 k 8) ^ 2) =
          (Real.exp (-8)) ^ 2 * ∑ k ∈ Finset.range 9, (dPoly 0 k 8) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, hsum, sq, ← Real.exp_add]
    norm_num
  have hexp16 : ((163 / 60 : ℝ) ^ 16) ≤ Real.exp 16 := by
    have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h16]
    exact pow_le_pow_left₀ (by norm_num) exp_one_ge_rat 16
  have hlt_sq : bL2Sq 0 8 8 < (73 / 100 : ℝ) ^ 2 := by
    rw [hb_eq, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos 16)]
    have hnum : (51401061137 / 11025 : ℝ) < (163 / 60 : ℝ) ^ 16 * (73 / 100 : ℝ) ^ 2 := by
      norm_num
    exact hnum.trans_le (mul_le_mul_of_nonneg_right hexp16 (by norm_num))
  have hsqrt_lt : Real.sqrt (bL2Sq 0 8 8) < 73 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 73 / 100)]
    exact Real.sqrt_lt_sqrt (by unfold bL2Sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hlt_sq
  linarith [beta735_lt_two_div_e]

/-! ## Scaling of `taylorCoeff` and the extremal function `extremalEight` (`F_8`) -/

lemma taylorCoeff_comp_mul
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {c : ℂ} (hc : ‖c‖ ≤ 1) (k : ℕ) :
    taylorCoeff (fun z => f (c * z)) k = c ^ k * taylorCoeff f k := by
  have hiter_diff : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball 0 1) := by
    intro m
    induction m with
    | zero => simpa using hf
    | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv Metric.isOpen_ball
  have hiter_eq : ∀ m : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv m (fun w : ℂ => f (c * w)) z = c ^ m * iteratedDeriv m f (c * z) := by
    intro m
    induction m with
    | zero => intro z _; simp
    | succ m ihm =>
      intro z hz
      have hcz : c * z ∈ Metric.ball (0 : ℂ) 1 := by
        have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have hnorm : ‖c * z‖ < 1 := by
          rw [norm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hc) hz_lt
        simpa [Metric.mem_ball, dist_zero_right] using hnorm
      have heq :
          iteratedDeriv m (fun w : ℂ => f (c * w)) =ᶠ[nhds z]
            fun w : ℂ => c ^ m * iteratedDeriv m f (c * w) :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) ihm
      rw [iteratedDeriv_succ, heq.deriv_eq]
      have houter :
          HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) (c * z)) (c * z) :=
        ((hiter_diff m).differentiableAt (Metric.isOpen_ball.mem_nhds hcz)).hasDerivAt
      have hinner : HasDerivAt (fun w : ℂ => c * w) c z :=
        ((hasDerivAt_id z).const_mul c).congr_deriv (mul_one c)
      have hcomp :
          HasDerivAt (fun w : ℂ => c ^ m * iteratedDeriv m f (c * w))
            (c ^ m * (deriv (iteratedDeriv m f) (c * z) * c)) z :=
        (houter.comp z hinner).const_mul (c ^ m)
      rw [hcomp.deriv, iteratedDeriv_succ, pow_succ]
      ring
  unfold taylorCoeff
  rw [hiter_eq k 0 (Metric.mem_ball_self zero_lt_one), mul_zero, mul_div_assoc]

/-- The eight-fold Krzyż extremal function `F_8(z) = exp(-(1 - z^8)/(1 + z^8))`. -/
noncomputable def extremalEight (z : ℂ) : ℂ :=
  Complex.exp (-((1 - z ^ 8) / (1 + z ^ 8)))

lemma differentiableOn_extremalEight :
    DifferentiableOn ℂ extremalEight (Metric.ball 0 1) := by
  unfold extremalEight
  refine DifferentiableOn.cexp (DifferentiableOn.neg ?_)
  refine ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.pow 8)).div
    ((differentiableOn_const (1 : ℂ)).add (differentiableOn_id.pow 8)) ?_
  intro z hz
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz8_lt : ‖-(z ^ 8)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz_lt (by decide)
  have h1 : 1 - (-(z ^ 8)) ≠ 0 := one_sub_ne_zero_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right]; exact hz8_lt)
  simpa [sub_neg_eq_add] using h1

lemma extremalEight_ne_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, extremalEight z ≠ 0 :=
  fun _ _ => Complex.exp_ne_zero _

lemma norm_extremalEight_le_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖extremalEight z‖ ≤ 1 := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let u : ℂ := -(z ^ 8)
  have hu_lt : ‖u‖ < 1 := by
    dsimp [u]; rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz_lt (by decide)
  have hden_ne : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right]; exact hu_lt)
  have hconj_ne : starRingEnd ℂ (1 - u) ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hmul : (1 - u) * starRingEnd ℂ (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (1 - u)
  have hre_nn : 0 ≤ ((1 + u) / (1 - u)).re := by
    have hdiv : (1 + u) / (1 - u) = ((1 + u) * starRingEnd ℂ (1 - u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hmul, mul_div_mul_right _ _ hconj_ne]
    rw [hdiv, Complex.div_ofReal_re]
    have hnum : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
      simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hnum]
    exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)
  have hrew : (1 - z ^ 8) / (1 + z ^ 8) = (1 + u) / (1 - u) := by
    dsimp [u]; ring_nf
  unfold extremalEight
  rw [hrew, Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_one_iff.mpr (by linarith)

lemma taylorCoeff_extremalEight_eight :
    taylorCoeff extremalEight 8 = ((2 / Real.exp 1 : ℝ) : ℂ) := by
  let P : ℂ → ℂ := fun z => Complex.exp (-1 : ℂ) * (1 + 2 * z ^ 8)
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 1) :=
    (differentiableOn_const _).mul
      ((differentiableOn_const (1 : ℂ)).add ((differentiableOn_id.pow 8).const_mul 2))
  -- Compare `extremalEight z = exp(-1) * exp(2 z^8 / (1 + z^8))` with `P z` via `O(‖z‖^{16})`!
  let w_fn : ℂ → ℂ := fun z => (2 * z ^ 8) / (1 + z ^ 8)
  have hw_diff : DifferentiableOn ℂ w_fn (Metric.ball 0 1) := by
    refine ((differentiableOn_id.pow 8).const_mul 2).div
      ((differentiableOn_const (1 : ℂ)).add (differentiableOn_id.pow 8)) ?_
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz8 : ‖-(z ^ 8)‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz_lt (by decide)
    have h1 := one_sub_ne_zero_of_mem_ball (by rw [Metric.mem_ball, dist_zero_right]; exact hz8)
    simpa [sub_neg_eq_add] using h1
  let rem_exp : ℂ → ℂ := fun u => Complex.exp u - (1 + u)
  have hrem_diff : DifferentiableOn ℂ rem_exp (Metric.ball 0 1) :=
    (Complex.differentiable_exp.differentiableOn).sub
      ((differentiableOn_const (1 : ℂ)).add differentiableOn_id)
  obtain ⟨C_e, hCe0, hCe⟩ := taylor_truncation_remainder_ball hrem_diff 1
  have hrem_tc0 : taylorCoeff rem_exp 0 = 0 := by
    rw [taylorCoeff_zero]; simp [rem_exp]
  have hrem_tc1 : taylorCoeff rem_exp 1 = 0 := by
    have hd : HasDerivAt rem_exp (Complex.exp 0 - 1) 0 := by
      dsimp [rem_exp]
      exact (Complex.hasDerivAt_exp 0).sub
        (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add (hasDerivAt_id 0)).congr_deriv (zero_add 1))
    have htc := taylorCoeff_deriv rem_exp 0
    simp only [zero_add, Nat.cast_one, one_mul] at htc
    rw [← htc, taylorCoeff_zero, hd.deriv, Complex.exp_zero, sub_self]
  have hdiff_tc0 : taylorCoeff (fun z => extremalEight z - P z) 8 = 0 := by
    refine taylorCoeff_eq_zero_of_norm_le_pow zero_lt_one
      (show DifferentiableOn ℂ (fun z => extremalEight z - P z) (Metric.ball 0 1) from
        differentiableOn_extremalEight.sub hP_diff)
      (m := 9) (C := 16 * C_e + 4) (δ := 1 / 4) (by positivity) (by norm_num) (by norm_num) ?_ (by decide)
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by linarith
    have hz8_le : ‖z‖ ^ 8 ≤ 1 / 2 := by
      have h1 : ‖z‖ ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ (norm_nonneg z) hz 8
      linarith [show (1 / 4 : ℝ) ^ 8 ≤ 1 / 2 by norm_num]
    have hden_ge : (1 / 2 : ℝ) ≤ ‖1 + z ^ 8‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(z ^ 8))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at htri
      linarith
    have hden_ne : 1 + z ^ 8 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hw_norm : ‖w_fn z‖ ≤ 4 * ‖z‖ ^ 8 := by
      dsimp [w_fn]
      rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
      have hdiv : (2 * ‖z‖ ^ 8) / ‖1 + z ^ 8‖ ≤ (2 * ‖z‖ ^ 8) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      linarith
    have hw_quarter : ‖w_fn z‖ ≤ 1 / 4 := by
      have h1 : ‖z‖ ^ 8 ≤ (1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ (norm_nonneg z) hz 8
      linarith [hw_norm, show 4 * (1 / 4 : ℝ) ^ 8 ≤ 1 / 4 by norm_num]
    have hrem_le : ‖rem_exp (w_fn z)‖ ≤ C_e * ‖w_fn z‖ ^ 2 := by
      have h := hCe (w_fn z) hw_quarter
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        hrem_tc0, hrem_tc1, zero_mul, add_zero, sub_zero] at h
      exact h
    have hexp_id : extremalEight z - P z =
        Complex.exp (-1 : ℂ) * (rem_exp (w_fn z) + (-2 * z ^ 16) / (1 + z ^ 8)) := by
      unfold extremalEight P
      dsimp [rem_exp, w_fn]
      have harg : -((1 - z ^ 8) / (1 + z ^ 8)) = (-1 : ℂ) + (2 * z ^ 8) / (1 + z ^ 8) := by
        field_simp [hden_ne]; ring
      rw [harg, Complex.exp_add]
      field_simp [hden_ne]
      ring
    have hz16_le : ‖z‖ ^ 16 ≤ ‖z‖ ^ 9 := by
      have hsub : ‖z‖ ^ 16 = ‖z‖ ^ 9 * ‖z‖ ^ 7 := by ring
      rw [hsub]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) 9) (pow_le_one₀ (norm_nonneg z) hz1)
    change ‖extremalEight z - P z‖ ≤ (16 * C_e + 4) * ‖z‖ ^ 9
    rw [hexp_id, norm_mul]
    have hexp1_le : ‖Complex.exp (-1 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Complex.one_re]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    have hpart2 : ‖(-2 * z ^ 16) / (1 + z ^ 8)‖ ≤ 4 * ‖z‖ ^ 9 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
      have hdiv : (2 * ‖z‖ ^ 16) / ‖1 + z ^ 8‖ ≤ (2 * ‖z‖ ^ 16) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      linarith
    have hpart1 : ‖rem_exp (w_fn z)‖ ≤ 16 * C_e * ‖z‖ ^ 9 := by
      have hw2 : ‖w_fn z‖ ^ 2 ≤ 16 * ‖z‖ ^ 16 := by
        have hsq := mul_self_le_mul_self (norm_nonneg _) hw_norm
        nlinarith
      calc
        ‖rem_exp (w_fn z)‖ ≤ C_e * ‖w_fn z‖ ^ 2 := hrem_le
        _ ≤ C_e * (16 * ‖z‖ ^ 16) := mul_le_mul_of_nonneg_left hw2 hCe0
        _ = 16 * C_e * ‖z‖ ^ 16 := by ring
        _ ≤ 16 * C_e * ‖z‖ ^ 9 := mul_le_mul_of_nonneg_left hz16_le (by positivity)
    calc
      ‖Complex.exp (-1 : ℂ)‖ * ‖rem_exp (w_fn z) + (-2 * z ^ 16) / (1 + z ^ 8)‖
          ≤ 1 * (‖rem_exp (w_fn z)‖ + ‖(-2 * z ^ 16) / (1 + z ^ 8)‖) :=
            mul_le_mul hexp1_le (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 16 * C_e * ‖z‖ ^ 9 + 4 * ‖z‖ ^ 9 := by linarith
      _ = (16 * C_e + 4) * ‖z‖ ^ 9 := by ring
  have hsub := taylorCoeff_sub_of_ball zero_lt_one differentiableOn_extremalEight hP_diff 8
  rw [hdiff_tc0] at hsub
  have htc_eq : taylorCoeff extremalEight 8 = taylorCoeff P 8 := sub_eq_zero.mp hsub.symm
  rw [htc_eq]
  -- Compute `taylorCoeff P 8 = 2 * exp(-1)`
  have hP_poly : P = fun z =>
      ∑ j ∈ Finset.range 9,
        (if j = 0 then Complex.exp (-1 : ℂ)
         else if j = 8 then 2 * Complex.exp (-1 : ℂ) else 0) * z ^ j := by
    funext z
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp [P]
    ring
  have htc_P : taylorCoeff P 8 = 2 * Complex.exp (-1 : ℂ) := by
    rw [hP_poly, taylorCoeff_poly_sum _ 8 8]
    norm_num
  rw [htc_P]
  have hexp_c : Complex.exp (-1 : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [hexp_c, Real.exp_neg]
  push_cast
  ring

/-! ## Compact 8-slot configuration space, global maximizer, and KKT variations -/

/-- Herglotz function associated with an 8-slot mass-atom pair `(lam, α)`. -/
noncomputable def herglotzSlot (lam : Fin 8 → ℝ) (α : Fin 8 → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin 8, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))

/-- Inner-type exponential `exp(-herglotzSlot lam α z)`. -/
noncomputable def innerSlot (lam : Fin 8 → ℝ) (α : Fin 8 → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-herglotzSlot lam α z)

/-- Unit-circle atom `α_j = exp(-i θ_j)` corresponding to `cfg.angle j` in `AtomicConfig`. -/
noncomputable def cfgAtom (cfg : AtomicConfig) (j : Fin cfg.N) : ℂ :=
  Complex.exp (-Complex.I * (cfg.angle j : ℂ))

lemma norm_cfgAtom (cfg : AtomicConfig) (j : Fin cfg.N) : ‖cfgAtom cfg j‖ = 1 := by
  unfold cfgAtom
  have h : -Complex.I * (cfg.angle j : ℂ) = ((-cfg.angle j : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma atomicHerglotz_eq_sum_cfgAtom (cfg : AtomicConfig) (z : ℂ) :
    atomicHerglotz cfg z =
      ∑ j : Fin cfg.N, (cfg.mass j : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)) := by
  unfold atomicHerglotz cfgAtom
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  let ζ : ℂ := Complex.exp (Complex.I * (cfg.angle j : ℂ))
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-Complex.I * (cfg.angle j : ℂ)) = ζ⁻¹ := by
    dsimp [ζ]; rw [← Complex.exp_neg]; congr 1; ring
  change (ζ + z) / (ζ - z) = (1 + Complex.exp (-Complex.I * (cfg.angle j : ℂ)) * z) /
    (1 - Complex.exp (-Complex.I * (cfg.angle j : ℂ)) * z)
  rw [hinv]
  have hnum : 1 + ζ⁻¹ * z = ζ⁻¹ * (ζ + z) := by field_simp [hζ_ne]
  have hden : 1 - ζ⁻¹ * z = ζ⁻¹ * (ζ - z) := by field_simp [hζ_ne]
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hζ_ne)]

lemma differentiableOn_atomicHerglotz_ball (cfg : AtomicConfig) :
    DifferentiableOn ℂ (atomicHerglotz cfg) (Metric.ball 0 1) := by
  have heq : atomicHerglotz cfg =
      fun z => ∑ j : Fin cfg.N, (cfg.mass j : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)) :=
    funext (atomicHerglotz_eq_sum_cfgAtom cfg)
  rw [heq]
  refine DifferentiableOn.fun_sum fun j _ => ?_
  refine (differentiableOn_const _).mul
    (((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const _).mul differentiableOn_id)).div
      ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const _).mul differentiableOn_id)) ?_)
  intro z hz
  apply one_sub_ne_zero_of_mem_ball
  rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_cfgAtom, one_mul]
  simpa [Metric.mem_ball, dist_zero_right] using hz

lemma atomicHerglotz_re_pos (cfg : AtomicConfig) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (atomicHerglotz cfg z).re := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [atomicHerglotz_eq_sum_cfgAtom, Complex.re_sum]
  have hne : (Finset.univ : Finset (Fin cfg.N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun j _ => ?_) hne
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine mul_pos (cfg.hmass j) ?_
  let u : ℂ := cfgAtom cfg j * z
  have hu_lt : ‖u‖ < 1 := by dsimp [u]; rw [norm_mul, norm_cfgAtom, one_mul]; exact hz_lt
  have hden_ne : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball (by
    rw [Metric.mem_ball, dist_zero_right]; exact hu_lt)
  have hconj_ne : starRingEnd ℂ (1 - u) ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hmul : (1 - u) * starRingEnd ℂ (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (1 - u)
  have hdiv : (1 + u) / (1 - u) = ((1 + u) * starRingEnd ℂ (1 - u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hmul, mul_div_mul_right _ _ hconj_ne]
  rw [show (1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z) = (1 + u) / (1 - u) from rfl,
    hdiv, Complex.div_ofReal_re]
  have hnum : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnum]
  exact div_pos (by nlinarith [norm_nonneg u]) (pow_pos (norm_pos_iff.mpr hden_ne) 2)

/-- The KKT polynomial `P(w) = a_8 + 2 ∑_{k=1}^8 a_{8-k} w^k` of a function `g`. -/
noncomputable def kktPoly (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  taylorCoeff g 8 + 2 * ∑ k ∈ Finset.Icc (1 : ℕ) 8, taylorCoeff g (8 - k) * w ^ k

lemma differentiableOn_innerSlot
    (lam : Fin 8 → ℝ) {α : Fin 8 → ℂ} (hα : ∀ j : Fin 8, ‖α j‖ = 1) :
    DifferentiableOn ℂ (innerSlot lam α) (Metric.ball 0 1) := by
  unfold innerSlot herglotzSlot
  refine DifferentiableOn.cexp (DifferentiableOn.neg ?_)
  refine DifferentiableOn.fun_sum fun j _ => ?_
  refine (differentiableOn_const _).mul
    (((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const _).mul differentiableOn_id)).div
      ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const _).mul differentiableOn_id)) ?_)
  intro z hz
  apply one_sub_ne_zero_of_mem_ball
  rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]
  simpa [Metric.mem_ball, dist_zero_right] using hz

/-- Compact 8-slot domain `K_8 = { (lam, α) ∈ [0, 8]^8 × 𝕋^8 | ∑_j lam_j ≤ 8 }`. -/
def slotCompactSet : Set ((Fin 8 → ℝ) × (Fin 8 → ℂ)) :=
  ((Set.pi Set.univ fun _ : Fin 8 => Set.Icc (0 : ℝ) 8) ×ˢ
    (Set.pi Set.univ fun _ : Fin 8 => Metric.sphere (0 : ℂ) 1)) ∩
    {p | (∑ j : Fin 8, p.1 j) ≤ 8}

lemma isCompact_slotCompactSet : IsCompact slotCompactSet := by
  unfold slotCompactSet
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin 8 => Set.Icc (0 : ℝ) 8) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsCompact (Set.pi Set.univ fun _ : Fin 8 => Metric.sphere (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_sphere (0 : ℂ) 1
  have hclosed : IsClosed {p : (Fin 8 → ℝ) × (Fin 8 → ℂ) | (∑ j : Fin 8, p.1 j) ≤ 8} :=
    isClosed_le (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst)
      continuous_const
  exact (h1.prod h2).inter_right hclosed

lemma continuousOn_taylorCoeff_innerSlot :
    ContinuousOn (fun p : (Fin 8 → ℝ) × (Fin 8 → ℂ) => taylorCoeff (innerSlot p.1 p.2) 8)
      slotCompactSet := by
  -- Use Cauchy's integral formula on the circle of radius `1 / 2` and uniform continuity on `slotCompactSet × [0, 2π]`!
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let Φ : ((Fin 8 → ℝ) × (Fin 8 → ℂ)) × ℝ → ℂ := fun q =>
    innerSlot q.1.1 q.1.2 (circlePt (1 / 2) q.2) *
      ((((1 / 2 : ℝ) : ℂ) ^ 8)⁻¹ * Complex.exp (-(8 : ℂ) * (q.2 : ℂ) * Complex.I))
  have hΦ_cont : ContinuousOn Φ (slotCompactSet ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hexp_w : Continuous (fun q : ((Fin 8 → ℝ) × (Fin 8 → ℂ)) × ℝ =>
        ((((1 / 2 : ℝ) : ℂ) ^ 8)⁻¹ * Complex.exp (-(8 : ℂ) * (q.2 : ℂ) * Complex.I))) := by
      fun_prop
    refine ContinuousOn.mul ?_ hexp_w.continuousOn
    unfold innerSlot herglotzSlot
    refine ContinuousOn.cexp (ContinuousOn.neg ?_)
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hlam_c : Continuous (fun q : ((Fin 8 → ℝ) × (Fin 8 → ℂ)) × ℝ => (q.1.1 j : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_fst.comp continuous_fst))
    have hα_c : Continuous (fun q : ((Fin 8 → ℝ) × (Fin 8 → ℂ)) × ℝ => q.1.2 j) :=
      (continuous_apply j).comp (continuous_snd.comp continuous_fst)
    have hz_c : Continuous (fun q : ((Fin 8 → ℝ) × (Fin 8 → ℂ)) × ℝ => circlePt (1 / 2) q.2) :=
      (continuous_circlePt (1 / 2)).comp continuous_snd
    refine hlam_c.continuousOn.mul ((continuousOn_const.add (hα_c.mul hz_c).continuousOn).div
      (continuousOn_const.sub (hα_c.mul hz_c).continuousOn) ?_)
    intro q hq
    have hα1 : ‖q.1.2 j‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hq.1.1.2 j (Set.mem_univ j)
    apply one_sub_ne_zero_of_mem_ball
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hα1, one_mul, norm_circlePt (by norm_num)]
    norm_num
  have hK : IsCompact (slotCompactSet ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    isCompact_slotCompactSet.prod isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous hΦ_cont
  have hrep : ∀ p ∈ slotCompactSet,
      taylorCoeff (innerSlot p.1 p.2) 8 =
        (1 / (2 * Real.pi : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ (p, θ) := by
    intro p hp
    have hα : ∀ j : Fin 8, ‖p.2 j‖ = 1 := fun j => by
      simpa [Metric.mem_sphere, dist_zero_right] using hp.1.2 j (Set.mem_univ j)
    exact taylorCoeff_eq_circle_integral_of_ball (differentiableOn_innerSlot p.1 hα)
      (by norm_num) (by norm_num) 8
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  refine ⟨δ, hδ_pos, fun p' hp' hdist => ?_⟩
  rw [dist_eq_norm, hrep p' hp', hrep p hp, ← mul_sub, norm_mul]
  have h1 : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg h2pi.le, one_div]
  rw [h1]
  have hi_p' : IntervalIntegrable (fun θ : ℝ => Φ (p', θ)) MeasureTheory.volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h2pi.le]
    exact hΦ_cont.comp (((continuous_const : Continuous (fun _ : ℝ => p')).prodMk continuous_id).continuousOn)
      (fun θ hθ => ⟨hp', hθ⟩)
  have hi_p : IntervalIntegrable (fun θ : ℝ => Φ (p, θ)) MeasureTheory.volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h2pi.le]
    exact hΦ_cont.comp (((continuous_const : Continuous (fun _ : ℝ => p)).prodMk continuous_id).continuousOn)
      (fun θ hθ => ⟨hp, hθ⟩)
  rw [← intervalIntegral.integral_sub hi_p' hi_p]
  have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖Φ (p', θ) - Φ (p, θ)‖ ≤ ε / 2 := by
    intro θ hθ
    rw [Set.uIoc_of_le h2pi.le] at hθ
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hθ.1.le, hθ.2⟩
    have hd : dist (p', θ) (p, θ) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    have hlt := hδ (p', θ) ⟨hp', hθ_mem⟩ (p, θ) ⟨hp, hθ_mem⟩ hd
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hint_le :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (Φ (p', θ) - Φ (p, θ))‖ ≤ (ε / 2) * (2 * Real.pi) := by
    simpa [Real.norm_of_nonneg h2pi.le] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hprod : (1 / (2 * Real.pi)) * (‖∫ θ in (0 : ℝ)..(2 * Real.pi), (Φ (p', θ) - Φ (p, θ))‖) ≤ ε / 2 := by
    calc
      (1 / (2 * Real.pi)) * (‖∫ θ in (0 : ℝ)..(2 * Real.pi), (Φ (p', θ) - Φ (p, θ))‖)
          ≤ (1 / (2 * Real.pi)) * ((ε / 2) * (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ε / 2 := by field_simp [h2pi.ne']
  linarith

/-- First-variation derivative `(d/ds)|_{s=0} taylorCoeff (g * exp(-s (1+wz)/(1-wz))) 8 = -kktPoly g w`. -/
lemma hasDerivAt_perturbation_eighth
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {w : ℂ} (hw : ‖w‖ = 1) :
    HasDerivAt
      (fun s : ℝ =>
        taylorCoeff (fun z => g z * Complex.exp (-(s : ℂ) * ((1 + w * z) / (1 - w * z)))) 8)
      (-kktPoly g w) 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let K : ℂ → ℂ := fun z => (1 + w * z) / (1 - w * z)
  have hK_diff : DifferentiableOn ℂ K (Metric.ball 0 1) := by
    refine ((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const w).mul differentiableOn_id)).div
      ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const w).mul differentiableOn_id)) ?_
    intro z hz
    apply one_sub_ne_zero_of_mem_ball
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hw, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  -- 1. Evaluate `taylorCoeff (g * K) 8 = kktPoly g w` by truncating `g` and `K` through degree 8!
  have htc_gK : taylorCoeff (fun z => g z * K z) 8 = kktPoly g w := by
    let Pg : ℂ → ℂ := fun z => ∑ j ∈ Finset.range 9, taylorCoeff g j * z ^ j
    let PK : ℂ → ℂ := fun z => 1 + 2 * ∑ k ∈ Finset.Icc (1 : ℕ) 8, (w * z) ^ k
    have hPg_diff : DifferentiableOn ℂ Pg (Metric.ball 0 2) := by
      refine DifferentiableOn.fun_sum fun j _ => ?_
      exact (differentiableOn_const _).mul (differentiableOn_id.pow j)
    have hPK_diff : DifferentiableOn ℂ PK (Metric.ball 0 2) := by
      refine (differentiableOn_const (1 : ℂ)).add ((differentiableOn_const (2 : ℂ)).mul ?_)
      refine DifferentiableOn.fun_sum fun k _ => ?_
      exact ((differentiableOn_const w).mul differentiableOn_id).pow k
    obtain ⟨Cg, hCg0, hCg⟩ := taylor_truncation_remainder_ball hg 8
    have hg_cb : ContinuousOn g (Metric.closedBall 0 (1 / 2)) :=
      hg.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
    obtain ⟨zg, _, hzg⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hg_cb)
    let Mg : ℝ := max 0 ‖g zg‖
    have hPK_cb : ContinuousOn PK (Metric.closedBall 0 (1 / 2)) :=
      (hPK_diff.mono (Metric.closedBall_subset_ball (by norm_num))).continuousOn
    obtain ⟨zK, _, hzK⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hPK_cb)
    let MPK : ℝ := max 0 ‖PK zK‖
    have hGK1 : DifferentiableOn ℂ (fun z => g z * K z) (Metric.ball 0 1) := hg.mul hK_diff
    have hGK2 : DifferentiableOn ℂ (fun z => Pg z * PK z) (Metric.ball 0 1) :=
      (hPg_diff.mul hPK_diff).mono (Metric.ball_subset_ball one_le_two)
    have hdiff0 : taylorCoeff (fun z => g z * K z - Pg z * PK z) 8 = 0 := by
      refine taylorCoeff_eq_zero_of_norm_le_pow zero_lt_one
        (show DifferentiableOn ℂ (fun z => g z * K z - Pg z * PK z) (Metric.ball 0 1) from hGK1.sub hGK2)
        (m := 9) (C := Mg * 4 + Cg * MPK) (δ := 1 / 4) (by positivity) (by norm_num) (by norm_num) ?_ (by decide)
      intro z hz
      have hz_half : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hden_ge : (1 / 2 : ℝ) ≤ ‖1 - w * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (w * z)
        rw [norm_one, norm_mul, hw, one_mul] at htri
        linarith
      have hden_ne : 1 - w * z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hK_rem : K z - PK z = (2 * (w * z) ^ 9) / (1 - w * z) := by
        dsimp [K, PK]
        have hIcc8 : (Finset.Icc (1 : ℕ) 8) = (Finset.range 8).map ⟨(· + 1), add_left_injective 1⟩ := by
          decide
        rw [hIcc8, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        field_simp [hden_ne]
        ring
      have hK_le : ‖K z - PK z‖ ≤ 4 * ‖z‖ ^ 9 := by
        rw [hK_rem, norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul, hw, one_mul]
        have hdiv : (2 * ‖z‖ ^ 9) / ‖1 - w * z‖ ≤ (2 * ‖z‖ ^ 9) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
        linarith
      have hg_le : ‖g z - Pg z‖ ≤ Cg * ‖z‖ ^ 9 := hCg z hz
      have hsplit : g z * K z - Pg z * PK z = g z * (K z - PK z) + (g z - Pg z) * PK z := by ring
      change ‖g z * K z - Pg z * PK z‖ ≤ (Mg * 4 + Cg * MPK) * ‖z‖ ^ 9
      rw [hsplit]
      calc
        ‖g z * (K z - PK z) + (g z - Pg z) * PK z‖
            ≤ ‖g z‖ * ‖K z - PK z‖ + ‖g z - Pg z‖ * ‖PK z‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ Mg * (4 * ‖z‖ ^ 9) + (Cg * ‖z‖ ^ 9) * MPK :=
              add_le_add
                (mul_le_mul (le_trans (hzg hz_half) (le_max_right 0 _)) hK_le (norm_nonneg _) (le_max_left 0 _))
                (mul_le_mul hg_le (le_trans (hzK hz_half) (le_max_right 0 _)) (norm_nonneg _) (by positivity))
        _ = (Mg * 4 + Cg * MPK) * ‖z‖ ^ 9 := by ring
    have hsub := taylorCoeff_sub_of_ball zero_lt_one hGK1 hGK2 8
    rw [hdiff0] at hsub
    rw [sub_eq_zero.mp hsub.symm]
    -- Compute `[z^8] (Pg z * PK z) = kktPoly g w` directly by `taylorCoeff_monomial`!
    have hprod_eq :
        (fun z : ℂ => Pg z * PK z) =
          fun z : ℂ =>
            (∑ j ∈ Finset.range 9, taylorCoeff g j * z ^ j) +
              ∑ k ∈ Finset.Icc (1 : ℕ) 8,
                ∑ j ∈ Finset.range 9, (2 * taylorCoeff g j * w ^ k) * z ^ (j + k) := by
      funext z
      dsimp [Pg, PK]
      rw [mul_add, mul_one]
      congr 1
      rw [← mul_assoc, Finset.mul_sum (Finset.Icc (1 : ℕ) 8)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm _ (2 : ℂ), Finset.mul_sum (Finset.range 9), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, pow_add]
      ring
    rw [hprod_eq]
    have hd1 : DifferentiableOn ℂ (fun z : ℂ => ∑ j ∈ Finset.range 9, taylorCoeff g j * z ^ j)
        (Metric.ball 0 2) := hPg_diff
    have hd2_term : ∀ k ∈ (Finset.Icc (1 : ℕ) 8),
        DifferentiableOn ℂ (fun z : ℂ => ∑ j ∈ Finset.range 9, (2 * taylorCoeff g j * w ^ k) * z ^ (j + k))
          (Metric.ball 0 2) := by
      intro k _
      refine DifferentiableOn.fun_sum fun j _ => ?_
      exact (differentiableOn_const _).mul (differentiableOn_id.pow (j + k))
    have hd2 : DifferentiableOn ℂ
        (fun z : ℂ => ∑ k ∈ Finset.Icc (1 : ℕ) 8,
          ∑ j ∈ Finset.range 9, (2 * taylorCoeff g j * w ^ k) * z ^ (j + k))
        (Metric.ball 0 2) :=
      DifferentiableOn.fun_sum hd2_term
    rw [taylorCoeff_add_of_ball zero_lt_two hd1 hd2 8,
      taylorCoeff_poly_sum (taylorCoeff g) 8 8, ite_eq_left_iff.mpr (fun h => (h le_rfl).elim),
      taylorCoeff_finset_sum_of_ball _ zero_lt_two hd2_term 8]
    unfold kktPoly
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk8 : k ≤ 8 := (Finset.mem_Icc.mp hk).2
    have hinner_d : ∀ j ∈ Finset.range 9,
        DifferentiableOn ℂ (fun z : ℂ => (2 * taylorCoeff g j * w ^ k) * z ^ (j + k)) (Metric.ball 0 2) :=
      fun j _ => (differentiableOn_const _).mul (differentiableOn_id.pow (j + k))
    rw [taylorCoeff_finset_sum_of_ball _ zero_lt_two hinner_d 8]
    have hsum_j :
        (∑ j ∈ Finset.range 9, taylorCoeff (fun z : ℂ => (2 * taylorCoeff g j * w ^ k) * z ^ (j + k)) 8) =
          ∑ j ∈ Finset.range 9, if j = 8 - k then 2 * taylorCoeff g j * w ^ k else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [taylorCoeff_const_mul_of_ball _ zero_lt_two
        (show DifferentiableOn ℂ (fun z : ℂ => z ^ (j + k)) (Metric.ball 0 2) from differentiableOn_id.pow (j + k)) 8,
        taylorCoeff_monomial (j + k) 8]
      have hiff : (j + k = 8) ↔ (j = 8 - k) := by omega
      by_cases hjk : j = 8 - k
      · have heq : j + k = 8 := hiff.mpr hjk
        simp only [heq, ↓reduceIte, mul_one]
        rw [hjk]
        simp
      · have hne : j + k ≠ 8 := mt hiff.mp hjk
        simp only [hne, hjk, ↓reduceIte, mul_zero]
    rw [hsum_j, Finset.sum_ite_eq' (Finset.range 9) (8 - k)]
    have hmem : 8 - k ∈ Finset.range 9 := Finset.mem_range.mpr (by omega)
    simp only [hmem, ↓reduceIte]
    ring
  -- 2. Prove `HasDerivAt` at `s = 0` via Cauchy circle integral on `C(0, 1 / 2)`!
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- On `|z| = 1 / 2`, `‖K z‖ ≤ 3` and `‖g z‖ ≤ Mg`.
  have hg_cb : ContinuousOn g (Metric.closedBall 0 (1 / 2)) :=
    hg.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨zg, _, hzg⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (continuous_norm.comp_continuousOn hg_cb)
  let Mg : ℝ := max 1 ‖g zg‖
  -- For `‖u‖ ≤ 3 * |s|` with `|s| ≤ 1 / 6`, `‖u‖ ≤ 1 / 2`, and `‖exp u - (1 + u)‖ ≤ ‖u‖^2`!
  -- Indeed, `Complex.norm_exp_sub_sum_le` or `taylor_truncation_remainder_ball` on `ball 0 2`!
  let rem2 : ℂ → ℂ := fun u => Complex.exp (2 * u) - (1 + 2 * u)
  have hrem2_d : DifferentiableOn ℂ rem2 (Metric.ball 0 1) :=
    (((differentiable_const (2 : ℂ)).mul differentiable_id).cexp.sub
      ((differentiable_const (1 : ℂ)).add ((differentiable_const (2 : ℂ)).mul differentiable_id))).differentiableOn
  obtain ⟨Ce2, hCe2_0, hCe2⟩ := taylor_truncation_remainder_ball hrem2_d 1
  have hr2_0 : taylorCoeff rem2 0 = 0 := by rw [taylorCoeff_zero]; simp [rem2]
  have hr2_1 : taylorCoeff rem2 1 = 0 := by
    have hd : HasDerivAt rem2 (Complex.exp 0 * 2 - 2) 0 := by
      dsimp [rem2]
      have h2u : HasDerivAt (fun u : ℂ => 2 * u) 2 0 :=
        ((hasDerivAt_id (0 : ℂ)).const_mul 2).congr_deriv (mul_one 2)
      exact (h2u.cexp.sub ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add h2u)).congr_deriv (by ring)
    have htc := taylorCoeff_deriv rem2 0
    simp only [zero_add, Nat.cast_one, one_mul] at htc
    rw [← htc, taylorCoeff_zero, hd.deriv, Complex.exp_zero, one_mul, sub_self]
  let B_const : ℝ := 256 * Mg * (Ce2 + 1) * 9
  have hB_pos : 0 < B_const := by
    dsimp [B_const]
    have hMg : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    positivity
  let δ : ℝ := min (1 / 6) (ε / B_const)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hB_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  have hs_sixth : |s| ≤ 1 / 6 := (hs.trans_le (min_le_left _ _)).le
  have hs_eps : |s| ≤ ε / B_const := (hs.trans_le (min_le_right _ _)).le
  -- Express `taylorCoeff (g * exp(-s K)) 8 - taylorCoeff g 8 - s * (-kktPoly g w)` as a single circle integral!
  have hgs_d : DifferentiableOn ℂ (fun z => g z * Complex.exp (-(s : ℂ) * K z)) (Metric.ball 0 1) :=
    hg.mul ((hK_diff.const_mul (-(s : ℂ))).cexp)
  have hlin_tc :
      taylorCoeff (fun z => g z * Complex.exp (-(s : ℂ) * K z)) 8 - taylorCoeff g 8 -
          (s : ℂ) * (-kktPoly g w) =
        taylorCoeff (fun z => g z * (Complex.exp (-(s : ℂ) * K z) - (1 - (s : ℂ) * K z))) 8 := by
    rw [← htc_gK]
    have hGK : DifferentiableOn ℂ (fun z => g z * K z) (Metric.ball 0 1) := hg.mul hK_diff
    have hd_sub1 : DifferentiableOn ℂ
        (fun z => g z * Complex.exp (-(s : ℂ) * K z) - g z) (Metric.ball 0 1) :=
      hgs_d.sub hg
    have hd_sK : DifferentiableOn ℂ (fun z => (s : ℂ) * (g z * K z)) (Metric.ball 0 1) :=
      (differentiableOn_const (s : ℂ)).mul hGK
    have h1 := taylorCoeff_sub_of_ball zero_lt_one hgs_d hg 8
    have h2 := taylorCoeff_add_of_ball zero_lt_one hd_sub1 hd_sK 8
    have h3 := taylorCoeff_const_mul_of_ball (s : ℂ) zero_lt_one hGK 8
    have hfun :
        (fun z => (g z * Complex.exp (-(s : ℂ) * K z) - g z) + (s : ℂ) * (g z * K z)) =
          fun z => g z * (Complex.exp (-(s : ℂ) * K z) - (1 - (s : ℂ) * K z)) := by
      funext z; ring
    rw [hfun] at h2
    rw [h2, h1, h3]
    ring
  change ‖taylorCoeff (fun z => g z * Complex.exp (-(s : ℂ) * K z)) 8 - taylorCoeff g 8 -
    s • (-kktPoly g w)‖ ≤ ε * ‖s‖
  rw [Complex.real_smul, hlin_tc]
  have hrem_z_d : DifferentiableOn ℂ
      (fun z => g z * (Complex.exp (-(s : ℂ) * K z) - (1 - (s : ℂ) * K z))) (Metric.ball 0 1) :=
    hg.mul (((hK_diff.const_mul (-(s : ℂ))).cexp).sub
      ((differentiableOn_const (1 : ℂ)).sub (hK_diff.const_mul (s : ℂ))))
  rw [taylorCoeff_eq_circle_integral_of_ball hrem_z_d (r := 1 / 2) (by norm_num) (by norm_num) 8,
    norm_mul]
  have h1 : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [one_div, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg h2pi.le, one_div]
  rw [h1]
  have hpt :
      ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖(g (circlePt (1 / 2) θ) *
            (Complex.exp (-(s : ℂ) * K (circlePt (1 / 2) θ)) -
              (1 - (s : ℂ) * K (circlePt (1 / 2) θ)))) *
          ((((1 / 2 : ℝ) : ℂ) ^ 8)⁻¹ * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))‖ ≤
          B_const * s ^ 2 := by
    intro θ _
    let z := circlePt (1 / 2) θ
    have hz_norm : ‖z‖ = 1 / 2 := norm_circlePt (by norm_num) θ
    have hz_half : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, hz_norm]
    have hKz_le : ‖K z‖ ≤ 3 := by
      dsimp [K]
      rw [norm_div]
      have hnum : ‖1 + w * z‖ ≤ 3 / 2 := by
        calc
          ‖1 + w * z‖ ≤ ‖(1 : ℂ)‖ + ‖w * z‖ := norm_add_le _ _
          _ = 3 / 2 := by rw [norm_one, norm_mul, hw, hz_norm]; norm_num
      have hden : (1 / 2 : ℝ) ≤ ‖1 - w * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (w * z)
        rw [norm_one, norm_mul, hw, hz_norm] at htri; linarith
      calc
        ‖1 + w * z‖ / ‖1 - w * z‖ ≤ (3 / 2) / (1 / 2) :=
          div_le_div₀ (by norm_num) hnum (by norm_num) hden
        _ = 3 := by norm_num
    let u : ℂ := (-(s : ℂ) * K z) / 2
    have hu_le : ‖u‖ ≤ (3 / 2) * |s| := by
      dsimp [u]
      rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      have := mul_le_mul_of_nonneg_left hKz_le (abs_nonneg s)
      linarith
    have hu_quarter : ‖u‖ ≤ 1 / 4 := by linarith
    have hrem2_le : ‖rem2 u‖ ≤ Ce2 * ‖u‖ ^ 2 := by
      have h := hCe2 u hu_quarter
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        hr2_0, hr2_1, zero_mul, add_zero, sub_zero] at h
      exact h
    have hrem_eq : Complex.exp (-(s : ℂ) * K z) - (1 - (s : ℂ) * K z) = rem2 u := by
      dsimp [rem2, u]
      have h2u : 2 * ((-(s : ℂ) * K z) / 2) = -(s : ℂ) * K z := by ring
      rw [h2u]
      congr 1
      ring
    have hexp_w_norm :
        ‖((((1 / 2 : ℝ) : ℂ) ^ 8)⁻¹ * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))‖ = 256 := by
      rw [norm_mul]
      have harg : -(8 : ℂ) * (θ : ℂ) * Complex.I = ((-8 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
    rw [norm_mul, norm_mul, hexp_w_norm, hrem_eq]
    have hg_le : ‖g z‖ ≤ Mg := le_trans (hzg hz_half) (le_max_right 1 _)
    have hu2_le : ‖u‖ ^ 2 ≤ 9 * s ^ 2 := by
      have hsq := mul_self_le_mul_self (norm_nonneg u) hu_le
      have habs2 : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
      nlinarith
    have hr_bound : ‖rem2 u‖ ≤ (Ce2 + 1) * 9 * s ^ 2 := by
      calc
        ‖rem2 u‖ ≤ Ce2 * ‖u‖ ^ 2 := hrem2_le
        _ ≤ (Ce2 + 1) * (9 * s ^ 2) :=
              mul_le_mul (by linarith) hu2_le (sq_nonneg _) (by positivity)
        _ = (Ce2 + 1) * 9 * s ^ 2 := by ring
    calc
      ‖g z‖ * ‖rem2 u‖ * 256
          ≤ Mg * ((Ce2 + 1) * 9 * s ^ 2) * 256 := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            exact mul_le_mul hg_le hr_bound (norm_nonneg _) (by positivity)
      _ = B_const * s ^ 2 := by dsimp [B_const]; ring
  have hint_le :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g (circlePt (1 / 2) θ) *
            (Complex.exp (-(s : ℂ) * K (circlePt (1 / 2) θ)) -
              (1 - (s : ℂ) * K (circlePt (1 / 2) θ)))) *
          ((((1 / 2 : ℝ) : ℂ) ^ 8)⁻¹ * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))‖ ≤
        (B_const * s ^ 2) * (2 * Real.pi) := by
    simpa [Real.norm_of_nonneg h2pi.le] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  calc
    (1 / (2 * Real.pi)) *
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            (g (circlePt (1 / 2) θ) *
              (Complex.exp (-(s : ℂ) * K (circlePt (1 / 2) θ)) -
                (1 - (s : ℂ) * K (circlePt (1 / 2) θ)))) *
            ((((1 / 2 : ℝ) : ℂ) ^ 8)⁻¹ * Complex.exp (-(8 : ℂ) * (θ : ℂ) * Complex.I))‖
        ≤ (1 / (2 * Real.pi)) * ((B_const * s ^ 2) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (B_const * |s|) * |s| := by
          have hs2 : s ^ 2 = |s| * |s| := by rw [← sq_abs, sq]
          rw [hs2]
          field_simp [h2pi.ne']
    _ ≤ ε * ‖s‖ := by
          rw [Real.norm_eq_abs]
          have hBs : B_const * |s| ≤ ε := by
            have := mul_le_mul_of_nonneg_left hs_eps hB_pos.le
            rwa [mul_div_cancel₀ _ hB_pos.ne'] at this
          exact mul_le_mul_of_nonneg_right hBs (abs_nonneg s)


private lemma hasDerivAt_re_of_complex {F : ℝ → ℂ} {L : ℂ} {x₀ : ℝ} (hF : HasDerivAt F L x₀) :
    HasDerivAt (fun s : ℝ => (F s).re) L.re x₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hF ⊢
  rw [Asymptotics.isLittleO_iff] at hF ⊢
  intro ε hε
  filter_upwards [hF hε] with h hh
  have hre : (F (x₀ + h)).re - (F x₀).re - h • L.re =
      (F (x₀ + h) - F x₀ - h • L).re := by
    simp [Complex.real_smul, smul_eq_mul]
  rw [hre, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans hh

/-- Coalesce any 8-slot `(lam, α) ∈ slotCompactSet` with positive total mass `0 < ∑_j lam_j` into an
`AtomicConfig` (`1 ≤ cfg.N ≤ 8`) having the exact same Herglotz function and total mass. -/
lemma exists_atomicConfig_of_slot
    (lam : Fin 8 → ℝ) (α : Fin 8 → ℂ)
    (hlam_nn : ∀ i : Fin 8, 0 ≤ lam i)
    (hα : ∀ i : Fin 8, ‖α i‖ = 1)
    (ht_pos : 0 < ∑ i : Fin 8, lam i) :
    ∃ cfg : AtomicConfig,
      cfg.N ≤ 8 ∧
      (∑ j : Fin cfg.N, cfg.mass j) = (∑ i : Fin 8, lam i) ∧
      ∀ z : ℂ, atomicHerglotz cfg z = herglotzSlot lam α z := by
  let posIdx : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => 0 < lam i)
  let angOf : Fin 8 → ℝ := fun i => Complex.arg (starRingEnd ℂ (α i))
  let S : Finset ℝ := posIdx.image angOf
  have hpos_ne : posIdx.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum0 : (∑ i : Fin 8, lam i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : ¬ (0 < lam i) := fun hi => by
        have : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      linarith [hlam_nn i]
    linarith
  have hS_ne : S.Nonempty := hpos_ne.image angOf
  let N : ℕ := S.card
  have hN_pos : 1 ≤ N := Finset.Nonempty.card_pos hS_ne
  have hN_le8 : N ≤ 8 :=
    (Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans (by simp))
  let emb : Fin N ↪o ℝ := S.orderEmbOfFin rfl
  let angle : Fin N → ℝ := fun j => emb j
  have hangle_strict : StrictMono angle := emb.strictMono
  have hangle_mem : ∀ j : Fin N, angle j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
  have hangle_bounds : ∀ j : Fin N, -Real.pi < angle j ∧ angle j ≤ Real.pi := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hangle_mem j)
    rw [← hi]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hangle_span : angle ⟨N - 1, by omega⟩ < angle ⟨0, by omega⟩ + 2 * Real.pi := by
    have h1 := (hangle_bounds ⟨N - 1, by omega⟩).2
    have h2 := (hangle_bounds ⟨0, by omega⟩).1
    linarith
  let fiber : Fin N → Finset (Fin 8) := fun j =>
    posIdx.filter (fun i => angOf i = angle j)
  let mass : Fin N → ℝ := fun j => ∑ i ∈ fiber j, lam i
  have hmass_pos : ∀ j : Fin N, 0 < mass j := by
    intro j
    obtain ⟨i, hi_pos, hi_eq⟩ := Finset.mem_image.mp (hangle_mem j)
    have hi_fib : i ∈ fiber j := Finset.mem_filter.mpr ⟨hi_pos, hi_eq⟩
    refine Finset.sum_pos' (fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2.le)
      ⟨i, hi_fib, (Finset.mem_filter.mp hi_pos).2⟩
  let cfg : AtomicConfig := {
    N := N
    hN := hN_pos
    mass := mass
    hmass := hmass_pos
    angle := angle
    hangle_strict := hangle_strict
    hangle_span := hangle_span
  }
  refine ⟨cfg, hN_le8, ?_, ?_⟩
  · -- Sum of masses over fibers equals `∑_i lam_i`!
    dsimp [cfg, mass, fiber]
    have hbij : (Finset.univ : Finset (Fin N)).biUnion fiber = posIdx := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
      constructor
      · rintro ⟨_, hi, _⟩; exact hi
      · intro hi
        have hmemS : angOf i ∈ S := Finset.mem_image_of_mem angOf hi
        -- `emb` is surjective onto `S`!
        have hrange : Set.range emb = (S : Set ℝ) := S.range_orderEmbOfFin rfl
        have : angOf i ∈ Set.range emb := by rw [hrange]; exact hmemS
        obtain ⟨j, hj⟩ := this
        exact ⟨j, hi, hj.symm⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N)) : Set (Fin N)) fiber := by
      intro j₁ _ j₂ _ hj_ne
      change Disjoint (fiber j₁) (fiber j₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have he1 := (Finset.mem_filter.mp hi₁).2
      have he2 := (Finset.mem_filter.mp hi₂).2
      exact hj_ne (emb.injective (he1.symm.trans he2))
    rw [← Finset.sum_biUnion hdisj, hbij]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not => ?_
    have hnot : ¬ (0 < lam i) := fun hpos => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    linarith [hlam_nn i]
  · intro z
    rw [atomicHerglotz_eq_sum_cfgAtom]
    have hbij : (Finset.univ : Finset (Fin N)).biUnion fiber = posIdx := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
      constructor
      · rintro ⟨_, hi, _⟩; exact hi
      · intro hi
        have hrange : Set.range emb = (S : Set ℝ) := S.range_orderEmbOfFin rfl
        have : angOf i ∈ Set.range emb := by rw [hrange]; exact Finset.mem_image_of_mem angOf hi
        obtain ⟨j, hj⟩ := this
        exact ⟨j, hi, hj.symm⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N)) : Set (Fin N)) fiber := by
      intro j₁ _ j₂ _ hj_ne
      change Disjoint (fiber j₁) (fiber j₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact hj_ne (emb.injective ((Finset.mem_filter.mp hi₁).2.symm.trans (Finset.mem_filter.mp hi₂).2))
    have hterm_eq :
        ∀ j : Fin N,
          ((∑ i ∈ fiber j, lam i : ℝ) : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)) =
            ∑ i ∈ fiber j, (lam i : ℂ) * ((1 + α i * z) / (1 - α i * z)) := by
      intro j
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hang_eq : angOf i = angle j := (Finset.mem_filter.mp hi).2
      have hatom_eq : cfgAtom cfg j = α i := by
        unfold cfgAtom
        change Complex.exp (-Complex.I * (angle j : ℂ)) = α i
        rw [← hang_eq]
        dsimp [angOf]
        have hexp_arg :
            Complex.exp ((Complex.arg (starRingEnd ℂ (α i)) : ℂ) * Complex.I) =
              starRingEnd ℂ (α i) := by
          have hn1 : (‖starRingEnd ℂ (α i)‖ : ℂ) = 1 := by
            rw [RCLike.norm_conj, hα i, Complex.ofReal_one]
          have h := Complex.norm_mul_exp_arg_mul_I (starRingEnd ℂ (α i))
          rwa [hn1, one_mul] at h
        have hconj_exp :
            Complex.exp (-Complex.I * (Complex.arg (starRingEnd ℂ (α i)) : ℂ)) =
              starRingEnd ℂ (Complex.exp ((Complex.arg (starRingEnd ℂ (α i)) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [hconj_exp, hexp_arg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hatom_eq]
    have hcfg_mass : ∀ j : Fin N, (cfg.mass j : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)) =
        ∑ i ∈ fiber j, (lam i : ℂ) * ((1 + α i * z) / (1 - α i * z)) := hterm_eq
    change (∑ j : Fin N, (cfg.mass j : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z))) =
      herglotzSlot lam α z
    simp_rw [hcfg_mass]
    rw [← Finset.sum_biUnion hdisj, hbij]
    unfold herglotzSlot
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not => ?_
    have hnot : ¬ (0 < lam i) := fun hpos => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    have h0 : lam i = 0 := by linarith [hlam_nn i]
    simp [h0]

/-- **Master Extremizer Existence and KKT First-Variation Theorem (`n = 8`)**:
either `KrzyzEighthCoefficientConjecture` already holds, or there exists an `AtomicConfig`
`cfg` with `1 ≤ cfg.N ≤ 8` and total mass `0 < t < 8` attaining the global supremum `M_8 > 2 / e`
with `taylorCoeff (atomicInner cfg) 8 = (M_8 : ℂ)` and satisfying the KKT boundary positivity
and complementary-slackness conditions. -/
def KrzyzEighthBoundProp : Prop :=
  ∀ (f : ℂ → ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
    (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
      ‖iteratedDeriv 8 f 0 / (Nat.factorial 8 : ℂ)‖ ≤ 2 / Real.exp 1

theorem exists_extremal_atomicConfig_or_proved :
    KrzyzEighthBoundProp ∨
      ∃ (cfg : AtomicConfig) (M₈ : ℝ),
        cfg.N ≤ 8 ∧
        2 / Real.exp 1 < M₈ ∧
        (∀ f : ℂ → ℂ,
          DifferentiableOn ℂ f (Metric.ball 0 1) →
          (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
          (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
            ‖taylorCoeff f 8‖ ≤ M₈) ∧
        (∑ j : Fin cfg.N, cfg.mass j) < 8 ∧
        taylorCoeff (atomicInner cfg) 8 = (M₈ : ℂ) ∧
        (∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (kktPoly (atomicInner cfg) w).re) ∧
        (∀ j : Fin cfg.N, (kktPoly (atomicInner cfg) (cfgAtom cfg j)).re = 0) := by
  have hslot_ne : slotCompactSet.Nonempty := by
    refine ⟨(fun _ => 0, fun _ => 1), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro _ _; simp
    · intro _ _; simp
    · simp
  have hnorm_cont : ContinuousOn
      (fun p : (Fin 8 → ℝ) × (Fin 8 → ℂ) => ‖taylorCoeff (innerSlot p.1 p.2) 8‖) slotCompactSet :=
    continuous_norm.comp_continuousOn continuousOn_taylorCoeff_innerSlot
  obtain ⟨p_max, hp_max_mem, hp_max⟩ :=
    isCompact_slotCompactSet.exists_isMaxOn hslot_ne hnorm_cont
  let M_slot : ℝ := ‖taylorCoeff (innerSlot p_max.1 p_max.2) 8‖
  -- Every `AtomicConfig` with `N ≤ 8` has `‖taylorCoeff (atomicInner cfg) 8‖ ≤ max (2 / e) M_slot`!
  have hatom_bound : ∀ cfg : AtomicConfig, cfg.N ≤ 8 →
      ‖taylorCoeff (atomicInner cfg) 8‖ ≤ max (2 / Real.exp 1) M_slot := by
    intro cfg hN_le
    let t : ℝ := ∑ j : Fin cfg.N, cfg.mass j
    have ht_pos : 0 < t := Finset.sum_pos (fun j _ => cfg.hmass j)
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one cfg.hN⟩, Finset.mem_univ _⟩
    by_cases ht8 : 8 ≤ t
    · have hp0 : atomicHerglotz cfg 0 = (t : ℂ) := by
        rw [atomicHerglotz_eq_sum_cfgAtom]
        simp [t, Complex.ofReal_sum]
      have hb := herglotz_exp_eighth_le_bL2 ht_pos
        (differentiableOn_atomicHerglotz_ball cfg) hp0 (atomicHerglotz_re_pos cfg)
      have hanti : bL2Sq 0 8 t ≤ bL2Sq 0 8 8 := bL2Sq_antitone 0 8 ht8
      have hlt : ‖taylorCoeff (atomicInner cfg) 8‖ < 2 / Real.exp 1 := by
        unfold atomicInner
        exact (hb.trans (Real.sqrt_le_sqrt hanti)).trans_lt sqrt_bL2Sq_eight_lt_two_div_e
      exact hlt.le.trans (le_max_left _ _)
    · push Not at ht8
      let lam_pad : Fin 8 → ℝ := fun i =>
        if h : i.1 < cfg.N then cfg.mass ⟨i.1, h⟩ else 0
      let α_pad : Fin 8 → ℂ := fun i =>
        if h : i.1 < cfg.N then cfgAtom cfg ⟨i.1, h⟩ else 1
      have hpad_mem : (lam_pad, α_pad) ∈ slotCompactSet := by
        have hsum_eq : (∑ i : Fin 8, lam_pad i) = t := by
          dsimp [lam_pad, t]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 8 => i.1 < cfg.N)]
          have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ i.1 < cfg.N),
              (if h : i.1 < cfg.N then cfg.mass ⟨i.1, h⟩ else 0)) = 0 :=
            Finset.sum_eq_zero fun i hi => by have hnot := (Finset.mem_filter.mp hi).2; simp [hnot]
          rw [h2, add_zero]
          refine Finset.sum_bij (fun (i : Fin 8) (hi : i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < cfg.N)) =>
            (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin cfg.N)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j _
            refine ⟨⟨j.1, lt_of_lt_of_le j.2 hN_le⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
          · intro i hi
            have hlt := (Finset.mem_filter.mp hi).2; simp [hlt]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i _
          dsimp [lam_pad]
          split_ifs with h
          · exact ⟨(cfg.hmass ⟨i.1, h⟩).le,
              (Finset.single_le_sum (fun k _ => (cfg.hmass k).le) (Finset.mem_univ ⟨i.1, h⟩)).trans ht8.le⟩
          · exact ⟨le_rfl, by norm_num⟩
        · intro i _
          rw [Metric.mem_sphere, dist_zero_right]
          dsimp [α_pad]
          split_ifs with h
          · exact norm_cfgAtom cfg ⟨i.1, h⟩
          · exact norm_one
        · change (∑ i : Fin 8, lam_pad i) ≤ 8; rw [hsum_eq]; exact ht8.le
      have hinner_eq : atomicInner cfg = innerSlot lam_pad α_pad := by
        funext z
        unfold atomicInner innerSlot
        congr 2
        rw [atomicHerglotz_eq_sum_cfgAtom]
        unfold herglotzSlot
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 8 => i.1 < cfg.N)]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => ¬ i.1 < cfg.N),
            (lam_pad i : ℂ) * ((1 + α_pad i * z) / (1 - α_pad i * z))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot := (Finset.mem_filter.mp hi).2
          simp [lam_pad, hnot]
        rw [h2, add_zero]
        refine Finset.sum_bij (fun (i : Fin 8) (hi : i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < cfg.N)) =>
          (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin cfg.N)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j _
          refine ⟨⟨j.1, lt_of_lt_of_le j.2 hN_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          simp [lam_pad, α_pad, hlt]
      rw [hinner_eq]
      exact (hp_max hpad_mem).trans (le_max_right _ _)
  -- Every bounded nonvanishing holomorphic `f : 𝔻 → ℂ` satisfies `‖taylorCoeff f 8‖ ≤ max (2 / e) M_slot`!
  have hall_bound : ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (Metric.ball 0 1) →
      (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
      (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
        ‖taylorCoeff f 8‖ ≤ max (2 / Real.exp 1) M_slot := by
    intro f hf_diff hf_nz hf_le
    have hC0 : 0 ≤ max (2 / Real.exp 1) M_slot := le_trans (by positivity) (le_max_left _ _)
    rcases exists_holomorphic_neg_log f hf_diff hf_nz hf_le with
        hconst | ⟨ζ, p, hζ_norm, hp_diff, hp_im0, hp_re, hrep⟩
    · unfold taylorCoeff; rw [hconst 8 (by decide), zero_div, norm_zero]; exact hC0
    · let r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
      have hr_pos : ∀ k : ℕ, 0 < r k := fun k => by
        dsimp [r]
        have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      have hr_lt : ∀ k : ℕ, r k < 1 := fun k => by
        dsimp [r]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
      have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds (1 : ℝ)) := by
        have hinv : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
          have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun k => by dsimp only [Function.comp_def]; push_cast; ring
        simpa [r] using tendsto_const_nhds.sub hinv
      have hbound_k : ∀ k : ℕ, (r k) ^ 8 * ‖taylorCoeff f 8‖ ≤ max (2 / Real.exp 1) M_slot := by
        intro k
        have hrc_le : ‖(r k : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le]; exact (hr_lt k).le
        have hscale := taylorCoeff_comp_mul hf_diff hrc_le 8
        have heq_ball : Set.EqOn (fun z : ℂ => f ((r k : ℂ) * z))
            (fun z : ℂ => ζ * Complex.exp (-p ((r k : ℂ) * z))) (Metric.ball 0 1) := by
          intro z hz
          have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
          exact hrep ((r k : ℂ) * z) (by
            rw [Metric.mem_ball, dist_zero_right, norm_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hrc_le) hz_lt)
        have htc_eq := taylorCoeff_eq_of_eqOn_ball heq_ball 8
        have hexp_d : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-p ((r k : ℂ) * z))) (Metric.ball 0 1) := by
          refine DifferentiableOn.cexp (DifferentiableOn.neg ?_)
          refine hp_diff.comp ((differentiable_const (r k : ℂ)).mul differentiable_id).differentiableOn ?_
          intro z hz
          have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
          rw [Metric.mem_ball, dist_zero_right, norm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) hrc_le) hz_lt
        rw [taylorCoeff_const_mul_of_ball ζ zero_lt_one hexp_d 8] at htc_eq
        have hnorm_eq :
            (r k) ^ 8 * ‖taylorCoeff f 8‖ =
              ‖taylorCoeff (fun z : ℂ => Complex.exp (-p ((r k : ℂ) * z))) 8‖ := by
          have h1 := congrArg norm (hscale.symm.trans htc_eq)
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le,
            hζ_norm, one_mul] at h1
          exact h1
        rw [hnorm_eq]
        rcases exists_atomic_dominating_coeff p hp_diff hp_im0 hp_re 8 (by decide) (r k) (hr_pos k) (hr_lt k)
          with hzero | ⟨cfg, hN_le, hdom⟩
        · unfold taylorCoeff; rw [hzero, zero_div, norm_zero]; exact hC0
        · exact hdom.trans (hatom_bound cfg hN_le)
      have hlim : Filter.Tendsto (fun k : ℕ => (r k) ^ 8 * ‖taylorCoeff f 8‖)
          Filter.atTop (nhds ‖taylorCoeff f 8‖) := by
        simpa using (hr_tendsto.pow 8).mul tendsto_const_nhds
      exact le_of_tendsto hlim (Filter.Eventually.of_forall hbound_k)
  -- Split on `M_slot ≤ 2 / Real.exp 1` vs `2 / Real.exp 1 < M_slot`!
  rcases le_or_gt M_slot (2 / Real.exp 1) with hle_two_e | hgt_two_e
  · left
    intro f hf_diff hf_nz hf_le
    have h := hall_bound f hf_diff hf_nz hf_le
    rw [max_eq_left hle_two_e] at h
    exact h
  · right
    have hmax_eq : max (2 / Real.exp 1) M_slot = M_slot := max_eq_right hgt_two_e.le
    have hall_M : ∀ f : ℂ → ℂ,
        DifferentiableOn ℂ f (Metric.ball 0 1) →
        (∀ z ∈ Metric.ball 0 1, f z ≠ 0) →
        (∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ 1) →
          ‖taylorCoeff f 8‖ ≤ M_slot := by
      intro f h1 h2 h3
      simpa [hmax_eq] using hall_bound f h1 h2 h3
    have hM_pos : 0 < M_slot := lt_trans (by positivity) hgt_two_e
    have hlam_nn : ∀ i : Fin 8, 0 ≤ p_max.1 i :=
      fun i => (hp_max_mem.1.1 i (Set.mem_univ i)).1
    have hα_unit : ∀ i : Fin 8, ‖p_max.2 i‖ = 1 := fun i => by
      simpa [Metric.mem_sphere, dist_zero_right] using hp_max_mem.1.2 i (Set.mem_univ i)
    have ht_pos : 0 < ∑ i : Fin 8, p_max.1 i := by
      by_contra hnot_pos
      have hsum0 : (∑ i : Fin 8, p_max.1 i) = 0 :=
        le_antisymm (not_lt.mp hnot_pos) (Finset.sum_nonneg fun i _ => hlam_nn i)
      have hall0 : ∀ i : Fin 8, p_max.1 i = 0 := fun i =>
        le_antisymm
          ((Finset.single_le_sum (fun k _ => hlam_nn k) (Finset.mem_univ i)).trans hsum0.le)
          (hlam_nn i)
      have hconst1 : innerSlot p_max.1 p_max.2 = fun _ => (1 : ℂ) := by
        funext z; unfold innerSlot herglotzSlot; simp [hall0]
      have htc0 : taylorCoeff (innerSlot p_max.1 p_max.2) 8 = 0 := by
        rw [hconst1]; unfold taylorCoeff; rw [iteratedDeriv_const]; simp
      have : M_slot = 0 := by dsimp [M_slot]; rw [htc0, norm_zero]
      linarith
    obtain ⟨cfg₀, hN_le8, hmass_eq, hH_eq⟩ :=
      exists_atomicConfig_of_slot p_max.1 p_max.2 hlam_nn hα_unit ht_pos
    have hinner0_eq : atomicInner cfg₀ = innerSlot p_max.1 p_max.2 := by
      funext z; unfold atomicInner innerSlot; rw [hH_eq z]
    have htc0_norm : ‖taylorCoeff (atomicInner cfg₀) 8‖ = M_slot := by
      rw [hinner0_eq]
    have ht_lt8 : (∑ j : Fin cfg₀.N, cfg₀.mass j) < 8 := by
      have hle8 : (∑ j : Fin cfg₀.N, cfg₀.mass j) ≤ 8 := by
        rw [hmass_eq]; exact hp_max_mem.2
      rcases lt_or_eq_of_le hle8 with hlt | heq8
      · exact hlt
      · have hp0 : atomicHerglotz cfg₀ 0 = ((8 : ℝ) : ℂ) := by
          rw [atomicHerglotz_eq_sum_cfgAtom]
          simp [← heq8, Complex.ofReal_sum]
        have hb := herglotz_exp_eighth_le_bL2 (t := 8) (by norm_num)
          (differentiableOn_atomicHerglotz_ball cfg₀) hp0 (atomicHerglotz_re_pos cfg₀)
        have hlt := hb.trans_lt sqrt_bL2Sq_eight_lt_two_div_e
        unfold atomicInner at htc0_norm
        linarith
    -- Rotate `cfg₀` by `φ = arg(taylorCoeff (atomicInner cfg₀) 8) / 8` so that `a_8 = (M_slot : ℂ)`!
    let a8_0 : ℂ := taylorCoeff (atomicInner cfg₀) 8
    let φ : ℝ := Complex.arg a8_0 / 8
    let cfg : AtomicConfig := {
      N := cfg₀.N
      hN := cfg₀.hN
      mass := cfg₀.mass
      hmass := cfg₀.hmass
      angle := fun j => cfg₀.angle j + φ
      hangle_strict := fun a b hab => by linarith [cfg₀.hangle_strict hab]
      hangle_span := by have := cfg₀.hangle_span; linarith
    }
    let c_rot : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
    have hc_norm : ‖c_rot‖ = 1 := by
      dsimp [c_rot]
      have h : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    have hinner_rot : ∀ z : ℂ, atomicInner cfg z = atomicInner cfg₀ (c_rot * z) := by
      intro z
      unfold atomicInner
      congr 2
      rw [atomicHerglotz_eq_sum_cfgAtom, atomicHerglotz_eq_sum_cfgAtom]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hat : cfgAtom cfg j = cfgAtom cfg₀ j * c_rot := by
        unfold cfgAtom
        dsimp [cfg, c_rot]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hat]
      dsimp [cfg]
      ring
    have hinner0_d : DifferentiableOn ℂ (atomicInner cfg₀) (Metric.ball 0 1) :=
      (differentiableOn_atomicHerglotz_ball cfg₀).neg.cexp
    have hinner_d : DifferentiableOn ℂ (atomicInner cfg) (Metric.ball 0 1) :=
      (differentiableOn_atomicHerglotz_ball cfg).neg.cexp
    have htc_cfg : taylorCoeff (atomicInner cfg) 8 = (M_slot : ℂ) := by
      have hfun_rot : atomicInner cfg = fun z => atomicInner cfg₀ (c_rot * z) := funext hinner_rot
      rw [hfun_rot, taylorCoeff_comp_mul hinner0_d hc_norm.le 8]
      have hc8 : c_rot ^ 8 = Complex.exp (-(Complex.arg a8_0 : ℂ) * Complex.I) := by
        dsimp [c_rot, φ]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have ha8_polar : a8_0 = (M_slot : ℂ) * Complex.exp ((Complex.arg a8_0 : ℂ) * Complex.I) := by
        have h := (Complex.norm_mul_exp_arg_mul_I a8_0).symm
        rwa [htc0_norm] at h
      change c_rot ^ 8 * a8_0 = (M_slot : ℂ)
      rw [hc8]
      nth_rw 2 [ha8_polar]
      calc
        Complex.exp (-(Complex.arg a8_0 : ℂ) * Complex.I) *
            ((M_slot : ℂ) * Complex.exp ((Complex.arg a8_0 : ℂ) * Complex.I))
            = (M_slot : ℂ) *
                (Complex.exp (-(Complex.arg a8_0 : ℂ) * Complex.I) *
                  Complex.exp ((Complex.arg a8_0 : ℂ) * Complex.I)) := by ring
        _ = (M_slot : ℂ) *
              Complex.exp (-(Complex.arg a8_0 : ℂ) * Complex.I +
                (Complex.arg a8_0 : ℂ) * Complex.I) := by rw [← Complex.exp_add]
        _ = (M_slot : ℂ) := by simp
    -- KKT variations on `atomicInner cfg`!
    have hkkt_nonneg : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ (kktPoly (atomicInner cfg) w).re := by
      intro w hw
      have hd_c := hasDerivAt_perturbation_eighth hinner_d hw
      have hd_re : HasDerivAt
          (fun s : ℝ =>
            (taylorCoeff (fun z => atomicInner cfg z *
              Complex.exp (-(s : ℂ) * ((1 + w * z) / (1 - w * z)))) 8).re)
          (-(kktPoly (atomicInner cfg) w).re) 0 := by
        simpa using hasDerivAt_re_of_complex hd_c
      -- For every `s > 0`, the perturbed function maps `𝔻 → 𝔻` without zeros, so its `.re ≤ M_slot`!
      have hle_pos : ∀ s : ℝ, 0 < s →
          (taylorCoeff (fun z => atomicInner cfg z *
            Complex.exp (-(s : ℂ) * ((1 + w * z) / (1 - w * z)))) 8).re ≤ M_slot := by
        intro s hs
        let fs : ℂ → ℂ := fun z =>
          atomicInner cfg z * Complex.exp (-(s : ℂ) * ((1 + w * z) / (1 - w * z)))
        have hK_d : DifferentiableOn ℂ (fun z => (1 + w * z) / (1 - w * z)) (Metric.ball 0 1) := by
          refine ((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const w).mul differentiableOn_id)).div
            ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const w).mul differentiableOn_id)) ?_
          intro z hz
          apply one_sub_ne_zero_of_mem_ball
          rw [Metric.mem_ball, dist_zero_right, norm_mul, hw, one_mul]
          simpa [Metric.mem_ball, dist_zero_right] using hz
        have hfs_d : DifferentiableOn ℂ fs (Metric.ball 0 1) :=
          hinner_d.mul ((hK_d.const_mul (-(s : ℂ))).cexp)
        have hfs_nz : ∀ z ∈ Metric.ball (0 : ℂ) 1, fs z ≠ 0 := fun z _ =>
          mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
        have hfs_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖fs z‖ ≤ 1 := by
          intro z hz
          have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
          dsimp [fs]; unfold atomicInner
          rw [← Complex.exp_add, Complex.norm_exp]
          have hH_pos := atomicHerglotz_re_pos cfg z hz
          let u : ℂ := w * z
          have hu_lt : ‖u‖ < 1 := by dsimp [u]; rw [norm_mul, hw, one_mul]; exact hz_lt
          have hden_ne : 1 - u ≠ 0 := one_sub_ne_zero_of_mem_ball (by
            rw [Metric.mem_ball, dist_zero_right]; exact hu_lt)
          have hconj_ne : starRingEnd ℂ (1 - u) ≠ 0 := by rwa [ne_eq, map_eq_zero]
          have hmul : (1 - u) * starRingEnd ℂ (1 - u) = ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
            simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (1 - u)
          have hdiv : (1 + u) / (1 - u) = ((1 + u) * starRingEnd ℂ (1 - u)) / ((‖1 - u‖ ^ 2 : ℝ) : ℂ) := by
            rw [← hmul, mul_div_mul_right _ _ hconj_ne]
          have hK_nn : 0 ≤ ((1 + w * z) / (1 - w * z)).re := by
            change 0 ≤ ((1 + u) / (1 - u)).re
            rw [hdiv, Complex.div_ofReal_re]
            have hnum : ((1 + u) * starRingEnd ℂ (1 - u)).re = 1 - ‖u‖ ^ 2 := by
              simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            rw [hnum]
            exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)
          have hre_neg : (-atomicHerglotz cfg z + -(s : ℂ) * ((1 + w * z) / (1 - w * z))).re ≤ 0 := by
            have hneg_s : (-(s : ℂ)) * ((1 + w * z) / (1 - w * z)) =
                -((s : ℂ) * ((1 + w * z) / (1 - w * z))) := by ring
            rw [hneg_s]
            simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            nlinarith
          exact Real.exp_le_one_iff.mpr hre_neg
        exact (Complex.re_le_norm _).trans (hall_M fs hfs_d hfs_nz hfs_le)
      -- Deduce `-(kktPoly (atomicInner cfg) w).re ≤ 0` from `HasDerivAt` at `0`!
      by_contra hlt_zero
      push Not at hlt_zero
      let c_pos : ℝ := -(kktPoly (atomicInner cfg) w).re
      have hc_pos : 0 < c_pos := by dsimp [c_pos]; linarith
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hd_re
      simp only [zero_add, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
        htc_cfg, Complex.ofReal_re, smul_eq_mul] at hd_re
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hd_re.def (half_pos hc_pos))
      let s₀ : ℝ := δ / 2
      have hs₀_pos : 0 < s₀ := half_pos hδ_pos
      have hs₀_dist : dist s₀ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]; dsimp [s₀]; linarith
      have hbound := hδ hs₀_dist
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs₀_pos] at hbound
      have h1 := (abs_le.mp hbound).1
      have h2 := hle_pos s₀ hs₀_pos
      dsimp [c_pos] at h1 hc_pos
      nlinarith
    have hkkt_zero : ∀ j : Fin cfg.N, (kktPoly (atomicInner cfg) (cfgAtom cfg j)).re = 0 := by
      intro j
      have hw : ‖cfgAtom cfg j‖ = 1 := norm_cfgAtom cfg j
      have hd_c := hasDerivAt_perturbation_eighth hinner_d hw
      have hd_re : HasDerivAt
          (fun s : ℝ =>
            (taylorCoeff (fun z => atomicInner cfg z *
              Complex.exp (-(s : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)))) 8).re)
          (-(kktPoly (atomicInner cfg) (cfgAtom cfg j)).re) 0 := by
        simpa using hasDerivAt_re_of_complex hd_c
      -- Local maximum on `(-cfg.mass j, cfg.mass j)`!
      have hloc_max : IsLocalMax
          (fun s : ℝ =>
            (taylorCoeff (fun z => atomicInner cfg z *
              Complex.exp (-(s : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)))) 8).re) 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (cfg.hmass j)] with s hs
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one,
          htc_cfg, Complex.ofReal_re]
        let cfg_s : AtomicConfig := {
          N := cfg.N
          hN := cfg.hN
          mass := fun k => if k = j then cfg.mass j + s else cfg.mass k
          hmass := fun k => by
            split_ifs with hkj
            · linarith [(abs_lt.mp hs).1]
            · exact cfg.hmass k
          angle := cfg.angle
          hangle_strict := cfg.hangle_strict
          hangle_span := cfg.hangle_span
        }
        have hfs_eq :
            (fun z => atomicInner cfg z *
              Complex.exp (-(s : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)))) =
              atomicInner cfg_s := by
          funext z
          unfold atomicInner
          rw [← Complex.exp_add]
          congr 1
          rw [atomicHerglotz_eq_sum_cfgAtom, atomicHerglotz_eq_sum_cfgAtom]
          have hat_eq : ∀ k : Fin cfg.N, cfgAtom cfg_s k = cfgAtom cfg k := fun _ => rfl
          simp_rw [hat_eq]
          dsimp [cfg_s]
          have hadd_s :
              (∑ k : Fin cfg.N, (cfg.mass k : ℂ) * ((1 + cfgAtom cfg k * z) / (1 - cfgAtom cfg k * z))) +
                (s : ℂ) * ((1 + cfgAtom cfg j * z) / (1 - cfgAtom cfg j * z)) =
              ∑ k : Fin cfg.N,
                (((if k = j then cfg.mass j + s else cfg.mass k : ℝ) : ℂ) *
                  ((1 + cfgAtom cfg k * z) / (1 - cfgAtom cfg k * z))) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [↓reduceIte, Complex.ofReal_add]
            have hrest :
                (∑ k ∈ Finset.univ.erase j,
                  (cfg.mass k : ℂ) * ((1 + cfgAtom cfg k * z) / (1 - cfgAtom cfg k * z))) =
                ∑ k ∈ Finset.univ.erase j,
                  (((if k = j then cfg.mass j + s else cfg.mass k : ℝ) : ℂ) *
                    ((1 + cfgAtom cfg k * z) / (1 - cfgAtom cfg k * z))) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              simp [Finset.ne_of_mem_erase hk]
            rw [← hrest]
            ring
          linear_combination -hadd_s
        rw [hfs_eq]
        have hcfg_s_le : ‖taylorCoeff (atomicInner cfg_s) 8‖ ≤ M_slot := by
          refine hall_M (atomicInner cfg_s)
            ((differentiableOn_atomicHerglotz_ball cfg_s).neg.cexp)
            (fun _ _ => Complex.exp_ne_zero _) ?_
          intro z hz
          unfold atomicInner
          rw [Complex.norm_exp, Complex.neg_re]
          exact Real.exp_le_one_iff.mpr (by linarith [atomicHerglotz_re_pos cfg_s z hz])
        exact (Complex.re_le_norm _).trans hcfg_s_le
      have hzero := hloc_max.hasDerivAt_eq_zero hd_re
      linarith
    exact ⟨cfg, M_slot, hN_le8, hgt_two_e, hall_M, ht_lt8, htc_cfg, hkkt_nonneg, hkkt_zero⟩

end TruthMines.KrzyzEighthExact
