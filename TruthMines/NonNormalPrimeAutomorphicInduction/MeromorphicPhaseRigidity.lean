/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Logic.Encodable.Basic
public import TruthMines.NonNormalPrimeAutomorphicInduction.LandauLogPoleBound

/-!
# Abstract Meromorphic Boundary-Phase Rigidity for Nonnegative Dirichlet Log-Series

This module proves the complete, self-contained abstract Step 5 rigidity theorem
(`meromorphic_nonneg_dirichlet_phase_rigidity` and its concrete Euler-factor corollary
`meromorphic_nonneg_dirichlet_eulerFactor_rigidity`) without assuming any boundary-phase
hypothesis on individual prime phases `Θ_{p_0}`:

Given a complex function `U : ℂ → ℂ` in meromorphic normal form (`MeromorphicNFOn`) on
`{s : ℂ | 1 / 2 - η < s.re}` (`η > 0`) that is analytic on `{s : ℂ | 1 / 2 < s.re}`, agrees on
`{s : ℂ | σ₁ < s.re}` (`σ₁ ≥ 1`) with `exp(∑'_{p, k} a(p, k) p^{-k s})` where `a(p, 0) = 0`,
`0 ≤ a(p, k) ≤ C₀ / k` (`k ≥ 1`), and `a(q, k) = 0` for `q ∈ S_bad`, and satisfies the
functional-equation critical-line conjugate-ratio law on `Re(s) = 1 / 2` up to bad-place
`S_bad`-supported trigonometric factors:

1. `summable_dirichlet_log_of_inv_k_bound` + `landau_nonneg_exp_dirichlet_halfPlane` extend the
   exponential Dirichlet representation `U(s) = exp(D(s))` to all of `{s : ℂ | 1 / 2 < s.re}`;
2. `meromorphic_criticalLine_bin_inv_bound` derives the critical-line unit-bin `ℓ²` bound
   `∑_{j : ℕ} b_j² < ∞` even in the presence of arbitrary critical-line poles;
3. Truncating at high bin cutoff `J₀`, applying `dyadic_dirichlet_tail_L2_bound` on
   `Re(s) = 1 / 2 + 1 / (m + 2)` (`m → ∞`), transferring to `Re(s) = 1 / 2` a.e. across the
   finite set of critical-line zeros/poles on `[T, 2T]` via `fatou_dyadic_L2_boundary_transfer`,
   and expanding the finite intermediate-prime torus phase product and `Θ_{p_0}` into uniformly
   convergent `C²` Fourier series on `AddCircle (1 : ℝ)` derives the hypothesis of
   `primePhaseSeries_all_coeffs_eq_zero` for every `p₀ ∉ S_bad`;
4. Consequently `a(p, k) = 0` for every `(p, k)` and `U(s) = 1` identically on
   `{s : ℂ | 1 / 2 - η < s.re}` (so all critical-line poles vanish retrospectively).
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Complex Filter MeasureTheory Set Topology AddCircle
open scoped BigOperators Classical

/-! ## Section 1: `C²` Periodic Unimodular Circle Maps & Multi-Prime Torus Product Approximation -/

/-- `‖exp(i x) - 1‖ ≤ |x|` for every `x : ℝ`. -/
theorem norm_exp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  let f : ℝ → ℂ := fun y => Complex.exp ((y : ℂ) * Complex.I)
  have hdf : ∀ y : ℝ, HasDerivAt f (Complex.exp ((y : ℂ) * Complex.I) * Complex.I) y := fun y => by
    have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) y :=
      Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    rw [one_mul] at hlin
    exact hlin.cexp
  have hbound := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (f := f) (C := 1)
    (fun y _ => (hdf y).differentiableAt)
    (fun y _ => by
      rw [(hdf y).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    convex_univ trivial trivial (x := 0) (y := x)
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hbound
  simpa [f, one_mul, Real.norm_eq_abs, abs_sub_comm] using hbound

/-- Structure bundling a `1`-periodic unimodular `C²` function `G : ℝ → ℂ`. -/
structure PeriodicUnimodularC2 (G : ℝ → ℂ) where
  G' : ℝ → ℂ
  G'' : ℝ → ℂ
  hper : Function.Periodic G 1
  hunit : ∀ x : ℝ, ‖G x‖ = 1
  hd1 : ∀ x : ℝ, HasDerivAt G (G' x) x
  hd2 : ∀ x : ℝ, HasDerivAt G' (G'' x) x
  hcont2 : Continuous G''

namespace PeriodicUnimodularC2

section CircleInstance

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

lemma continuous_G {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) : Continuous G :=
  continuous_iff_continuousAt.mpr fun x => (hG.hd1 x).continuousAt

lemma continuous_G' {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) : Continuous hG.G' :=
  continuous_iff_continuousAt.mpr fun x => (hG.hd2 x).continuousAt

lemma periodic_G' {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) : Function.Periodic hG.G' 1 := by
  intro x
  have hshift := HasDerivAt.scomp x (hG.hd1 (x + 1)) ((hasDerivAt_id x).add_const (1 : ℝ))
  rw [one_smul] at hshift
  have hsame : (G ∘ fun y : ℝ => id y + 1) = G := funext hG.hper
  rw [hsame] at hshift
  exact hshift.unique (hG.hd1 x)

/-- Lift `G` to `C(AddCircle (1 : ℝ), ℂ)`. -/
def toCircleMap {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) : C(AddCircle (1 : ℝ), ℂ) where
  toFun := hG.hper.lift
  continuous_toFun := by
    rw [continuous_coinduced_dom]
    exact hG.continuous_G

@[simp]
lemma toCircleMap_coe_apply {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) (x : ℝ) :
    hG.toCircleMap (x : AddCircle (1 : ℝ)) = G x :=
  Function.Periodic.lift_coe hG.hper x

lemma fourierCoeff_norm_le_one {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) (n : ℤ) :
    ‖fourierCoeff hG.toCircleMap n‖ ≤ 1 := by
  calc ‖fourierCoeff hG.toCircleMap n‖
      = ‖∫ y : AddCircle (1 : ℝ), fourier (-n) y • hG.toCircleMap y ∂haarAddCircle‖ := rfl
    _ ≤ ∫ y : AddCircle (1 : ℝ),
          ‖fourier (-n) y • hG.toCircleMap y‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
    _ = ∫ _ : AddCircle (1 : ℝ), (1 : ℝ) ∂haarAddCircle := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        induction y using QuotientAddGroup.induction_on with
        | H x =>
          dsimp only
          rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul,
            toCircleMap_coe_apply, hG.hunit x]
    _ = 1 := by simp

lemma fourierCoeff_eq_fourierCoeffOn {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) (n : ℤ) :
    fourierCoeff hG.toCircleMap n = fourierCoeffOn zero_lt_one G n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, fourierCoeffOn_eq_integral]
  simp only [sub_zero, zero_add]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [smul_eq_mul, smul_eq_mul, fourier_coe_apply, fourier_coe_apply, toCircleMap_coe_apply,
    sub_zero]

lemma summable_fourierCoeff {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) :
    Summable (fourierCoeff hG.toCircleMap) := by
  have hG_end : G 1 - G 0 = 0 := by
    have h10 : G 1 = G 0 := by simpa using hG.hper 0
    rw [h10, sub_self]
  have hG'_end : hG.G' 1 - hG.G' 0 = 0 := by
    have h10 : hG.G' 1 = hG.G' 0 := by simpa using hG.periodic_G' 0
    rw [h10, sub_self]
  let C : ℝ := (∫ x in (0 : ℝ)..1, ‖hG.G'' x‖) / (4 * Real.pi ^ 2)
  have hinv_sq : ∀ n : ℤ, n ≠ 0 →
      ‖fourierCoeff hG.toCircleMap n‖ ≤ C / (n : ℝ) ^ 2 := by
    intro n hn
    rw [hG.fourierCoeff_eq_fourierCoeffOn n]
    have hibp1 := fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun x _ => hG.hd1 x)
      (hG.continuous_G'.intervalIntegrable 0 1)
    have hibp2 := fourierCoeffOn_of_hasDerivAt zero_lt_one hn (fun x _ => hG.hd2 x)
      (hG.hcont2.intervalIntegrable 0 1)
    simp only [hG_end, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
      sub_zero, one_mul] at hibp1
    simp only [hG'_end, mul_zero, zero_sub, Complex.ofReal_one, Complex.ofReal_zero,
      sub_zero, one_mul] at hibp2
    rw [hibp1, hibp2]
    have hnorm_fc2 : ‖fourierCoeffOn zero_lt_one hG.G'' n‖ ≤ ∫ x in (0 : ℝ)..1, ‖hG.G'' x‖ := by
      rw [fourierCoeffOn_eq_integral]
      have h1 : (1 / ((1 : ℝ) - 0)) = 1 := by norm_num
      rw [h1, one_smul]
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one) ?_
      exact le_of_eq (intervalIntegral.integral_congr fun x _ => by
        rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul])
    have halg : (1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))) *
        (-(1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
          (-fourierCoeffOn zero_lt_one hG.G'' n))) =
        fourierCoeffOn zero_lt_one hG.G'' n /
          ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ 2) := by ring
    rw [halg, norm_div, norm_pow]
    have hden : ‖-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ ^ 2 =
        4 * Real.pi ^ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| := by
        simp [abs_of_pos Real.pi_pos, mul_left_comm, mul_comm]
      rw [h1]
      ring_nf
      rw [sq_abs]
    rw [hden]
    dsimp [C]
    rw [div_div]
    exact div_le_div_of_nonneg_right hnorm_fc2 (by positivity)
  have hmaj : Summable (fun n : ℤ => C * |(n : ℝ)| ^ (-2 : ℝ) + if n = 0 then (1 : ℝ) else 0) :=
    ((Real.summable_abs_int_rpow one_lt_two).mul_left C).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmaj)
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : C * |(0 : ℝ)| ^ (-2 : ℝ) = 0 := by norm_num
    simp only [Int.cast_zero, h0, zero_add, ↓reduceIte]
    exact hG.fourierCoeff_norm_le_one 0
  · simp only [hn, ↓reduceIte, add_zero]
    have hrpow : C * |(n : ℝ)| ^ (-2 : ℝ) = C / (n : ℝ) ^ 2 := by
      rw [Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
      norm_num [sq_abs]
    rw [hrpow]
    exact hinv_sq n hn

/-- Uniform Fourier partial-sum approximation on `ℝ` with Fourier coefficients of norm `≤ 1`. -/
lemma uniform_fourier_approx {G : ℝ → ℂ} (hG : PeriodicUnimodularC2 G) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset ℤ, ∀ x : ℝ,
      ‖G x - ∑ n ∈ B, fourierCoeff hG.toCircleMap n *
        Complex.exp (↑(2 * Real.pi * (n : ℝ) * x) * Complex.I)‖ ≤ ε := by
  have hsum_norm : Summable (fun n : ℤ => ‖fourierCoeff hG.toCircleMap n‖) :=
    hG.summable_fourierCoeff.norm
  have htend : Tendsto
      (fun B : Finset ℤ => ∑ n ∈ B, ‖fourierCoeff hG.toCircleMap n‖)
      atTop (𝓝 (∑' n : ℤ, ‖fourierCoeff hG.toCircleMap n‖)) := hsum_norm.hasSum
  rw [Metric.tendsto_nhds] at htend
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (htend ε hε)
  have hB_dist := hB B le_rfl
  rw [Real.dist_eq] at hB_dist
  have htail_le : (∑' n : ℤ, ‖fourierCoeff hG.toCircleMap n‖) -
      (∑ n ∈ B, ‖fourierCoeff hG.toCircleMap n‖) ≤ ε := by
    linarith [(abs_lt.mp hB_dist).1]
  refine ⟨B, fun x => ?_⟩
  have hpt := has_pointwise_sum_fourier_series_of_summable hG.summable_fourierCoeff
    (x : AddCircle (1 : ℝ))
  rw [toCircleMap_coe_apply] at hpt
  let term : ℤ → ℂ := fun n =>
    fourierCoeff hG.toCircleMap n * Complex.exp (↑(2 * Real.pi * (n : ℝ) * x) * Complex.I)
  have hpt_term : HasSum term (G x) := by
    have hfun_eq : (fun i : ℤ =>
        fourierCoeff hG.toCircleMap i • fourier i (x : AddCircle (1 : ℝ))) = term := by
      ext n
      rw [smul_eq_mul, fourier_coe_apply]
      dsimp [term]
      congr 2
      push_cast
      ring
    rwa [hfun_eq] at hpt
  have hterm_sum : Summable term := hpt_term.summable
  have hterm_norm : ∀ n : ℤ, ‖term n‖ = ‖fourierCoeff hG.toCircleMap n‖ := fun n => by
    dsimp [term]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hdiff_eq : G x - ∑ n ∈ B, term n = ∑' n : ℤ, if n ∈ B then 0 else term n := by
    have hsplit : ∀ n : ℤ, term n = (if n ∈ B then term n else 0) + (if n ∈ B then 0 else term n) :=
      fun n => by by_cases hn : n ∈ B <;> simp [hn]
    have hs1 : Summable (fun n : ℤ => if n ∈ B then term n else 0) :=
      summable_of_ne_finset_zero (s := B) fun n hn => by simp [hn]
    have hs2 : Summable (fun n : ℤ => if n ∈ B then 0 else term n) :=
      hsum_norm.of_norm_bounded fun n => by
        by_cases hn : n ∈ B <;> simp [hn, hterm_norm n]
    rw [← hpt_term.tsum_eq]
    conv_lhs => arg 1; arg 1; ext n; rw [hsplit n]
    rw [Summable.tsum_add hs1 hs2, tsum_eq_sum (s := B) (fun n hn => by simp [hn])]
    have hsum_eq : (∑ n ∈ B, if n ∈ B then term n else 0) = ∑ n ∈ B, term n :=
      Finset.sum_congr rfl fun n hn => by simp [hn]
    rw [hsum_eq, add_sub_cancel_left]
  have hnorm_tail_eq :
      (∑' n : ℤ, if n ∈ B then (0 : ℝ) else ‖fourierCoeff hG.toCircleMap n‖) =
        (∑' n : ℤ, ‖fourierCoeff hG.toCircleMap n‖) -
          ∑ n ∈ B, ‖fourierCoeff hG.toCircleMap n‖ := by
    have hsplit : ∀ n : ℤ, ‖fourierCoeff hG.toCircleMap n‖ =
        (if n ∈ B then ‖fourierCoeff hG.toCircleMap n‖ else 0) +
          (if n ∈ B then 0 else ‖fourierCoeff hG.toCircleMap n‖) :=
      fun n => by by_cases hn : n ∈ B <;> simp [hn]
    have hs1 : Summable (fun n : ℤ => if n ∈ B then ‖fourierCoeff hG.toCircleMap n‖ else 0) :=
      summable_of_ne_finset_zero (s := B) fun n hn => by simp [hn]
    have hs2 : Summable (fun n : ℤ => if n ∈ B then (0 : ℝ) else ‖fourierCoeff hG.toCircleMap n‖) :=
      Summable.of_nonneg_of_le (fun n => by by_cases hn : n ∈ B <;> simp [hn])
        (fun n => by by_cases hn : n ∈ B <;> simp [hn]) hsum_norm
    have htot : (∑' n : ℤ, ‖fourierCoeff hG.toCircleMap n‖) =
        (∑ n ∈ B, ‖fourierCoeff hG.toCircleMap n‖) +
          ∑' n : ℤ, if n ∈ B then (0 : ℝ) else ‖fourierCoeff hG.toCircleMap n‖ := by
      conv_lhs => arg 1; ext n; rw [hsplit n]
      rw [Summable.tsum_add hs1 hs2, tsum_eq_sum (s := B) (fun n hn => by simp [hn])]
      congr 1
      exact Finset.sum_congr rfl fun n hn => by simp [hn]
    linarith
  rw [hdiff_eq]
  have hs2_norm : Summable (fun n : ℤ =>
      if n ∈ B then (0 : ℝ) else ‖fourierCoeff hG.toCircleMap n‖) :=
    Summable.of_nonneg_of_le (fun n => by by_cases hn : n ∈ B <;> simp [hn])
      (fun n => by by_cases hn : n ∈ B <;> simp [hn]) hsum_norm
  calc ‖∑' n : ℤ, if n ∈ B then 0 else term n‖
      ≤ ∑' n : ℤ, ‖if n ∈ B then (0 : ℂ) else term n‖ :=
        norm_tsum_le_tsum_norm (hs2_norm.congr fun n => by
          by_cases hn : n ∈ B <;> simp [hn, hterm_norm n])
    _ = ∑' n : ℤ, if n ∈ B then (0 : ℝ) else ‖fourierCoeff hG.toCircleMap n‖ := by
        congr 1; ext n; by_cases hn : n ∈ B <;> simp [hn, hterm_norm n]
    _ = (∑' n : ℤ, ‖fourierCoeff hG.toCircleMap n‖) -
          ∑ n ∈ B, ‖fourierCoeff hG.toCircleMap n‖ := hnorm_tail_eq
    _ ≤ ε := htail_le

/-- Build `PeriodicUnimodularC2` from any `C²` `1`-periodic real phase `Θ : ℝ → ℝ`. -/
def ofRealPhase (Θ Θ' Θ'' : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hd1 : ∀ x : ℝ, HasDerivAt Θ (Θ' x) x) (hd2 : ∀ x : ℝ, HasDerivAt Θ' (Θ'' x) x)
    (hcont2 : Continuous Θ'') :
    PeriodicUnimodularC2 (fun x : ℝ => Complex.exp ((Θ x : ℂ) * Complex.I)) where
  G' := fun x => Complex.exp ((Θ x : ℂ) * Complex.I) * ((Θ' x : ℂ) * Complex.I)
  G'' := fun x =>
    (Complex.exp ((Θ x : ℂ) * Complex.I) * ((Θ' x : ℂ) * Complex.I)) * ((Θ' x : ℂ) * Complex.I) +
      Complex.exp ((Θ x : ℂ) * Complex.I) * ((Θ'' x : ℂ) * Complex.I)
  hper := fun x => by simp [hper x]
  hunit := fun x => Complex.norm_exp_ofReal_mul_I (Θ x)
  hd1 := fun x => ((hd1 x).ofReal_comp.mul_const Complex.I).cexp
  hd2 := fun x =>
    (((hd1 x).ofReal_comp.mul_const Complex.I).cexp).mul
      ((hd2 x).ofReal_comp.mul_const Complex.I)
  hcont2 := by
    have hcont0 : Continuous Θ := continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
    have hcont1 : Continuous Θ' := continuous_iff_continuousAt.mpr fun x => (hd2 x).continuousAt
    have hcF : Continuous (fun x : ℝ => Complex.exp ((Θ x : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hcont0).mul continuous_const)
    have hc1 : Continuous (fun x : ℝ => (Θ' x : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hcont1).mul continuous_const
    have hc2 : Continuous (fun x : ℝ => (Θ'' x : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hcont2).mul continuous_const
    exact ((hcF.mul hc1).mul hc1).add (hcF.mul hc2)

lemma ofRealPhase_toCircleMap_eq (Θ Θ' Θ'' : ℝ → ℝ) (hper : Function.Periodic Θ 1)
    (hd1 : ∀ x : ℝ, HasDerivAt Θ (Θ' x) x) (hd2 : ∀ x : ℝ, HasDerivAt Θ' (Θ'' x) x)
    (hcont2 : Continuous Θ'') :
    (ofRealPhase Θ Θ' Θ'' hper hd1 hd2 hcont2).toCircleMap =
      expPhaseMap Θ hper (continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt) := by
  ext y
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    rw [toCircleMap_coe_apply, expPhaseMap_coe_apply]

/-- Build `PeriodicUnimodularC2` for any non-tempered bad-place linear Euler factor
`(1 - conj(u) exp(-2π i f y)) / (1 - u exp(2π i f y))` (`‖u‖ ≠ 1`, `f : ℕ`). -/
def ofBadPlaceLinearFactor (f : ℕ) {u : ℂ} (hu : ‖u‖ ≠ 1) :
    PeriodicUnimodularC2 (fun y : ℝ =>
      (1 - starRingEnd ℂ u * Complex.exp (↑(-2 * Real.pi * (f : ℝ) * y) * Complex.I)) /
        (1 - u * Complex.exp (↑(2 * Real.pi * (f : ℝ) * y) * Complex.I))) := by
  let ω : ℝ := 2 * Real.pi * (f : ℝ)
  let N : ℝ → ℂ := fun y => 1 - starRingEnd ℂ u * Complex.exp (↑(-ω * y) * Complex.I)
  let D : ℝ → ℂ := fun y => 1 - u * Complex.exp (↑(ω * y) * Complex.I)
  let N' : ℝ → ℂ := fun y =>
    -(starRingEnd ℂ u * (Complex.exp (↑(-ω * y) * Complex.I) * (↑(-ω) * Complex.I)))
  let D' : ℝ → ℂ := fun y => -(u * (Complex.exp (↑(ω * y) * Complex.I) * (↑ω * Complex.I)))
  let N'' : ℝ → ℂ := fun y =>
    -(starRingEnd ℂ u *
      (Complex.exp (↑(-ω * y) * Complex.I) * (↑(-ω) * Complex.I) * (↑(-ω) * Complex.I)))
  let D'' : ℝ → ℂ := fun y =>
    -(u * (Complex.exp (↑(ω * y) * Complex.I) * (↑ω * Complex.I) * (↑ω * Complex.I)))
  have hD_ne : ∀ y : ℝ, D y ≠ 0 := fun y =>
    badPlace_one_sub_mul_ne_zero_of_norm_ne_one hu (Complex.norm_exp_ofReal_mul_I (ω * y))
  have hdN : ∀ y : ℝ, HasDerivAt N (N' y) y := fun y => by
    have hlin : HasDerivAt (fun x : ℝ => -ω * x) (-ω) y := by
      simpa using (hasDerivAt_id y).const_mul (-ω)
    have hexp := (hlin.ofReal_comp.mul_const Complex.I).cexp
    exact ((hasDerivAt_const y (1 : ℂ)).sub (hexp.const_mul (starRingEnd ℂ u))).congr_deriv
      (by dsimp [N']; ring)
  have hdD : ∀ y : ℝ, HasDerivAt D (D' y) y := fun y => by
    have hlin : HasDerivAt (fun x : ℝ => ω * x) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have hexp := (hlin.ofReal_comp.mul_const Complex.I).cexp
    exact ((hasDerivAt_const y (1 : ℂ)).sub (hexp.const_mul u)).congr_deriv
      (by dsimp [D']; ring)
  have hdN' : ∀ y : ℝ, HasDerivAt N' (N'' y) y := fun y => by
    have hlin : HasDerivAt (fun x : ℝ => -ω * x) (-ω) y := by
      simpa using (hasDerivAt_id y).const_mul (-ω)
    have hexp := (hlin.ofReal_comp.mul_const Complex.I).cexp
    exact ((hexp.mul_const (↑(-ω) * Complex.I)).const_mul (starRingEnd ℂ u)).neg
  have hdD' : ∀ y : ℝ, HasDerivAt D' (D'' y) y := fun y => by
    have hlin : HasDerivAt (fun x : ℝ => ω * x) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have hexp := (hlin.ofReal_comp.mul_const Complex.I).cexp
    exact ((hexp.mul_const (↑ω * Complex.I)).const_mul u).neg
  let Q1_num : ℝ → ℂ := fun y => N' y * D y - N y * D' y
  let Q1_den : ℝ → ℂ := fun y => D y ^ 2
  have hdQ1_num : ∀ y : ℝ,
      HasDerivAt Q1_num ((N'' y * D y + N' y * D' y) - (N' y * D' y + N y * D'' y)) y :=
    fun y => ((hdN' y).mul (hdD y)).sub ((hdN y).mul (hdD' y))
  have hdQ1_den : ∀ y : ℝ, HasDerivAt Q1_den (2 * D y * D' y) y := fun y => by
    have h1 : HasDerivAt (fun x : ℝ => D x * D x) (D' y * D y + D y * D' y) y :=
      (hdD y).mul (hdD y)
    have hfun : (fun x : ℝ => D x * D x) = Q1_den := by ext x; dsimp [Q1_den]; ring
    rw [hfun] at h1
    exact h1.congr_deriv (by ring)
  refine
    { G' := fun y => Q1_num y / Q1_den y
      G'' := fun y =>
        (((N'' y * D y + N' y * D' y) - (N' y * D' y + N y * D'' y)) * Q1_den y -
          Q1_num y * (2 * D y * D' y)) / (Q1_den y ^ 2)
      hper := fun y => by
        have he1 : Complex.exp (↑(-2 * Real.pi * (f : ℝ) * (y + 1)) * Complex.I) =
            Complex.exp (↑(-2 * Real.pi * (f : ℝ) * y) * Complex.I) := by
          have harg : ↑(-2 * Real.pi * (f : ℝ) * (y + 1)) * Complex.I =
              ↑(-2 * Real.pi * (f : ℝ) * y) * Complex.I +
                ((-f : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        have he2 : Complex.exp (↑(2 * Real.pi * (f : ℝ) * (y + 1)) * Complex.I) =
            Complex.exp (↑(2 * Real.pi * (f : ℝ) * y) * Complex.I) := by
          have harg : ↑(2 * Real.pi * (f : ℝ) * (y + 1)) * Complex.I =
              ↑(2 * Real.pi * (f : ℝ) * y) * Complex.I +
                ((f : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
            push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        simp only [he1, he2]
      hunit := fun y => by
        have hinv : Complex.exp (↑(-2 * Real.pi * (f : ℝ) * y) * Complex.I) =
            (Complex.exp (↑(2 * Real.pi * (f : ℝ) * y) * Complex.I))⁻¹ := by
          rw [← Complex.exp_neg]
          congr 1; push_cast; ring
        rw [hinv]
        exact badPlace_linear_factor_conj_ratio_norm
          (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (f : ℝ) * y)) (hD_ne y)
      hd1 := fun y => by
        have hq := (hdN y).div (hdD y) (hD_ne y)
        have hfun : (N / D) = fun x : ℝ =>
            (1 - starRingEnd ℂ u * Complex.exp (↑(-2 * Real.pi * (f : ℝ) * x) * Complex.I)) /
              (1 - u * Complex.exp (↑(2 * Real.pi * (f : ℝ) * x) * Complex.I)) := by
          ext x; dsimp [N, D, ω]; ring_nf
        rw [hfun] at hq
        exact hq
      hd2 := fun y => by
        have hq2 := (hdQ1_num y).div (hdQ1_den y) (pow_ne_zero 2 (hD_ne y))
        have hfun2 : (Q1_num / Q1_den) = fun x : ℝ => Q1_num x / Q1_den x := rfl
        rw [hfun2] at hq2
        exact hq2
      hcont2 := by
        have hcN : Continuous N := continuous_const.sub (continuous_const.mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)))
        have hcD : Continuous D := continuous_const.sub (continuous_const.mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)))
        have hcN' : Continuous N' := (continuous_const.mul
          ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)).mul continuous_const)).neg
        have hcD' : Continuous D' := (continuous_const.mul
          ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)).mul continuous_const)).neg
        have hcN'' : Continuous N'' := (continuous_const.mul
          (((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)).mul continuous_const).mul continuous_const)).neg
        have hcD'' : Continuous D'' := (continuous_const.mul
          (((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)).mul continuous_const).mul continuous_const)).neg
        have hcQ1_num : Continuous Q1_num := (hcN'.mul hcD).sub (hcN.mul hcD')
        have hcQ1_den : Continuous Q1_den := hcD.pow 2
        refine Continuous.div ?_ (hcQ1_den.pow 2) (fun y => pow_ne_zero 2 (pow_ne_zero 2 (hD_ne y)))
        exact (((hcN''.mul hcD).add (hcN'.mul hcD')).sub
          ((hcN'.mul hcD').add (hcN.mul hcD''))).mul hcQ1_den |>.sub
          (hcQ1_num.mul ((continuous_const.mul hcD).mul hcD')) }

end CircleInstance

end PeriodicUnimodularC2
namespace PeriodicUnimodularC2

/-- Constant `1` as a `PeriodicUnimodularC2` function. -/
def constOne : PeriodicUnimodularC2 (fun _ : ℝ => (1 : ℂ)) where
  G' := fun _ => 0
  G'' := fun _ => 0
  hper := fun _ => rfl
  hunit := fun _ => norm_one
  hd1 := fun x => hasDerivAt_const x (1 : ℂ)
  hd2 := fun x => hasDerivAt_const x (0 : ℂ)
  hcont2 := continuous_const

/-- Pointwise product of two `PeriodicUnimodularC2` functions. -/
def mul {G₁ G₂ : ℝ → ℂ} (h₁ : PeriodicUnimodularC2 G₁) (h₂ : PeriodicUnimodularC2 G₂) :
    PeriodicUnimodularC2 (fun x : ℝ => G₁ x * G₂ x) where
  G' := fun x => h₁.G' x * G₂ x + G₁ x * h₂.G' x
  G'' := fun x =>
    (h₁.G'' x * G₂ x + h₁.G' x * h₂.G' x) + (h₁.G' x * h₂.G' x + G₁ x * h₂.G'' x)
  hper := fun x => by simp [h₁.hper x, h₂.hper x]
  hunit := fun x => by rw [norm_mul, h₁.hunit x, h₂.hunit x, mul_one]
  hd1 := fun x => (h₁.hd1 x).mul (h₂.hd1 x)
  hd2 := fun x =>
    (((h₁.hd2 x).mul (h₂.hd1 x)).add ((h₁.hd1 x).mul (h₂.hd2 x)))
  hcont2 :=
    (((h₁.hcont2.mul h₂.continuous_G).add (h₁.continuous_G'.mul h₂.continuous_G')).add
      ((h₁.continuous_G'.mul h₂.continuous_G').add (h₁.continuous_G.mul h₂.hcont2)))

lemma finsetProd_nonempty {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, Nonempty (PeriodicUnimodularC2 (F i))) :
    Nonempty (PeriodicUnimodularC2 (fun x : ℝ => ∏ i ∈ s, F i x)) := by
  classical
  revert hF
  refine Finset.induction_on s (fun _ => ?_) (fun a s ha ih hF => ?_)
  · exact ⟨by simpa using constOne⟩
  · obtain ⟨ha1⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨hs1⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    exact ⟨by simpa only [Finset.prod_insert ha] using ha1.mul hs1⟩

/-- Pointwise `Finset.prod` of `PeriodicUnimodularC2` functions. -/
def finsetProd {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, PeriodicUnimodularC2 (F i)) :
    PeriodicUnimodularC2 (fun x : ℝ => ∏ i ∈ s, F i x) :=
  (finsetProd_nonempty s F (fun i hi => ⟨hF i hi⟩)).some

end PeriodicUnimodularC2

private def encodeInt (z : ℤ) : ℕ :=
  match z with
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

private def decodeInt (m : ℕ) : ℤ :=
  if m % 2 = 0 then Int.ofNat (m / 2) else Int.negSucc (m / 2)

private lemma decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  cases z with
  | ofNat n =>
    have hm : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    simp only [encodeInt, decodeInt, hm, ↓reduceIte, hd]
  | negSucc n =>
    have hm : ¬((2 * n + 1) % 2 = 0) := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    simp only [encodeInt, decodeInt, hm, ↓reduceIte, hd]

private def encodeIntNat (p : ℤ × ℕ) : ℕ :=
  Nat.pair (encodeInt p.1) p.2

private def decodeIntNat (c : ℕ) : ℤ × ℕ :=
  (decodeInt (Nat.unpair c).1, (Nat.unpair c).2)

private lemma decodeIntNat_encodeIntNat (p : ℤ × ℕ) :
    decodeIntNat (encodeIntNat p) = p := by
  rcases p with ⟨n, r⟩
  simp [encodeIntNat, decodeIntNat, Nat.unpair_pair, decodeInt_encodeInt]

private lemma encodeIntNat_injective : Function.Injective encodeIntNat :=
  Function.LeftInverse.injective decodeIntNat_encodeIntNat

/-- **Multi-Prime Unimodular Torus Product Approximation**:
For any finite prime set `S : Finset Nat.Primes`, family `G : Nat.Primes → ℝ → ℂ` with
`PeriodicUnimodularC2 (G q)` for each `q ∈ S`, and `ε > 0`, the product
`∏_{q ∈ S} G_q((log q / (2π)) t)` is uniformly approximated on all of `ℝ` within `ε` by a finite
trigonometric polynomial on `S` with distinct integer frequency vectors and all coefficients of
norm `≤ 1`. -/
theorem multiPrime_unimodular_product_approx
    (S : Finset Nat.Primes) (G : Nat.Primes → ℝ → ℂ)
    (hG : ∀ q ∈ S, PeriodicUnimodularC2 (G q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : Finset ℕ) (m : ℕ → Nat.Primes → ℤ)
      (_ : ∀ r1 ∈ R, ∀ r2 ∈ R, (∀ q ∈ S, m r1 q = m r2 q) → r1 = r2)
      (d : ℕ → ℂ) (_ : ∀ r_idx ∈ R, ‖d r_idx‖ ≤ 1),
      ∀ t : ℝ,
        ‖(∏ q ∈ S, G q ((Real.log (q : ℝ) / (2 * Real.pi)) * t)) -
          ∑ r_idx ∈ R, d r_idx *
            Complex.exp (↑((∑ q ∈ S, (m r_idx q : ℝ) * Real.log (q : ℝ)) * t) *
              Complex.I)‖ ≤ ε := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  revert hG ε
  refine Finset.induction_on S (fun _ ε hε => ?_) (fun q₀ S hq₀ ih hG ε hε => ?_)
  · refine ⟨{0}, (fun _ _ => 0), (fun r1 hr1 r2 hr2 _ => by
      rw [Finset.mem_singleton.mp hr1, Finset.mem_singleton.mp hr2]),
      (fun _ => 1), (fun _ _ => by simp), fun t => ?_⟩
    simp [hε.le]
  · have hGq₀ : PeriodicUnimodularC2 (G q₀) := hG q₀ (Finset.mem_insert_self q₀ S)
    have hGS : ∀ q ∈ S, PeriodicUnimodularC2 (G q) :=
      fun q hq => hG q (Finset.mem_insert_of_mem hq)
    obtain ⟨RS, mS, hdistS, dS, hdS, happS⟩ := ih hGS (half_pos hε)
    let MS : ℝ := (RS.card : ℝ) + 1
    have hMS_pos : 0 < MS := by dsimp [MS]; positivity
    obtain ⟨B₀, hB₀⟩ := hGq₀.uniform_fourier_approx (div_pos (half_pos hε) hMS_pos)
    let R : Finset ℕ := (B₀ ×ˢ RS).image encodeIntNat
    let m : ℕ → Nat.Primes → ℤ := fun c q =>
      if q = q₀ then (decodeIntNat c).1 else mS (decodeIntNat c).2 q
    let d : ℕ → ℂ := fun c =>
      fourierCoeff hGq₀.toCircleMap (decodeIntNat c).1 * dS (decodeIntNat c).2
    have hdist : ∀ r1 ∈ R, ∀ r2 ∈ R,
        (∀ q ∈ insert q₀ S, m r1 q = m r2 q) → r1 = r2 := by
      intro r1 hr1 r2 hr2 hmeq
      obtain ⟨⟨n1, s1⟩, hp1, rfl⟩ := Finset.mem_image.mp hr1
      obtain ⟨⟨n2, s2⟩, hp2, rfl⟩ := Finset.mem_image.mp hr2
      have h1S : s1 ∈ RS := (Finset.mem_product.mp hp1).2
      have h2S : s2 ∈ RS := (Finset.mem_product.mp hp2).2
      have hnq₀ := hmeq q₀ (Finset.mem_insert_self q₀ S)
      dsimp [m] at hnq₀
      simp only [decodeIntNat_encodeIntNat, ↓reduceIte] at hnq₀
      have hs_eq : s1 = s2 := by
        refine hdistS s1 h1S s2 h2S fun q hq => ?_
        have hqq₀ : q ≠ q₀ := fun h => hq₀ (h ▸ hq)
        have hmq := hmeq q (Finset.mem_insert_of_mem hq)
        dsimp [m] at hmq
        simp only [decodeIntNat_encodeIntNat, hqq₀, ↓reduceIte] at hmq
        exact hmq
      rw [hnq₀, hs_eq]
    have hd_norm : ∀ r_idx ∈ R, ‖d r_idx‖ ≤ 1 := by
      intro r_idx hr_idx
      obtain ⟨⟨n, s⟩, hp, rfl⟩ := Finset.mem_image.mp hr_idx
      dsimp [d]
      rw [decodeIntNat_encodeIntNat, norm_mul]
      calc ‖fourierCoeff hGq₀.toCircleMap n‖ * ‖dS s‖
          ≤ 1 * 1 := mul_le_mul (hGq₀.fourierCoeff_norm_le_one n)
              (hdS s (Finset.mem_product.mp hp).2) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨R, m, hdist, d, hd_norm, fun t => ?_⟩
    rw [Finset.prod_insert hq₀]
    let x₀ : ℝ := (Real.log (q₀ : ℝ) / (2 * Real.pi)) * t
    let prodS : ℂ := ∏ q ∈ S, G q ((Real.log (q : ℝ) / (2 * Real.pi)) * t)
    let PS : ℂ := ∑ s ∈ RS, dS s *
      Complex.exp (↑((∑ q ∈ S, (mS s q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)
    let P₀ : ℂ := ∑ n ∈ B₀, fourierCoeff hGq₀.toCircleMap n *
      Complex.exp (↑(2 * Real.pi * (n : ℝ) * x₀) * Complex.I)
    have hPS_norm : ‖PS‖ ≤ MS := by
      dsimp [PS, MS]
      calc ‖∑ s ∈ RS, dS s *
            Complex.exp (↑((∑ q ∈ S, (mS s q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖
          ≤ ∑ s ∈ RS, ‖dS s *
              Complex.exp (↑((∑ q ∈ S, (mS s q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _s ∈ RS, (1 : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hdS s hs
        _ = (RS.card : ℝ) := by simp
        _ ≤ (RS.card : ℝ) + 1 := by linarith
    have hprod_eq : P₀ * PS =
        ∑ r_idx ∈ R, d r_idx *
          Complex.exp (↑((∑ q ∈ insert q₀ S, (m r_idx q : ℝ) * Real.log (q : ℝ)) * t) *
            Complex.I) := by
      dsimp [R]
      rw [Finset.sum_image (fun p1 _ p2 _ h => encodeIntNat_injective h), Finset.sum_product]
      dsimp [P₀, PS]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp [d, m]
      rw [decodeIntNat_encodeIntNat, Finset.sum_insert hq₀]
      simp only [↓reduceIte]
      have hsumS' : ∑ q ∈ S, ((if q = q₀ then n else mS s q : ℤ) : ℝ) * Real.log (q : ℝ) =
          ∑ q ∈ S, (mS s q : ℝ) * Real.log (q : ℝ) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqq₀ : q ≠ q₀ := fun h => hq₀ (h ▸ hq)
        simp [hqq₀]
      rw [hsumS']
      have hx₀_arg : 2 * Real.pi * (n : ℝ) * x₀ = (n : ℝ) * Real.log (q₀ : ℝ) * t := by
        dsimp [x₀]
        field_simp [Real.pi_ne_zero]
      rw [hx₀_arg]
      calc (fourierCoeff hGq₀.toCircleMap n *
              Complex.exp (↑((n : ℝ) * Real.log (q₀ : ℝ) * t) * Complex.I)) *
            (dS s * Complex.exp (↑((∑ q ∈ S, (mS s q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I))
          = (fourierCoeff hGq₀.toCircleMap n * dS s) *
              (Complex.exp (↑((n : ℝ) * Real.log (q₀ : ℝ) * t) * Complex.I) *
                Complex.exp (↑((∑ q ∈ S, (mS s q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)) := by
              ring
        _ = (fourierCoeff hGq₀.toCircleMap n * dS s) *
              Complex.exp (↑(((n : ℝ) * Real.log (q₀ : ℝ) +
                ∑ q ∈ S, (mS s q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I) := by
              congr 1
              rw [← Complex.exp_add]
              congr 1
              push_cast
              ring
    rw [← hprod_eq]
    have hdecomp : G q₀ x₀ * prodS - P₀ * PS =
        G q₀ x₀ * (prodS - PS) + (G q₀ x₀ - P₀) * PS := by ring
    change ‖G q₀ x₀ * prodS - P₀ * PS‖ ≤ ε
    rw [hdecomp]
    calc ‖G q₀ x₀ * (prodS - PS) + (G q₀ x₀ - P₀) * PS‖
        ≤ ‖G q₀ x₀ * (prodS - PS)‖ + ‖(G q₀ x₀ - P₀) * PS‖ := norm_add_le _ _
      _ = ‖G q₀ x₀‖ * ‖prodS - PS‖ + ‖G q₀ x₀ - P₀‖ * ‖PS‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * (ε / 2) + ((ε / 2) / MS) * MS := by
          rw [hGq₀.hunit x₀]
          exact add_le_add
            (mul_le_mul_of_nonneg_left (happS t) zero_le_one)
            (mul_le_mul (hB₀ x₀) hPS_norm (norm_nonneg _) (by positivity))
      _ = ε := by field_simp [hMS_pos.ne']; ring

/-- Product of two trigonometric polynomials supported on disjoint finite prime sets `S₁` and `S₂`
with distinct exponent vectors and coefficient norms `≤ 1`. -/
theorem combine_disjoint_multiPrime_sums
    (S₁ S₂ : Finset Nat.Primes) (hdisj : Disjoint S₁ S₂)
    (R₁ : Finset ℕ) (m₁ : ℕ → Nat.Primes → ℤ)
    (hdist₁ : ∀ r1 ∈ R₁, ∀ r2 ∈ R₁, (∀ q ∈ S₁, m₁ r1 q = m₁ r2 q) → r1 = r2)
    (d₁ : ℕ → ℂ) (hd₁ : ∀ r ∈ R₁, ‖d₁ r‖ ≤ 1)
    (R₂ : Finset ℕ) (m₂ : ℕ → Nat.Primes → ℤ)
    (hdist₂ : ∀ r1 ∈ R₂, ∀ r2 ∈ R₂, (∀ q ∈ S₂, m₂ r1 q = m₂ r2 q) → r1 = r2)
    (d₂ : ℕ → ℂ) (hd₂ : ∀ r ∈ R₂, ‖d₂ r‖ ≤ 1) :
    ∃ (R : Finset ℕ) (m : ℕ → Nat.Primes → ℤ)
      (_ : ∀ r1 ∈ R, ∀ r2 ∈ R, (∀ q ∈ S₁ ∪ S₂, m r1 q = m r2 q) → r1 = r2)
      (d : ℕ → ℂ) (_ : ∀ r ∈ R, ‖d r‖ ≤ 1),
      ∀ t : ℝ,
        (∑ r1 ∈ R₁, d₁ r1 *
            Complex.exp (↑((∑ q ∈ S₁, (m₁ r1 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)) *
          (∑ r2 ∈ R₂, d₂ r2 *
            Complex.exp (↑((∑ q ∈ S₂, (m₂ r2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)) =
        ∑ r ∈ R, d r *
          Complex.exp (↑((∑ q ∈ S₁ ∪ S₂, (m r q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I) := by
  let R : Finset ℕ := (R₁ ×ˢ R₂).image (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
  let m : ℕ → Nat.Primes → ℤ := fun c q =>
    if q ∈ S₁ then m₁ (Nat.unpair c).1 q else m₂ (Nat.unpair c).2 q
  let d : ℕ → ℂ := fun c => d₁ (Nat.unpair c).1 * d₂ (Nat.unpair c).2
  have hpair_inj : Function.Injective (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    dsimp only at h
    have hu := congrArg Nat.unpair h
    simpa [Nat.unpair_pair] using hu
  refine ⟨R, m, ?_, d, ?_, fun t => ?_⟩
  · intro c1 hc1 c2 hc2 hmeq
    obtain ⟨⟨a1, b1⟩, hp1, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨⟨a2, b2⟩, hp2, rfl⟩ := Finset.mem_image.mp hc2
    have ha_eq : a1 = a2 := by
      refine hdist₁ a1 (Finset.mem_product.mp hp1).1 a2 (Finset.mem_product.mp hp2).1 fun q hq => ?_
      have hm := hmeq q (Finset.mem_union_left S₂ hq)
      dsimp [m] at hm
      simp only [Nat.unpair_pair, hq, ↓reduceIte] at hm
      exact hm
    have hb_eq : b1 = b2 := by
      refine hdist₂ b1 (Finset.mem_product.mp hp1).2 b2 (Finset.mem_product.mp hp2).2 fun q hq => ?_
      have hq_not1 : q ∉ S₁ := Finset.disjoint_right.mp hdisj hq
      have hm := hmeq q (Finset.mem_union_right S₁ hq)
      dsimp [m] at hm
      simp only [Nat.unpair_pair, hq_not1, ↓reduceIte] at hm
      exact hm
    rw [ha_eq, hb_eq]
  · intro c hc
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hc
    dsimp [d]
    rw [Nat.unpair_pair, norm_mul]
    calc ‖d₁ a‖ * ‖d₂ b‖
        ≤ 1 * 1 := mul_le_mul (hd₁ a (Finset.mem_product.mp hp).1)
            (hd₂ b (Finset.mem_product.mp hp).2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · dsimp [R]
    rw [Finset.sum_image (fun p1 _ p2 _ h => hpair_inj h), Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    dsimp [d, m]
    rw [Nat.unpair_pair, Finset.sum_union hdisj]
    have h1 : ∑ q ∈ S₁, ((if q ∈ S₁ then m₁ r1 q else m₂ r2 q : ℤ) : ℝ) * Real.log (q : ℝ) =
        ∑ q ∈ S₁, (m₁ r1 q : ℝ) * Real.log (q : ℝ) :=
      Finset.sum_congr rfl fun q hq => by simp [hq]
    have h2 : ∑ q ∈ S₂, ((if q ∈ S₁ then m₁ r1 q else m₂ r2 q : ℤ) : ℝ) * Real.log (q : ℝ) =
        ∑ q ∈ S₂, (m₂ r2 q : ℝ) * Real.log (q : ℝ) :=
      Finset.sum_congr rfl fun q hq => by simp [Finset.disjoint_right.mp hdisj hq]
    rw [h1, h2]
    calc (d₁ r1 * Complex.exp (↑((∑ q ∈ S₁, (m₁ r1 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)) *
          (d₂ r2 * Complex.exp (↑((∑ q ∈ S₂, (m₂ r2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I))
        = (d₁ r1 * d₂ r2) *
            (Complex.exp (↑((∑ q ∈ S₁, (m₁ r1 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I) *
              Complex.exp (↑((∑ q ∈ S₂, (m₂ r2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)) := by
            ring
      _ = (d₁ r1 * d₂ r2) *
            Complex.exp (↑(((∑ q ∈ S₁, (m₁ r1 q : ℝ) * Real.log (q : ℝ)) +
              (∑ q ∈ S₂, (m₂ r2 q : ℝ) * Real.log (q : ℝ))) * t) * Complex.I) := by
            congr 1
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring

/-! ## Section 2: Finite Low-Frequency Prime-Power Cutoff & Infinite Tail Dyadic `L²` Bound -/

/-- Finite set of all prime-power pairs `(p, k)` (`1 ≤ k ≤ N`, `2 ≤ p ≤ N`) up to
`N = ⌈exp(J₀)⌉₊ + 2`. -/
def lowPrimePows (J₀ : ℕ) : Finset (Nat.Primes × ℕ) :=
  let N : ℕ := Nat.ceil (Real.exp (J₀ : ℝ)) + 2
  ((Finset.Icc 2 N).subtype Nat.Prime) ×ˢ (Finset.Icc 1 N)

theorem primePowLog_ge_of_notMem_lowPrimePows (J₀ : ℕ) (pk : Nat.Primes × ℕ)
    (hk : pk.2 ≠ 0) (hnot : pk ∉ lowPrimePows J₀) :
    (J₀ : ℝ) ≤ primePowLog pk ∧ (J₀ : ℤ) ≤ Int.floor (primePowLog pk) := by
  let N : ℕ := Nat.ceil (Real.exp (J₀ : ℝ)) + 2
  have hk1 : 1 ≤ pk.2 := Nat.pos_of_ne_zero hk
  have hp2 : 2 ≤ (pk.1 : ℕ) := pk.1.2.two_le
  have hpow_gt : N < (pk.1 : ℕ) ^ pk.2 := by
    by_contra hle
    rw [not_lt] at hle
    apply hnot
    unfold lowPrimePows
    refine Finset.mem_product.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨hp2, ?_⟩),
      Finset.mem_Icc.mpr ⟨hk1, ?_⟩⟩
    · exact le_trans (Nat.le_self_pow hk (pk.1 : ℕ)) hle
    · have h1 : pk.2 < 2 ^ pk.2 := pk.2.lt_two_pow_self
      have h2 : 2 ^ pk.2 ≤ (pk.1 : ℕ) ^ pk.2 := Nat.pow_le_pow_left hp2 pk.2
      exact (lt_of_lt_of_le h1 h2).le.trans hle
  have hexp_le : Real.exp (J₀ : ℝ) ≤ ((pk.1 : ℕ) ^ pk.2 : ℝ) := by
    have h1 : Real.exp (J₀ : ℝ) ≤ (Nat.ceil (Real.exp (J₀ : ℝ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (J₀ : ℝ)) : ℝ) < ((pk.1 : ℕ) ^ pk.2 : ℝ) := by
      have hN : Nat.ceil (Real.exp (J₀ : ℝ)) < N := by dsimp [N]; omega
      exact_mod_cast lt_trans hN hpow_gt
    exact h1.trans h2.le
  have hlog_ge : (J₀ : ℝ) ≤ primePowLog pk := by
    have h1 := Real.log_le_log (Real.exp_pos (J₀ : ℝ)) hexp_le
    rw [Real.log_exp] at h1
    have h2 : Real.log (((pk.1 : ℕ) ^ pk.2 : ℕ) : ℝ) = primePowLog pk := by
      push_cast
      rw [Real.log_pow]
      rfl
    have h1' : (J₀ : ℝ) ≤ Real.log (((pk.1 : ℕ) ^ pk.2 : ℕ) : ℝ) := by
      push_cast; exact h1
    rwa [h2] at h1'
  refine ⟨hlog_ge, ?_⟩
  exact Int.le_floor.mpr (by exact_mod_cast hlog_ge)

private def exhaustPrimePows (M : ℕ) : Finset (Nat.Primes × ℕ) :=
  ((Finset.Icc 2 M).subtype Nat.Prime) ×ˢ (Finset.range M)

private lemma mem_exhaustPrimePows_of_gt (pk : Nat.Primes × ℕ) {M : ℕ}
    (hM : max (pk.1 : ℕ) pk.2 < M) :
    pk ∈ exhaustPrimePows M := by
  unfold exhaustPrimePows
  have hp_le : (pk.1 : ℕ) ≤ M := (le_max_left (pk.1 : ℕ) pk.2).trans hM.le
  have hk_lt : pk.2 < M := lt_of_le_of_lt (le_max_right (pk.1 : ℕ) pk.2) hM
  exact Finset.mem_product.mpr
    ⟨Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨pk.1.2.two_le, hp_le⟩),
      Finset.mem_range.mpr hk_lt⟩

/-- **Infinite High-Frequency Tail Dyadic `L²` Bound**:
For any nonnegative Dirichlet log-series `a : Nat.Primes → ℕ → ℝ` (`a p 0 = 0`, `a p k ≥ 0`)
summable on `Re(s) > 1 / 2` with `ℓ²` unit-bin sequence `b_j`, and any tail predicate
`isTail : Nat.Primes × ℕ → Prop` supported in `{pk | J₀ ≤ primePowLog pk}`, every vertical line
`Re(s) = 1 / 2 + σ` (`σ > 0`) and every `T ≥ 1` satisfy
`∫_{t ∈ (T, 2T]} (-2 Im D_tail(1/2 + σ + i t))² dt ≤ 960 * T * ∑'_{m : ℕ} b_{m + J₀}²`. -/
theorem infinite_tail_dyadic_im_L2_bound
    (a : Nat.Primes → ℕ → ℝ) (ha_zero : ∀ p, a p 0 = 0)
    (ha_nonneg : ∀ p k, 1 ≤ k → 0 ≤ a p k)
    (hsum_half : ∀ σ : ℝ, 1 / 2 < σ →
      Summable (fun pk : Nat.Primes × ℕ => a pk.1 pk.2 * Real.exp (-primePowLog pk * σ)))
    (hbin_l2 : Summable (fun j : ℕ =>
      (dirichletHalfLineBin (fun pk : Nat.Primes × ℕ => a pk.1 pk.2) primePowLog j) ^ 2))
    (J₀ : ℕ) (isTail : Nat.Primes × ℕ → Prop)
    (htail_ge : ∀ pk : Nat.Primes × ℕ, isTail pk → pk.2 ≠ 0 → (J₀ : ℝ) ≤ primePowLog pk)
    {σ T : ℝ} (hσ : 0 < σ) (hT : 1 ≤ T) :
    let b := dirichletHalfLineBin (fun pk : Nat.Primes × ℕ => a pk.1 pk.2) primePowLog
    let Ψ : ℝ → ℝ := fun t =>
      ∑' pk : Nat.Primes × ℕ,
        if isTail pk then
          -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σ)) *
            Real.sin (primePowLog pk * t)
        else 0
    Integrable (fun t => (Ψ t) ^ 2) (volume.restrict (Ioc T (2 * T))) ∧
      ∫ t in Ioc T (2 * T), (Ψ t) ^ 2 ≤
        960 * T * ∑' m : ℕ, (b (m + J₀)) ^ 2 := by
  intro b Ψ
  have ha_all_nn : ∀ pk : Nat.Primes × ℕ, 0 ≤ a pk.1 pk.2 := by
    intro ⟨p, k⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp [ha_zero p]
    · exact ha_nonneg p k (Nat.pos_of_ne_zero hk)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  let z : Nat.Primes × ℕ → ℂ := fun pk =>
    if isTail pk then
      ((a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σ)) : ℝ) : ℂ)
    else 0
  have hz_norm : ∀ pk : Nat.Primes × ℕ,
      ‖z pk‖ = if isTail pk then a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σ)) else 0 := by
    intro pk
    dsimp [z]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (ha_all_nn pk) (Real.exp_pos _).le)]
    · exact norm_zero
  have hz_sum : Summable (fun pk : Nat.Primes × ℕ => ‖z pk‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pk => ?_)
      (hsum_half (1 / 2 + σ) (by linarith))
    rw [hz_norm pk]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (ha_all_nn pk) (Real.exp_pos _).le
  let D_tail : ℝ → ℂ := fun t =>
    ∑' pk : Nat.Primes × ℕ, z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I)
  let S_approx : ℕ → ℝ → ℂ := fun M t =>
    ∑ pk ∈ exhaustPrimePows M, z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I)
  have htail_sq_sum : Summable (fun m : ℕ => (b (m + J₀)) ^ 2) :=
    (summable_nat_add_iff J₀).mpr hbin_l2
  let B_tail : ℝ := 240 * T * ∑' m : ℕ, (b (m + J₀)) ^ 2
  have hB_tail_nn : 0 ≤ B_tail := by
    dsimp [B_tail]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)
  have hS_cont : ∀ M : ℕ, Continuous (S_approx M) := fun M =>
    continuous_finsetSum _ fun pk _ =>
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))
  have hS_int : ∀ M : ℕ, Integrable (fun t => ‖S_approx M t‖ ^ 2)
      (volume.restrict (Ioc T (2 * T))) := fun M =>
    (((hS_cont M).norm).pow 2).integrableOn_Ioc
  have hS_bound : ∀ M : ℕ, ∫ t in Ioc T (2 * T), ‖S_approx M t‖ ^ 2 ≤ B_tail := by
    intro M
    let I : Finset (Nat.Primes × ℕ) :=
      (exhaustPrimePows M).filter (fun pk => isTail pk ∧ pk.2 ≠ 0)
    have hS_eq : ∀ t : ℝ, S_approx M t =
        ∑ pk ∈ I, z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I) := by
      intro t
      dsimp [S_approx, I]
      rw [← Finset.sum_filter_add_sum_filter_not (exhaustPrimePows M)
        (fun pk => isTail pk ∧ pk.2 ≠ 0)]
      have hzero_rest :
          ∑ pk ∈ (exhaustPrimePows M).filter (fun pk => ¬(isTail pk ∧ pk.2 ≠ 0)),
            z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I) = 0 := by
        refine Finset.sum_eq_zero fun pk hpk => ?_
        have hnot := (Finset.mem_filter.mp hpk).2
        dsimp [z]
        by_cases ht : isTail pk
        · have hk0 : pk.2 = 0 := by
            by_contra hne; exact hnot ⟨ht, hne⟩
          simp [ht, hk0, ha_zero pk.1]
        · simp [ht]
      rw [hzero_rest, add_zero]
    let J : Finset ℤ := I.image (fun pk => Int.floor (primePowLog pk))
    have hJ : ∀ pk ∈ I, Int.floor (primePowLog pk) ∈ J :=
      fun pk hpk => Finset.mem_image_of_mem _ hpk
    have hdyadic := dyadic_dirichlet_tail_L2_bound I z primePowLog J hJ hT
    have hint_eq : (∫ t in Ioc T (2 * T), ‖S_approx M t‖ ^ 2) =
        ∫ t in T..(2 * T),
          ‖∑ pk ∈ I, z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      rw [hS_eq t]
    have hbin_sum_le : ∑ j ∈ J, (dirichletBinNorm I z primePowLog j) ^ 2 ≤
        ∑' m : ℕ, (b (m + J₀)) ^ 2 := by
      have hJ_ge : ∀ j ∈ J, (J₀ : ℤ) ≤ j := by
        intro j hj
        obtain ⟨pk, hpk, rfl⟩ := Finset.mem_image.mp hj
        have hmem := (Finset.mem_filter.mp hpk).2
        exact Int.le_floor.mpr (by exact_mod_cast htail_ge pk hmem.1 hmem.2)
      let toShift : ℤ → ℕ := fun j => (j - (J₀ : ℤ)).toNat
      have htoShift_inj : Set.InjOn toShift J := by
        intro j1 hj1 j2 hj2 heq
        have h1 := hJ_ge j1 hj1
        have h2 := hJ_ge j2 hj2
        dsimp [toShift] at heq
        omega
      have hbin_le_b : ∀ j ∈ J, dirichletBinNorm I z primePowLog j ≤ b (toShift j + J₀) := by
        intro j hj
        have hj_ge := hJ_ge j hj
        have hnat_eq : ((toShift j + J₀ : ℕ) : ℝ) = (j : ℝ) := by
          have hz_eq : ((toShift j + J₀ : ℕ) : ℤ) = j := by dsimp [toShift]; omega
          exact_mod_cast hz_eq
        unfold dirichletBinNorm
        dsimp [b, dirichletHalfLineBin]
        have hf_nn : ∀ pk : Nat.Primes × ℕ,
            0 ≤ (if ((toShift j + J₀ : ℕ) : ℝ) ≤ primePowLog pk ∧
                primePowLog pk < ((toShift j + J₀ : ℕ) : ℝ) + 1
              then a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) else 0) := by
          intro pk
          split_ifs
          · exact mul_nonneg (ha_all_nn pk) (Real.exp_pos _).le
          · exact le_rfl
        have hf_sum : Summable (fun pk : Nat.Primes × ℕ =>
            if ((toShift j + J₀ : ℕ) : ℝ) ≤ primePowLog pk ∧
                primePowLog pk < ((toShift j + J₀ : ℕ) : ℝ) + 1
            then a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) else 0) := by
          have hfin_supp : ∀ pk ∉ lowPrimePows (toShift j + J₀ + 1),
              (if ((toShift j + J₀ : ℕ) : ℝ) ≤ primePowLog pk ∧
                  primePowLog pk < ((toShift j + J₀ : ℕ) : ℝ) + 1
                then a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) else 0) = 0 := by
            intro pk hnot
            by_cases hk0 : pk.2 = 0
            · simp [hk0, ha_zero pk.1]
            · have hge := (primePowLog_ge_of_notMem_lowPrimePows
                (toShift j + J₀ + 1) pk hk0 hnot).1
              have hnot_cond : ¬(((toShift j + J₀ : ℕ) : ℝ) ≤ primePowLog pk ∧
                  primePowLog pk < ((toShift j + J₀ : ℕ) : ℝ) + 1) := by
                rintro ⟨_, hlt⟩
                have hcast : ((toShift j + J₀ + 1 : ℕ) : ℝ) =
                    ((toShift j + J₀ : ℕ) : ℝ) + 1 := by push_cast; ring
                rw [hcast] at hge
                linarith
              rw [ite_eq_right_iff]
              intro hcond
              exact (hnot_cond hcond).elim
          exact summable_of_ne_finset_zero hfin_supp
        refine le_trans ?_ (hf_sum.sum_le_tsum (I.filter (fun pk => Int.floor (primePowLog pk) = j))
          (fun pk _ => hf_nn pk))
        refine Finset.sum_le_sum fun pk hpk => ?_
        have hfl : Int.floor (primePowLog pk) = j := (Finset.mem_filter.mp hpk).2
        have hlo : ((toShift j + J₀ : ℕ) : ℝ) ≤ primePowLog pk := by
          rw [hnat_eq]; exact hfl ▸ Int.floor_le (primePowLog pk)
        have hhi : primePowLog pk < ((toShift j + J₀ : ℕ) : ℝ) + 1 := by
          rw [hnat_eq]; exact hfl ▸ Int.lt_floor_add_one (primePowLog pk)
        simp only [hlo, hhi, and_self, ↓reduceIte, hz_norm pk]
        split_ifs
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (ha_all_nn pk)
          have hlam_nn := primePowLog_nonneg pk
          nlinarith
        · exact mul_nonneg (ha_all_nn pk) (Real.exp_pos _).le
      calc ∑ j ∈ J, (dirichletBinNorm I z primePowLog j) ^ 2
          ≤ ∑ j ∈ J, (b (toShift j + J₀)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hnn : 0 ≤ dirichletBinNorm I z primePowLog j :=
              Finset.sum_nonneg fun _ _ => norm_nonneg _
            exact pow_le_pow_left₀ hnn (hbin_le_b j hj) 2
        _ = ∑ m ∈ J.image toShift, (b (m + J₀)) ^ 2 :=
            (Finset.sum_image (f := fun m : ℕ => (b (m + J₀)) ^ 2) htoShift_inj).symm
        _ ≤ ∑' m : ℕ, (b (m + J₀)) ^ 2 :=
            htail_sq_sum.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    rw [hint_eq]
    have h1 : ∫ t in T..(2 * T),
        ‖∑ pk ∈ I, z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I)‖ ^ 2 ≤
        240 * T * ∑ j ∈ J, (dirichletBinNorm I z primePowLog j) ^ 2 := by
      have := (div_le_iff₀' hT_pos).mp (by simpa only [one_div_mul_eq_div] using hdyadic)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hbin_sum_le (by positivity))
  have hS_lim : ∀ t : ℝ, Tendsto (fun M : ℕ => S_approx M t) atTop (𝓝 (D_tail t)) := by
    intro t
    let g : Nat.Primes × ℕ → ℂ := fun pk =>
      z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I)
    have hg_norm : ∀ pk, ‖g pk‖ = ‖z pk‖ := fun pk => by
      dsimp [g]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have _hg_sum : Summable g := Summable.of_norm (hz_sum.congr fun pk => (hg_norm pk).symm)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htend_z : Tendsto (fun F : Finset (Nat.Primes × ℕ) => ∑ pk ∈ F, ‖z pk‖)
        atTop (𝓝 (∑' pk, ‖z pk‖)) := hz_sum.hasSum
    rw [Metric.tendsto_nhds] at htend_z
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp (htend_z ε hε)
    have hF_dist := hF F le_rfl
    rw [Real.dist_eq] at hF_dist
    have hF_tail : (∑' pk, ‖z pk‖) - (∑ pk ∈ F, ‖z pk‖) < ε := by
      linarith [(abs_lt.mp hF_dist).1]
    let M₀ : ℕ := F.sup (fun pk => max (pk.1 : ℕ) pk.2) + 1
    rw [Filter.eventually_atTop]
    refine ⟨M₀, fun M hM => ?_⟩
    have hF_sub : F ⊆ exhaustPrimePows M := by
      intro pk hpk
      refine mem_exhaustPrimePows_of_gt pk ?_
      have hle : max (pk.1 : ℕ) pk.2 ≤ F.sup (fun q => max (q.1 : ℕ) q.2) :=
        Finset.le_sup (f := fun q : Nat.Primes × ℕ => max (q.1 : ℕ) q.2) hpk
      omega
    rw [dist_eq_norm]
    have hdiff : S_approx M t - D_tail t =
        -(∑' pk : Nat.Primes × ℕ, if pk ∈ exhaustPrimePows M then 0 else g pk) := by
      dsimp [S_approx, D_tail]
      have hsp : ∀ pk, g pk =
          (if pk ∈ exhaustPrimePows M then g pk else 0) +
            (if pk ∈ exhaustPrimePows M then 0 else g pk) :=
        fun pk => by by_cases h : pk ∈ exhaustPrimePows M <;> simp [h]
      have hs1 : Summable (fun pk => if pk ∈ exhaustPrimePows M then g pk else 0) :=
        summable_of_ne_finset_zero (s := exhaustPrimePows M) fun pk h => by simp [h]
      have hs2 : Summable (fun pk => if pk ∈ exhaustPrimePows M then (0 : ℂ) else g pk) :=
        hz_sum.of_norm_bounded fun pk => by
          by_cases h : pk ∈ exhaustPrimePows M <;> simp [h, hg_norm pk]
      have htot : (∑' pk, g pk) =
          (∑ pk ∈ exhaustPrimePows M, g pk) +
            ∑' pk, if pk ∈ exhaustPrimePows M then 0 else g pk := by
        conv_lhs => arg 1; ext pk; rw [hsp pk]
        rw [Summable.tsum_add hs1 hs2,
          tsum_eq_sum (s := exhaustPrimePows M) (fun pk h => by simp [h])]
        congr 1
        exact Finset.sum_congr rfl fun pk h => by simp [h]
      dsimp [g] at htot ⊢
      rw [htot]
      ring
    rw [hdiff, norm_neg]
    have hs2_norm : Summable (fun pk =>
        if pk ∈ exhaustPrimePows M then (0 : ℝ) else ‖z pk‖) :=
      Summable.of_nonneg_of_le (fun pk => by by_cases h : pk ∈ exhaustPrimePows M <;> simp [h])
        (fun pk => by by_cases h : pk ∈ exhaustPrimePows M <;> simp [h]) hz_sum
    have hnorm_split :
        (∑' pk, if pk ∈ exhaustPrimePows M then (0 : ℝ) else ‖z pk‖) =
          (∑' pk, ‖z pk‖) - ∑ pk ∈ exhaustPrimePows M, ‖z pk‖ := by
      have hsp : ∀ pk, ‖z pk‖ =
          (if pk ∈ exhaustPrimePows M then ‖z pk‖ else 0) +
            (if pk ∈ exhaustPrimePows M then 0 else ‖z pk‖) :=
        fun pk => by by_cases h : pk ∈ exhaustPrimePows M <;> simp [h]
      have hs1 : Summable (fun pk => if pk ∈ exhaustPrimePows M then ‖z pk‖ else 0) :=
        summable_of_ne_finset_zero (s := exhaustPrimePows M) fun pk h => by simp [h]
      have htot : (∑' pk, ‖z pk‖) =
          (∑ pk ∈ exhaustPrimePows M, ‖z pk‖) +
            ∑' pk, if pk ∈ exhaustPrimePows M then (0 : ℝ) else ‖z pk‖ := by
        conv_lhs => arg 1; ext pk; rw [hsp pk]
        rw [Summable.tsum_add hs1 hs2_norm,
          tsum_eq_sum (s := exhaustPrimePows M) (fun pk h => by simp [h])]
        congr 1
        exact Finset.sum_congr rfl fun pk h => by simp [h]
      linarith
    have hsub_le : ∑ pk ∈ F, ‖z pk‖ ≤ ∑ pk ∈ exhaustPrimePows M, ‖z pk‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => norm_nonneg _)
    calc ‖∑' pk, if pk ∈ exhaustPrimePows M then 0 else g pk‖
        ≤ ∑' pk, ‖if pk ∈ exhaustPrimePows M then (0 : ℂ) else g pk‖ :=
          norm_tsum_le_tsum_norm (hs2_norm.congr fun pk => by
            by_cases h : pk ∈ exhaustPrimePows M <;> simp [h, hg_norm pk])
      _ = ∑' pk, if pk ∈ exhaustPrimePows M then (0 : ℝ) else ‖z pk‖ := by
          congr 1; ext pk; by_cases h : pk ∈ exhaustPrimePows M <;> simp [h, hg_norm pk]
      _ = (∑' pk, ‖z pk‖) - ∑ pk ∈ exhaustPrimePows M, ‖z pk‖ := hnorm_split
      _ ≤ (∑' pk, ‖z pk‖) - ∑ pk ∈ F, ‖z pk‖ := by linarith
      _ < ε := hF_tail
  obtain ⟨hD_int, hD_bound⟩ := fatou_dyadic_L2_boundary_transfer hB_tail_nn S_approx D_tail
    hS_int hS_bound (Eventually.of_forall hS_lim)
  have hΨ_eq : ∀ t : ℝ, Ψ t = 2 * (D_tail t).im := by
    intro t
    dsimp [Ψ, D_tail]
    have hsum_c : Summable (fun pk =>
        z pk * Complex.exp (↑(-primePowLog pk * t) * Complex.I)) :=
      Summable.of_norm (hz_sum.congr fun pk => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [Complex.im_tsum hsum_c, ← tsum_mul_left]
    congr 1
    ext pk
    dsimp [z]
    split_ifs with ht
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      have hsin_neg : Real.sin (-primePowLog pk * t) = -Real.sin (primePowLog pk * t) := by
        rw [show -primePowLog pk * t = -(primePowLog pk * t) by ring, Real.sin_neg]
      rw [hsin_neg]
      ring
    · simp
  have hΨ_meas : AEStronglyMeasurable (fun t => (Ψ t) ^ 2)
      (volume.restrict (Ioc T (2 * T))) := by
    have hD_meas : AEStronglyMeasurable D_tail (volume.restrict (Ioc T (2 * T))) :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun M => (hS_cont M).aestronglyMeasurable) (Eventually.of_forall hS_lim)
    have hΨ_m : AEStronglyMeasurable Ψ (volume.restrict (Ioc T (2 * T))) := by
      have : Ψ = fun t => 2 * (D_tail t).im := funext hΨ_eq
      rw [this]
      exact (Complex.continuous_im.comp_aestronglyMeasurable hD_meas).const_mul 2
    exact hΨ_m.pow 2
  have hΨ_le : ∀ t : ℝ, (Ψ t) ^ 2 ≤ 4 * ‖D_tail t‖ ^ 2 := by
    intro t
    rw [hΨ_eq t]
    have him : |(D_tail t).im| ≤ ‖D_tail t‖ := Complex.abs_im_le_norm (D_tail t)
    have hsq : ((D_tail t).im) ^ 2 ≤ ‖D_tail t‖ ^ 2 := by
      rw [← sq_abs ((D_tail t).im)]
      exact pow_le_pow_left₀ (abs_nonneg _) him 2
    linarith
  have hΨ_int : Integrable (fun t => (Ψ t) ^ 2) (volume.restrict (Ioc T (2 * T))) :=
    Integrable.mono' (hD_int.const_mul 4) hΨ_meas
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hΨ_le t)
  refine ⟨hΨ_int, ?_⟩
  calc ∫ t in Ioc T (2 * T), (Ψ t) ^ 2
      ≤ ∫ t in Ioc T (2 * T), 4 * ‖D_tail t‖ ^ 2 :=
        integral_mono hΨ_int (hD_int.const_mul 4) hΨ_le
    _ = 4 * ∫ t in Ioc T (2 * T), ‖D_tail t‖ ^ 2 := integral_const_mul 4 _
    _ ≤ 4 * B_tail := mul_le_mul_of_nonneg_left hD_bound (by norm_num)
    _ = 960 * T * ∑' m : ℕ, (b (m + J₀)) ^ 2 := by dsimp [B_tail]; ring
/-! ## Section 3: Meromorphic Critical-Line Continuity a.e. & Normal-Form Identity Principle -/

private lemma convex_halfPlane_re_gt (c : ℝ) : Convex ℝ {z : ℂ | c < z.re} := by
  intro x hx y hy a b ha hb hab
  change c < (a • x + b • y).re
  change c < x.re at hx
  change c < y.re at hy
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp [hy]
  · have h1 : a * c < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * c ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show a * c + b * c = (a + b) * c by ring, show (a + b) * c = c by rw [hab, one_mul]]

/-- For any `U` in meromorphic normal form on `{s | 1 / 2 - η < s.re}` (`η > 0`) with `U 2 ≠ 0`,
`U` is continuous and nonzero at `(1 / 2 : ℂ) + (t : ℂ) * I` for all `t ∈ [T, 2T]` outside a
finite set; hence `U(1/2 + 1/(m+2) + i t) / conj(U(1/2 + 1/(m+2) + i t))` converges a.e. on
`(T, 2T]` to the unimodular boundary ratio `U(1/2 + i t) / conj(U(1/2 + i t))`. -/
theorem meromorphicNFOn_ae_boundary_tendsto
    {η : ℝ} (hη : 0 < η) (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU2_ne : U (2 : ℂ) ≠ 0) {T : ℝ} (_hT : 0 < T) :
    ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioc T (2 * T))),
      U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 ∧
        ‖U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = 1 ∧
        Tendsto
          (fun m : ℕ =>
            U ((1 / 2 : ℂ) + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              starRingEnd ℂ
                (U ((1 / 2 : ℂ) + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
          atTop
          (𝓝 (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))) := by
  let Ω : Set ℂ := {s : ℂ | 1 / 2 - η < s.re}
  have hz₂_mem : (2 : ℂ) ∈ Ω := by
    change 1 / 2 - η < (2 : ℂ).re
    rw [Complex.re_ofNat]
    linarith
  have hord_z₂ : meromorphicOrderAt U (2 : ℂ) = 0 :=
    (hU_mero hz₂_mem).meromorphicOrderAt_eq_zero_iff.mpr hU2_ne
  have hΩ_conn : IsConnected Ω := ⟨⟨(2 : ℂ), hz₂_mem⟩, (convex_halfPlane_re_gt _).isPreconnected⟩
  have hord_ne_top : ∀ z : Ω, meromorphicOrderAt U (z : ℂ) ≠ ⊤ :=
    (hU_mero.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hΩ_conn).mp
      ⟨⟨(2 : ℂ), hz₂_mem⟩, by simp [hord_z₂]⟩
  have hlocal : ∀ t₀ : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ t : ℝ, |t - t₀| < r → t ≠ t₀ →
        ContinuousAt U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ∧
          U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t₀
    let z₀ : ℂ := (1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I
    have hz₀_mem : z₀ ∈ Ω := by
      change 1 / 2 - η < z₀.re
      dsimp [z₀]
      simp [hη]
    obtain ⟨g, hg_ana, hg_ne, hU_ev⟩ :=
      (meromorphicOrderAt_ne_top_iff (hU_mero hz₀_mem).meromorphicAt).mp
        (hord_ne_top ⟨z₀, hz₀_mem⟩)
    let c₀ : ℤ := (meromorphicOrderAt U z₀).untop₀
    obtain ⟨r₁, hr₁, hg_ball⟩ := Metric.eventually_nhds_iff_ball.mp hg_ana.eventually_analyticAt
    obtain ⟨r₂, hr₂, hg_nz⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hg_ana.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hg_ne)
    obtain ⟨r₃, hr₃, hU_fac⟩ := Metric.eventually_nhds_iff_ball.mp
      (eventually_nhdsWithin_iff.mp hU_ev)
    let r : ℝ := min r₁ (min r₂ r₃)
    have hr_pos : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
    refine ⟨r, hr_pos, fun t ht_lt ht_ne => ?_⟩
    let z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hsub : z - z₀ = ((t - t₀ : ℝ) : ℂ) * Complex.I := by
      dsimp [z, z₀]; push_cast; ring
    have hz_dist : dist z z₀ < r := by
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
      exact ht_lt
    have hz_ne : z ≠ z₀ := by
      intro heq
      have h0 : z - z₀ = 0 := sub_eq_zero.mpr heq
      rw [hsub] at h0
      have ht0 : ((t - t₀ : ℝ) : ℂ) = 0 := (mul_eq_zero.mp h0).resolve_right Complex.I_ne_zero
      exact ht_ne (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ht0))
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz_ne
    have hz_r₁ : z ∈ Metric.ball z₀ r₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hz_dist (min_le_left _ _))
    have hz_r₂ : z ∈ Metric.ball z₀ r₂ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hz_dist ((min_le_right _ _).trans (min_le_left _ _)))
    have hz_r₃ : z ∈ Metric.ball z₀ r₃ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hz_dist ((min_le_right _ _).trans (min_le_right _ _)))
    have hev_z : U =ᶠ[𝓝 z] fun w : ℂ => (w - z₀) ^ c₀ * g w := by
      have hop : IsOpen (Metric.ball z₀ r₃ \ {z₀}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      filter_upwards [hop.mem_nhds ⟨hz_r₃, hz_ne⟩] with w hw
      simpa only [smul_eq_mul] using hU_fac w hw.1 hw.2
    have hcont_rhs : ContinuousAt (fun w : ℂ => (w - z₀) ^ c₀ * g w) z :=
      ((continuousAt_id.sub continuousAt_const).zpow₀ c₀ (Or.inl hsub_ne)).mul
        (hg_ball z hz_r₁).continuousAt
    refine ⟨hcont_rhs.congr hev_z.symm, ?_⟩
    rw [hev_z.eq_of_nhds]
    exact mul_ne_zero (zpow_ne_zero c₀ hsub_ne) (hg_nz z hz_r₂)
  choose r hr_pos hr_prop using hlocal
  obtain ⟨S_cov, hcov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t₀ : ℝ => Metric.ball t₀ (r t₀))
    (fun t₀ => Metric.isOpen_ball)
    (fun t₀ _ => Set.mem_iUnion.mpr ⟨t₀, Metric.mem_ball_self (hr_pos t₀)⟩)
  let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
  have hnull : μ (S_cov : Set ℝ) = 0 := S_cov.finite_toSet.measure_zero μ
  have hae_notMem : ∀ᵐ (t : ℝ) ∂μ, t ∉ (S_cov : Set ℝ) :=
    (ae_iff.mpr (by simpa [Classical.not_not] using hnull))
  have hae_Ioc : ∀ᵐ (t : ℝ) ∂μ, t ∈ Ioc T (2 * T) :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hae_notMem, hae_Ioc] with t ht_not ht_mem
  have ht_cc : t ∈ Icc T (2 * T) := ⟨ht_mem.1.le, ht_mem.2⟩
  obtain ⟨t₀, ht₀_in, ht_ball⟩ := Set.mem_iUnion₂.mp (hcov ht_cc)
  have ht_ne : t ≠ t₀ := fun h => ht_not (h ▸ ht₀_in)
  rw [Metric.mem_ball, Real.dist_eq] at ht_ball
  obtain ⟨hcont_t, hne_t⟩ := hr_prop t₀ t ht_ball ht_ne
  have hnorm1 : ‖U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
      starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne_t)]
  refine ⟨hne_t, hnorm1, ?_⟩
  have hσ_lim : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 2) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have harg_lim : Tendsto
      (fun m : ℕ => (1 / 2 : ℂ) + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      atTop (𝓝 ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) := by
    have h0 : (1 / 2 : ℂ) + ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I =
        (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by simp
    rw [← h0]
    exact ((tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hσ_lim)).add
      tendsto_const_nhds)
  have hU_lim : Tendsto
      (fun m : ℕ => U ((1 / 2 : ℂ) + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) :=
    hcont_t.tendsto.comp harg_lim
  have hconj_lim : Tendsto
      (fun m : ℕ =>
        starRingEnd ℂ (U ((1 / 2 : ℂ) + ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 (starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))) :=
    (Complex.continuous_conj.continuousAt.tendsto).comp hU_lim
  have hconj_ne : starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hne_t
  exact hU_lim.div hconj_lim hconj_ne

/-- Normal-form identity principle on `{s | 1 / 2 - η < s.re}`: if `U` has `MeromorphicNFOn` on
`{s | 1 / 2 - η < s.re}` (`η > 0`) and `U s = 1` for all `s` with `1 / 2 < s.re`, then `U s = 1`
for all `s` with `1 / 2 - η < s.re`. -/
theorem meromorphicNFOn_eq_one_of_halfPlane
    {η : ℝ} (hη : 0 < η) (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_one : ∀ s : ℂ, 1 / 2 < s.re → U s = 1) :
    ∀ s : ℂ, 1 / 2 - η < s.re → U s = 1 := by
  let Ω : Set ℂ := {s : ℂ | 1 / 2 - η < s.re}
  have hz₂_mem : (2 : ℂ) ∈ Ω := by
    change 1 / 2 - η < (2 : ℂ).re
    rw [Complex.re_ofNat]; linarith
  have hΩ_conn : IsConnected Ω := ⟨⟨(2 : ℂ), hz₂_mem⟩, (convex_halfPlane_re_gt _).isPreconnected⟩
  have hdiff_mero : MeromorphicOn (fun z : ℂ => U z - 1) Ω :=
    hU_mero.meromorphicOn.sub (analyticOnNhd_const.meromorphicOn)
  have hord2_top : meromorphicOrderAt (fun z : ℂ => U z - 1) (2 : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hop : IsOpen {s : ℂ | 1 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2_half : (2 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
      change 1 / 2 < (2 : ℂ).re; norm_num
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [hop.mem_nhds h2_half] with z hz
    simp [hU_one z hz]
  have hall_top : ∀ z : Ω, meromorphicOrderAt (fun w : ℂ => U w - 1) (z : ℂ) = ⊤ := by
    intro z
    by_contra hne
    have hall_ne := (hdiff_mero.exists_meromorphicOrderAt_ne_top_iff_forall hΩ_conn).mp ⟨z, hne⟩
    exact hall_ne ⟨(2 : ℂ), hz₂_mem⟩ hord2_top
  intro s hs
  have htop_s := hall_top ⟨s, hs⟩
  rw [meromorphicOrderAt_eq_top_iff] at htop_s
  have hev_ne : U =ᶠ[𝓝[≠] s] fun _ : ℂ => (1 : ℂ) := by
    filter_upwards [htop_s] with z hz
    exact sub_eq_zero.mp hz
  have hev_nhds : U =ᶠ[𝓝 s] fun _ : ℂ => (1 : ℂ) :=
    ((hU_mero hs).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
      analyticAt_const.meromorphicNFAt).mp hev_ne
  exact hev_nhds.eq_of_nhds

/-! ## Section 4: The Main Abstract Meromorphic Step 5 Rigidity Theorem -/

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (y : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i y) y) :
    HasDerivAt (fun x : ℝ => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i y) y := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ => ?_) (fun a s ha ih hf => ?_)
  · simpa using hasDerivAt_const y (0 : ℝ)
  · have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd := ha1.add hs1
    have hfun : (f a + fun x : ℝ => ∑ i ∈ s, f i x) =
        fun x : ℝ => f a x + ∑ i ∈ s, f i x := rfl
    rw [hfun] at hadd
    simpa only [Finset.sum_insert ha] using hadd

private lemma finitePrimePhase_C2 (F_low : Finset (Nat.Primes × ℕ))
    (a : Nat.Primes → ℕ → ℝ) (q : Nat.Primes) :
    let Θ : ℝ → ℝ := fun y =>
      ∑ pk ∈ F_low.filter (fun pk => pk.1 = q),
        -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
          Real.sin (2 * Real.pi * (pk.2 : ℝ) * y)
    let Θ' : ℝ → ℝ := fun y =>
      ∑ pk ∈ F_low.filter (fun pk => pk.1 = q),
        -4 * Real.pi * (pk.2 : ℝ) * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
          Real.cos (2 * Real.pi * (pk.2 : ℝ) * y)
    let Θ'' : ℝ → ℝ := fun y =>
      ∑ pk ∈ F_low.filter (fun pk => pk.1 = q),
        8 * Real.pi ^ 2 * (pk.2 : ℝ) ^ 2 * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
          Real.sin (2 * Real.pi * (pk.2 : ℝ) * y)
    Function.Periodic Θ 1 ∧
      (∀ y : ℝ, HasDerivAt Θ (Θ' y) y) ∧
      (∀ y : ℝ, HasDerivAt Θ' (Θ'' y) y) ∧
      Continuous Θ'' := by
  intro Θ Θ' Θ''
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    dsimp [Θ]
    refine Finset.sum_congr rfl fun pk _ => ?_
    congr 1
    have harg : 2 * Real.pi * (pk.2 : ℝ) * (y + 1) =
        2 * Real.pi * (pk.2 : ℝ) * y + (pk.2 : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  · intro y
    dsimp [Θ, Θ']
    refine hasDerivAt_finset_sum_real (F_low.filter (fun pk => pk.1 = q))
      (fun pk x => -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
        Real.sin (2 * Real.pi * (pk.2 : ℝ) * x))
      (fun pk x => -4 * Real.pi * (pk.2 : ℝ) * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
        Real.cos (2 * Real.pi * (pk.2 : ℝ) * x)) y fun pk _ => ?_
    have hlin : HasDerivAt (fun x : ℝ => (2 * Real.pi * (pk.2 : ℝ)) * x)
        ((2 * Real.pi * (pk.2 : ℝ)) * 1) y :=
      (hasDerivAt_id y).const_mul (2 * Real.pi * (pk.2 : ℝ))
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * (pk.2 : ℝ) * y)).comp y hlin
    exact (hsin.const_mul (-2 * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2))).congr_deriv (by ring)
  · intro y
    dsimp [Θ', Θ'']
    refine hasDerivAt_finset_sum_real (F_low.filter (fun pk => pk.1 = q))
      (fun pk x => -4 * Real.pi * (pk.2 : ℝ) * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
        Real.cos (2 * Real.pi * (pk.2 : ℝ) * x))
      (fun pk x => 8 * Real.pi ^ 2 * (pk.2 : ℝ) ^ 2 * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
        Real.sin (2 * Real.pi * (pk.2 : ℝ) * x)) y fun pk _ => ?_
    have hlin : HasDerivAt (fun x : ℝ => (2 * Real.pi * (pk.2 : ℝ)) * x)
        ((2 * Real.pi * (pk.2 : ℝ)) * 1) y :=
      (hasDerivAt_id y).const_mul (2 * Real.pi * (pk.2 : ℝ))
    have hcos := (Real.hasDerivAt_cos (2 * Real.pi * (pk.2 : ℝ) * y)).comp y hlin
    exact (hcos.const_mul
      (-4 * Real.pi * (pk.2 : ℝ) * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2))).congr_deriv
      (by ring)
  · dsimp [Θ'']
    refine continuous_finsetSum _ fun pk _ => ?_
    exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private lemma volume_restrict_Ioc_real_univ {T : ℝ} (hT : 0 < T) :
    (volume.restrict (Ioc T (2 * T))).real Set.univ = T := by
  simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma l2_to_l1_dyadic_amgm {T α : ℝ} (hT : 0 < T) (hα : 0 < α)
    (F0 : ℝ → ℂ)
    (hF0_meas : AEStronglyMeasurable (fun t => ‖F0 t‖) (volume.restrict (Ioc T (2 * T))))
    (hF0_sq_int : Integrable (fun t => ‖F0 t‖ ^ 2) (volume.restrict (Ioc T (2 * T))))
    (hF0_sq_bd : ∫ t in Ioc T (2 * T), ‖F0 t‖ ^ 2 ≤ α ^ 2 * T) :
    Integrable (fun t => ‖F0 t‖) (volume.restrict (Ioc T (2 * T))) ∧
      (1 / T) * (∫ t in T..(2 * T), ‖F0 t‖) ≤ α := by
  let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
  have hconst_int : Integrable (fun _ : ℝ => α / 2) μ := integrable_const _
  have hmajor_int : Integrable (fun t => α / 2 + ‖F0 t‖ ^ 2 / (2 * α)) μ :=
    hconst_int.add (hF0_sq_int.div_const (2 * α))
  have hpt_amgm : ∀ t : ℝ, ‖F0 t‖ ≤ α / 2 + ‖F0 t‖ ^ 2 / (2 * α) := by
    intro t
    have hrew : α / 2 + ‖F0 t‖ ^ 2 / (2 * α) - ‖F0 t‖ = (‖F0 t‖ - α) ^ 2 / (2 * α) := by
      field_simp [hα.ne']; ring
    have hnn : 0 ≤ (‖F0 t‖ - α) ^ 2 / (2 * α) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hF0_int : Integrable (fun t => ‖F0 t‖) μ :=
    Integrable.mono' hmajor_int hF0_meas
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt_amgm t)
  refine ⟨hF0_int, ?_⟩
  have hμ_len : μ.real Set.univ = T := volume_restrict_Ioc_real_univ hT
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  have hc_eval : (∫ _t, (α / 2) ∂μ) = (α / 2) * T := by
    rw [integral_const, hμ_len, smul_eq_mul, mul_comm]
  have hd_eval : (∫ t, (‖F0 t‖ ^ 2 / (2 * α)) ∂μ) = (∫ t, ‖F0 t‖ ^ 2 ∂μ) / (2 * α) :=
    integral_div (2 * α) (fun t => ‖F0 t‖ ^ 2)
  have hint_le : (∫ t, ‖F0 t‖ ∂μ) ≤ α * T := by
    calc ∫ t, ‖F0 t‖ ∂μ
        ≤ ∫ t, (α / 2 + ‖F0 t‖ ^ 2 / (2 * α)) ∂μ :=
          integral_mono hF0_int hmajor_int hpt_amgm
      _ = (∫ _t, (α / 2) ∂μ) + ∫ t, (‖F0 t‖ ^ 2 / (2 * α)) ∂μ :=
          integral_add hconst_int (hF0_sq_int.div_const (2 * α))
      _ = (α / 2) * T + (∫ t, ‖F0 t‖ ^ 2 ∂μ) / (2 * α) := by
          rw [hc_eval, hd_eval]
      _ ≤ (α / 2) * T + (α ^ 2 * T) / (2 * α) :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hF0_sq_bd (by positivity))
      _ = α * T := by field_simp [hα.ne']; ring
  calc (1 / T) * ∫ t, ‖F0 t‖ ∂μ
      ≤ (1 / T) * (α * T) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = α := by field_simp [hT.ne']

private lemma integral_le_four_add {μ : Measure ℝ} {f g1 g2 : ℝ → ℝ} {M c1 c2 : ℝ}
    (hf : Integrable f μ) (hg1 : Integrable g1 μ) (hg2 : Integrable g2 μ)
    (hc1 : Integrable (fun _ : ℝ => c1) μ) (hc2 : Integrable (fun _ : ℝ => c2) μ)
    (hpt : ∀ t : ℝ, f t ≤ g1 t + M * g2 t + c1 + c2) :
    (∫ t, f t ∂μ) ≤
      (∫ t, g1 t ∂μ) + M * (∫ t, g2 t ∂μ) + μ.real Set.univ * c1 + μ.real Set.univ * c2 := by
  have h12 : Integrable (fun t : ℝ => g1 t + M * g2 t) μ := hg1.add (hg2.const_mul M)
  have h123 : Integrable (fun t : ℝ => g1 t + M * g2 t + c1) μ := h12.add hc1
  have h1234 : Integrable (fun t : ℝ => g1 t + M * g2 t + c1 + c2) μ := h123.add hc2
  calc ∫ t, f t ∂μ
      ≤ ∫ t, (g1 t + M * g2 t + c1 + c2) ∂μ := integral_mono hf h1234 hpt
    _ = (∫ t, (g1 t + M * g2 t + c1) ∂μ) + ∫ _t, c2 ∂μ := integral_add h123 hc2
    _ = ((∫ t, (g1 t + M * g2 t) ∂μ) + ∫ _t, c1 ∂μ) + ∫ _t, c2 ∂μ := by
          rw [integral_add h12 hc1]
    _ = ((∫ t, g1 t ∂μ) + ∫ t, M * g2 t ∂μ + ∫ _t, c1 ∂μ) + ∫ _t, c2 ∂μ := by
          rw [integral_add hg1 (hg2.const_mul M)]
    _ = (∫ t, g1 t ∂μ) + M * (∫ t, g2 t ∂μ) + μ.real Set.univ * c1 + μ.real Set.univ * c2 := by
          rw [integral_const_mul, integral_const, integral_const, smul_eq_mul, smul_eq_mul]

set_option maxHeartbeats 800000 in
/-- **Abstract Meromorphic Nonnegative-Dirichlet Boundary-Phase Rigidity Theorem (Step 5)**:
Let `U : ℂ → ℂ` be in meromorphic normal form (`MeromorphicNFOn`) on `{s : ℂ | 1 / 2 - η < s.re}`
(`η > 0`), analytic on `{s : ℂ | 1 / 2 < s.re}`, and equal on `{s : ℂ | σ₁ < s.re}` (`σ₁ ≥ 1`)
to `exp(∑'_{p, k} a(p, k) exp(-k (log p) s))` where `a(p, 0) = 0`, `0 ≤ a(p, k) ≤ C₀ / k` (`k ≥ 1`),
and `a(q, k) = 0` for `q ∈ S_bad`. If `U` satisfies the critical-line conjugate-ratio phase law
`hFE_phase` on `Re(s) = 1 / 2` up to `S_bad`-supported trigonometric factors, then **without
assuming any phase hypothesis on individual primes**:
1. `a p k = 0` for **every** prime `p` and every `k : ℕ`, and
2. `U s = 1` identically for every `s : ℂ` with `1 / 2 - η < s.re` (so `U` has no critical-line
   zeros or poles). -/
theorem meromorphic_nonneg_dirichlet_phase_rigidity
    {η σ₁ C₀ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁) (hC₀ : 0 ≤ C₀)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (a : Nat.Primes → ℕ → ℝ)
    (ha_zero : ∀ p, a p 0 = 0)
    (ha_nonneg : ∀ p k, 1 ≤ k → 0 ≤ a p k)
    (ha_bound : ∀ p k, 1 ≤ k → a p k ≤ C₀ / (k : ℝ))
    (S_bad : Finset Nat.Primes)
    (ha_bad : ∀ q ∈ S_bad, ∀ k, a q k = 0)
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (a pk.1 pk.2 : ℂ) * Complex.exp (-(primePowLog pk : ℂ) * s)))
    (c : ℂ) (hc : ‖c‖ = 1) (b : ℝ)
    (hFE_phase : ∀ ε_fe : ℝ, 0 < ε_fe →
      ∃ (R_bad : Finset ℕ) (m_bad : ℕ → Nat.Primes → ℤ)
        (_ : ∀ r1 ∈ R_bad, ∀ r2 ∈ R_bad, (∀ q ∈ S_bad, m_bad r1 q = m_bad r2 q) → r1 = r2)
        (d_bad : ℕ → ℂ) (_ : ∀ r_idx ∈ R_bad, ‖d_bad r_idx‖ ≤ 1)
        (T0 : ℝ) (_ : 1 ≤ T0),
        ∀ T : ℝ, T0 ≤ T →
          (1 / T) * (∫ t in T..(2 * T),
            ‖c * Complex.exp (↑(b * t) * Complex.I) -
              (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
                starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
                (∑ r_idx ∈ R_bad, d_bad r_idx *
                  Complex.exp (↑((∑ q ∈ S_bad, (m_bad r_idx q : ℝ) * Real.log (q : ℝ)) * t) *
                    Complex.I))‖) ≤ ε_fe) :
    (∀ p : Nat.Primes, ∀ k : ℕ, a p k = 0) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have ha_all_nn : ∀ pk : Nat.Primes × ℕ, 0 ≤ a pk.1 pk.2 := by
    intro ⟨p, k⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp [ha_zero p]
    · exact ha_nonneg p k (Nat.pos_of_ne_zero hk)
  have hsum_init : ∀ σ : ℝ, σ₁ < σ →
      Summable (fun pk : Nat.Primes × ℕ => a pk.1 pk.2 * Real.exp (-primePowLog pk * σ)) :=
    fun σ hσ => summable_dirichlet_log_of_inv_k_bound a ha_zero ha_nonneg hC₀ ha_bound
      (lt_of_le_of_lt hσ₁ hσ)
  obtain ⟨hsum_half, hsum_deriv, hU_half⟩ :=
    landau_nonneg_exp_dirichlet_halfPlane
      (fun pk : Nat.Primes × ℕ => a pk.1 pk.2) primePowLog
      ha_all_nn primePowLog_nonneg (by linarith : (1 / 2 : ℝ) ≤ σ₁)
      hsum_init U hU_ana hU_exp
  obtain ⟨_, hbin_l2⟩ :=
    meromorphic_criticalLine_bin_inv_bound
      (fun pk : Nat.Primes × ℕ => a pk.1 pk.2) primePowLog
      ha_all_nn primePowLog_nonneg hη U hU_mero hsum_half hsum_deriv hU_half
  have hU2_ne : U (2 : ℂ) ≠ 0 := by
    rw [(hU_half (2 : ℂ) (by norm_num)).1]
    exact Complex.exp_ne_zero _
  have hgood_zero : ∀ p₀ : Nat.Primes, p₀ ∉ S_bad → ∀ k : ℕ, 1 ≤ k → a p₀ k = 0 := by
    intro p₀ hp₀_not_bad
    let r₀ : ℝ := Real.exp (-Real.log (p₀ : ℝ) / 2)
    have hr₀_pos : 0 < r₀ := Real.exp_pos _
    have hr₀_lt1 : r₀ < 1 := by
      dsimp [r₀]
      rw [Real.exp_lt_one_iff]
      have hp1 : (1 : ℝ) < (p₀ : ℝ) := by exact_mod_cast p₀.2.one_lt
      have hlog_pos : 0 < Real.log (p₀ : ℝ) := Real.log_pos hp1
      linarith
    have ha_p₀_bd : ∀ k : ℕ, 1 ≤ k → |a p₀ k| ≤ C₀ := by
      intro k hk
      rw [abs_of_nonneg (ha_nonneg p₀ k hk)]
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc a p₀ k ≤ C₀ / (k : ℝ) := ha_bound p₀ k hk
        _ ≤ C₀ / 1 := div_le_div_of_nonneg_left hC₀ zero_lt_one hk_ge1
        _ = C₀ := div_one C₀
    refine primePhaseSeries_all_coeffs_eq_zero p₀ (a p₀) hr₀_pos hr₀_lt1 hC₀ ha_p₀_bd c hc b ?_
    dsimp only
    intro ε hε
    obtain ⟨R_bad, m_bad, hdist_bad, d_bad, hd_bad, T0, hT0, hFE⟩ :=
      hFE_phase (ε / 4) (by positivity)
    let M_bad : ℝ := (R_bad.card : ℝ) + 1
    have hM_bad_pos : 0 < M_bad := by dsimp [M_bad]; positivity
    let α : ℝ := ε / (4 * M_bad)
    have hα_pos : 0 < α := div_pos hε (by positivity)
    let δ_tail : ℝ := α ^ 2 / 960
    have hδ_tail_pos : 0 < δ_tail := by dsimp [δ_tail]; positivity
    let binSeq := dirichletHalfLineBin (fun pk : Nat.Primes × ℕ => a pk.1 pk.2) primePowLog
    obtain ⟨J₀, hJ₀_tail⟩ : ∃ J₀ : ℕ, ∑' m : ℕ, (binSeq (m + J₀)) ^ 2 ≤ δ_tail := by
      have hrange : Tendsto
          (fun N : ℕ => ∑ j ∈ Finset.range N, (binSeq j) ^ 2)
          atTop (𝓝 (∑' j : ℕ, (binSeq j) ^ 2)) :=
        hbin_l2.hasSum.comp tendsto_finset_range
      rw [Metric.tendsto_nhds] at hrange
      obtain ⟨J₀, hJ⟩ := Filter.eventually_atTop.mp (hrange δ_tail hδ_tail_pos)
      refine ⟨J₀, ?_⟩
      have hdist_J := hJ J₀ le_rfl
      rw [Real.dist_eq] at hdist_J
      have hsplit_J := hbin_l2.sum_add_tsum_nat_add J₀
      change (∑ j ∈ Finset.range J₀, (binSeq j) ^ 2) + ∑' m : ℕ, (binSeq (m + J₀)) ^ 2 =
        ∑' j : ℕ, (binSeq j) ^ 2 at hsplit_J
      have hdiff_lt : (∑' j : ℕ, (binSeq j) ^ 2) - ∑ j ∈ Finset.range J₀, (binSeq j) ^ 2 < δ_tail := by
        linarith [(abs_lt.mp hdist_J).1]
      linarith
    let F_low : Finset (Nat.Primes × ℕ) :=
      (lowPrimePows J₀).filter (fun pk => pk.1 ≠ p₀ ∧ pk.1 ∉ S_bad)
    let S_mid : Finset Nat.Primes := F_low.image Prod.fst
    have hp₀_not_mid : p₀ ∉ S_mid := by
      intro hmem
      obtain ⟨pk, hpk, heq⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_filter.mp hpk).2.1 heq
    have hdisj_bad_mid : Disjoint S_bad S_mid := by
      rw [Finset.disjoint_right]
      intro q hq_mid hq_bad
      obtain ⟨pk, hpk, rfl⟩ := Finset.mem_image.mp hq_mid
      exact (Finset.mem_filter.mp hpk).2.2 hq_bad
    let Θ_mid : Nat.Primes → ℝ → ℝ := fun q y =>
      ∑ pk ∈ F_low.filter (fun pk => pk.1 = q),
        -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
          Real.sin (2 * Real.pi * (pk.2 : ℝ) * y)
    let G_mid : Nat.Primes → ℝ → ℂ := fun q y =>
      Complex.exp ((Θ_mid q y : ℂ) * Complex.I)
    have hG_mid : ∀ q ∈ S_mid, PeriodicUnimodularC2 (G_mid q) := by
      intro q _
      obtain ⟨hp, hd1, hd2, hc2⟩ := finitePrimePhase_C2 F_low a q
      exact PeriodicUnimodularC2.ofRealPhase _ _ _ hp hd1 hd2 hc2
    obtain ⟨R_mid, m_mid, hdist_mid, d_mid, hd_mid, happ_mid⟩ :=
      multiPrime_unimodular_product_approx S_mid G_mid hG_mid hα_pos
    obtain ⟨R_tot, m_tot, hdist_tot, d_tot, hd_tot, hcomb_tot⟩ :=
      combine_disjoint_multiPrime_sums S_bad S_mid hdisj_bad_mid
        R_bad m_bad hdist_bad d_bad hd_bad R_mid m_mid hdist_mid d_mid hd_mid
    let S' : Finset Nat.Primes := S_bad ∪ S_mid
    have hp₀_not_S' : p₀ ∉ S' := by
      simp only [S', Finset.mem_union, not_or]
      exact ⟨hp₀_not_bad, hp₀_not_mid⟩
    let M_tot : ℝ := (R_tot.card : ℝ) + 1
    have hM_tot_pos : 0 < M_tot := by dsimp [M_tot]; positivity
    have hper_p₀ := primePhaseSeries_periodic (a p₀) r₀
    have hd1_p₀ := primePhaseSeries_hasDerivAt_first (a p₀) hr₀_pos.le hr₀_lt1 hC₀ ha_p₀_bd
    have hd2_p₀ := primePhaseSeries_hasDerivAt_second (a p₀) hr₀_pos.le hr₀_lt1 hC₀ ha_p₀_bd
    have hcont2_p₀ := primePhaseSeries_continuous_second (a p₀) hr₀_pos.le hr₀_lt1 hC₀ ha_p₀_bd
    let hGp₀ := PeriodicUnimodularC2.ofRealPhase
      (primePhaseSeries (a p₀) r₀) (primePhaseDeriv1 (a p₀) r₀) (primePhaseDeriv2 (a p₀) r₀)
      hper_p₀ hd1_p₀ hd2_p₀ hcont2_p₀
    obtain ⟨BF, hBF_approx⟩ := hGp₀.uniform_fourier_approx (div_pos (by positivity : 0 < ε / 4) hM_tot_pos)
    have hT0_pos : 0 < T0 := lt_of_lt_of_le zero_lt_one hT0
    refine ⟨S', hp₀_not_S', R_tot, m_tot, hdist_tot, d_tot, hd_tot, BF, T0, hT0_pos, ?_⟩
    intro T hT_ge
    have hT_ge1 : 1 ≤ T := hT0.trans hT_ge
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
    let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
    let isTail : Nat.Primes × ℕ → Prop := fun pk => pk.1 ≠ p₀ ∧ pk ∉ lowPrimePows J₀
    have htail_ge : ∀ pk : Nat.Primes × ℕ, isTail pk → pk.2 ≠ 0 → (J₀ : ℝ) ≤ primePowLog pk :=
      fun pk hpk hk => (primePowLog_ge_of_notMem_lowPrimePows J₀ pk hk hpk.2).1
    let E_U0 : ℝ → ℂ := fun t =>
      U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
    let Θ₀_t : ℝ → ℝ := fun t =>
      primePhaseSeries (a p₀) r₀ ((Real.log (p₀ : ℝ) / (2 * Real.pi)) * t)
    let Φ_mid0 : ℝ → ℝ := fun t =>
      ∑ pk ∈ F_low,
        -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk / 2) *
          Real.sin (primePowLog pk * t)
    let E_p₀_0 : ℝ → ℂ := fun t => Complex.exp ((Θ₀_t t : ℂ) * Complex.I)
    let E_mid_0 : ℝ → ℂ := fun t => Complex.exp ((Φ_mid0 t : ℂ) * Complex.I)
    let F0 : ℝ → ℂ := fun t => E_U0 t - E_p₀_0 t * E_mid_0 t
    have hL1_F0 : Integrable (fun t => ‖F0 t‖) μ ∧
        (1 / T) * (∫ t in T..(2 * T), ‖F0 t‖) ≤ α := by
      let σSeq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
      have hσ_pos : ∀ m : ℕ, 0 < σSeq m := fun m => by dsimp [σSeq]; positivity
      let E_Um : ℕ → ℝ → ℂ := fun m t =>
        U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I))
      let Θm_t : ℕ → ℝ → ℝ := fun m t =>
        ∑' k : ℕ,
          if k = 0 then 0
          else -2 * a p₀ k * Real.exp (-primePowLog (p₀, k) * (1 / 2 + σSeq m)) *
            Real.sin (primePowLog (p₀, k) * t)
      let Φ_mid_m : ℕ → ℝ → ℝ := fun m t =>
        ∑ pk ∈ F_low,
          -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σSeq m)) *
            Real.sin (primePowLog pk * t)
      let Ψ_tail_m : ℕ → ℝ → ℝ := fun m t =>
        ∑' pk : Nat.Primes × ℕ,
          if isTail pk then
            -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σSeq m)) *
              Real.sin (primePowLog pk * t)
          else 0
      let Fm : ℕ → ℝ → ℂ := fun m t =>
        E_Um m t -
          Complex.exp ((Θm_t m t : ℂ) * Complex.I) *
            Complex.exp ((Φ_mid_m m t : ℂ) * Complex.I)
      have hFm_id : ∀ m : ℕ, ∀ t : ℝ,
          ‖Fm m t‖ ≤ |Ψ_tail_m m t| := by
        intro m t
        let s : ℂ := (1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I
        have hs_re : s.re = 1 / 2 + σSeq m := by dsimp [s]; simp
        have hs_half : 1 / 2 < s.re := by rw [hs_re]; linarith [hσ_pos m]
        have hUs := (hU_half s hs_half).1
        let D_val : ℂ := ∑' pk : Nat.Primes × ℕ,
          (a pk.1 pk.2 : ℂ) * Complex.exp (-(primePowLog pk : ℂ) * s)
        have hE_Um_eq : E_Um m t = Complex.exp (((2 * D_val.im : ℝ) : ℂ) * Complex.I) := by
          dsimp [E_Um]
          change U s / starRingEnd ℂ (U s) = _
          have hUs' : U s = Complex.exp D_val := hUs
          rw [hUs', ← Complex.exp_conj, ← Complex.exp_sub]
          congr 1
          apply Complex.ext
          · simp
          · simp; ring
        have h2im_decomp : 2 * D_val.im = Θm_t m t + Φ_mid_m m t + Ψ_tail_m m t := by
          have hsum_c : Summable (fun pk : Nat.Primes × ℕ =>
              (a pk.1 pk.2 : ℂ) * Complex.exp (-(primePowLog pk : ℂ) * s)) := by
            refine Summable.of_norm_bounded (hsum_half (1 / 2 + σSeq m) (by linarith [hσ_pos m]))
              fun pk => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_all_nn pk), Complex.norm_exp]
            have hre : (-(primePowLog pk : ℂ) * s).re = -primePowLog pk * (1 / 2 + σSeq m) := by
              simp [hs_re]
            rw [hre]
          let term_im : Nat.Primes × ℕ → ℝ := fun pk =>
            -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σSeq m)) *
              Real.sin (primePowLog pk * t)
          have hterm_sum : Summable term_im := by
            refine Summable.of_norm_bounded
              ((hsum_half (1 / 2 + σSeq m) (by linarith [hσ_pos m])).mul_left 2) fun pk => ?_
            dsimp [term_im]
            rw [abs_mul, abs_mul, abs_mul,
              show |(-2 : ℝ)| = 2 by norm_num,
              abs_of_nonneg (ha_all_nn pk), abs_of_pos (Real.exp_pos _)]
            calc 2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σSeq m)) *
                  |Real.sin (primePowLog pk * t)|
                ≤ 2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σSeq m)) * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
                    (mul_nonneg (mul_nonneg zero_le_two (ha_all_nn pk)) (Real.exp_pos _).le)
              _ = 2 * (a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σSeq m))) := by ring
          have hD_im : 2 * D_val.im = ∑' pk : Nat.Primes × ℕ, term_im pk := by
            dsimp [D_val]
            rw [Complex.im_tsum hsum_c, ← tsum_mul_left]
            congr 1; ext pk
            have hexp_s : Complex.exp (-(primePowLog pk : ℂ) * s) =
                ((Real.exp (-primePowLog pk * (1 / 2 + σSeq m)) : ℝ) : ℂ) *
                  Complex.exp (↑(-primePowLog pk * t) * Complex.I) := by
              push_cast
              rw [← Complex.exp_add]
              congr 1; dsimp [s]; ring
            rw [hexp_s, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
              Complex.exp_ofReal_mul_I_im]
            have hsn : Real.sin (-primePowLog pk * t) = -Real.sin (primePowLog pk * t) := by
              rw [show -primePowLog pk * t = -(primePowLog pk * t) by ring, Real.sin_neg]
            rw [hsn]
            dsimp [term_im]; ring
          rw [hD_im]
          let f1 : Nat.Primes × ℕ → ℝ := fun pk => if pk.1 = p₀ then term_im pk else 0
          let f2 : Nat.Primes × ℕ → ℝ := fun pk => if pk ∈ F_low then term_im pk else 0
          let f3 : Nat.Primes × ℕ → ℝ := fun pk => if isTail pk then term_im pk else 0
          have hpt_split : ∀ pk : Nat.Primes × ℕ, term_im pk = (f1 pk + f2 pk) + f3 pk := by
            intro pk
            dsimp [f1, f2, f3, isTail, F_low]
            by_cases hp : pk.1 = p₀
            · simp [hp]
            · by_cases hbad : pk.1 ∈ S_bad
              · have ha0 : a pk.1 pk.2 = 0 := ha_bad pk.1 hbad pk.2
                have ht0 : term_im pk = 0 := by dsimp [term_im]; rw [ha0]; ring
                by_cases hlow : pk ∈ lowPrimePows J₀ <;> simp [hp, hbad, hlow, ht0]
              · by_cases hlow : pk ∈ lowPrimePows J₀ <;> simp [hp, hbad, hlow]
          have hs1 : Summable f1 :=
            hterm_sum.norm.of_norm_bounded fun pk => by
              dsimp [f1]; by_cases h : pk.1 = p₀ <;> simp [h]
          have hs2 : Summable f2 :=
            summable_of_ne_finset_zero (s := F_low) fun pk h => by dsimp [f2]; simp [h]
          have hs3 : Summable f3 :=
            hterm_sum.norm.of_norm_bounded fun pk => by
              dsimp [f3]; by_cases h : isTail pk <;> simp [h]
          conv_lhs => arg 1; ext pk; rw [hpt_split pk]
          rw [Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2]
          congr 1
          congr 1
          · have hinj : Function.Injective (fun k : ℕ => (p₀, k)) := Prod.mk_right_injective p₀
            have hsupp : Function.support f1 ⊆ Set.range (fun k : ℕ => (p₀, k)) := by
              intro ⟨p, k⟩ hmem
              rw [Function.mem_support] at hmem
              by_contra hnot
              apply hmem
              have hne : p ≠ p₀ := fun h => hnot ⟨k, by rw [h]⟩
              dsimp [f1]; simp [hne]
            rw [← hinj.tsum_eq hsupp]
            dsimp [Θm_t, f1, term_im]
            congr 1; ext k
            by_cases hk0 : k = 0
            · subst hk0; simp [ha_zero p₀]
            · simp [hk0]
          · rw [tsum_eq_sum (s := F_low) (fun pk h => by dsimp [f2]; simp [h])]
            exact Finset.sum_congr rfl fun pk h => by dsimp [f2, term_im]; simp [h]
        dsimp [Fm]
        rw [hE_Um_eq, h2im_decomp]
        have hexp_prod :
            Complex.exp ((((Θm_t m t + Φ_mid_m m t + Ψ_tail_m m t : ℝ) : ℂ)) * Complex.I) -
              Complex.exp ((Θm_t m t : ℂ) * Complex.I) *
                Complex.exp ((Φ_mid_m m t : ℂ) * Complex.I) =
            (Complex.exp ((Θm_t m t : ℂ) * Complex.I) *
              Complex.exp ((Φ_mid_m m t : ℂ) * Complex.I)) *
              (Complex.exp ((Ψ_tail_m m t : ℂ) * Complex.I) - 1) := by
          have h1 : Complex.exp ((((Θm_t m t + Φ_mid_m m t + Ψ_tail_m m t : ℝ) : ℂ)) * Complex.I) =
              Complex.exp ((Θm_t m t : ℂ) * Complex.I) *
                Complex.exp ((Φ_mid_m m t : ℂ) * Complex.I) *
                Complex.exp ((Ψ_tail_m m t : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [h1]; ring
        rw [hexp_prod, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
        exact norm_exp_ofReal_mul_I_sub_one_le (Ψ_tail_m m t)
      have hFm_cont : ∀ m : ℕ, Continuous (Fm m) := by
        intro m
        have hline_cont : Continuous (fun t : ℝ =>
            (1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hU_line_cont : Continuous (fun t : ℝ =>
            U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I)) := by
          rw [continuous_iff_continuousAt]
          intro t
          have hhalf : 1 / 2 < ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I).re := by
            simp; linarith [hσ_pos m]
          exact ContinuousAt.comp (g := U)
            (f := fun u : ℝ => (1 / 2 : ℂ) + (σSeq m : ℂ) + (u : ℂ) * Complex.I)
            (hU_ana _ hhalf).continuousAt hline_cont.continuousAt
        have hU_line_ne : ∀ t : ℝ,
            U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
          intro t
          have hhalf : 1 / 2 < ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I).re := by
            simp; linarith [hσ_pos m]
          rw [(hU_half _ hhalf).1]
          exact Complex.exp_ne_zero _
        have hEUm_cont : Continuous (E_Um m) :=
          hU_line_cont.div (Complex.continuous_conj.comp hU_line_cont)
            (fun t => (map_ne_zero (starRingEnd ℂ)).mpr (hU_line_ne t))
        have hΘm_cont : Continuous (Θm_t m) := by
          refine continuous_tsum
            (u := fun k : ℕ => 2 * C₀ * r₀ ^ k)
            (fun k => by
              by_cases hk0 : k = 0
              · simp [hk0]; exact continuous_const
              · simp only [hk0, ↓reduceIte]
                exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
            ((summable_geometric_of_lt_one hr₀_pos.le hr₀_lt1).mul_left (2 * C₀))
            fun k t => ?_
          by_cases hk0 : k = 0
          · subst hk0; simp; positivity
          · simp only [hk0, ↓reduceIte, Real.norm_eq_abs]
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hexp_le : Real.exp (-primePowLog (p₀, k) * (1 / 2 + σSeq m)) ≤ r₀ ^ k := by
              dsimp [r₀]
              rw [← Real.exp_nat_mul]
              refine Real.exp_le_exp.mpr ?_
              unfold primePowLog
              dsimp only
              have hlog_nn : 0 ≤ Real.log (p₀ : ℝ) :=
                Real.log_nonneg (by exact_mod_cast p₀.2.one_lt.le)
              have hkl_nn : 0 ≤ (k : ℝ) * Real.log (p₀ : ℝ) :=
                mul_nonneg (Nat.cast_nonneg k) hlog_nn
              have hmul_nn : 0 ≤ ((k : ℝ) * Real.log (p₀ : ℝ)) * σSeq m :=
                mul_nonneg hkl_nn (hσ_pos m).le
              linarith [show -((k : ℝ) * Real.log (p₀ : ℝ)) * (1 / 2 + σSeq m) =
                (k : ℝ) * (-Real.log (p₀ : ℝ) / 2) - ((k : ℝ) * Real.log (p₀ : ℝ)) * σSeq m by ring]
            rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
              abs_of_nonneg (ha_nonneg p₀ k hk1), abs_of_pos (Real.exp_pos _)]
            calc 2 * a p₀ k * Real.exp (-primePowLog (p₀, k) * (1 / 2 + σSeq m)) *
                  |Real.sin (primePowLog (p₀, k) * t)|
                ≤ 2 * C₀ * r₀ ^ k * 1 := by
                  have h1 : 2 * a p₀ k ≤ 2 * C₀ := by
                    have := ha_p₀_bd k hk1
                    rw [abs_of_nonneg (ha_nonneg p₀ k hk1)] at this
                    linarith
                  have h2 : 2 * a p₀ k * Real.exp (-primePowLog (p₀, k) * (1 / 2 + σSeq m)) ≤
                      2 * C₀ * r₀ ^ k :=
                    mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
                  exact mul_le_mul h2 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
              _ = 2 * C₀ * r₀ ^ k := mul_one _
        have hΦm_cont : Continuous (Φ_mid_m m) :=
          continuous_finsetSum _ fun pk _ =>
            continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        exact hEUm_cont.sub
          ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hΘm_cont).mul continuous_const)).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hΦm_cont).mul continuous_const)))
      have hFm_int : ∀ m : ℕ, Integrable (fun t => ‖Fm m t‖ ^ 2) μ := fun m =>
        (((hFm_cont m).norm).pow 2).integrableOn_Ioc
      have hFm_bound : ∀ m : ℕ, ∫ t in Ioc T (2 * T), ‖Fm m t‖ ^ 2 ≤ α ^ 2 * T := by
        intro m
        obtain ⟨hΨ_int, hΨ_bd⟩ := infinite_tail_dyadic_im_L2_bound a ha_zero ha_nonneg
          hsum_half hbin_l2 J₀ isTail htail_ge (hσ_pos m) hT_ge1
        have hΨ_fn_eq :
            (fun t : ℝ =>
              (∑' pk : Nat.Primes × ℕ,
                @ite ℝ (isTail pk) (Classical.propDecidable (isTail pk))
                  (-2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σSeq m)) *
                    Real.sin (primePowLog pk * t)) 0) ^ 2) =
            (fun t : ℝ => (Ψ_tail_m m t) ^ 2) := by
          ext t; dsimp [Ψ_tail_m]
          congr 2; ext pk
          exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
        have hΨ_int' : Integrable (fun t : ℝ => (Ψ_tail_m m t) ^ 2) μ := by
          dsimp [μ]
          rwa [hΨ_fn_eq] at hΨ_int
        have hΨ_bd' : (∫ t in Ioc T (2 * T), (Ψ_tail_m m t) ^ 2) ≤
            960 * T * ∑' k : ℕ, (binSeq (k + J₀)) ^ 2 := by
          dsimp [binSeq]
          rwa [hΨ_fn_eq] at hΨ_bd
        have hpt_sq : ∀ t : ℝ, ‖Fm m t‖ ^ 2 ≤ (Ψ_tail_m m t) ^ 2 := by
          intro t
          rw [← sq_abs (Ψ_tail_m m t)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hFm_id m t) 2
        calc ∫ t in Ioc T (2 * T), ‖Fm m t‖ ^ 2
            ≤ ∫ t in Ioc T (2 * T), (Ψ_tail_m m t) ^ 2 :=
              integral_mono (hFm_int m) hΨ_int' hpt_sq
          _ ≤ 960 * T * ∑' k : ℕ, (binSeq (k + J₀)) ^ 2 := hΨ_bd'
          _ ≤ 960 * T * δ_tail :=
              mul_le_mul_of_nonneg_left hJ₀_tail (by positivity)
          _ = α ^ 2 * T := by dsimp [δ_tail]; ring
      have hσ_lim0 : Tendsto σSeq atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa only [σSeq, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
      have hΘm_lim : ∀ t : ℝ, Tendsto (fun m : ℕ => Θm_t m t) atTop (𝓝 (Θ₀_t t)) := by
        intro t
        let g_clamp : ℝ → ℝ := fun σ =>
          ∑' k : ℕ,
            if k = 0 then (0 : ℝ)
            else -2 * a p₀ k * Real.exp (-primePowLog (p₀, k) * (1 / 2 + max 0 σ)) *
              Real.sin (primePowLog (p₀, k) * t)
        have hg_cont : Continuous g_clamp := by
          refine continuous_tsum
            (u := fun k : ℕ => 2 * C₀ * r₀ ^ k)
            (fun k => by
              by_cases hk0 : k = 0
              · simp [hk0]; exact continuous_const
              · simp only [hk0, ↓reduceIte]
                exact (continuous_const.mul (Real.continuous_exp.comp
                  (continuous_const.mul (continuous_const.add
                    (continuous_const.max continuous_id))))).mul continuous_const)
            ((summable_geometric_of_lt_one hr₀_pos.le hr₀_lt1).mul_left (2 * C₀))
            fun k σ => ?_
          by_cases hk0 : k = 0
          · subst hk0; simp; positivity
          · simp only [hk0, ↓reduceIte, Real.norm_eq_abs]
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hexp_le : Real.exp (-primePowLog (p₀, k) * (1 / 2 + max 0 σ)) ≤ r₀ ^ k := by
              dsimp [r₀]; rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
              unfold primePowLog; dsimp only
              have hlog_nn : 0 ≤ Real.log (p₀ : ℝ) :=
                Real.log_nonneg (by exact_mod_cast p₀.2.one_lt.le)
              have hkl_nn : 0 ≤ (k : ℝ) * Real.log (p₀ : ℝ) :=
                mul_nonneg (Nat.cast_nonneg k) hlog_nn
              have hmax_nn : 0 ≤ max 0 σ := le_max_left 0 σ
              have hmul_nn : 0 ≤ ((k : ℝ) * Real.log (p₀ : ℝ)) * max 0 σ :=
                mul_nonneg hkl_nn hmax_nn
              linarith [show -((k : ℝ) * Real.log (p₀ : ℝ)) * (1 / 2 + max 0 σ) =
                (k : ℝ) * (-Real.log (p₀ : ℝ) / 2) -
                  ((k : ℝ) * Real.log (p₀ : ℝ)) * max 0 σ by ring]
            rw [abs_mul, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
              abs_of_nonneg (ha_nonneg p₀ k hk1), abs_of_pos (Real.exp_pos _)]
            have h1 : 2 * a p₀ k ≤ 2 * C₀ := by
              have := ha_p₀_bd k hk1
              rw [abs_of_nonneg (ha_nonneg p₀ k hk1)] at this
              linarith
            have h2 : 2 * a p₀ k * Real.exp (-primePowLog (p₀, k) * (1 / 2 + max 0 σ)) ≤
                2 * C₀ * r₀ ^ k :=
              mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
            calc 2 * a p₀ k * Real.exp (-primePowLog (p₀, k) * (1 / 2 + max 0 σ)) *
                  |Real.sin (primePowLog (p₀, k) * t)|
                ≤ 2 * C₀ * r₀ ^ k * 1 :=
                  mul_le_mul h2 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
              _ = 2 * C₀ * r₀ ^ k := mul_one _
        have hg0 : g_clamp 0 = Θ₀_t t := by
          dsimp [g_clamp, Θ₀_t, primePhaseSeries, primePhaseTerm]
          congr 1; ext k
          split_ifs with hk0
          · rfl
          · rw [max_self]
            have hrpow : r₀ ^ k = Real.exp (-primePowLog (p₀, k) * (1 / 2 + 0)) := by
              dsimp [r₀]; rw [← Real.exp_nat_mul]
              congr 1; unfold primePowLog; dsimp only; ring
            have hsin_arg : 2 * Real.pi * (k : ℝ) * ((Real.log (p₀ : ℝ) / (2 * Real.pi)) * t) =
                primePowLog (p₀, k) * t := by
              unfold primePowLog; dsimp only
              field_simp [Real.pi_ne_zero]
            rw [hrpow, hsin_arg]
        have hgm : (fun m : ℕ => g_clamp (σSeq m)) = (fun m : ℕ => Θm_t m t) := by
          ext m
          dsimp [g_clamp, Θm_t]
          congr 1; ext k
          rw [max_eq_right (hσ_pos m).le]
        rw [← hg0, ← hgm]
        exact hg_cont.continuousAt.tendsto.comp hσ_lim0
      have hΦm_lim : ∀ t : ℝ, Tendsto (fun m : ℕ => Φ_mid_m m t) atTop (𝓝 (Φ_mid0 t)) := by
        intro t
        have hc : Continuous (fun σ : ℝ =>
            ∑ pk ∈ F_low,
              -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + σ)) *
                Real.sin (primePowLog pk * t)) :=
          continuous_finsetSum _ fun pk _ =>
            (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.add continuous_id)))).mul continuous_const
        have h0 : (∑ pk ∈ F_low,
            -2 * a pk.1 pk.2 * Real.exp (-primePowLog pk * (1 / 2 + 0)) *
              Real.sin (primePowLog pk * t)) = Φ_mid0 t := by
          dsimp [Φ_mid0]
          refine Finset.sum_congr rfl fun pk _ => ?_
          have hhalf_eq : -primePowLog pk * (1 / 2 + 0) = -primePowLog pk / 2 := by ring
          rw [hhalf_eq]
        rw [← h0]
        exact hc.continuousAt.tendsto.comp hσ_lim0
      have hae_U := meromorphicNFOn_ae_boundary_tendsto hη U hU_mero hU2_ne hT_pos
      have hae_Fm_lim : ∀ᵐ (t : ℝ) ∂μ, Tendsto (fun m : ℕ => Fm m t) atTop (𝓝 (F0 t)) := by
        filter_upwards [hae_U] with t ⟨_, _, hEU_lim⟩
        dsimp [Fm, F0, E_p₀_0, E_mid_0]
        have h1 : Tendsto (fun m : ℕ => Complex.exp ((Θm_t m t : ℂ) * Complex.I))
            atTop (𝓝 (Complex.exp ((Θ₀_t t : ℂ) * Complex.I))) :=
          ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto).comp
            (hΘm_lim t)
        have h2 : Tendsto (fun m : ℕ => Complex.exp ((Φ_mid_m m t : ℂ) * Complex.I))
            atTop (𝓝 (Complex.exp ((Φ_mid0 t : ℂ) * Complex.I))) :=
          ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto).comp
            (hΦm_lim t)
        exact hEU_lim.sub (h1.mul h2)
      obtain ⟨hF0_sq_int, hF0_sq_bd⟩ := fatou_dyadic_L2_boundary_transfer
        (by positivity : 0 ≤ α ^ 2 * T) Fm F0 hFm_int hFm_bound hae_Fm_lim
      have hF0_meas : AEStronglyMeasurable (fun t => ‖F0 t‖) μ :=
        (aestronglyMeasurable_of_tendsto_ae atTop
          (fun m => (hFm_cont m).aestronglyMeasurable) hae_Fm_lim).norm
      exact l2_to_l1_dyadic_amgm hT_pos hα_pos F0 hF0_meas hF0_sq_int hF0_sq_bd
    have hEmid_prod : ∀ t : ℝ,
        E_mid_0 t = ∏ q ∈ S_mid, G_mid q ((Real.log (q : ℝ) / (2 * Real.pi)) * t) := by
      intro t
      dsimp [E_mid_0, G_mid]
      rw [← Complex.exp_sum]
      congr 1
      have hmap : ∀ pk ∈ F_low, Prod.fst pk ∈ S_mid :=
        fun pk hpk => Finset.mem_image_of_mem Prod.fst hpk
      have hfib : Φ_mid0 t =
          ∑ q ∈ S_mid, Θ_mid q ((Real.log (q : ℝ) / (2 * Real.pi)) * t) := by
        dsimp [Φ_mid0, Θ_mid]
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun pk hpk => ?_
        have hpq : pk.1 = q := (Finset.mem_filter.mp hpk).2
        congr 1
        have harg : 2 * Real.pi * (pk.2 : ℝ) * ((Real.log (q : ℝ) / (2 * Real.pi)) * t) =
            primePowLog pk * t := by
          rw [← hpq]; unfold primePowLog
          field_simp [Real.pi_ne_zero]
        rw [harg]
      rw [hfib, Complex.ofReal_sum, Finset.sum_mul]
    let P_bad : ℝ → ℂ := fun t =>
      ∑ r_idx ∈ R_bad, d_bad r_idx *
        Complex.exp (↑((∑ q ∈ S_bad, (m_bad r_idx q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)
    let P_mid : ℝ → ℂ := fun t =>
      ∑ r_idx ∈ R_mid, d_mid r_idx *
        Complex.exp (↑((∑ q ∈ S_mid, (m_mid r_idx q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)
    let P_tot : ℝ → ℂ := fun t =>
      ∑ r_idx ∈ R_tot, d_tot r_idx *
        Complex.exp (↑((∑ q ∈ S', (m_tot r_idx q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)
    let hcont_p₀ : Continuous (primePhaseSeries (a p₀) r₀) :=
      continuous_iff_continuousAt.mpr fun x => (hd1_p₀ x).continuousAt
    let f_p₀ := expPhaseMap (primePhaseSeries (a p₀) r₀) hper_p₀ hcont_p₀
    have hf_eq : hGp₀.toCircleMap = f_p₀ :=
      PeriodicUnimodularC2.ofRealPhase_toCircleMap_eq _ _ _ hper_p₀ hd1_p₀ hd2_p₀ hcont2_p₀
    let P_p₀ : ℝ → ℂ := fun t =>
      ∑ n ∈ BF, fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) n *
        Complex.exp (↑((n : ℝ) * Real.log (p₀ : ℝ) * t) * Complex.I)
    have hPbad_norm : ∀ t : ℝ, ‖P_bad t‖ ≤ M_bad := by
      intro t; dsimp [P_bad, M_bad]
      calc ‖∑ r_idx ∈ R_bad, d_bad r_idx *
            Complex.exp (↑((∑ q ∈ S_bad, (m_bad r_idx q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖
          ≤ ∑ r_idx ∈ R_bad, ‖d_bad r_idx *
              Complex.exp (↑((∑ q ∈ S_bad, (m_bad r_idx q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ R_bad, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hd_bad r hr
        _ = (R_bad.card : ℝ) := by simp
        _ ≤ (R_bad.card : ℝ) + 1 := by linarith
    have hPtot_norm : ∀ t : ℝ, ‖P_tot t‖ ≤ M_tot := by
      intro t; dsimp [P_tot, M_tot]
      calc ‖∑ r_idx ∈ R_tot, d_tot r_idx *
            Complex.exp (↑((∑ q ∈ S', (m_tot r_idx q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖
          ≤ ∑ r_idx ∈ R_tot, ‖d_tot r_idx *
              Complex.exp (↑((∑ q ∈ S', (m_tot r_idx q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r ∈ R_tot, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hd_tot r hr
        _ = (R_tot.card : ℝ) := by simp
        _ ≤ (R_tot.card : ℝ) + 1 := by linarith
    have hprod_BF_Rtot : ∀ t : ℝ,
        P_p₀ t * P_tot t =
          ∑ p ∈ BF ×ˢ R_tot,
            (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) p.1 * d_tot p.2) *
              Complex.exp (↑(((p.1 : ℝ) * Real.log (p₀ : ℝ) +
                ∑ q ∈ S', (m_tot p.2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I) := by
      intro t
      dsimp [P_p₀, P_tot]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      calc (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) n *
              Complex.exp (↑((n : ℝ) * Real.log (p₀ : ℝ) * t) * Complex.I)) *
            (d_tot r * Complex.exp (↑((∑ q ∈ S', (m_tot r q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I))
          = (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) n * d_tot r) *
              (Complex.exp (↑((n : ℝ) * Real.log (p₀ : ℝ) * t) * Complex.I) *
                Complex.exp (↑((∑ q ∈ S', (m_tot r q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)) := by
              ring
        _ = (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) n * d_tot r) *
              Complex.exp (↑(((n : ℝ) * Real.log (p₀ : ℝ) +
                ∑ q ∈ S', (m_tot r q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I) := by
              congr 1
              rw [← Complex.exp_add]
              congr 1; push_cast; ring
    have hpt_4way : ∀ t : ℝ,
        ‖c * Complex.exp (↑(b * t) * Complex.I) -
            ∑ p ∈ BF ×ˢ R_tot,
              (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) p.1 * d_tot p.2) *
                Complex.exp (↑(((p.1 : ℝ) * Real.log (p₀ : ℝ) +
                  ∑ q ∈ S', (m_tot p.2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖ ≤
          ‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖ +
            M_bad * ‖F0 t‖ + ε / 4 + ε / 4 := by
      intro t
      rw [← hprod_BF_Rtot t]
      have hP_comb : P_bad t * P_mid t = P_tot t := hcomb_tot t
      have hdecomp :
          c * Complex.exp (↑(b * t) * Complex.I) - P_p₀ t * P_tot t =
            (c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t) +
              (F0 t * P_bad t) +
              (E_p₀_0 t * (E_mid_0 t - P_mid t) * P_bad t) +
              ((E_p₀_0 t - P_p₀ t) * P_tot t) := by
        dsimp [F0]
        rw [← hP_comb]
        ring
      rw [hdecomp]
      have h2 : ‖F0 t * P_bad t‖ ≤ M_bad * ‖F0 t‖ := by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hPbad_norm t) (norm_nonneg _)
      have hαM_eq : α * M_bad = ε / 4 := by
        dsimp [α]
        have hne : M_bad ≠ 0 := hM_bad_pos.ne'
        field_simp
      have h3 : ‖E_p₀_0 t * (E_mid_0 t - P_mid t) * P_bad t‖ ≤ ε / 4 := by
        rw [norm_mul, norm_mul]
        have hEp0_1 : ‖E_p₀_0 t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        rw [hEp0_1, one_mul, hEmid_prod t]
        calc ‖(∏ q ∈ S_mid, G_mid q ((Real.log (q : ℝ) / (2 * Real.pi)) * t)) - P_mid t‖ *
              ‖P_bad t‖
            ≤ α * M_bad :=
              mul_le_mul (happ_mid t) (hPbad_norm t) (norm_nonneg _) hα_pos.le
          _ = ε / 4 := hαM_eq
      have h4 : ‖(E_p₀_0 t - P_p₀ t) * P_tot t‖ ≤ ε / 4 := by
        rw [norm_mul]
        have hBF_t := hBF_approx ((Real.log (p₀ : ℝ) / (2 * Real.pi)) * t)
        have hPp0_eq :
            (∑ n ∈ BF, fourierCoeff hGp₀.toCircleMap n *
              Complex.exp (↑(2 * Real.pi * (n : ℝ) *
                ((Real.log (p₀ : ℝ) / (2 * Real.pi)) * t)) * Complex.I)) = P_p₀ t := by
          dsimp [P_p₀]
          refine Finset.sum_congr rfl fun n _ => ?_
          have hfc : fourierCoeff hGp₀.toCircleMap n =
              fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) n := by
            rw [hf_eq]
          rw [hfc]
          congr 2
          have harg : 2 * Real.pi * (n : ℝ) * ((Real.log (p₀ : ℝ) / (2 * Real.pi)) * t) =
              (n : ℝ) * Real.log (p₀ : ℝ) * t := by
            field_simp [Real.pi_ne_zero]
          rw [harg]
        rw [hPp0_eq] at hBF_t
        have hεM_nn : 0 ≤ (ε / 4) / M_tot :=
          div_nonneg (div_nonneg hε.le (by norm_num)) hM_tot_pos.le
        calc ‖E_p₀_0 t - P_p₀ t‖ * ‖P_tot t‖
            ≤ ((ε / 4) / M_tot) * M_tot :=
              mul_le_mul hBF_t (hPtot_norm t) (norm_nonneg _) hεM_nn
          _ = ε / 4 := div_mul_cancel₀ (ε / 4) hM_tot_pos.ne'
      calc ‖(c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t) +
              F0 t * P_bad t +
              E_p₀_0 t * (E_mid_0 t - P_mid t) * P_bad t +
              (E_p₀_0 t - P_p₀ t) * P_tot t‖
          ≤ ‖(c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t) +
              F0 t * P_bad t +
              E_p₀_0 t * (E_mid_0 t - P_mid t) * P_bad t‖ +
              ‖(E_p₀_0 t - P_p₀ t) * P_tot t‖ := norm_add_le _ _
        _ ≤ (‖(c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t) +
              F0 t * P_bad t‖ +
              ‖E_p₀_0 t * (E_mid_0 t - P_mid t) * P_bad t‖) +
              ‖(E_p₀_0 t - P_p₀ t) * P_tot t‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖ +
              ‖F0 t * P_bad t‖) +
              ‖E_p₀_0 t * (E_mid_0 t - P_mid t) * P_bad t‖) +
              ‖(E_p₀_0 t - P_p₀ t) * P_tot t‖ :=
            add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
        _ ≤ ((‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖ +
              M_bad * ‖F0 t‖) + ε / 4) + ε / 4 :=
            add_le_add (add_le_add (add_le_add le_rfl h2) h3) h4
    have hEU0_meas : AEStronglyMeasurable E_U0 μ := by
      have hae_U := meromorphicNFOn_ae_boundary_tendsto hη U hU_mero hU2_ne hT_pos
      let σSeq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
      have hEm_cont : ∀ m : ℕ, Continuous (fun t : ℝ =>
          U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I))) := by
        intro m
        have hσm : 0 < σSeq m := by dsimp [σSeq]; positivity
        have hlc : Continuous (fun t : ℝ =>
            (1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        have hUc : Continuous (fun t : ℝ =>
            U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I)) := by
          rw [continuous_iff_continuousAt]; intro t
          have hh : 1 / 2 < ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I).re := by
            simp; linarith
          exact ContinuousAt.comp (g := U)
            (f := fun u : ℝ => (1 / 2 : ℂ) + (σSeq m : ℂ) + (u : ℂ) * Complex.I)
            (hU_ana _ hh).continuousAt hlc.continuousAt
        have hUnz : ∀ t : ℝ, U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
          intro t
          have hh : 1 / 2 < ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I).re := by
            simp; linarith
          rw [(hU_half _ hh).1]; exact Complex.exp_ne_zero _
        exact hUc.div (Complex.continuous_conj.comp hUc)
          (fun t => (map_ne_zero (starRingEnd ℂ)).mpr (hUnz t))
      exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun m => (hEm_cont m).aestronglyMeasurable)
        (hae_U.mono fun _ h => h.2.2)
    have hFE_int : Integrable
        (fun t : ℝ => ‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖) μ := by
      have hc_cont : Continuous (fun t : ℝ => c * Complex.exp (↑(b * t) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
      have hPb_cont : Continuous P_bad :=
        continuous_finsetSum _ fun r _ =>
          continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
      have hmeas : AEStronglyMeasurable
          (fun t : ℝ => ‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖) μ :=
        (hc_cont.aestronglyMeasurable.sub (hEU0_meas.mul hPb_cont.aestronglyMeasurable)).norm
      have hae_bd : ∀ᵐ t ∂μ,
          ‖‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖‖ ≤ 1 + M_bad := by
        filter_upwards [meromorphicNFOn_ae_boundary_tendsto hη U hU_mero hU2_ne hT_pos] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖
            ≤ ‖c * Complex.exp (↑(b * t) * Complex.I)‖ + ‖E_U0 t * P_bad t‖ := norm_sub_le _ _
          _ = 1 + ‖E_U0 t‖ * ‖P_bad t‖ := by
              rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul]
          _ ≤ 1 + 1 * M_bad := by
              rw [ht.2.1]; exact add_le_add le_rfl (by linarith [hPbad_norm t])
          _ = 1 + M_bad := by ring
      exact Integrable.mono' (integrable_const (1 + M_bad)) hmeas hae_bd
    have hLHS_int : Integrable
        (fun t : ℝ =>
          ‖c * Complex.exp (↑(b * t) * Complex.I) -
            ∑ p ∈ BF ×ˢ R_tot,
              (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) p.1 * d_tot p.2) *
                Complex.exp (↑(((p.1 : ℝ) * Real.log (p₀ : ℝ) +
                  ∑ q ∈ S', (m_tot p.2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖) μ := by
      have hcont : Continuous (fun t : ℝ =>
          ‖c * Complex.exp (↑(b * t) * Complex.I) -
            ∑ p ∈ BF ×ˢ R_tot,
              (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) p.1 * d_tot p.2) *
                Complex.exp (↑(((p.1 : ℝ) * Real.log (p₀ : ℝ) +
                  ∑ q ∈ S', (m_tot p.2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖) :=
        ((continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))).sub
          (continuous_finsetSum _ fun p _ =>
            continuous_const.mul (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
                continuous_const)))).norm
      exact hcont.integrableOn_Ioc
    have hμ_len : μ.real Set.univ = T := volume_restrict_Ioc_real_univ hT_pos
    have hint_cmp :
        (∫ t,
          ‖c * Complex.exp (↑(b * t) * Complex.I) -
            ∑ p ∈ BF ×ˢ R_tot,
              (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) p.1 * d_tot p.2) *
                Complex.exp (↑(((p.1 : ℝ) * Real.log (p₀ : ℝ) +
                  ∑ q ∈ S', (m_tot p.2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖ ∂μ) ≤
        (∫ t, ‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖ ∂μ) +
          M_bad * (∫ t, ‖F0 t‖ ∂μ) + T * (ε / 4) + T * (ε / 4) := by
      have hcmp := integral_le_four_add hLHS_int hFE_int hL1_F0.1
        (integrable_const (ε / 4)) (integrable_const (ε / 4)) hpt_4way
      rwa [hμ_len] at hcmp
    have hFE_T := hFE T hT_ge
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)] at hFE_T ⊢
    have hF0_T := hL1_F0.2
    rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)] at hF0_T
    change (1 / T) * (∫ t, ‖c * Complex.exp (↑(b * t) * Complex.I) - E_U0 t * P_bad t‖ ∂μ) ≤ ε / 4
      at hFE_T
    change (1 / T) * (∫ t, ‖F0 t‖ ∂μ) ≤ α at hF0_T
    change (1 / T) * (∫ t,
        ‖c * Complex.exp (↑(b * t) * Complex.I) -
          ∑ p ∈ BF ×ˢ R_tot,
            (fourierCoeff (f_p₀ : AddCircle (1 : ℝ) → ℂ) p.1 * d_tot p.2) *
              Complex.exp (↑(((p.1 : ℝ) * Real.log (p₀ : ℝ) +
                ∑ q ∈ S', (m_tot p.2 q : ℝ) * Real.log (q : ℝ)) * t) * Complex.I)‖ ∂μ) ≤ ε
    have hmul_cmp := mul_le_mul_of_nonneg_left hint_cmp (by positivity : 0 ≤ 1 / T)
    have hsplit_mul : ∀ I1 I2 : ℝ,
        (1 / T) * (I1 + M_bad * I2 + T * (ε / 4) + T * (ε / 4)) =
          (1 / T) * I1 + M_bad * ((1 / T) * I2) + ε / 4 + ε / 4 := by
      intro I1 I2
      field_simp [hT_pos.ne']
    rw [hsplit_mul] at hmul_cmp
    have hMα_eq : M_bad * α = ε / 4 := by
      dsimp [α]
      have hne : M_bad ≠ 0 := hM_bad_pos.ne'
      field_simp
    have hM_F0 : M_bad * ((1 / T) * ∫ t, ‖F0 t‖ ∂μ) ≤ ε / 4 :=
      (mul_le_mul_of_nonneg_left hF0_T hM_bad_pos.le).trans_eq hMα_eq
    linarith
  have hall_a_zero : ∀ p : Nat.Primes, ∀ k : ℕ, a p k = 0 := by
    intro p k
    by_cases hp : p ∈ S_bad
    · exact ha_bad p hp k
    · rcases eq_or_ne k 0 with rfl | hk
      · exact ha_zero p
      · exact hgood_zero p hp k (Nat.pos_of_ne_zero hk)
  refine ⟨hall_a_zero, ?_⟩
  have hU_one_half : ∀ s : ℂ, 1 / 2 < s.re → U s = 1 := by
    intro s hs
    rw [(hU_half s hs).1]
    have h0 : (∑' pk : Nat.Primes × ℕ,
        (a pk.1 pk.2 : ℂ) * Complex.exp (-(primePowLog pk : ℂ) * s)) = 0 := by
      simp [hall_a_zero]
    rw [h0, Complex.exp_zero]
  exact meromorphicNFOn_eq_one_of_halfPlane hη U hU_mero hU_one_half

private lemma norm_finset_prod_eq_one {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, ‖g i‖ = 1) : ‖∏ i ∈ s, g i‖ = 1 := by
  classical
  revert hg
  refine Finset.induction_on s (fun _ => by simp) (fun a s ha ih hg => ?_)
  rw [Finset.prod_insert ha, norm_mul, hg a (Finset.mem_insert_self a s),
    ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), mul_one]

private lemma ae_finset_ball {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (P : ι → ℝ → Prop) (hP : ∀ i ∈ s, ∀ᵐ (t : ℝ) ∂μ, P i t) :
    ∀ᵐ (t : ℝ) ∂μ, ∀ i ∈ s, P i t := by
  classical
  revert hP
  refine Finset.induction_on s (fun _ => Eventually.of_forall fun _ i hi => by simp at hi)
    (fun a s ha ih hP => ?_)
  have ha1 := hP a (Finset.mem_insert_self a s)
  have hs1 := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
  filter_upwards [ha1, hs1] with t hta hts i hi
  rcases Finset.mem_insert.mp hi with rfl | his
  · exact hta
  · exact hts i his

/-- **Concrete Bad-Place Linear Euler-Factor Reduction to `hFE_phase` (Without Bad-Place Ramanujan)**:
Suppose `U` is in meromorphic normal form on `{s | 1 / 2 - η < s.re}` (`η > 0`) with `U 2 ≠ 0`,
and on `Re(s) = 1 / 2` satisfies the exact functional-equation identity a.e. (`∀ᵐ t : ℝ`):
`(U(1/2 + i t) / conj(U(1/2 + i t))) * ∏_{l : Fin L} ((1 - conj(u l) z_l⁻¹) / (1 - u l z_l)) = c₀ exp(i b₀ t)`
where `z_l = exp(i (f l : ℝ) (log (q l)) t)`, `q l ∈ S_bad`, and `u l ∈ ℂ` are **arbitrary**
(both tempered `‖u l‖ = 1` and non-tempered `‖u l‖ ≠ 1`, assuming `1 - u l z_l ≠ 0` a.e. when
`‖u l‖ = 1`). Then there exist `(c, hc : ‖c‖ = 1, b)` satisfying `hFE_phase`. -/
theorem badPlace_eulerFactors_satisfy_FE_phase
    {η : ℝ} (hη : 0 < η) (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU2_ne : U (2 : ℂ) ≠ 0)
    (S_bad : Finset Nat.Primes)
    {L : ℕ} (q : Fin L → Nat.Primes) (hq : ∀ l, q l ∈ S_bad)
    (f : Fin L → ℕ) (u : Fin L → ℂ)
    (hae_nz : ∀ l : Fin L, ‖u l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u l * Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L,
          (1 - starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) /
            (1 - u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    ∃ (c : ℂ) (_ : ‖c‖ = 1) (b : ℝ),
      ∀ ε_fe : ℝ, 0 < ε_fe →
        ∃ (R_bad : Finset ℕ) (m_bad : ℕ → Nat.Primes → ℤ)
          (_ : ∀ r1 ∈ R_bad, ∀ r2 ∈ R_bad, (∀ p ∈ S_bad, m_bad r1 p = m_bad r2 p) → r1 = r2)
          (d_bad : ℕ → ℂ) (_ : ∀ r_idx ∈ R_bad, ‖d_bad r_idx‖ ≤ 1)
          (T0 : ℝ) (_ : 1 ≤ T0),
          ∀ T : ℝ, T0 ≤ T →
            (1 / T) * (∫ t in T..(2 * T),
              ‖c * Complex.exp (↑(b * t) * Complex.I) -
                (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
                  starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
                  (∑ r_idx ∈ R_bad, d_bad r_idx *
                    Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
                      Complex.I))‖) ≤ ε_fe := by
  let U_unit : Finset (Fin L) := Finset.univ.filter (fun l => ‖u l‖ = 1)
  let U_non : Finset (Fin L) := Finset.univ.filter (fun l => ‖u l‖ ≠ 1)
  let c : ℂ := c₀ * ∏ l ∈ U_unit, (-(u l))
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    rw [norm_mul, hc₀, one_mul]
    refine norm_finset_prod_eq_one U_unit (fun l => -(u l)) fun l hl => ?_
    rw [norm_neg]
    exact (Finset.mem_filter.mp hl).2
  let b : ℝ := b₀ + ∑ l ∈ U_unit, (f l : ℝ) * Real.log (q l : ℝ)
  refine ⟨c, hc_norm, b, fun ε_fe hε_fe => ?_⟩
  let factorF : Fin L → ℝ → ℂ := fun l y =>
    (1 - starRingEnd ℂ (u l) * Complex.exp (↑(-2 * Real.pi * (f l : ℝ) * y) * Complex.I)) /
      (1 - u l * Complex.exp (↑(2 * Real.pi * (f l : ℝ) * y) * Complex.I))
  let G_bad : Nat.Primes → ℝ → ℂ := fun p y =>
    ∏ l ∈ U_non.filter (fun l => q l = p), factorF l y
  have hG_bad : ∀ p ∈ S_bad, PeriodicUnimodularC2 (G_bad p) := by
    intro p _
    refine PeriodicUnimodularC2.finsetProd _ factorF fun l hl => ?_
    have hnu : ‖u l‖ ≠ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    exact PeriodicUnimodularC2.ofBadPlaceLinearFactor (f l) hnu
  obtain ⟨R_bad, m_bad, hdist_bad, d_bad, hd_bad, happ_bad⟩ :=
    multiPrime_unimodular_product_approx S_bad G_bad hG_bad hε_fe
  refine ⟨R_bad, m_bad, hdist_bad, d_bad, hd_bad, 1, le_rfl, fun T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
  have hae_all_nz : ∀ᵐ (t : ℝ) ∂volume, ∀ l ∈ U_unit,
      1 - u l * Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) ≠ 0 :=
    ae_finset_ball U_unit _ (fun l hl => hae_nz l (Finset.mem_filter.mp hl).2)
  have hae_reduced : ∀ᵐ (t : ℝ) ∂μ,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)) =
      c * Complex.exp (↑(b * t) * Complex.I) := by
    filter_upwards [ae_restrict_of_ae hFE_exact, ae_restrict_of_ae hae_all_nz] with t hfe hnz
    have hsplit_L :
        (∏ l : Fin L,
          (1 - starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) /
            (1 - u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) =
        (∏ l ∈ U_unit, (-(starRingEnd ℂ (u l)) *
            Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) *
          (∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)) := by
      have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin L => ‖u l‖ = 1)
        (fun l =>
          (1 - starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) /
            (1 - u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)))).symm
      rw [hpart]
      congr 1
      · refine Finset.prod_congr rfl fun l hl => ?_
        have hu1 : ‖u l‖ = 1 := (Finset.mem_filter.mp hl).2
        let z : ℂ := Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)
        have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        have hz_inv : Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) = z⁻¹ := by
          dsimp [z]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [hz_inv, badPlace_unit_circle_monomial hu1 hz1 (hnz l hl), neg_mul]
      · dsimp [G_bad, U_non, factorF]
        have hmaps : ∀ l ∈ Finset.univ.filter (fun l : Fin L => ¬‖u l‖ = 1), q l ∈ S_bad :=
          fun l _ => hq l
        rw [← Finset.prod_fiberwise_of_maps_to hmaps]
        refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun l hl => ?_
        have hql : q l = p := (Finset.mem_filter.mp hl).2
        have ha1 : -2 * Real.pi * (f l : ℝ) * ((Real.log (p : ℝ) / (2 * Real.pi)) * t) =
            -(f l : ℝ) * Real.log (q l : ℝ) * t := by
          rw [← hql]; field_simp [Real.pi_ne_zero]
        have ha2 : 2 * Real.pi * (f l : ℝ) * ((Real.log (p : ℝ) / (2 * Real.pi)) * t) =
            (f l : ℝ) * Real.log (q l : ℝ) * t := by
          rw [← hql]; field_simp [Real.pi_ne_zero]
        rw [ha1, ha2]
    rw [hsplit_L, ← mul_assoc] at hfe
    have hunit_inv :
        (∏ l ∈ U_unit, (-(starRingEnd ℂ (u l)) *
            Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) *
          (∏ l ∈ U_unit, (-(u l) *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l hl => ?_
      have hu1 : ‖u l‖ = 1 := (Finset.mem_filter.mp hl).2
      have hconj_mul : starRingEnd ℂ (u l) * u l = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; norm_num
      have hexp_mul :
          Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have h0 : ↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I +
            ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero]
      calc (-(starRingEnd ℂ (u l)) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) *
            (-(u l) * Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))
          = (starRingEnd ℂ (u l) * u l) *
              (Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) *
                Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) := by ring
        _ = 1 := by rw [hconj_mul, hexp_mul, mul_one]
    have hrhs_mul :
        (c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) *
          (∏ l ∈ U_unit, (-(u l) *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) =
        c * Complex.exp (↑(b * t) * Complex.I) := by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      dsimp [c, b]
      have hexp_eq :
          Complex.exp (↑(b₀ * t) * Complex.I) *
            Complex.exp (∑ l ∈ U_unit, ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) =
          Complex.exp (↑((b₀ + ∑ l ∈ U_unit, (f l : ℝ) * Real.log (q l : ℝ)) * t) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      calc (c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) *
            ((∏ l ∈ U_unit, -u l) *
              Complex.exp (∑ l ∈ U_unit, ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))
          = (c₀ * ∏ l ∈ U_unit, -u l) *
              (Complex.exp (↑(b₀ * t) * Complex.I) *
                Complex.exp (∑ l ∈ U_unit, ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) := by
              ring
        _ = (c₀ * ∏ l ∈ U_unit, -u l) *
              Complex.exp (↑((b₀ + ∑ l ∈ U_unit, (f l : ℝ) * Real.log (q l : ℝ)) * t) * Complex.I) := by
              rw [hexp_eq]
    have hmul := congrArg
      (fun w => w * (∏ l ∈ U_unit, (-(u l) *
        Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)))) hfe
    rw [hrhs_mul] at hmul
    have hlhs_cancel :
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
          ∏ l ∈ U_unit, -starRingEnd ℂ (u l) *
            Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) *
          (∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)) *
          (∏ l ∈ U_unit, -u l *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) =
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)) *
          ((∏ l ∈ U_unit, -starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) *
            (∏ l ∈ U_unit, -u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) := by ring
    rw [hlhs_cancel, hunit_inv, mul_one] at hmul
    exact hmul
  have hae_U := meromorphicNFOn_ae_boundary_tendsto hη U hU_mero hU2_ne hT_pos
  have hae_pt : ∀ᵐ (t : ℝ) ∂μ,
      ‖c * Complex.exp (↑(b * t) * Complex.I) -
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∑ r_idx ∈ R_bad, d_bad r_idx *
            Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
              Complex.I))‖ ≤ ε_fe := by
    filter_upwards [hae_reduced, hae_U] with t hred ⟨_, hnorm1, _⟩
    rw [← hred, ← mul_sub, norm_mul, hnorm1, one_mul]
    exact happ_bad t
  let prodBad : ℝ → ℂ := fun t =>
    ∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)
  have hprod_cont : Continuous prodBad :=
    continuous_finsetProd S_bad fun p hp =>
      (hG_bad p hp).continuous_G.comp (continuous_const.mul continuous_id)
  have hprod_unit : ∀ t : ℝ, ‖prodBad t‖ = 1 := by
    intro t; dsimp [prodBad]
    exact norm_finset_prod_eq_one S_bad _ fun p hp => (hG_bad p hp).hunit _
  have hEU_meas : AEStronglyMeasurable
      (fun t : ℝ => U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) μ := by
    have hcts : Continuous (fun t : ℝ =>
        (c * Complex.exp (↑(b * t) * Complex.I)) / prodBad t) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))).div hprod_cont
        (fun t => norm_ne_zero_iff.mp (by rw [hprod_unit t]; exact one_ne_zero))
    refine hcts.aestronglyMeasurable.congr ?_
    filter_upwards [hae_reduced] with t hred
    change (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
      starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) * prodBad t =
      c * Complex.exp (↑(b * t) * Complex.I) at hred
    have hne : prodBad t ≠ 0 := norm_ne_zero_iff.mp (by rw [hprod_unit t]; exact one_ne_zero)
    exact ((eq_div_iff hne).mpr hred).symm
  have hdiff_meas : AEStronglyMeasurable
      (fun t : ℝ =>
        ‖c * Complex.exp (↑(b * t) * Complex.I) -
          (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
            (∑ r_idx ∈ R_bad, d_bad r_idx *
              Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
                Complex.I))‖) μ := by
    have hc_cont : Continuous (fun t : ℝ => c * Complex.exp (↑(b * t) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))
    have hPb_cont : Continuous (fun t : ℝ =>
        ∑ r_idx ∈ R_bad, d_bad r_idx *
          Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
            Complex.I)) :=
      continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const))
    exact (hc_cont.aestronglyMeasurable.sub (hEU_meas.mul hPb_cont.aestronglyMeasurable)).norm
  have hdiff_int : Integrable
      (fun t : ℝ =>
        ‖c * Complex.exp (↑(b * t) * Complex.I) -
          (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
            (∑ r_idx ∈ R_bad, d_bad r_idx *
              Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
                Complex.I))‖) μ :=
    Integrable.mono' (integrable_const ε_fe) hdiff_meas
      (hae_pt.mono fun t ht => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact ht)
  have hμ_len : μ.real Set.univ = T := by
    simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  have hint_le :
      (∫ t, ‖c * Complex.exp (↑(b * t) * Complex.I) -
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∑ r_idx ∈ R_bad, d_bad r_idx *
            Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
              Complex.I))‖ ∂μ) ≤ T * ε_fe := by
    calc _ ≤ ∫ _t, ε_fe ∂μ := integral_mono_ae hdiff_int (integrable_const ε_fe) hae_pt
      _ = T * ε_fe := by rw [integral_const, hμ_len, smul_eq_mul]
  calc (1 / T) * ∫ t, ‖c * Complex.exp (↑(b * t) * Complex.I) -
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∑ r_idx ∈ R_bad, d_bad r_idx *
            Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
              Complex.I))‖ ∂μ
      ≤ (1 / T) * (T * ε_fe) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ε_fe := by field_simp [hT_pos.ne']

/-- **Direct Euler-Factor Corollary of `meromorphic_nonneg_dirichlet_phase_rigidity`**:
Under the hypotheses of `meromorphic_nonneg_dirichlet_phase_rigidity` together with the exact
critical-line bad-place linear Euler-factor functional equation of
`badPlace_eulerFactors_satisfy_FE_phase` (allowing both tempered and non-tempered bad-place
parameters without bad-place Ramanujan), `a p k = 0` for all `(p, k)` and `U s = 1` for all
`s` with `1 / 2 - η < s.re`. -/
theorem meromorphic_nonneg_dirichlet_eulerFactor_rigidity
    {η σ₁ C₀ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁) (hC₀ : 0 ≤ C₀)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (a : Nat.Primes → ℕ → ℝ)
    (ha_zero : ∀ p, a p 0 = 0)
    (ha_nonneg : ∀ p k, 1 ≤ k → 0 ≤ a p k)
    (ha_bound : ∀ p k, 1 ≤ k → a p k ≤ C₀ / (k : ℝ))
    (S_bad : Finset Nat.Primes)
    (ha_bad : ∀ p ∈ S_bad, ∀ k, a p k = 0)
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (a pk.1 pk.2 : ℂ) * Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L : ℕ} (q : Fin L → Nat.Primes) (hq : ∀ l, q l ∈ S_bad)
    (f : Fin L → ℕ) (u : Fin L → ℂ)
    (hae_nz : ∀ l : Fin L, ‖u l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u l * Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L,
          (1 - starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) /
            (1 - u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ p : Nat.Primes, ∀ k : ℕ, a p k = 0) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have hsum_init : ∀ σ : ℝ, σ₁ < σ →
      Summable (fun pk : Nat.Primes × ℕ => a pk.1 pk.2 * Real.exp (-primePowLog pk * σ)) :=
    fun σ hσ => summable_dirichlet_log_of_inv_k_bound a ha_zero ha_nonneg hC₀ ha_bound
      (lt_of_le_of_lt hσ₁ hσ)
  have ha_all_nn : ∀ pk : Nat.Primes × ℕ, 0 ≤ a pk.1 pk.2 := by
    intro ⟨p, k⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp [ha_zero p]
    · exact ha_nonneg p k (Nat.pos_of_ne_zero hk)
  obtain ⟨_, _, hU_half⟩ :=
    landau_nonneg_exp_dirichlet_halfPlane
      (fun pk : Nat.Primes × ℕ => a pk.1 pk.2) primePowLog
      ha_all_nn primePowLog_nonneg (by linarith : (1 / 2 : ℝ) ≤ σ₁)
      hsum_init U hU_ana hU_exp
  have hU2_ne : U (2 : ℂ) ≠ 0 := by
    rw [(hU_half (2 : ℂ) (by norm_num)).1]
    exact Complex.exp_ne_zero _
  obtain ⟨c, hc, b, hFE_phase⟩ :=
    badPlace_eulerFactors_satisfy_FE_phase hη U hU_mero hU2_ne S_bad q hq f u hae_nz
      c₀ hc₀ b₀ hFE_exact
  exact meromorphic_nonneg_dirichlet_phase_rigidity hη hσ₁ hC₀ U hU_mero hU_ana
    a ha_zero ha_nonneg ha_bound S_bad ha_bad hU_exp c hc b hFE_phase

/-- **Asymptotic-Archimedean Upgrade of `meromorphic_nonneg_dirichlet_eulerFactor_rigidity`**:
Allows the archimedean phase factor `E_arch : ℝ → ℂ` in the critical-line functional equation to
be **any** function converging to a unit-modulus constant `c₀` (`‖c₀‖ = 1`) as `t → +∞`
(`Tendsto E_arch atTop (𝓝 c₀)`), rather than requiring `E_arch t = c₀` identically. -/
theorem meromorphic_nonneg_dirichlet_archimedean_eulerFactor_rigidity
    {η σ₁ C₀ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁) (hC₀ : 0 ≤ C₀)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (a : Nat.Primes → ℕ → ℝ)
    (ha_zero : ∀ p, a p 0 = 0)
    (ha_nonneg : ∀ p k, 1 ≤ k → 0 ≤ a p k)
    (ha_bound : ∀ p k, 1 ≤ k → a p k ≤ C₀ / (k : ℝ))
    (S_bad : Finset Nat.Primes)
    (ha_bad : ∀ p ∈ S_bad, ∀ k, a p k = 0)
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (a pk.1 pk.2 : ℂ) * Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L : ℕ} (q : Fin L → Nat.Primes) (hq : ∀ l, q l ∈ S_bad)
    (f : Fin L → ℕ) (u : Fin L → ℂ)
    (hae_nz : ∀ l : Fin L, ‖u l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u l * Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch : ℝ → ℂ) (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1)
    (hE_arch : Tendsto E_arch atTop (𝓝 c₀))
    (b₀ : ℝ)
    (hFE_arch : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L,
          (1 - starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) /
            (1 - u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) =
        E_arch t * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ p : Nat.Primes, ∀ k : ℕ, a p k = 0) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have hsum_init : ∀ σ : ℝ, σ₁ < σ →
      Summable (fun pk : Nat.Primes × ℕ => a pk.1 pk.2 * Real.exp (-primePowLog pk * σ)) :=
    fun σ hσ => summable_dirichlet_log_of_inv_k_bound a ha_zero ha_nonneg hC₀ ha_bound
      (lt_of_le_of_lt hσ₁ hσ)
  have ha_all_nn : ∀ pk : Nat.Primes × ℕ, 0 ≤ a pk.1 pk.2 := by
    intro ⟨p, k⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp [ha_zero p]
    · exact ha_nonneg p k (Nat.pos_of_ne_zero hk)
  obtain ⟨_, _, hU_half⟩ :=
    landau_nonneg_exp_dirichlet_halfPlane
      (fun pk : Nat.Primes × ℕ => a pk.1 pk.2) primePowLog
      ha_all_nn primePowLog_nonneg (by linarith : (1 / 2 : ℝ) ≤ σ₁)
      hsum_init U hU_ana hU_exp
  have hU2_ne : U (2 : ℂ) ≠ 0 := by
    rw [(hU_half (2 : ℂ) (by norm_num)).1]
    exact Complex.exp_ne_zero _
  let U_unit : Finset (Fin L) := Finset.univ.filter (fun l => ‖u l‖ = 1)
  let U_non : Finset (Fin L) := Finset.univ.filter (fun l => ‖u l‖ ≠ 1)
  let c : ℂ := c₀ * ∏ l ∈ U_unit, (-(u l))
  have hc_norm : ‖c‖ = 1 := by
    dsimp [c]
    rw [norm_mul, hc₀, one_mul]
    refine norm_finset_prod_eq_one U_unit (fun l => -(u l)) fun l hl => ?_
    rw [norm_neg]
    exact (Finset.mem_filter.mp hl).2
  let b : ℝ := b₀ + ∑ l ∈ U_unit, (f l : ℝ) * Real.log (q l : ℝ)
  refine meromorphic_nonneg_dirichlet_phase_rigidity hη hσ₁ hC₀ U hU_mero hU_ana
    a ha_zero ha_nonneg ha_bound S_bad ha_bad hU_exp c hc_norm b ?_
  intro ε_fe hε_fe
  have hε2 : 0 < ε_fe / 2 := half_pos hε_fe
  let factorF : Fin L → ℝ → ℂ := fun l y =>
    (1 - starRingEnd ℂ (u l) * Complex.exp (↑(-2 * Real.pi * (f l : ℝ) * y) * Complex.I)) /
      (1 - u l * Complex.exp (↑(2 * Real.pi * (f l : ℝ) * y) * Complex.I))
  let G_bad : Nat.Primes → ℝ → ℂ := fun p y =>
    ∏ l ∈ U_non.filter (fun l => q l = p), factorF l y
  have hG_bad : ∀ p ∈ S_bad, PeriodicUnimodularC2 (G_bad p) := by
    intro p _
    refine PeriodicUnimodularC2.finsetProd _ factorF fun l hl => ?_
    have hnu : ‖u l‖ ≠ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
    exact PeriodicUnimodularC2.ofBadPlaceLinearFactor (f l) hnu
  obtain ⟨R_bad, m_bad, hdist_bad, d_bad, hd_bad, happ_bad⟩ :=
    multiPrime_unimodular_product_approx S_bad G_bad hG_bad hε2
  obtain ⟨T_arch, hT_arch⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hE_arch) (ε_fe / 2) hε2)
  let T0 : ℝ := max 1 T_arch
  have hT0_ge1 : 1 ≤ T0 := le_max_left 1 T_arch
  refine ⟨R_bad, m_bad, hdist_bad, d_bad, hd_bad, T0, hT0_ge1, fun T hT => ?_⟩
  have hT_ge1 : 1 ≤ T := hT0_ge1.trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT_ge1
  have hT_ge_arch : T_arch ≤ T := (le_max_right 1 T_arch).trans hT
  let μ : Measure ℝ := volume.restrict (Ioc T (2 * T))
  have hae_all_nz : ∀ᵐ (t : ℝ) ∂volume, ∀ l ∈ U_unit,
      1 - u l * Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) ≠ 0 :=
    ae_finset_ball U_unit _ (fun l hl => hae_nz l (Finset.mem_filter.mp hl).2)
  have hae_U := meromorphicNFOn_ae_boundary_tendsto hη U hU_mero hU2_ne hT_pos
  have hae_Ioc : ∀ᵐ (t : ℝ) ∂μ, t ∈ Ioc T (2 * T) := ae_restrict_mem measurableSet_Ioc
  have hae_pt : ∀ᵐ (t : ℝ) ∂μ,
      ‖c * Complex.exp (↑(b * t) * Complex.I) -
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∑ r_idx ∈ R_bad, d_bad r_idx *
            Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
              Complex.I))‖ ≤ ε_fe := by
    filter_upwards [ae_restrict_of_ae hFE_arch, ae_restrict_of_ae hae_all_nz, hae_U, hae_Ioc]
      with t hfe hnz ⟨_, hnorm1, _⟩ ht_mem
    have ht_arch : T_arch ≤ t := hT_ge_arch.trans ht_mem.1.le
    have hE_dist : ‖E_arch t - c₀‖ < ε_fe / 2 := by
      simpa [dist_eq_norm] using hT_arch t ht_arch
    have hsplit_L :
        (∏ l : Fin L,
          (1 - starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) /
            (1 - u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) =
        (∏ l ∈ U_unit, (-(starRingEnd ℂ (u l)) *
            Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) *
          (∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)) := by
      have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l : Fin L => ‖u l‖ = 1)
        (fun l =>
          (1 - starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) /
            (1 - u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)))).symm
      rw [hpart]
      congr 1
      · refine Finset.prod_congr rfl fun l hl => ?_
        have hu1 : ‖u l‖ = 1 := (Finset.mem_filter.mp hl).2
        let z : ℂ := Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)
        have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        have hz_inv : Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) = z⁻¹ := by
          dsimp [z]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
        rw [hz_inv, badPlace_unit_circle_monomial hu1 hz1 (hnz l hl), neg_mul]
      · dsimp [G_bad, U_non, factorF]
        have hmaps : ∀ l ∈ Finset.univ.filter (fun l : Fin L => ¬‖u l‖ = 1), q l ∈ S_bad :=
          fun l _ => hq l
        rw [← Finset.prod_fiberwise_of_maps_to hmaps]
        refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun l hl => ?_
        have hql : q l = p := (Finset.mem_filter.mp hl).2
        have ha1 : -2 * Real.pi * (f l : ℝ) * ((Real.log (p : ℝ) / (2 * Real.pi)) * t) =
            -(f l : ℝ) * Real.log (q l : ℝ) * t := by
          rw [← hql]; field_simp [Real.pi_ne_zero]
        have ha2 : 2 * Real.pi * (f l : ℝ) * ((Real.log (p : ℝ) / (2 * Real.pi)) * t) =
            (f l : ℝ) * Real.log (q l : ℝ) * t := by
          rw [← hql]; field_simp [Real.pi_ne_zero]
        rw [ha1, ha2]
    rw [hsplit_L, ← mul_assoc] at hfe
    have hunit_inv :
        (∏ l ∈ U_unit, (-(starRingEnd ℂ (u l)) *
            Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) *
          (∏ l ∈ U_unit, (-(u l) *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun l hl => ?_
      have hu1 : ‖u l‖ = 1 := (Finset.mem_filter.mp hl).2
      have hconj_mul : starRingEnd ℂ (u l) * u l = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu1]; norm_num
      have hexp_mul :
          Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have h0 : ↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I +
            ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I = 0 := by
          push_cast; ring
        rw [h0, Complex.exp_zero]
      calc (-(starRingEnd ℂ (u l)) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) *
            (-(u l) * Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))
          = (starRingEnd ℂ (u l) * u l) *
              (Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) *
                Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) := by ring
        _ = 1 := by rw [hconj_mul, hexp_mul, mul_one]
    have hmul := congrArg
      (fun w => w * (∏ l ∈ U_unit, (-(u l) *
        Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)))) hfe
    have hlhs_cancel :
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) *
          ∏ l ∈ U_unit, -starRingEnd ℂ (u l) *
            Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) *
          (∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)) *
          (∏ l ∈ U_unit, -u l *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) =
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)) *
          ((∏ l ∈ U_unit, -starRingEnd ℂ (u l) *
              Complex.exp (↑(-(f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) *
            (∏ l ∈ U_unit, -u l *
              Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) := by ring
    have hrhs_arch :
        (E_arch t * Complex.exp (↑(b₀ * t) * Complex.I)) *
          (∏ l ∈ U_unit, (-(u l) *
            Complex.exp (↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))) =
        (E_arch t * ∏ l ∈ U_unit, -u l) * Complex.exp (↑(b * t) * Complex.I) := by
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
      dsimp [b]
      have hexp_eq :
          Complex.exp (↑(b₀ * t) * Complex.I) *
            Complex.exp (∑ l ∈ U_unit, ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I) =
          Complex.exp (↑((b₀ + ∑ l ∈ U_unit, (f l : ℝ) * Real.log (q l : ℝ)) * t) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1; push_cast
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      calc (E_arch t * Complex.exp (↑(b₀ * t) * Complex.I)) *
            ((∏ l ∈ U_unit, -u l) *
              Complex.exp (∑ l ∈ U_unit, ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I))
          = (E_arch t * ∏ l ∈ U_unit, -u l) *
              (Complex.exp (↑(b₀ * t) * Complex.I) *
                Complex.exp (∑ l ∈ U_unit, ↑((f l : ℝ) * Real.log (q l : ℝ) * t) * Complex.I)) := by ring
        _ = (E_arch t * ∏ l ∈ U_unit, -u l) *
              Complex.exp (↑((b₀ + ∑ l ∈ U_unit, (f l : ℝ) * Real.log (q l : ℝ)) * t) * Complex.I) := by
              rw [hexp_eq]
    rw [hlhs_cancel, hunit_inv, mul_one, hrhs_arch] at hmul
    let EU_t : ℂ := U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
      starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))
    let P_bad_t : ℂ := ∏ p ∈ S_bad, G_bad p ((Real.log (p : ℝ) / (2 * Real.pi)) * t)
    let S_bad_t : ℂ := ∑ r_idx ∈ R_bad, d_bad r_idx *
      Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) * Complex.I)
    change EU_t * P_bad_t = (E_arch t * ∏ l ∈ U_unit, -u l) * Complex.exp (↑(b * t) * Complex.I)
      at hmul
    have hnorm_prod_u : ‖∏ l ∈ U_unit, -u l‖ = 1 :=
      norm_finset_prod_eq_one U_unit (fun l => -(u l)) fun l hl => by
        rw [norm_neg]; exact (Finset.mem_filter.mp hl).2
    have h1 : ‖c * Complex.exp (↑(b * t) * Complex.I) -
        (E_arch t * ∏ l ∈ U_unit, -u l) * Complex.exp (↑(b * t) * Complex.I)‖ ≤ ε_fe / 2 := by
      dsimp [c]
      have hfac : (c₀ * ∏ l ∈ U_unit, -u l) * Complex.exp (↑(b * t) * Complex.I) -
          (E_arch t * ∏ l ∈ U_unit, -u l) * Complex.exp (↑(b * t) * Complex.I) =
          (c₀ - E_arch t) * (∏ l ∈ U_unit, -u l) * Complex.exp (↑(b * t) * Complex.I) := by ring
      rw [hfac, norm_mul, norm_mul, hnorm_prod_u, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
        norm_sub_rev]
      exact hE_dist.le
    have h2 : ‖EU_t * P_bad_t - EU_t * S_bad_t‖ ≤ ε_fe / 2 := by
      rw [← mul_sub, norm_mul, hnorm1, one_mul]
      exact happ_bad t
    calc ‖c * Complex.exp (↑(b * t) * Complex.I) - EU_t * S_bad_t‖
        ≤ ‖c * Complex.exp (↑(b * t) * Complex.I) -
            (E_arch t * ∏ l ∈ U_unit, -u l) * Complex.exp (↑(b * t) * Complex.I)‖ +
          ‖EU_t * P_bad_t - EU_t * S_bad_t‖ := by
            rw [hmul]
            exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε_fe / 2 + ε_fe / 2 := add_le_add h1 h2
      _ = ε_fe := add_halves ε_fe
  let σSeq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hEU_meas : AEStronglyMeasurable
      (fun t : ℝ => U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) μ := by
    have hEm_cont : ∀ m : ℕ, Continuous (fun t : ℝ =>
        U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I))) := by
      intro m
      have hσm : 0 < σSeq m := by dsimp [σSeq]; positivity
      have hlc : Continuous (fun t : ℝ =>
          (1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hUc : Continuous (fun t : ℝ =>
          U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I)) := by
        rw [continuous_iff_continuousAt]; intro t
        have hh : 1 / 2 < ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I).re := by
          simp; linarith
        exact ContinuousAt.comp (g := U)
          (f := fun u : ℝ => (1 / 2 : ℂ) + (σSeq m : ℂ) + (u : ℂ) * Complex.I)
          (hU_ana _ hh).continuousAt hlc.continuousAt
      have hUnz : ∀ t : ℝ, U ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
        intro t
        have hh : 1 / 2 < ((1 / 2 : ℂ) + (σSeq m : ℂ) + (t : ℂ) * Complex.I).re := by
          simp; linarith
        rw [(hU_half _ hh).1]; exact Complex.exp_ne_zero _
      exact hUc.div (Complex.continuous_conj.comp hUc)
        (fun t => (map_ne_zero (starRingEnd ℂ)).mpr (hUnz t))
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (hEm_cont m).aestronglyMeasurable)
      (hae_U.mono fun _ h => h.2.2)
  have hdiff_meas : AEStronglyMeasurable
      (fun t : ℝ =>
        ‖c * Complex.exp (↑(b * t) * Complex.I) -
          (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
            (∑ r_idx ∈ R_bad, d_bad r_idx *
              Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
                Complex.I))‖) μ := by
    have hc_cont : Continuous (fun t : ℝ => c * Complex.exp (↑(b * t) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const))
    have hPb_cont : Continuous (fun t : ℝ =>
        ∑ r_idx ∈ R_bad, d_bad r_idx *
          Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
            Complex.I)) :=
      continuous_finsetSum _ fun _ _ =>
        continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const))
    exact (hc_cont.aestronglyMeasurable.sub (hEU_meas.mul hPb_cont.aestronglyMeasurable)).norm
  have hdiff_int : Integrable
      (fun t : ℝ =>
        ‖c * Complex.exp (↑(b * t) * Complex.I) -
          (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
            starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
            (∑ r_idx ∈ R_bad, d_bad r_idx *
              Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
                Complex.I))‖) μ :=
    Integrable.mono' (integrable_const ε_fe) hdiff_meas
      (hae_pt.mono fun t ht => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact ht)
  have hμ_len : μ.real Set.univ = T := by
    simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  have hint_le :
      (∫ t, ‖c * Complex.exp (↑(b * t) * Complex.I) -
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∑ r_idx ∈ R_bad, d_bad r_idx *
            Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
              Complex.I))‖ ∂μ) ≤ T * ε_fe := by
    calc _ ≤ ∫ _t, ε_fe ∂μ := integral_mono_ae hdiff_int (integrable_const ε_fe) hae_pt
      _ = T * ε_fe := by rw [integral_const, hμ_len, smul_eq_mul]
  calc (1 / T) * ∫ t, ‖c * Complex.exp (↑(b * t) * Complex.I) -
        (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
          (∑ r_idx ∈ R_bad, d_bad r_idx *
            Complex.exp (↑((∑ p ∈ S_bad, (m_bad r_idx p : ℝ) * Real.log (p : ℝ)) * t) *
              Complex.I))‖ ∂μ
      ≤ (1 / T) * (T * ε_fe) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ε_fe := by field_simp [hT_pos.ne']

end TruthMines.NonNormalPrimeAutomorphicInduction

end
