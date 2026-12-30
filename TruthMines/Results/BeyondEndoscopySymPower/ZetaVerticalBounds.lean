/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RiemannZetaVerticalBounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Additional exact zeta identities

This module retains the original exact Euler–Maclaurin series value and
derivative at the pole and the subcritical-strip growth estimate.
The shared trapezoid representation and bounds are supplied by Core.
-/
@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open TruthMines.Core.NumberTheory.Analytic
  (trapezoidTerm differentiableOn_tsum_trapezoidTerm riemannZeta_eq_trapezoid_one
   differentiable_trapezoidTerm norm_trapezoidTerm_le hasDerivAt_trapezoidTerm
   riemannZeta_eq_trapezoid_cutoff norm_trapezoid_tail_le)

open Filter MeasureTheory Set Complex
open scoped BigOperators Topology Real

noncomputable section

/-- Exact evaluation of the Euler–Maclaurin integral series at `s = 1`:
$\sum_{n = 0}^\infty \int_{n+1}^{n+2} \frac{(x - (n+1))(n+2 - x)}{x^3} \, dx = \gamma - \frac{1}{2}$. -/
theorem tsum_trapezoidTerm_one :
    ∑' n : ℕ, trapezoidTerm n 1 =
      (((Real.eulerMascheroniConstant - (1 : ℝ) / 2 : ℝ)) : ℂ) := by
  have hdiff := differentiableOn_tsum_trapezoidTerm
  have hmem : (1 : ℂ) ∈ {s : ℂ | -1 < s.re} := by simp
  have hopen : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcont : ContinuousAt (fun s : ℂ => ∑' n : ℕ, trapezoidTerm n s) 1 :=
    (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
  have hrhs_lim :
      Tendsto (fun s : ℂ => (1 : ℂ) / 2 + (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s)
        (𝓝[≠] 1) (𝓝 ((1 : ℂ) / 2 + ∑' n : ℕ, trapezoidTerm n 1)) := by
    have hc : Tendsto (fun s : ℂ => (1 : ℂ) / 2 + (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s)
        (𝓝 1) (𝓝 ((1 : ℂ) / 2 + ((1 : ℂ) * (1 + 1) / 2) * ∑' n : ℕ, trapezoidTerm n 1)) :=
      tendsto_const_nhds.add (((continuous_id.mul (continuous_id.add continuous_const)).div_const 2).tendsto 1 |>.mul hcont.tendsto)
    simpa using hc.mono_left nhdsWithin_le_nhds
  have hlhs_lim :
      Tendsto (fun s : ℂ => (1 : ℂ) / 2 + (s * (s + 1) / 2) * ∑' n : ℕ, trapezoidTerm n s)
        (𝓝[≠] 1) (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    refine tendsto_riemannZeta_sub_one_div.congr' ?_
    have hnhds : {s : ℂ | -1 < s.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds hmem
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hnhds, self_mem_nhdsWithin]
      with s hs hne
    rw [riemannZeta_eq_trapezoid_one hs hne]
    ring
  have hEq := tendsto_nhds_unique hrhs_lim hlhs_lim
  push_cast
  linear_combination hEq

/-- Termwise derivative of `∑' n, trapezoidTerm n s` at `s = 1`. -/
theorem hasSum_deriv_trapezoidTerm_one :
    HasSum
      (fun n : ℕ =>
        ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
          -((((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) * Real.log x : ℝ) : ℂ) *
            (x : ℂ) ^ (-(3 : ℂ))))
      (deriv (fun s : ℂ => ∑' n : ℕ, trapezoidTerm n s) 1) := by
  let U : Set ℂ := {s : ℂ | (0 : ℝ) < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsum : Summable (fun n : ℕ => ((1 : ℝ) / 6) * (((n : ℝ) + 1) ^ (-(2 : ℝ)))) := by
    have hp : Summable (fun n : ℕ => ((n : ℝ) ^ (-(2 : ℝ)))) :=
      (Real.summable_nat_rpow (p := -2)).mpr (by norm_num)
    have hp1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using hp1.mul_left ((1 : ℝ) / 6)
  have hraw := hasSum_deriv_of_summable_norm (F := trapezoidTerm) hsum
    (fun n => (differentiable_trapezoidTerm n).differentiableOn) hU_open
    (fun n w hw => by
      have hw0 : 0 < w.re := hw
      refine (norm_trapezoidTerm_le n (by linarith)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (by change (0 : ℝ) < (1 : ℂ).re; norm_num : (1 : ℂ) ∈ U)
  have hfun :
      (fun n : ℕ => deriv (trapezoidTerm n) 1) =
        (fun n : ℕ =>
          ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
            -((((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) * Real.log x : ℝ) : ℂ) *
              (x : ℂ) ^ (-(3 : ℂ)))) := by
    funext n
    rw [(hasDerivAt_trapezoidTerm n 1).deriv]
    congr 1
    funext x
    have h3 : -(1 : ℂ) - 2 = -(3 : ℂ) := by ring
    rw [h3]
  rwa [← hfun]

/-- Uniform polynomial vertical growth of `riemannZeta` in the strip `0 < σ < 1`:
for all `|y| ≥ 1`, `‖ζ(σ + i y)‖ ≤ (2 / (1 - σ) + 6) * (1 + |y|)^(1 - σ)`. -/
theorem norm_riemannZeta_strip_le_rpow {σ y : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hy : 1 ≤ |y|) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤
      (2 / (1 - σ) + 6) * ((1 + |y|) ^ (1 - σ)) := by
  let s : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  have hs_re : s.re = σ := by simp [s]
  have hy_ne : y ≠ 0 := by intro h; rw [h, abs_zero] at hy; linarith
  have hs_ne : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp [s] at him
    exact hy_ne him
  let N : ℕ := Nat.floor |y| + 2
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have hN1 : 1 ≤ N := by omega
  have hN_gt : |y| < (N : ℝ) - 1 := by
    dsimp [N]; push_cast
    linarith [Nat.lt_floor_add_one |y|]
  have hN_le0 : (N : ℝ) ≤ |y| + 2 := by
    dsimp [N]; push_cast
    linarith [Nat.floor_le (abs_nonneg y)]
  have hN_le : (N : ℝ) ≤ 2 * (1 + |y|) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hcut := riemannZeta_eq_trapezoid_cutoff N hN1 (by rw [hs_re]; linarith) hs_ne
  change ‖riemannZeta s‖ ≤ _
  rw [hcut]
  have h1mσ_pos : 0 < 1 - σ := by linarith
  have hrpow_ge1 : 1 ≤ (1 + |y|) ^ (1 - σ) :=
    Real.one_le_rpow (by linarith) h1mσ_pos.le
  have h1 : ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖ ≤
      (2 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) := by
    have hstep_int : ∀ n : ℕ, 1 ≤ n →
        ((n + 1 : ℝ) ^ (-σ)) ≤
          (((n + 1 : ℝ) ^ (1 - σ)) / (1 - σ)) - (((n : ℝ) ^ (1 - σ)) / (1 - σ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
          HasDerivAt (fun t : ℝ => (t ^ (1 - σ)) / (1 - σ)) (x ^ (-σ)) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hx_pos : 0 < x := lt_of_lt_of_le hn_pos hx.1
        have hd := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).div_const (1 - σ)
        refine hd.congr_deriv ?_
        have hexp : 1 - σ - 1 = -σ := by ring
        rw [hexp, mul_comm, mul_div_cancel_right₀ _ h1mσ_pos.ne']
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (n : ℝ) ((n : ℝ) + 1) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
        refine (continuousOn_of_forall_continuousAt (fun x hx => ?_)).integrableOn_Icc
        exact Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hconst : ((n + 1 : ℝ) ^ (-σ)) =
          ∫ _x : ℝ in (n : ℝ)..((n : ℝ) + 1), ((n + 1 : ℝ) ^ (-σ)) := by simp
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const hint (fun x hx => ?_)
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn_pos hx.1) hx.2 (by linarith)
    have htele_sum : ∀ M : ℕ,
        ∑ n ∈ Finset.range M, ((n + 1 : ℝ) ^ (-σ)) ≤
          1 + (((M : ℝ) ^ (1 - σ)) / (1 - σ)) := by
      intro M
      induction M with
      | zero =>
        simp only [Finset.sum_range_zero, Nat.cast_zero]
        have h0 : 0 ≤ ((0 : ℝ) ^ (1 - σ)) / (1 - σ) :=
          div_nonneg (Real.rpow_nonneg le_rfl _) h1mσ_pos.le
        linarith
      | succ M ih =>
        rcases Nat.eq_zero_or_pos M with rfl | hM_pos
        · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Real.one_rpow, Nat.cast_one]
          have h1 : 0 ≤ (1 : ℝ) / (1 - σ) := by positivity
          linarith
        · rw [Finset.sum_range_succ]
          have hst := hstep_int M hM_pos
          have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
    calc
      ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖
          ≤ ∑ n ∈ Finset.range (N - 1), ((n + 1 : ℝ) ^ (-σ)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [hs_re]
      _ ≤ 1 + ((((N - 1 : ℕ) : ℝ) ^ (1 - σ)) / (1 - σ)) := htele_sum (N - 1)
      _ ≤ (1 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) +
            (((1 + |y|) ^ (1 - σ)) / (1 - σ)) := by
        have h1_le : 1 ≤ (1 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) := by
          have hdiv : 1 ≤ 1 / (1 - σ) := by
            rw [le_div_iff₀ h1mσ_pos]; linarith
          nlinarith
        have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ 1 + |y| := by
          have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            exact_mod_cast Nat.cast_sub (R := ℝ) hN1
          rw [hc]; linarith [hN_le0]
        have hrpow_le : (((N - 1 : ℕ) : ℝ) ^ (1 - σ)) ≤ (1 + |y|) ^ (1 - σ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hNm1_le h1mσ_pos.le
        have hdiv2 := div_le_div_of_nonneg_right hrpow_le h1mσ_pos.le
        linarith
      _ = (2 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) := by ring
  have hN_rpow_le : (N : ℝ) ^ (1 - σ) ≤ 2 * ((1 + |y|) ^ (1 - σ)) := by
    calc
      (N : ℝ) ^ (1 - σ) ≤ (2 * (1 + |y|)) ^ (1 - σ) :=
        Real.rpow_le_rpow hN_pos.le hN_le h1mσ_pos.le
      _ = (2 ^ (1 - σ)) * ((1 + |y|) ^ (1 - σ)) :=
        Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 ^ (1 : ℝ)) * ((1 + |y|) ^ (1 - σ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * ((1 + |y|) ^ (1 - σ)) := by simp
  have h2 : ‖(((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ ≤ 2 * ((1 + |y|) ^ (1 - σ)) := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hexp : (1 - s).re = 1 - σ := by simp [hs_re]
    rw [hexp]
    have hden : 1 ≤ ‖s - 1‖ := by
      have him : (s - 1).im = y := by simp [s]
      have habs : |y| ≤ ‖s - 1‖ := by rw [← him]; exact Complex.abs_im_le_norm (s - 1)
      linarith
    calc
      (N : ℝ) ^ (1 - σ) / ‖s - 1‖ ≤ (2 * ((1 + |y|) ^ (1 - σ))) / 1 :=
        div_le_div₀ (by positivity) hN_rpow_le zero_lt_one hden
      _ = 2 * ((1 + |y|) ^ (1 - σ)) := div_one _
  have h3 : ‖((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s))‖ ≤ (1 + |y|) ^ (1 - σ) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN_pos]
    have hn12 : ‖(1 : ℂ) / 2‖ = (1 : ℝ) / 2 := by norm_num
    rw [hn12]
    have hrpow : (N : ℝ) ^ (-s).re ≤ 1 := by
      calc
        (N : ℝ) ^ (-s).re ≤ (N : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by simp [hs_re]; linarith)
        _ = 1 := Real.rpow_zero _
    linarith
  have h4 : ‖(s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ ≤
      3 * ((1 + |y|) ^ (1 - σ)) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat]
    have htail := norm_trapezoid_tail_le hN2 (by rw [hs_re]; linarith)
    rw [hs_re] at htail
    have hNm1_ge1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hs_norm : ‖s‖ ≤ 2 * ((N : ℝ) - 1) := by
      have htri : ‖s‖ ≤ σ + |y| := by
        dsimp [s]
        calc
          ‖(σ : ℂ) + Complex.I * (y : ℂ)‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (y : ℂ)‖ :=
            norm_add_le _ _
          _ = σ + |y| := by simp [Complex.norm_real, Real.norm_of_nonneg hσ0.le]
      linarith
    have hs1_norm : ‖s + 1‖ ≤ 2 * (N : ℝ) := by
      have htri : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s 1
      linarith
    have hprod : ‖s‖ * ‖s + 1‖ / 2 ≤ 2 * (N : ℝ) * ((N : ℝ) - 1) := by
      have hmul := mul_le_mul hs_norm hs1_norm (norm_nonneg _) (by linarith)
      linarith
    calc
      (‖s‖ * ‖s + 1‖ / 2) * ‖∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
          ≤ (2 * (N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) ^ (-σ)) / (6 * ((N : ℝ) - 1))) :=
        mul_le_mul hprod htail (norm_nonneg _) (by positivity)
      _ = ((1 : ℝ) / 3) * ((N : ℝ) * ((N : ℝ) ^ (-σ))) := by
        field_simp [(by linarith : (N : ℝ) - 1 ≠ 0)]
        ring
      _ = ((1 : ℝ) / 3) * ((N : ℝ) ^ (1 - σ)) := by
        congr 1
        rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one]
      _ ≤ ((1 : ℝ) / 3) * (2 * ((1 + |y|) ^ (1 - σ))) :=
        mul_le_mul_of_nonneg_left hN_rpow_le (by positivity)
      _ ≤ 3 * ((1 + |y|) ^ (1 - σ)) := by nlinarith [hrpow_ge1]
  calc
    ‖(∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
        (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)) +
        (s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖
        ≤ ‖∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))‖ +
            ‖(((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1)‖ +
            ‖((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s))‖ +
            ‖(s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s‖ := by
      have ha := norm_add_le
        ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
          (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1) + ((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
        ((s * (s + 1) / 2) * ∑' m : ℕ, trapezoidTerm (m + (N - 1)) s)
      have hb := norm_add_le
        ((∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s))) +
          (((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
        (((1 : ℂ) / 2) * (((N : ℝ) : ℂ) ^ (-s)))
      have hc := norm_add_le
        (∑ n ∈ Finset.range (N - 1), (((n + 1 : ℝ) : ℂ) ^ (-s)))
        ((((N : ℝ) : ℂ) ^ (1 - s)) / (s - 1))
      linarith
    _ ≤ (2 / (1 - σ)) * ((1 + |y|) ^ (1 - σ)) + 2 * ((1 + |y|) ^ (1 - σ)) +
          ((1 + |y|) ^ (1 - σ)) + 3 * ((1 + |y|) ^ (1 - σ)) := by linarith
    _ = (2 / (1 - σ) + 6) * ((1 + |y|) ^ (1 - σ)) := by ring

end

end TruthMines.Results.BeyondEndoscopySymPower
