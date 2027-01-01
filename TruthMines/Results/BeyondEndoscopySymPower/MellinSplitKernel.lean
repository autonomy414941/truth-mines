/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Results.BeyondEndoscopySymPower.Statement
public import TruthMines.Results.BeyondEndoscopySymPower.GlobalCollapse
public import TruthMines.Results.BeyondEndoscopySymPower.MellinVerticalDecay
public import TruthMines.Results.BeyondEndoscopySymPower.ContourContinuation
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaStripBounds

/-!
# Fourier and Mellin–Barnes Kernel Representations of the $\mathrm{GL}_2$ $\mathrm{Sym}^k$ Orbital Terms

This module establishes the exact vertical divisor-power integral representations required by
`exists_hyperbolic_meromorphicContinuation` and `exists_elliptic_meromorphicContinuation`:
1. **Hyperbolic + Unipotent Fourier Inversion**: Combining strict divisor pairs (`e^2 ≠ n`) with
   the diagonal square term (`e^2 = n`) gives the bilateral Laplace kernel
   $-\frac{1}{2} \sum_{e \mid n} \exp(-(\kappa - 1/2) |\log n - 2 \log e|)$, whose Fourier
   transform and Fourier inversion yield the `H_hyp κ (I * t)` divisor-power vertical integral.
2. **Pre-Poisson Theta-Split Upper Incomplete Gamma Mellin Transform & Inversion**: Exact closed
   form `(((4 * w - 1) * Gamma (w + 1 / 2)) / (2 * w * (w - 1 / 2))) * G_split x₀ w` for the
   Mellin transform of `splitGammaProfile x₀` at `s = w - 1 / 2`, together with uniform
   exponential decay `0 ≤ splitGammaProfile x₀ Z ≤ (1 + exp X) * exp (-exp (-2 * X) * Z)` for all
   `Z > 0` and Mellin inversion on `Re(w) = 1`.
3. **Direct $y$-Domain Beta/Chebyshev Recurrence for `thetaArch`**: Exact evaluation of
   `∫ y in Ioo (-1) 1, thetaArch κ y * ((1 - y ^ 2 : ℝ) : ℂ) ^ (w - 1 / 2)` for all `κ ≥ 2` and
   `0 < w.re` without trigonometric inverse-function singularities.
4. **Fubini Collapse & Vertical Contour Shift (`Re(w) = 1 → Re(w) = 0`)**: Combining Mellin
   inversion at `w = 1 + I * t` with `tsum_klZero_double`, `U_mellin_eq_explicit`, and
   `vertical_contour_shift` yields the vertical `E_unit κ * G_split (Real.log A)` and
   constant-split divisor-power representations for all constant `A > 0`; the proof uses
   orbital-angle splits `x`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE (exists_gamma_strip_exp_bounds)

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-! ## 1. Hyperbolic + Unipotent Orbital Terms via Bilateral Exponential Fourier Inversion -/

private lemma filter_divisors_sq_eq_card (n : ℕ) (hn : 1 ≤ n) :
    ((n.divisors.filter (fun a => a * a = n)).card : ℂ) = if IsSquare n then 1 else 0 := by
  by_cases hsq : IsSquare n
  · rw [ite_eq_left hsq]
    obtain ⟨r, hr⟩ := hsq
    have hr_pos : 0 < r := by
      by_contra h0; push Not at h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hr; omega
    have hset : n.divisors.filter (fun a => a * a = n) = {r} := by
      ext a
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ha⟩
        exact Nat.mul_self_inj.mp (ha.trans hr)
      · intro ha
        rw [ha]
        exact ⟨⟨⟨r, hr⟩, by omega⟩, hr.symm⟩
    rw [hset, Finset.card_singleton, Nat.cast_one]
  · rw [ite_eq_right hsq]
    have hemp : n.divisors.filter (fun a => a * a = n) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, ha⟩
      exact hsq ⟨a, ha.symm⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]

/-- Combining `hyperbolicOrbitalTerm κ n` and `unipotentOrbitalTerm n` restores the full divisor
sum over all `e ∈ n.divisors`. -/
lemma hyperbolic_add_unipotent_eq_full_divisor_sum (κ n : ℕ) (hn : 1 ≤ n) :
    hyperbolicOrbitalTerm κ n + unipotentOrbitalTerm n =
      (-(1 / 2 : ℂ)) *
        ∑ e ∈ n.divisors,
          (((min ((e : ℝ) / Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ) / (e : ℝ))) ^ (2 * κ - 1) : ℝ) :
            ℂ) := by
  unfold hyperbolicOrbitalTerm unipotentOrbitalTerm
  let term : ℕ → ℂ := fun e =>
    (((min ((e : ℝ) / Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ) / (e : ℝ))) ^ (2 * κ - 1) : ℝ) : ℂ)
  have hsplit :
      (∑ e ∈ n.divisors, term e) =
        (∑ e ∈ n.divisors.filter (fun a => a * a ≠ n), term e) +
          (∑ e ∈ n.divisors.filter (fun a => a * a = n), term e) := by
    simpa [not_not] using
      (Finset.sum_filter_add_sum_filter_not n.divisors (fun a => a * a ≠ n) term).symm
  have hdiag :
      (∑ e ∈ n.divisors.filter (fun a => a * a = n), term e) =
        if IsSquare n then 1 else 0 := by
    have hconst : ∀ e ∈ n.divisors.filter (fun a => a * a = n), term e = 1 := by
      intro e he
      have he_eq : e * e = n := (Finset.mem_filter.mp he).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have he_pos : (0 : ℝ) < (e : ℝ) := by
        have : 0 < e := by
          by_contra h0; push Not at h0
          have he0 : e = 0 := by omega
          rw [he0] at he_eq; omega
        exact_mod_cast this
      have hsqrt : Real.sqrt (n : ℝ) = (e : ℝ) := by
        have : (n : ℝ) = (e : ℝ) ^ 2 := by
          rw [sq]
          exact_mod_cast he_eq.symm
        rw [this, Real.sqrt_sq he_pos.le]
      dsimp [term]
      rw [hsqrt, div_self he_pos.ne', min_self, one_pow, ofReal_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      filter_divisors_sq_eq_card n hn]
  change (-(1 / 2 : ℂ)) * (∑ a ∈ n.divisors.filter (fun a => a * a ≠ n), term a) +
      (if IsSquare n then -(1 / 2 : ℂ) else 0) =
    (-(1 / 2 : ℂ)) * ∑ e ∈ n.divisors, term e
  rw [hsplit, hdiag]
  split_ifs <;> ring

private lemma min_div_sqrt_pow_eq_exp_abs_log {κ n e : ℕ} (hκ : 1 ≤ κ) (hn : 1 ≤ n) (he : 1 ≤ e) :
    ((min ((e : ℝ) / Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ) / (e : ℝ))) ^ (2 * κ - 1)) =
      Real.exp (-(((κ : ℝ) - (1 / 2 : ℝ)) * |Real.log (n : ℝ) - 2 * Real.log (e : ℝ)|)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let x : ℝ := Real.log (n : ℝ) - 2 * Real.log (e : ℝ)
  have hlog_sqrt : Real.log (Real.sqrt (n : ℝ)) = (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_sqrt hn_pos.le]; ring
  have h1 : (e : ℝ) / Real.sqrt (n : ℝ) = Real.exp (-(1 / 2 : ℝ) * x) := by
    rw [← Real.exp_log (div_pos he_pos hsqrt_pos),
      Real.log_div he_pos.ne' hsqrt_pos.ne', hlog_sqrt]
    congr 1; dsimp [x]; ring
  have h2 : Real.sqrt (n : ℝ) / (e : ℝ) = Real.exp ((1 / 2 : ℝ) * x) := by
    rw [← Real.exp_log (div_pos hsqrt_pos he_pos),
      Real.log_div hsqrt_pos.ne' he_pos.ne', hlog_sqrt]
    congr 1; dsimp [x]; ring
  have hmin_exp :
      min (Real.exp (-(1 / 2 : ℝ) * x)) (Real.exp ((1 / 2 : ℝ) * x)) =
        Real.exp (-(1 / 2 : ℝ) * |x|) := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx, min_eq_left]
      exact Real.exp_le_exp.mpr (by linarith)
    · push Not at hx
      rw [abs_of_neg hx, min_eq_right]
      · congr 1; ring
      · exact Real.exp_le_exp.mpr (by linarith)
  rw [h1, h2, hmin_exp, ← Real.exp_nat_mul]
  congr 1
  have hk_cast : ((2 * κ - 1 : ℕ) : ℝ) = 2 * (κ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  rw [hk_cast]
  dsimp [x]
  ring

/-- Fourier transform of the bilateral exponential `u ↦ exp (-2π c |u|)` for `0 < c`. -/
private lemma fourier_exp_abs_eq {c : ℝ} (hc : 0 < c) :
    Continuous (fun u : ℝ => ((Real.exp (-(2 * Real.pi * c) * |u|) : ℝ) : ℂ)) ∧
    Integrable (fun u : ℝ => ((Real.exp (-(2 * Real.pi * c) * |u|) : ℝ) : ℂ)) ∧
    (∀ v : ℝ,
      FourierTransform.fourier
        (fun u : ℝ => ((Real.exp (-(2 * Real.pi * c) * |u|) : ℝ) : ℂ)) v =
        ((c / (Real.pi * (c ^ 2 + v ^ 2)) : ℝ) : ℂ)) := by
  let f : ℝ → ℂ := fun u => ((Real.exp (-(2 * Real.pi * c) * |u|) : ℝ) : ℂ)
  have h2pic : 0 < 2 * Real.pi * c := by positivity
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  -- Integrability on Ioi 0 and Iic 0
  have hint_pos_real : IntegrableOn (fun u : ℝ => Real.exp (-(2 * Real.pi * c) * u)) (Ioi 0) := by
    have ha : ((-(2 * Real.pi * c) : ℝ) : ℂ).re < 0 := by simp; linarith
    have hc_int := integrableOn_exp_mul_complex_Ioi ha (0 : ℝ)
    have hre : IntegrableOn (fun x : ℝ => (Complex.exp (((-(2 * Real.pi * c) : ℝ) : ℂ) * (x : ℂ))).re)
        (Ioi 0) := hc_int.re
    refine hre.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only
    have : Complex.exp (((-(2 * Real.pi * c) : ℝ) : ℂ) * (u : ℂ)) =
        ((Real.exp (-(2 * Real.pi * c) * u) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ofReal_exp]
    rw [this, ofReal_re]
  have hint_neg_real : IntegrableOn (fun u : ℝ => Real.exp ((2 * Real.pi * c) * u)) (Iic 0) := by
    have ha : (((2 * Real.pi * c) : ℝ) : ℂ).re > 0 := by simp; linarith
    have hc_int := integrableOn_exp_mul_complex_Iic ha (0 : ℝ)
    have hre : IntegrableOn (fun x : ℝ => (Complex.exp ((((2 * Real.pi * c) : ℝ) : ℂ) * (x : ℂ))).re)
        (Iic 0) := hc_int.re
    refine hre.congr_fun (fun u _ => ?_) measurableSet_Iic
    dsimp only
    have : Complex.exp ((((2 * Real.pi * c) : ℝ) : ℂ) * (u : ℂ)) =
        ((Real.exp ((2 * Real.pi * c) * u) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ofReal_exp]
    rw [this, ofReal_re]
  have hf_pos : IntegrableOn f (Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ => ((Real.exp (-(2 * Real.pi * c) * u) : ℝ) : ℂ)) (Ioi 0) :=
      Integrable.ofReal hint_pos_real
    refine h0.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    dsimp [f]
    rw [abs_of_pos hu0]
  have hf_neg : IntegrableOn f (Iic 0) := by
    have h0 : IntegrableOn (fun u : ℝ => ((Real.exp ((2 * Real.pi * c) * u) : ℝ) : ℂ)) (Iic 0) :=
      Integrable.ofReal hint_neg_real
    refine h0.congr_fun (fun u hu => ?_) measurableSet_Iic
    have hu0 : u ≤ 0 := hu
    dsimp [f]
    rw [abs_of_nonpos hu0]
    congr 2; ring
  have hf_int : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hf_neg.union hf_pos
  refine ⟨hf_cont, hf_int, fun v => ?_⟩
  rw [Real.fourier_eq']
  let g : ℝ → ℂ := fun u =>
    Complex.exp (((-2 * Real.pi * inner ℝ u v : ℝ) : ℂ) * I) • f u
  have hg_int : Integrable g := by
    refine Integrable.mono' hf_int.norm
      ((by fun_prop : Continuous (fun u : ℝ =>
        Complex.exp (((-2 * Real.pi * inner ℝ u v : ℝ) : ℂ) * I))).aestronglyMeasurable.smul
        hf_int.aestronglyMeasurable)
      (Eventually.of_forall (fun u => ?_))
    change ‖Complex.exp (((-2 * Real.pi * inner ℝ u v : ℝ) : ℂ) * I) * f u‖ ≤ ‖f u‖
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : (∫ u : ℝ, g u) = (∫ u in Iic (0 : ℝ), g u) + (∫ u in Ioi (0 : ℝ), g u) := by
    have hcompl : (Iic (0 : ℝ))ᶜ = Ioi (0 : ℝ) := compl_Iic
    have h := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hg_int
    rwa [hcompl, eq_comm] at h
  change ∫ u : ℝ, g u = _
  rw [hsplit]
  let a_neg : ℂ := ((2 * Real.pi : ℝ) : ℂ) * ((c : ℂ) - I * (v : ℂ))
  let a_pos : ℂ := -((2 * Real.pi : ℝ) : ℂ) * ((c : ℂ) + I * (v : ℂ))
  have haneg_re : 0 < a_neg.re := by
    dsimp [a_neg]; simp; positivity
  have hapos_re : a_pos.re < 0 := by
    dsimp [a_pos]; simp; positivity
  have hg_neg_eq : ∀ u ∈ Iic (0 : ℝ), g u = Complex.exp (a_neg * (u : ℂ)) := by
    intro u hu
    have hu0 : u ≤ 0 := hu
    have hinner_u : inner ℝ u v = u * v := by simp [mul_comm]
    change Complex.exp (((-2 * Real.pi * inner ℝ u v : ℝ) : ℂ) * I) • f u = _
    rw [smul_eq_mul, hinner_u]
    dsimp [f, a_neg]
    rw [abs_of_nonpos hu0, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hg_pos_eq : ∀ u ∈ Ioi (0 : ℝ), g u = Complex.exp (a_pos * (u : ℂ)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hinner_u : inner ℝ u v = u * v := by simp [mul_comm]
    change Complex.exp (((-2 * Real.pi * inner ℝ u v : ℝ) : ℂ) * I) • f u = _
    rw [smul_eq_mul, hinner_u]
    dsimp [f, a_pos]
    rw [abs_of_pos hu0, ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Iic hg_neg_eq,
    setIntegral_congr_fun measurableSet_Ioi hg_pos_eq,
    integral_exp_mul_complex_Iic haneg_re 0,
    integral_exp_mul_complex_Ioi hapos_re 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  have haneg_ne : a_neg ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hapos_ne : a_pos ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hcv_ne : (((c ^ 2 + v ^ 2 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hprod_den : ((c : ℂ) - I * (v : ℂ)) * ((c : ℂ) + I * (v : ℂ)) =
      (((c ^ 2 + v ^ 2 : ℝ)) : ℂ) := by
    push_cast
    calc ((c : ℂ) - I * (v : ℂ)) * ((c : ℂ) + I * (v : ℂ))
        = (c : ℂ) ^ 2 - (I ^ 2) * ((v : ℂ) ^ 2) := by ring
      _ = (c : ℂ) ^ 2 + (v : ℂ) ^ 2 := by rw [I_sq]; ring
  dsimp [a_neg, a_pos] at haneg_ne hapos_ne ⊢
  have hc1_ne : (c : ℂ) - I * (v : ℂ) ≠ 0 :=
    right_ne_zero_of_mul haneg_ne
  have hc2_ne : (c : ℂ) + I * (v : ℂ) ≠ 0 :=
    right_ne_zero_of_mul hapos_ne
  push_cast
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi_ne)
    (mul_ne_zero hc1_ne hc2_ne))
  calc (1 / (2 * (Real.pi : ℂ) * ((c : ℂ) - I * (v : ℂ))) +
        -(1 : ℂ) / (-(2 * (Real.pi : ℂ)) * ((c : ℂ) + I * (v : ℂ)))) *
        (2 * (Real.pi : ℂ) * (((c : ℂ) - I * (v : ℂ)) * ((c : ℂ) + I * (v : ℂ))))
      = ((c : ℂ) + I * (v : ℂ)) + ((c : ℂ) - I * (v : ℂ)) := by
          field_simp [hpi_ne, hc1_ne, hc2_ne]
    _ = 2 * (c : ℂ) := by ring
    _ = ((c : ℂ) / ((Real.pi : ℂ) * ((c : ℂ) ^ 2 + (v : ℂ) ^ 2))) *
          (2 * (Real.pi : ℂ) * (((c : ℂ) ^ 2 + (v : ℂ) ^ 2))) := by
          have hcv2 : (c : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by simpa using hcv_ne
          field_simp [hpi_ne, hcv2]
    _ = ((c : ℂ) / ((Real.pi : ℂ) * ((c : ℂ) ^ 2 + (v : ℂ) ^ 2))) *
          (2 * (Real.pi : ℂ) * (((c : ℂ) - I * (v : ℂ)) * ((c : ℂ) + I * (v : ℂ)))) := by
          have hpd : ((c : ℂ) - I * (v : ℂ)) * ((c : ℂ) + I * (v : ℂ)) =
              (c : ℂ) ^ 2 + (v : ℂ) ^ 2 := by simpa using hprod_den
          rw [hpd]

/-- Exact Fourier-inversion vertical divisor-power integral representation of
`hyperbolicOrbitalTerm κ n + unipotentOrbitalTerm n` for `κ ≥ 2` and `n ≥ 1`. -/
theorem hyperbolic_add_unipotent_eq_vertical_integral {κ : ℕ} (hκ : 2 ≤ κ) (n : ℕ) (hn : 1 ≤ n) :
    hyperbolicOrbitalTerm κ n + unipotentOrbitalTerm n =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, H_hyp κ (I * (t : ℂ)) *
          ∑ e ∈ n.divisors,
            ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ))) := by
  let c : ℝ := (κ : ℝ) - (1 / 2 : ℝ)
  have hc_ge : (3 : ℝ) / 2 ≤ c := by
    have : (2 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
    dsimp [c]; linarith
  have hc_pos : 0 < c := by linarith
  let f : ℝ → ℂ := fun u => ((Real.exp (-(2 * Real.pi * c) * |u|) : ℝ) : ℂ)
  obtain ⟨hf_cont, hf_int, hf_four⟩ := fourier_exp_abs_eq hc_pos
  have hFf_int : Integrable (FourierTransform.fourier f) := by
    have hcont : Continuous (FourierTransform.fourier f) := by
      rw [show FourierTransform.fourier f =
          fun v : ℝ => ((c / (Real.pi * (c ^ 2 + v ^ 2)) : ℝ) : ℂ) by funext v; exact hf_four v]
      refine continuous_ofReal.comp ?_
      refine continuous_const.div ?_ (fun v => by positivity)
      fun_prop
    refine Integrable.mono'
      (integrable_inv_one_add_sq.const_mul (c / Real.pi))
      hcont.aestronglyMeasurable (Eventually.of_forall (fun v => ?_))
    rw [hf_four v, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hden : Real.pi * (1 + v ^ 2) ≤ Real.pi * (c ^ 2 + v ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have : (1 : ℝ) ≤ c ^ 2 := by nlinarith
      linarith
    calc c / (Real.pi * (c ^ 2 + v ^ 2))
        ≤ c / (Real.pi * (1 + v ^ 2)) :=
          div_le_div_of_nonneg_left hc_pos.le (by positivity) hden
      _ = (c / Real.pi) * ((1 + v ^ 2)⁻¹) := by field_simp [Real.pi_pos.ne']
  have hinv_eq := hf_cont.fourierInv_fourier_eq hf_int hFf_int
  have hH_int : Integrable (fun t : ℝ => H_hyp κ (I * (t : ℂ))) := by
    have hcont : Continuous (fun t : ℝ => H_hyp κ (I * (t : ℂ))) := by
      refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hmem : I * (t : ℂ) ∈ {w : ℂ | -1 < w.re ∧ w.re < (5 : ℝ) / 4} :=
        ⟨by simp, by simp⟩
      exact ContinuousAt.comp (g := H_hyp κ) (f := fun u : ℝ => I * (u : ℂ))
        (analyticOnNhd_H_hyp_strip hκ _ hmem).continuousAt
        (by fun_prop : Continuous (fun u : ℝ => I * (u : ℂ))).continuousAt
    refine Integrable.mono'
      (integrable_inv_one_add_sq.const_mul (4 * ((κ : ℝ) + 1)))
      hcont.aestronglyMeasurable (Eventually.of_forall (fun t => ?_))
    have h0 := norm_H_hyp_strip_le hκ (w := I * (t : ℂ)) (by simp) (by simp)
    simpa [div_eq_mul_inv] using h0
  -- Termwise identity for each divisor e ∈ n.divisors
  have hterm : ∀ e ∈ n.divisors,
      (-(1 / 2 : ℂ)) *
        (((min ((e : ℝ) / Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ) / (e : ℝ))) ^ (2 * κ - 1) : ℝ) :
          ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, H_hyp κ (I * (t : ℂ)) *
            (((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) := by
    intro e he
    have he_pos_nat : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos_nat
    rw [min_div_sqrt_pow_eq_exp_abs_log (by omega) hn he_pos_nat]
    let x_e : ℝ := Real.log (n : ℝ) - 2 * Real.log (e : ℝ)
    let w_e : ℝ := x_e / (2 * Real.pi)
    have hfw : f w_e = ((Real.exp (-(c * |x_e|)) : ℝ) : ℂ) := by
      dsimp [f, w_e]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      congr 2
      field_simp [Real.pi_pos.ne']
    have hpt : FourierTransformInv.fourierInv (FourierTransform.fourier f) w_e = f w_e :=
      congrFun hinv_eq w_e
    rw [hfw] at hpt
    change (-(1 / 2 : ℂ)) * ((Real.exp (-(c * |x_e|)) : ℝ) : ℂ) = _
    rw [← hpt, Real.fourierInv_eq']
    rw [← integral_const_mul (-(1 / 2 : ℂ)), ← integral_const_mul (1 / (2 * (Real.pi : ℂ)))]
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only
    rw [smul_eq_mul, hf_four t, H_hyp_imaginary κ t]
    have hinner : ((2 * Real.pi * inner ℝ t w_e : ℝ) : ℂ) * I =
        I * (t : ℂ) * ((x_e : ℝ) : ℂ) := by
      have hreal : 2 * Real.pi * inner ℝ t w_e = t * x_e := by
        simp only [Real.inner_apply]
        dsimp [w_e]
        field_simp [Real.pi_pos.ne']
      rw [hreal]
      push_cast; ring
    have hexp_pow : Complex.exp (I * (t : ℂ) * ((x_e : ℝ) : ℂ)) =
        ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ))) := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [cpow_def_of_ne_zero hn_ne, cpow_def_of_ne_zero he_ne, ← Complex.exp_add]
      congr 1
      have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, ← ofReal_log hn_pos.le]
      have hloge : Complex.log (e : ℂ) = ((Real.log (e : ℝ) : ℝ) : ℂ) := by
        rw [show (e : ℂ) = ((e : ℝ) : ℂ) by norm_cast, ← ofReal_log he_pos.le]
      rw [hlogn, hloge]
      dsimp [x_e]; push_cast; ring
    rw [hinner, hexp_pow]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    dsimp [c]
    push_cast
    field_simp [hpi_ne]
  rw [hyperbolic_add_unipotent_eq_full_divisor_sum κ n hn, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hint_each : ∀ e ∈ n.divisors,
      Integrable (fun t : ℝ =>
        H_hyp κ (I * (t : ℂ)) * (((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ))))) := by
    intro e he
    have he_pos_nat : 1 ≤ e := Nat.pos_of_mem_divisors he
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos_nat
    have hcont_pow : Continuous (fun t : ℝ =>
        ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) := by
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfn : (fun t : ℝ => ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) =
          fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (I * (t : ℂ))) *
            Complex.exp (Complex.log (e : ℂ) * (-2 * I * (t : ℂ))) := by
        funext t
        rw [cpow_def_of_ne_zero hn_ne, cpow_def_of_ne_zero he_ne]
      rw [hfn]; fun_prop
    refine Integrable.mono' hH_int.norm
      (hH_int.aestronglyMeasurable.mul hcont_pow.aestronglyMeasurable)
      (Eventually.of_forall (fun t => ?_))
    rw [norm_mul, norm_mul,
      show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
      show (e : ℂ) = ((e : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos he_pos]
    simp
  rw [← integral_finsetSum n.divisors hint_each]
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [Finset.mul_sum]

lemma hyperbolic_add_unipotent_dirichletCoeff_eq_shell (k κ d : ℕ) :
    hyperbolicDirichletCoeff k κ d + unipotentDirichletCoeff k d =
      shellDirichletCoeff k (fun n => hyperbolicOrbitalTerm κ n + unipotentOrbitalTerm n) d := by
  unfold hyperbolicDirichletCoeff unipotentDirichletCoeff shellDirichletCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring

/-! ## 2. Pre-Poisson Theta-Split Incomplete Gamma Profile: Decay, Mellin Transform & Inversion -/

/-- Pre-Poisson theta-split incomplete-Gamma profile
$h_{x_0}(Z) = \Gamma(1, e^{2 x_0} Z) + \sqrt{Z} \, \Gamma(1/2, e^{-2 x_0} Z)$ for $Z > 0$
(and $0$ for $Z \le 0$). -/
def splitGammaProfile (x₀ Z : ℝ) : ℝ :=
  if 0 < Z then
    upperIncompleteGamma 1 (Real.exp (2 * x₀) * Z) +
      Real.sqrt Z * upperIncompleteGamma ((1 : ℝ) / 2) (Real.exp (-2 * x₀) * Z)
  else 0

lemma upperIncompleteGamma_one_eq_exp (x : ℝ) :
    upperIncompleteGamma 1 x = Real.exp (-x) := by
  unfold upperIncompleteGamma
  have hcongr : ∀ u : ℝ, Real.exp (-u) * Real.rpow u ((1 : ℝ) - 1) = Real.exp (-u) := by
    intro u
    change Real.exp (-u) * (u ^ ((1 : ℝ) - 1)) = Real.exp (-u)
    rw [sub_self, Real.rpow_zero, mul_one]
  simp_rw [hcongr]
  exact integral_exp_neg_Ioi x

lemma integrableOn_exp_neg_Ioi (x : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi x) := by
  have ha : ((-1 : ℂ)).re < 0 := by simp
  have hc := integrableOn_exp_mul_complex_Ioi ha x
  have hre : IntegrableOn (fun u : ℝ => (Complex.exp ((-1 : ℂ) * (u : ℂ))).re) (Ioi x) := hc.re
  refine hre.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only
  have : Complex.exp ((-1 : ℂ) * (u : ℂ)) = ((Real.exp (-u) : ℝ) : ℂ) := by
    rw [neg_one_mul, ← ofReal_neg, ofReal_exp]
  rw [this, ofReal_re]

lemma integrableOn_gammaHalf_Ioi {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * (u ^ ((1 : ℝ) / 2 - 1))) (Ioi x) :=
  (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)).mono_set
    (Ioi_subset_Ioi hx)

lemma upperIncompleteGamma_half_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ upperIncompleteGamma ((1 : ℝ) / 2) x := by
  unfold upperIncompleteGamma
  refine setIntegral_nonneg measurableSet_Ioi (fun u hu => ?_)
  have hu_pos : 0 < u := lt_of_le_of_lt hx hu
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _)

lemma upperIncompleteGamma_half_le_rpow_mul_exp {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma ((1 : ℝ) / 2) x ≤
      (x ^ (-(1 : ℝ) / 2)) * Real.exp (-x) := by
  unfold upperIncompleteGamma
  have hdom : IntegrableOn
      (fun u : ℝ => (x ^ (-(1 : ℝ) / 2)) * Real.exp (-u)) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).const_mul _
  have hle :
      (∫ u in Ioi x, Real.exp (-u) * (u ^ ((1 : ℝ) / 2 - 1))) ≤
        ∫ u in Ioi x, (x ^ (-(1 : ℝ) / 2)) * Real.exp (-u) := by
    refine setIntegral_mono_on (integrableOn_gammaHalf_Ioi hx.le) hdom measurableSet_Ioi
      (fun u hu => ?_)
    have hu_gt : x < u := hu
    have hrpow : u ^ ((1 : ℝ) / 2 - 1) ≤ x ^ (-(1 : ℝ) / 2) := by
      rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]
      exact Real.rpow_le_rpow_of_nonpos hx hu_gt.le (by norm_num)
    calc Real.exp (-u) * (u ^ ((1 : ℝ) / 2 - 1))
        ≤ Real.exp (-u) * (x ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
      _ = (x ^ (-(1 : ℝ) / 2)) * Real.exp (-u) := mul_comm _ _
  change (∫ u in Ioi x, Real.exp (-u) * (u ^ ((1 : ℝ) / 2 - 1))) ≤ _
  refine hle.trans ?_
  rw [integral_const_mul, integral_exp_neg_Ioi x]

lemma continuousAt_upperIncompleteGamma_half {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (upperIncompleteGamma ((1 : ℝ) / 2)) x₀ := by
  let g : ℝ → ℝ := fun u => Real.exp (-u) * (u ^ ((1 : ℝ) / 2 - 1))
  have hg_Ioi : IntegrableOn g (Ioi 0) := integrableOn_gammaHalf_Ioi le_rfl
  let B : ℝ := x₀ + 1
  have hB : 0 < B := by dsimp [B]; linarith
  have hg_Icc : IntegrableOn g (Icc 0 B) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hg_Ioi.mono_set Ioc_subset_Ioi_self
  have hprim_cont : ContinuousOn (fun x : ℝ => ∫ u in Ioc 0 x, g u) (Icc 0 B) :=
    intervalIntegral.continuousOn_primitive hg_Icc
  have hdecomp : ∀ x ∈ Ioo (0 : ℝ) B,
      upperIncompleteGamma ((1 : ℝ) / 2) x = (∫ u in Ioi 0, g u) - (∫ u in Ioc 0 x, g u) := by
    intro x hx
    have hunion : Ioc (0 : ℝ) x ∪ Ioi x = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hx.1.le
    have hdisj : Disjoint (Ioc (0 : ℝ) x) (Ioi x) := Ioc_disjoint_Ioi_same
    have hsum := setIntegral_union hdisj measurableSet_Ioi
      (hg_Ioi.mono_set Ioc_subset_Ioi_self) (hg_Ioi.mono_set (Ioi_subset_Ioi hx.1.le))
    rw [hunion] at hsum
    unfold upperIncompleteGamma
    change ∫ u in Ioi x, g u = _
    linarith
  have hmem : x₀ ∈ Ioo (0 : ℝ) B := ⟨hx₀, by dsimp [B]; linarith⟩
  have hcont_sub : ContinuousAt (fun x : ℝ => (∫ u in Ioi 0, g u) - (∫ u in Ioc 0 x, g u)) x₀ :=
    continuousAt_const.sub
      (hprim_cont.continuousAt (Icc_mem_nhds hx₀ (by dsimp [B]; linarith)))
  exact hcont_sub.congr
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hmem) (fun x hx => (hdecomp x hx).symm))

/-- Uniform single-exponential bound on `splitGammaProfile x₀ Z` valid simultaneously for all
`Z > 0` (both `Z → 0⁺` and `Z → +∞`) whenever `|x₀| ≤ X`. -/
lemma splitGammaProfile_nonneg_and_le_exp {x₀ X Z : ℝ} (hx : |x₀| ≤ X) (hZ : 0 < Z) :
    0 ≤ splitGammaProfile x₀ Z ∧
      splitGammaProfile x₀ Z ≤
        (1 + Real.exp X) * Real.exp (-Real.exp (-2 * X) * Z) := by
  have hx_pair := abs_le.mp hx
  unfold splitGammaProfile
  rw [ite_eq_left hZ, upperIncompleteGamma_one_eq_exp]
  have hu2_pos : 0 < Real.exp (-2 * x₀) * Z := by positivity
  have hnn : 0 ≤ Real.exp (-(Real.exp (2 * x₀) * Z)) +
      Real.sqrt Z * upperIncompleteGamma ((1 : ℝ) / 2) (Real.exp (-2 * x₀) * Z) :=
    add_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.sqrt_nonneg Z) (upperIncompleteGamma_half_nonneg hu2_pos.le))
  refine ⟨hnn, ?_⟩
  have h1 : Real.exp (-(Real.exp (2 * x₀) * Z)) ≤ Real.exp (-Real.exp (-2 * X) * Z) := by
    refine Real.exp_le_exp.mpr ?_
    have hexp_ge : Real.exp (-2 * X) ≤ Real.exp (2 * x₀) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have h2_raw := upperIncompleteGamma_half_le_rpow_mul_exp hu2_pos
  have hsqrt_cancel :
      Real.sqrt Z * ((Real.exp (-2 * x₀) * Z) ^ (-(1 : ℝ) / 2)) = Real.exp x₀ := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (Real.exp_pos _).le hZ.le,
      ← Real.exp_mul, show (-2 * x₀) * (-(1 : ℝ) / 2) = x₀ by ring]
    calc (Z ^ ((1 : ℝ) / 2)) * (Real.exp x₀ * (Z ^ (-(1 : ℝ) / 2)))
        = Real.exp x₀ * ((Z ^ ((1 : ℝ) / 2)) * (Z ^ (-(1 : ℝ) / 2))) := by ring
      _ = Real.exp x₀ * 1 := by
          rw [← Real.rpow_add hZ]; norm_num
      _ = Real.exp x₀ := mul_one _
  have h2 :
      Real.sqrt Z * upperIncompleteGamma ((1 : ℝ) / 2) (Real.exp (-2 * x₀) * Z) ≤
        Real.exp X * Real.exp (-Real.exp (-2 * X) * Z) := by
    calc Real.sqrt Z * upperIncompleteGamma ((1 : ℝ) / 2) (Real.exp (-2 * x₀) * Z)
        ≤ Real.sqrt Z *
            (((Real.exp (-2 * x₀) * Z) ^ (-(1 : ℝ) / 2)) *
              Real.exp (-(Real.exp (-2 * x₀) * Z))) :=
          mul_le_mul_of_nonneg_left h2_raw (Real.sqrt_nonneg Z)
      _ = Real.exp x₀ * Real.exp (-(Real.exp (-2 * x₀) * Z)) := by
          rw [← mul_assoc, hsqrt_cancel]
      _ ≤ Real.exp X * Real.exp (-Real.exp (-2 * X) * Z) := by
          refine mul_le_mul (Real.exp_le_exp.mpr hx_pair.2) (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le (Real.exp_pos _).le
          have hexp_ge : Real.exp (-2 * X) ≤ Real.exp (-2 * x₀) :=
            Real.exp_le_exp.mpr (by linarith)
          nlinarith
  linarith

lemma continuousAt_splitGammaProfile (x₀ : ℝ) {Z₀ : ℝ} (hZ₀ : 0 < Z₀) :
    ContinuousAt (fun Z : ℝ => (splitGammaProfile x₀ Z : ℂ)) Z₀ := by
  let g : ℝ → ℂ := fun Z =>
    (((Real.exp (-(Real.exp (2 * x₀) * Z)) +
      Real.sqrt Z * upperIncompleteGamma ((1 : ℝ) / 2) (Real.exp (-2 * x₀) * Z) : ℝ)) : ℂ)
  have hg_cont : ContinuousAt g Z₀ := by
    refine continuous_ofReal.continuousAt.comp ?_
    refine ContinuousAt.add (by fun_prop) (ContinuousAt.mul Real.continuous_sqrt.continuousAt ?_)
    exact ContinuousAt.comp (g := upperIncompleteGamma ((1 : ℝ) / 2))
      (f := fun Z : ℝ => Real.exp (-2 * x₀) * Z)
      (continuousAt_upperIncompleteGamma_half (by positivity))
      (by fun_prop : Continuous (fun Z : ℝ => Real.exp (-2 * x₀) * Z)).continuousAt
  refine hg_cont.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds hZ₀] with Z hZ
  have hZp : 0 < Z := hZ
  dsimp [g]
  unfold splitGammaProfile
  rw [ite_eq_left hZp, upperIncompleteGamma_one_eq_exp]

private lemma integrableOn_rpow_mul_exp_neg_mul {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    IntegrableOn (fun Z : ℝ => (Z ^ (σ - 1)) * Real.exp (-(r * Z))) (Ioi 0) := by
  have hg0 : IntegrableOn (fun u : ℝ => Real.exp (-u) * (u ^ (σ - 1))) (Ioi 0) :=
    Real.GammaIntegral_convergent hσ
  have h1 : Integrable
      (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun v : ℝ => Real.exp (-v) * (v ^ (σ - 1))) u) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg0
  have hsub := h1.comp_mul_left' hr.ne'
  have hind : IntegrableOn
      (fun Z : ℝ => Real.exp (-(r * Z)) * ((r * Z) ^ (σ - 1))) (Ioi 0) := by
    refine (integrable_indicator_iff measurableSet_Ioi).mp ?_
    refine hsub.congr (Eventually.of_forall (fun Z => ?_))
    by_cases hZ : 0 < Z
    · have hrZ : 0 < r * Z := mul_pos hr hZ
      have hmemZ : Z ∈ Ioi (0 : ℝ) := hZ
      have hmemrZ : r * Z ∈ Ioi (0 : ℝ) := hrZ
      change (Ioi (0 : ℝ)).indicator (fun v : ℝ => Real.exp (-v) * (v ^ (σ - 1))) (r * Z) =
        (Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-(r * u)) * ((r * u) ^ (σ - 1))) Z
      rw [Set.indicator_of_mem hmemrZ, Set.indicator_of_mem hmemZ]
    · have hrZ : ¬ (0 < r * Z) := fun h => hZ (pos_of_mul_pos_right h hr.le)
      have hmemZ : Z ∉ Ioi (0 : ℝ) := hZ
      have hmemrZ : r * Z ∉ Ioi (0 : ℝ) := hrZ
      change (Ioi (0 : ℝ)).indicator (fun v : ℝ => Real.exp (-v) * (v ^ (σ - 1))) (r * Z) =
        (Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-(r * u)) * ((r * u) ^ (σ - 1))) Z
      rw [Set.indicator_of_notMem hmemrZ, Set.indicator_of_notMem hmemZ]
  have hr_pow_ne : (r ^ (σ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hscaled : IntegrableOn
      (fun Z : ℝ => ((r ^ (σ - 1))⁻¹) * (Real.exp (-(r * Z)) * ((r * Z) ^ (σ - 1)))) (Ioi 0) :=
    hind.const_mul ((r ^ (σ - 1))⁻¹)
  refine hscaled.congr_fun (fun Z hZ => ?_) measurableSet_Ioi
  dsimp only
  have hZp : 0 < Z := hZ
  rw [Real.mul_rpow hr.le hZp.le]
  field_simp [hr_pow_ne]

lemma mellinConvergent_splitGammaProfile (x₀ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun Z : ℝ => (splitGammaProfile x₀ Z : ℂ)) s := by
  let r : ℝ := Real.exp (-2 * |x₀|)
  have hr_pos : 0 < r := Real.exp_pos _
  have hdom_c : IntegrableOn
      (fun Z : ℝ => (Z : ℂ) ^ (s - 1) * Complex.exp (-((r : ℂ) * (Z : ℂ)))) (Ioi 0) := by
    have hreal := integrableOn_rpow_mul_exp_neg_mul hs hr_pos
    refine Integrable.mono' hreal ?_
      ((ae_restrict_mem measurableSet_Ioi).mono (fun Z hZ => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine continuousOn_of_forall_continuousAt (fun Z hZ => ?_)
      have hZp : 0 < Z := hZ
      refine ContinuousAt.mul ?_ (by fun_prop)
      exact ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hZp)
    · have hZp : 0 < Z := hZ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZp, sub_re, one_re]
      have hexp : Complex.exp (-((r : ℂ) * (Z : ℂ))) = ((Real.exp (-(r * Z)) : ℝ) : ℂ) := by
        rw [← ofReal_mul, ← ofReal_neg, ofReal_exp]
      rw [hexp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hmeas : AEStronglyMeasurable
      (fun Z : ℝ => (Z : ℂ) ^ (s - 1) • (splitGammaProfile x₀ Z : ℂ))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_of_forall_continuousAt (fun Z hZ => ?_)
    have hZp : 0 < Z := hZ
    change ContinuousAt (fun Z : ℝ => (Z : ℂ) ^ (s - 1) * (splitGammaProfile x₀ Z : ℂ)) Z
    refine ContinuousAt.mul ?_ (continuousAt_splitGammaProfile x₀ hZp)
    exact ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
      (Complex.ofReal_mem_slitPlane.mpr hZp)
  refine Integrable.mono' (hdom_c.norm.const_mul (1 + Real.exp |x₀|)) hmeas
    ((ae_restrict_mem measurableSet_Ioi).mono (fun Z hZ => ?_))
  have hZp : 0 < Z := hZ
  obtain ⟨hnn, hle⟩ := splitGammaProfile_nonneg_and_le_exp (le_refl |x₀|) hZp
  rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
  have hexp : ‖Complex.exp (-((r : ℂ) * (Z : ℂ)))‖ = Real.exp (-(r * Z)) := by
    have : Complex.exp (-((r : ℂ) * (Z : ℂ))) = ((Real.exp (-(r * Z)) : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← ofReal_neg, ofReal_exp]
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hexp]
  have hneg_r : -r * Z = -(r * Z) := by ring
  rw [← hneg_r]
  calc ‖(Z : ℂ) ^ (s - 1)‖ * splitGammaProfile x₀ Z
      ≤ ‖(Z : ℂ) ^ (s - 1)‖ * ((1 + Real.exp |x₀|) * Real.exp (-r * Z)) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = (1 + Real.exp |x₀|) * (‖(Z : ℂ) ^ (s - 1)‖ * Real.exp (-r * Z)) := by ring

/-- Exact closed form of the Mellin transform of `splitGammaProfile x₀` at `s = w - 1 / 2` for
`1 / 2 < w.re`. -/
theorem mellin_splitGammaProfile_eq (x₀ : ℝ) {w : ℂ} (hw : (1 : ℝ) / 2 < w.re) :
    mellin (fun Z : ℝ => (splitGammaProfile x₀ Z : ℂ)) (w - (1 / 2 : ℂ)) =
      (((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
        G_split x₀ w := by
  let s : ℂ := w - (1 / 2 : ℂ)
  have hs_re : 0 < s.re := by dsimp [s]; simp; norm_num; linarith
  have hw_pos : 0 < w.re := by linarith
  have hw_ne0 : w ≠ 0 := by intro h; rw [h] at hw_pos; simp at hw_pos
  have hs_ne0 : s ≠ 0 := by intro h; rw [h] at hs_re; simp at hs_re
  let r₁ : ℝ := Real.exp (2 * x₀)
  let r₂ : ℝ := Real.exp (-2 * x₀)
  have hr₁_pos : 0 < r₁ := Real.exp_pos _
  have hr₂_pos : 0 < r₂ := Real.exp_pos _
  let f₁ : ℝ → ℂ := fun Z => (Z : ℂ) ^ (s - 1) * Complex.exp (-((r₁ : ℂ) * (Z : ℂ)))
  let f₂ : ℝ → ℂ := fun Z =>
    (Z : ℂ) ^ (s - 1) *
      (((Real.sqrt Z * upperIncompleteGamma ((1 : ℝ) / 2) (r₂ * Z) : ℝ)) : ℂ)
  have hconv_all := mellinConvergent_splitGammaProfile x₀ hs_re
  have hf₁_int : IntegrableOn f₁ (Ioi 0) := by
    have hreal := integrableOn_rpow_mul_exp_neg_mul hs_re hr₁_pos
    refine Integrable.mono' hreal ?_ ((ae_restrict_mem measurableSet_Ioi).mono (fun Z hZ => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine continuousOn_of_forall_continuousAt (fun Z hZ => ?_)
      have hZp : 0 < Z := hZ
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr hZp)).mul (by fun_prop)
    · have hZp : 0 < Z := hZ
      dsimp [f₁]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZp, sub_re, one_re]
      have hexp : Complex.exp (-((r₁ : ℂ) * (Z : ℂ))) = ((Real.exp (-(r₁ * Z)) : ℝ) : ℂ) := by
        rw [← ofReal_mul, ← ofReal_neg, ofReal_exp]
      rw [hexp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsum_eq : ∀ Z ∈ Ioi (0 : ℝ),
      (Z : ℂ) ^ (s - 1) • (splitGammaProfile x₀ Z : ℂ) = f₁ Z + f₂ Z := by
    intro Z hZ
    have hZp : 0 < Z := hZ
    rw [smul_eq_mul]
    unfold splitGammaProfile
    rw [ite_eq_left hZp, upperIncompleteGamma_one_eq_exp]
    dsimp [f₁, f₂, r₁, r₂]
    have hexp : ((Real.exp (-(Real.exp (2 * x₀) * Z)) : ℝ) : ℂ) =
        Complex.exp (-(((Real.exp (2 * x₀) : ℝ) : ℂ) * (Z : ℂ))) := by
      rw [← ofReal_mul, ← ofReal_neg, ofReal_exp]
    rw [ofReal_add, hexp]; ring
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := by
    have htot : IntegrableOn (fun Z : ℝ => f₁ Z + f₂ Z) (Ioi 0) :=
      hconv_all.congr_fun hsum_eq measurableSet_Ioi
    have hsub : IntegrableOn (fun Z : ℝ => (f₁ Z + f₂ Z) - f₁ Z) (Ioi 0) :=
      htot.sub hf₁_int
    exact hsub.congr_fun (fun Z _ => by simp) measurableSet_Ioi
  change mellin (fun Z : ℝ => (splitGammaProfile x₀ Z : ℂ)) s = _
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ioi hsum_eq, integral_add hf₁_int hf₂_int]
  have hI₁ : (∫ Z : ℝ in Ioi 0, f₁ Z) =
      Complex.exp ((1 - 2 * w) * (x₀ : ℂ)) * Gamma s := by
    dsimp [f₁]
    rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs_re hr₁_pos]
    congr 1
    have h1r : (1 : ℂ) / (r₁ : ℂ) = ((Real.exp (-2 * x₀) : ℝ) : ℂ) := by
      dsimp [r₁]
      have : (Real.exp (2 * x₀))⁻¹ = Real.exp (-2 * x₀) := by
        rw [show -2 * x₀ = -(2 * x₀) by ring, Real.exp_neg]
      rw [one_div, ← ofReal_inv, this]
    rw [h1r]
    have hlog : Complex.log ((Real.exp (-2 * x₀) : ℝ) : ℂ) = ((-2 * x₀ : ℝ) : ℂ) := by
      rw [← ofReal_log (Real.exp_pos _).le, Real.log_exp]
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'), hlog]
    congr 1
    dsimp [s]; push_cast; ring
  -- Evaluate ∫_{Ioi 0} f₂ Z via Fubini on (Ioi 0) × (Ioi 0)
  let K₂ : ℝ × ℝ → ℂ := fun p =>
    if r₂ * p.1 < p.2 then
      ((p.1 : ℂ) ^ (w - 1)) * (((Real.exp (-p.2) * (p.2 ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)
    else 0
  have hf₂_fub_eq : ∀ Z ∈ Ioi (0 : ℝ),
      f₂ Z = ∫ u : ℝ in Ioi 0, K₂ (Z, u) := by
    intro Z hZ
    have hZp : 0 < Z := hZ
    dsimp [f₂, K₂]
    have hpowZ : (Z : ℂ) ^ (s - 1) * ((Real.sqrt Z : ℝ) : ℂ) = (Z : ℂ) ^ (w - 1) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hZp.le,
        ← cpow_add _ _ (ofReal_ne_zero.mpr hZp.ne')]
      congr 1; dsimp [s]; push_cast; ring
    have hu_int :
        (((upperIncompleteGamma ((1 : ℝ) / 2) (r₂ * Z) : ℝ)) : ℂ) =
          ∫ u : ℝ in Ioi 0,
            if r₂ * Z < u then
              (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)
            else 0 := by
      unfold upperIncompleteGamma
      have hcast_int :
          (((∫ u : ℝ in Ioi (r₂ * Z), Real.exp (-u) * Real.rpow u ((1 : ℝ) / 2 - 1)) : ℝ) : ℂ) =
            ∫ u : ℝ in Ioi (r₂ * Z),
              (((Real.exp (-u) * Real.rpow u ((1 : ℝ) / 2 - 1) : ℝ)) : ℂ) :=
        integral_ofReal.symm
      rw [hcast_int]
      have hrZ_pos : 0 < r₂ * Z := mul_pos hr₂_pos hZp
      have hind_eq :
          (∫ u : ℝ in Ioi (r₂ * Z),
              (((Real.exp (-u) * Real.rpow u ((1 : ℝ) / 2 - 1) : ℝ)) : ℂ)) =
            ∫ u : ℝ in Ioi 0,
              (Ioi (r₂ * Z)).indicator
                (fun v : ℝ => (((Real.exp (-v) * (v ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)) u := by
        rw [setIntegral_indicator measurableSet_Ioi,
          inter_eq_self_of_subset_right (Ioi_subset_Ioi hrZ_pos.le)]
        refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
        change (((Real.exp (-u) * (u ^ ((1 : ℝ) / 2 - 1)) : ℝ)) : ℂ) =
          (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)
        rw [show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by norm_num]
      rw [hind_eq]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      by_cases hlt : r₂ * Z < u
      · have hmem : u ∈ Ioi (r₂ * Z) := hlt
        rw [Set.indicator_of_mem hmem, ite_eq_left hlt]
      · have hmem : u ∉ Ioi (r₂ * Z) := hlt
        rw [Set.indicator_of_notMem hmem, ite_eq_right hlt]
    calc (Z : ℂ) ^ (s - 1) * (((Real.sqrt Z * upperIncompleteGamma ((1 : ℝ) / 2) (r₂ * Z) : ℝ)) : ℂ)
        = ((Z : ℂ) ^ (s - 1) * ((Real.sqrt Z : ℝ) : ℂ)) *
            (((upperIncompleteGamma ((1 : ℝ) / 2) (r₂ * Z) : ℝ)) : ℂ) := by
            rw [ofReal_mul]; ring
      _ = (Z : ℂ) ^ (w - 1) *
            ∫ u : ℝ in Ioi 0,
              if r₂ * Z < u then
                (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)
              else 0 := by
            rw [hpowZ, hu_int]
      _ = ∫ u : ℝ in Ioi 0,
            if r₂ * Z < u then
              (Z : ℂ) ^ (w - 1) * (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)
            else 0 := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
            split_ifs <;> simp
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have hK₂_meas : AEStronglyMeasurable K₂ (μ₀.prod μ₀) := by
    have hopen_sub : IsOpen {p : ℝ × ℝ | r₂ * p.1 < p.2} :=
      isOpen_lt (by fun_prop) continuous_snd
    have hcont_body : ContinuousOn
        (fun p : ℝ × ℝ =>
          ((p.1 : ℂ) ^ (w - 1)) * (((Real.exp (-p.2) * (p.2 ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ))
        ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
      refine continuousOn_of_forall_continuousAt (fun p hp => ?_)
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      refine ContinuousAt.mul ?_ ?_
      · exact ContinuousAt.cpow (continuous_ofReal.comp continuous_fst).continuousAt
          continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hp1)
      · refine continuous_ofReal.continuousAt.comp (ContinuousAt.mul (by fun_prop) ?_)
        exact ContinuousAt.rpow continuous_snd.continuousAt continuousAt_const (Or.inl hp2.ne')
    let S_lt : Set (ℝ × ℝ) := {p : ℝ × ℝ | r₂ * p.1 < p.2}
    have heq_ind : EqOn K₂
        (S_lt.indicator (fun p : ℝ × ℝ =>
          ((p.1 : ℂ) ^ (w - 1)) * (((Real.exp (-p.2) * (p.2 ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)))
        ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) := by
      intro p _
      dsimp [K₂]
      by_cases hlt : r₂ * p.1 < p.2
      · have hmem : p ∈ S_lt := hlt
        rw [ite_eq_left hlt, Set.indicator_of_mem hmem]
      · have hmem : p ∉ S_lt := hlt
        rw [ite_eq_right hlt, Set.indicator_of_notMem hmem]
    have hprod_res : μ₀.prod μ₀ = (volume.prod volume).restrict ((Ioi (0 : ℝ)) ×ˢ (Ioi (0 : ℝ))) :=
      Measure.prod_restrict (Ioi 0) (Ioi 0)
    rw [hprod_res]
    exact ((hcont_body.aestronglyMeasurable
      (measurableSet_Ioi.prod measurableSet_Ioi)).indicator hopen_sub.measurableSet).congr
      ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono
        (fun p hp => (heq_ind hp).symm))
  have hmp_swap : MeasurePreserving Prod.swap (μ₀.prod μ₀) (μ₀.prod μ₀) :=
    Measure.measurePreserving_swap
  have hK₂_int_swap : Integrable (K₂ ∘ Prod.swap) (μ₀.prod μ₀) := by
    have hmeas_swap : AEStronglyMeasurable (K₂ ∘ Prod.swap) (μ₀.prod μ₀) :=
      hK₂_meas.comp_measurePreserving hmp_swap
    refine (integrable_prod_iff hmeas_swap).mpr ⟨?_, ?_⟩
    · refine ((ae_restrict_mem measurableSet_Ioi).mono (fun u hu => ?_))
      have hu_pos : 0 < u := hu
      have hr₁r₂ : r₁ * r₂ = 1 := by
        dsimp [r₁, r₂]; rw [← Real.exp_add]; simp
      have hdom_Z : IntegrableOn (fun Z : ℝ => Z ^ (w.re - 1)) (Ioc 0 (r₁ * u)) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
        exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hdom_Ioi : IntegrableOn
          ((Ioc 0 (r₁ * u)).indicator
            (fun v : ℝ => (Real.exp (-u) * (u ^ (-(1 : ℝ) / 2))) * (v ^ (w.re - 1))))
          (Ioi 0) volume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
        have hcm : IntegrableOn
            (fun v : ℝ => (Real.exp (-u) * (u ^ (-(1 : ℝ) / 2))) * (v ^ (w.re - 1)))
            (Ioc 0 (r₁ * u)) volume := hdom_Z.const_mul _
        rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc]
        exact hcm.mono_set inter_subset_left
      have hmeas_Z : AEStronglyMeasurable (fun Z : ℝ => K₂ (Z, u)) (volume.restrict (Ioi 0)) := by
        let S_Z : Set ℝ := {Z : ℝ | r₂ * Z < u}
        have hopen_Z : IsOpen S_Z := isOpen_lt (continuous_const.mul (continuous_id' : Continuous (fun Z : ℝ => Z))) continuous_const
        have hmeas_SZ : MeasurableSet S_Z := hopen_Z.measurableSet
        have hcont_Z : ContinuousOn
            (fun Z : ℝ =>
              ((Z : ℂ) ^ (w - 1)) * (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ))
            (Ioi 0) := by
          refine continuousOn_of_forall_continuousAt (fun Z hZ => ?_)
          have hZp : 0 < Z := hZ
          exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
            (Complex.ofReal_mem_slitPlane.mpr hZp)).mul continuousAt_const
        have hind_meas : AEStronglyMeasurable
            (S_Z.indicator (fun Z : ℝ =>
              ((Z : ℂ) ^ (w - 1)) * (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)))
            (volume.restrict (Ioi 0)) :=
          (hcont_Z.aestronglyMeasurable measurableSet_Ioi).indicator hmeas_SZ
        refine hind_meas.congr ((ae_restrict_mem measurableSet_Ioi).mono (fun Z _ => ?_))
        dsimp [K₂]
        by_cases h : r₂ * Z < u
        · have hm : Z ∈ S_Z := h
          rw [Set.indicator_of_mem hm, ite_eq_left h]
        · have hm : Z ∉ S_Z := h
          rw [Set.indicator_of_notMem hm, ite_eq_right h]
      refine Integrable.mono' hdom_Ioi hmeas_Z
        ((ae_restrict_mem measurableSet_Ioi).mono (fun Z hZ => ?_))
      have hZp : 0 < Z := hZ
      dsimp [Function.comp, K₂]
      by_cases hlt : r₂ * Z < u
      · have hZ_le : Z ≤ r₁ * u := by
          calc Z = (r₁ * r₂) * Z := by rw [hr₁r₂, one_mul]
            _ = r₁ * (r₂ * Z) := by ring
            _ ≤ r₁ * u := mul_le_mul_of_nonneg_left hlt.le hr₁_pos.le
        have hmem_Ioc : Z ∈ Ioc 0 (r₁ * u) := ⟨hZp, hZ_le⟩
        rw [ite_eq_left hlt, Set.indicator_of_mem hmem_Ioc, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hZp, sub_re, one_re,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
      · rw [ite_eq_right hlt, norm_zero]
        by_cases hmem : Z ∈ Ioc 0 (r₁ * u)
        · rw [Set.indicator_of_mem hmem]
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _))
            (Real.rpow_nonneg hZp.le _)
        · rw [Set.indicator_of_notMem hmem]
    · have hr₁r₂ : r₁ * r₂ = 1 := by
        dsimp [r₁, r₂]; rw [← Real.exp_add]; simp
      have hdom_u : IntegrableOn
          (fun u : ℝ =>
            ((r₁ ^ w.re) / w.re) * (Real.exp (-u) * (u ^ ((s.re + 1) - 1))))
          (Ioi 0) :=
        (Real.GammaIntegral_convergent (by linarith : 0 < s.re + 1)).const_mul _
      refine hdom_u.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hu_pos : 0 < u := hu
      have hset_eq : ∀ Z ∈ Ioi (0 : ℝ),
          ‖K₂ (Z, u)‖ =
            if Z < r₁ * u then
              (Real.exp (-u) * (u ^ (-(1 : ℝ) / 2))) * (Z ^ (w.re - 1))
            else 0 := by
        intro Z hZ
        have hZp : 0 < Z := hZ
        have hiff : r₂ * Z < u ↔ Z < r₁ * u := by
          constructor
          · intro h
            calc Z = r₁ * (r₂ * Z) := by rw [← mul_assoc, hr₁r₂, one_mul]
              _ < r₁ * u := mul_lt_mul_of_pos_left h hr₁_pos
          · intro h
            calc r₂ * Z < r₂ * (r₁ * u) := mul_lt_mul_of_pos_left h hr₂_pos
              _ = u := by rw [← mul_assoc, mul_comm r₂ r₁, hr₁r₂, one_mul]
        dsimp [K₂]
        by_cases hlt : Z < r₁ * u
        · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt, norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hZp, sub_re, one_re,
            Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _)),
            mul_comm]
        · rw [ite_eq_right (mt hiff.mp hlt), ite_eq_right hlt, norm_zero]
      change ((r₁ ^ w.re) / w.re) * (Real.exp (-u) * (u ^ ((s.re + 1) - 1))) =
        ∫ Z : ℝ in Ioi 0, ‖K₂ (Z, u)‖
      rw [setIntegral_congr_fun measurableSet_Ioi hset_eq]
      have hind_eq :
          (∫ Z : ℝ in Ioi 0,
              if Z < r₁ * u then
                (Real.exp (-u) * (u ^ (-(1 : ℝ) / 2))) * (Z ^ (w.re - 1))
              else 0) =
            ∫ Z : ℝ in Ioo 0 (r₁ * u),
              (Real.exp (-u) * (u ^ (-(1 : ℝ) / 2))) * (Z ^ (w.re - 1)) := by
        have h1 :
            (∫ Z : ℝ in Ioi 0,
                if Z < r₁ * u then
                  (Real.exp (-u) * (u ^ (-(1 : ℝ) / 2))) * (Z ^ (w.re - 1))
                else 0) =
              ∫ Z : ℝ in Ioi 0,
                (Iio (r₁ * u)).indicator
                  (fun v : ℝ =>
                    (Real.exp (-u) * (u ^ (-(1 : ℝ) / 2))) * (v ^ (w.re - 1))) Z := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
          by_cases hlt : Z < r₁ * u
          · have hm : Z ∈ Iio (r₁ * u) := hlt
            rw [ite_eq_left hlt, Set.indicator_of_mem hm]
          · have hm : Z ∉ Iio (r₁ * u) := hlt
            rw [ite_eq_right hlt, Set.indicator_of_notMem hm]
        rw [h1, setIntegral_indicator measurableSet_Iio]
        rfl
      have hr₁u_pos : 0 < r₁ * u := mul_pos hr₁_pos hu_pos
      rw [hind_eq, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr₁u_pos.le,
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < w.re - 1)),
        show w.re - 1 + 1 = w.re by ring,
        Real.zero_rpow hw_pos.ne', sub_zero,
        Real.mul_rpow hr₁_pos.le hu_pos.le]
      have hs_exp : (s.re + 1) - 1 = -(1 : ℝ) / 2 + w.re := by
        dsimp [s]; simp; ring
      rw [hs_exp, Real.rpow_add hu_pos]
      ring
  have hK₂_int : Integrable K₂ (μ₀.prod μ₀) := by
    have hcomp : (K₂ ∘ Prod.swap) ∘ Prod.swap = K₂ := by
      funext p; cases p; rfl
    rw [← hcomp]
    exact (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr
      hK₂_int_swap
  have hswap := integral_integral_swap (μ := μ₀) (ν := μ₀)
    (f := fun Z u => K₂ (Z, u)) hK₂_int
  have hI₂_eq_swap : (∫ Z : ℝ in Ioi 0, f₂ Z) =
      ∫ u : ℝ in Ioi 0, ∫ Z : ℝ in Ioi 0, K₂ (Z, u) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hf₂_fub_eq]
    exact hswap
  have hr₁r₂ : r₁ * r₂ = 1 := by
    dsimp [r₁, r₂]; rw [← Real.exp_add]; simp
  have hinner_Z : ∀ u ∈ Ioi (0 : ℝ),
      (∫ Z : ℝ in Ioi 0, K₂ (Z, u)) =
        (Complex.exp (2 * w * (x₀ : ℂ)) / w) *
          ((u : ℂ) ^ ((s + 1) - 1) * Complex.exp (-(1 : ℂ) * (u : ℂ))) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hr₁u_pos : 0 < r₁ * u := mul_pos hr₁_pos hu_pos
    have hiff : ∀ Z : ℝ, r₂ * Z < u ↔ Z < r₁ * u := by
      intro Z
      constructor
      · intro h
        calc Z = r₁ * (r₂ * Z) := by rw [← mul_assoc, hr₁r₂, one_mul]
          _ < r₁ * u := mul_lt_mul_of_pos_left h hr₁_pos
      · intro h
        calc r₂ * Z < r₂ * (r₁ * u) := mul_lt_mul_of_pos_left h hr₂_pos
          _ = u := by rw [← mul_assoc, mul_comm r₂ r₁, hr₁r₂, one_mul]
    have h1 :
        (∫ Z : ℝ in Ioi 0, K₂ (Z, u)) =
          ∫ Z : ℝ in Ioo 0 (r₁ * u),
            ((Z : ℂ) ^ (w - 1)) *
              (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ) := by
      have hind :
          (∫ Z : ℝ in Ioi 0, K₂ (Z, u)) =
            ∫ Z : ℝ in Ioi 0,
              (Iio (r₁ * u)).indicator
                (fun Z : ℝ =>
                  ((Z : ℂ) ^ (w - 1)) *
                    (((Real.exp (-u) * (u ^ (-(1 : ℝ) / 2)) : ℝ)) : ℂ)) Z := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun Z _ => ?_)
        dsimp [K₂]
        by_cases hlt : Z < r₁ * u
        · have hm : Z ∈ Iio (r₁ * u) := hlt
          rw [ite_eq_left ((hiff Z).mpr hlt), Set.indicator_of_mem hm]
        · have hm : Z ∉ Iio (r₁ * u) := hlt
          rw [ite_eq_right (mt (hiff Z).mp hlt), Set.indicator_of_notMem hm]
      rw [hind, setIntegral_indicator measurableSet_Iio]
      rfl
    rw [h1, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr₁u_pos.le,
      intervalIntegral.integral_mul_const,
      integral_cpow (Or.inl (by simp; linarith : -1 < (w - 1).re)),
      ofReal_zero, show w - 1 + 1 = w by ring, zero_cpow hw_ne0, sub_zero]
    have hr₁u_cpow : (((r₁ * u : ℝ)) : ℂ) ^ w =
        Complex.exp (2 * w * (x₀ : ℂ)) * ((u : ℂ) ^ w) := by
      rw [ofReal_mul, mul_cpow_ofReal_nonneg hr₁_pos.le hu_pos.le]
      congr 1
      dsimp [r₁]
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr₁_pos.ne'),
        ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1; push_cast; ring
    have hu_pow : ((u : ℂ) ^ w) * (((u ^ (-(1 : ℝ) / 2) : ℝ)) : ℂ) =
        (u : ℂ) ^ ((s + 1) - 1) := by
      rw [ofReal_cpow hu_pos.le, ← cpow_add _ _ (ofReal_ne_zero.mpr hu_pos.ne')]
      congr 1; dsimp [s]; push_cast; ring
    have hexp_u : ((Real.exp (-u) : ℝ) : ℂ) = Complex.exp (-(1 : ℂ) * (u : ℂ)) := by
      rw [ofReal_exp]; congr 1; push_cast; ring
    rw [hr₁u_cpow, ofReal_mul, hexp_u]
    calc ((Complex.exp (2 * w * (x₀ : ℂ)) * (u : ℂ) ^ w) / w) *
          (Complex.exp (-(1 : ℂ) * (u : ℂ)) * (((u ^ (-(1 : ℝ) / 2) : ℝ)) : ℂ))
        = (Complex.exp (2 * w * (x₀ : ℂ)) / w) *
            (((u : ℂ) ^ w * (((u ^ (-(1 : ℝ) / 2) : ℝ)) : ℂ)) *
              Complex.exp (-(1 : ℂ) * (u : ℂ))) := by ring
      _ = (Complex.exp (2 * w * (x₀ : ℂ)) / w) *
            ((u : ℂ) ^ ((s + 1) - 1) * Complex.exp (-(1 : ℂ) * (u : ℂ))) := by rw [hu_pow]
  have hI₂ : (∫ Z : ℝ in Ioi 0, f₂ Z) =
      ((s * Complex.exp (2 * w * (x₀ : ℂ))) / w) * Gamma s := by
    rw [hI₂_eq_swap, setIntegral_congr_fun measurableSet_Ioi hinner_Z, integral_const_mul]
    have hsp1_re : 0 < (s + 1).re := by simp; linarith
    have hint_sp1 := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s + 1) (r := 1)
      hsp1_re zero_lt_one
    have hcongr_u :
        (∫ u : ℝ in Ioi 0, (u : ℂ) ^ ((s + 1) - 1) * Complex.exp (-(1 : ℂ) * (u : ℂ))) =
          ((1 : ℂ) / ((1 : ℝ) : ℂ)) ^ (s + 1) * Gamma (s + 1) := by
      simpa using hint_sp1
    rw [hcongr_u]
    simp only [ofReal_one, div_one, one_cpow, one_mul]
    rw [Complex.Gamma_add_one s hs_ne0]
    ring
  rw [hI₁, hI₂]
  have hGs1 : Gamma (w + (1 / 2 : ℂ)) = (w - (1 / 2 : ℂ)) * Gamma s := by
    have : w + (1 / 2 : ℂ) = s + 1 := by dsimp [s]; ring
    rw [this, Complex.Gamma_add_one s hs_ne0]
  rw [hGs1]
  have hN := (mul_G_split x₀ w).symm
  have hs_def : s = w - (1 / 2 : ℂ) := rfl
  rw [hs_def] at hs_ne0 ⊢
  have hden2_ne : 2 * w * (w - (1 / 2 : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hw_ne0) hs_ne0
  calc Complex.exp ((1 - 2 * w) * (x₀ : ℂ)) * Gamma (w - (1 / 2 : ℂ)) +
        (((w - (1 / 2 : ℂ)) * Complex.exp (2 * w * (x₀ : ℂ))) / w) * Gamma (w - (1 / 2 : ℂ))
      = (Gamma (w - (1 / 2 : ℂ)) / w) * N_split x₀ w := by
          unfold N_split; field_simp [hw_ne0]
    _ = (Gamma (w - (1 / 2 : ℂ)) / w) * ((2 * w - (1 / 2 : ℂ)) * G_split x₀ w) := by rw [hN]
    _ = (((4 * w - 1) * ((w - (1 / 2 : ℂ)) * Gamma (w - (1 / 2 : ℂ)))) /
          (2 * w * (w - (1 / 2 : ℂ)))) * G_split x₀ w := by
          apply mul_right_cancel₀ hden2_ne
          have hr : (((4 * w - 1) * ((w - (1 / 2 : ℂ)) * Gamma (w - (1 / 2 : ℂ)))) /
                (2 * w * (w - (1 / 2 : ℂ)))) * G_split x₀ w * (2 * w * (w - (1 / 2 : ℂ))) =
              (((4 * w - 1) * ((w - (1 / 2 : ℂ)) * Gamma (w - (1 / 2 : ℂ)))) /
                (2 * w * (w - (1 / 2 : ℂ))) * (2 * w * (w - (1 / 2 : ℂ)))) * G_split x₀ w := by
            ring
          rw [hr, div_mul_cancel₀ _ hden2_ne]
          field_simp [hw_ne0]; try ring

lemma verticalIntegrable_mellin_splitGammaProfile_half (x₀ : ℝ) :
    Complex.VerticalIntegrable
      (mellin (fun Z : ℝ => (splitGammaProfile x₀ Z : ℂ))) ((1 : ℝ) / 2) := by
  unfold Complex.VerticalIntegrable
  obtain ⟨C_G, hCG_pos, hG_bnd⟩ := exists_G_D_split_strip_bound 1 1 |x₀| (abs_nonneg x₀)
  obtain ⟨_, C_hi, M_gam, _, hChi_pos, hMgam_nn, hGam_bnds⟩ :=
    exists_gamma_strip_exp_bounds (a := (3 : ℝ) / 2) (b := (3 : ℝ) / 2) (by norm_num) le_rfl
  obtain ⟨C_tail, hCtail_pos, hCtail⟩ := exists_exp_neg_pi_half_le_rpow_neg_three_halves M_gam
  have hcont : Continuous (fun t : ℝ =>
      mellin (fun Z : ℝ => (splitGammaProfile x₀ Z : ℂ))
        ((((1 : ℝ) / 2 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    have hfn : (fun t : ℝ =>
        mellin (fun Z : ℝ => (splitGammaProfile x₀ Z : ℂ))
          ((((1 : ℝ) / 2 : ℝ) : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ =>
          let w : ℂ := 1 + (t : ℂ) * I
          (((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
            G_split x₀ w := by
      funext t
      have hw : ((((1 : ℝ) / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 + (t : ℂ) * I) - (1 / 2 : ℂ) := by
        push_cast; ring
      rw [hw, mellin_splitGammaProfile_eq x₀ (by simp; norm_num)]
    rw [hfn]
    refine Continuous.mul ?_ ((differentiable_G_split x₀).continuous.comp (by fun_prop))
    refine Continuous.div ?_ (by fun_prop) (fun t => ?_)
    · refine Continuous.mul (by fun_prop) ?_
      refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hnot : ∀ m : ℕ, (1 + (t : ℂ) * I) + (1 / 2 : ℂ) ≠ -(m : ℂ) := by
        intro m hm
        have hre := congrArg Complex.re hm
        simp at hre; norm_num at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ContinuousAt.comp (g := Gamma) (f := fun u : ℝ => (1 + (u : ℂ) * I) + (1 / 2 : ℂ))
        (Complex.differentiableAt_Gamma _ hnot).continuousAt
        (by fun_prop : Continuous (fun u : ℝ => (1 + (u : ℂ) * I) + (1 / 2 : ℂ))).continuousAt
    · refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
      · intro h; have := congrArg Complex.re h; simp at this
      · intro h; have := congrArg Complex.re h; simp at this; norm_num at this
  refine Integrable.mono'
    (integrable_one_add_abs_rpow_neg_three_halves.const_mul (8 * C_hi * C_G * C_tail))
    hcont.aestronglyMeasurable (Eventually.of_forall (fun t => ?_))
  let w : ℂ := 1 + (t : ℂ) * I
  have hw_eq : ((((1 : ℝ) / 2 : ℝ) : ℂ) + (t : ℂ) * I) = w - (1 / 2 : ℂ) := by
    dsimp [w]; push_cast; ring
  rw [hw_eq, mellin_splitGammaProfile_eq x₀ (by dsimp [w]; simp; norm_num)]
  have hrat_le : ‖(4 * w - 1) / (2 * w * (w - (1 / 2 : ℂ)))‖ ≤ 8 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    have hnum : ‖4 * w - 1‖ ≤ 4 * (1 + |t|) := by
      have : 4 * w - 1 = (3 : ℂ) + (4 : ℂ) * ((t : ℂ) * I) := by dsimp [w]; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real]
      linarith [abs_nonneg t]
    have hden1 : (1 + |t|) / 2 ≤ ‖w‖ := by
      have h1 : (1 : ℝ) ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w; dsimp [w] at this; simpa using this
      have h2 : |t| ≤ ‖w‖ := by
        have := Complex.abs_im_le_norm w; dsimp [w] at this; simpa using this
      linarith
    have hden2 : (1 / 2 : ℝ) ≤ ‖w - (1 / 2 : ℂ)‖ := by
      have := Complex.abs_re_le_norm (w - (1 / 2 : ℂ))
      dsimp [w] at this; simp at this; norm_num at this; linarith
    have hden : (1 + |t|) / 2 ≤ 2 * ‖w‖ * ‖w - (1 / 2 : ℂ)‖ := by
      nlinarith [abs_nonneg t, norm_nonneg w]
    calc ‖4 * w - 1‖ / (2 * ‖w‖ * ‖w - (1 / 2 : ℂ)‖)
        ≤ (4 * (1 + |t|)) / ((1 + |t|) / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 8 := by
          have hp : 0 < 1 + |t| := by positivity
          field_simp [hp.ne']; norm_num
  have hGam : ‖Gamma (w + (1 / 2 : ℂ))‖ ≤
      C_hi * ((1 + |t|) ^ M_gam) * Real.exp (-(Real.pi / 2) * |t|) := by
    have h0 := (hGam_bnds (w + (1 / 2 : ℂ))
      (by dsimp [w]; simp; norm_num) (by dsimp [w]; simp; norm_num)).2
    have him : (w + (1 / 2 : ℂ)).im = t := by dsimp [w]; simp
    rw [him] at h0
    exact h0
  have hG_le : ‖G_split x₀ w‖ ≤ C_G :=
    (hG_bnd x₀ w (le_refl |x₀|) (by dsimp [w]; simp) (by dsimp [w]; simp)).1
  have hre_form :
      (((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) * G_split x₀ w =
        ((4 * w - 1) / (2 * w * (w - (1 / 2 : ℂ)))) * Gamma (w + (1 / 2 : ℂ)) * G_split x₀ w := by
    ring
  rw [hre_form, norm_mul, norm_mul]
  have htail_t := hCtail |t| (abs_nonneg t)
  calc ‖(4 * w - 1) / (2 * w * (w - (1 / 2 : ℂ)))‖ * ‖Gamma (w + (1 / 2 : ℂ))‖ * ‖G_split x₀ w‖
      ≤ 8 * (C_hi * ((1 + |t|) ^ M_gam) * Real.exp (-(Real.pi / 2) * |t|)) * C_G := by
        refine mul_le_mul (mul_le_mul hrat_le hGam (norm_nonneg _) (by positivity))
          hG_le (norm_nonneg _) (by positivity)
    _ = (8 * C_hi * C_G) * (((1 + |t|) ^ M_gam) * Real.exp (-(Real.pi / 2) * |t|)) := by ring
    _ ≤ (8 * C_hi * C_G) * (C_tail * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left htail_t (by positivity)
    _ = (8 * C_hi * C_G * C_tail) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by ring

/-- Mellin inversion representation of `splitGammaProfile x₀ Z` (`Z > 0`) as a vertical integral
along `w = 1 + I * t`. -/
theorem splitGammaProfile_eq_vertical_integral (x₀ : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    (splitGammaProfile x₀ Z : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          ((Z : ℂ) ^ ((1 / 2 : ℂ) - (1 + I * (t : ℂ)))) *
            ((((4 * (1 + I * (t : ℂ)) - 1) * Gamma ((1 + I * (t : ℂ)) + (1 / 2 : ℂ))) /
              (2 * (1 + I * (t : ℂ)) * ((1 + I * (t : ℂ)) - (1 / 2 : ℂ)))) *
              G_split x₀ (1 + I * (t : ℂ))) := by
  have hinv := mellinInv_mellin_eq ((1 : ℝ) / 2)
    (fun u : ℝ => (splitGammaProfile x₀ u : ℂ)) hZ
    (mellinConvergent_splitGammaProfile x₀ (by norm_num))
    (verticalIntegrable_mellin_splitGammaProfile_half x₀)
    (continuousAt_splitGammaProfile x₀ hZ)
  rw [← hinv]
  unfold mellinInv
  rw [Complex.real_smul]
  have hcast_pi : (((1 / (2 * Real.pi) : ℝ)) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; rfl
  rw [hcast_pi]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [smul_eq_mul]
  have hw_arg : ((((1 : ℝ) / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 + I * (t : ℂ)) - (1 / 2 : ℂ) := by
    push_cast; ring
  have hw_exp : -((((1 : ℝ) / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) - (1 + I * (t : ℂ)) := by
    push_cast; ring
  rw [hw_exp, hw_arg, mellin_splitGammaProfile_eq x₀ (by simp; norm_num)]

/-! ## 3. Direct $y$-Domain Beta/Chebyshev Evaluation of the `thetaArch` Mellin Integral -/

private lemma integrableOn_thetaArch_cpow (κ : ℕ) {w : ℂ} (hw : (1 : ℝ) / 2 ≤ w.re) :
    IntegrableOn
      (fun y : ℝ => thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)))
      (Ioo (-1 : ℝ) 1) := by
  have hcont : ContinuousOn
      (fun y : ℝ => thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)))
      (Ioo (-1 : ℝ) 1) := by
    refine continuousOn_of_forall_continuousAt (fun y hy => ?_)
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hth : ContinuousAt (thetaArch κ) y := by
      let raw : ℝ → ℂ := fun u =>
        (I / (2 * (Real.pi : ℂ))) *
          ((((u : ℂ) + I * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)) -
            (((u : ℂ) - I * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)))
      have hraw : ContinuousAt raw y := by dsimp [raw]; fun_prop
      refine hraw.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
      dsimp [raw]; unfold thetaArch
      rw [ite_eq_left (abs_lt.mpr hu)]
    refine hth.mul ?_
    exact ContinuousAt.cpow
      (continuous_ofReal.comp (by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2))).continuousAt
      continuousAt_const (Complex.ofReal_mem_slitPlane.mpr h1y_pos)
  have hdom : IntegrableOn (fun _ : ℝ => (Real.pi)⁻¹) (Ioo (-1 : ℝ) 1) := by
    simp
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono (fun y hy => ?_))
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h1y_le1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1y_pos]
  have hexp_nn : 0 ≤ (w - (1 / 2 : ℂ)).re := by simp; norm_num; linarith
  have hrpow_le1 : (1 - y ^ 2) ^ (w - (1 / 2 : ℂ)).re ≤ 1 :=
    Real.rpow_le_one h1y_pos.le h1y_le1 hexp_nn
  calc ‖thetaArch κ y‖ * ((1 - y ^ 2) ^ (w - (1 / 2 : ℂ)).re)
      ≤ (Real.pi)⁻¹ * 1 :=
        mul_le_mul (norm_thetaArch_le κ y) hrpow_le1 (by positivity) (by positivity)
    _ = (Real.pi)⁻¹ := mul_one _

/-- Base case `κ = 1` of the `thetaArch` Beta integral for `1 / 2 ≤ w.re`. -/
private lemma thetaArch_one_mellin_integral_eq {w : ℂ} (hw : (1 : ℝ) / 2 ≤ w.re) :
    (∫ y in Ioo (-1 : ℝ) 1,
        thetaArch 1 y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) =
      -((1 : ℂ) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
        (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) := by
  have hw_pos : 0 < w.re := by linarith
  have hpt : ∀ y ∈ Ioo (-1 : ℝ) 1,
      thetaArch 1 y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) =
        -((1 : ℂ) / (Real.pi : ℂ)) * (((1 - y ^ 2 : ℝ)) : ℂ) ^ w := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    unfold thetaArch
    rw [ite_eq_left hy_abs, show 2 * 1 - 1 = 1 by norm_num, pow_one, pow_one]
    have hsub :
        ((y : ℂ) + I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) -
          ((y : ℂ) - I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)) =
          2 * I * (((1 - y ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ)) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow h1y_pos.le]
      push_cast; ring
    rw [hsub]
    have hI2 : (I / (2 * (Real.pi : ℂ))) * (2 * I * (((1 - y ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ))) =
        -((1 : ℂ) / (Real.pi : ℂ)) * (((1 - y ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ)) := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
      calc (I / (2 * (Real.pi : ℂ))) * (2 * I * (((1 - y ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ)))
          = ((I ^ 2) / (Real.pi : ℂ)) * (((1 - y ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ)) := by
              field_simp [hpi_ne]
        _ = -((1 : ℂ) / (Real.pi : ℂ)) * (((1 - y ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ)) := by
              rw [I_sq]; ring
    rw [hI2, mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr h1y_pos.ne')]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul]
  have heven_split :
      (∫ y in Ioo (-1 : ℝ) 1, (((1 - y ^ 2 : ℝ)) : ℂ) ^ w) =
        2 * ∫ y in Ioo (0 : ℝ) 1, (((1 - y ^ 2 : ℝ)) : ℂ) ^ w := by
    let g0 : ℝ → ℂ := fun y =>
      if |y| < 1 then (((1 - y ^ 2 : ℝ)) : ℂ) ^ w else 0
    have hg0_Ioo : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
        (∫ y in Ioo a b, (((1 - y ^ 2 : ℝ)) : ℂ) ^ w) = ∫ y in a..b, g0 y := by
      intro a b ha hab hb
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
      have habs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp [g0]; rw [ite_eq_left habs]
    have hg0_int : ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g0 volume a b := by
      intro a b ha hab hb
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hdom : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a b) := by simp
      have hmeas : AEStronglyMeasurable g0 (volume.restrict (Ioc a b)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hcont : ContinuousOn (fun y : ℝ => (((1 - y ^ 2 : ℝ)) : ℂ) ^ w) (Ioo a b) := by
          refine continuousOn_of_forall_continuousAt (fun y hy => ?_)
          have h1y_pos : 0 < 1 - y ^ 2 := by
            have hy_lo : -1 < y := lt_of_le_of_lt ha hy.1
            have hy_hi : y < 1 := lt_of_lt_of_le hy.2 hb
            nlinarith [hy_lo, hy_hi]
          exact ContinuousAt.cpow
            (continuous_ofReal.comp (by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2))).continuousAt
            continuousAt_const (Complex.ofReal_mem_slitPlane.mpr h1y_pos)
        exact (hcont.aestronglyMeasurable measurableSet_Ioo).congr
          ((ae_restrict_mem measurableSet_Ioo).mono (fun y hy => by
            have habs : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
            dsimp [g0]; rw [ite_eq_left habs]))
      refine Integrable.mono' hdom hmeas ((ae_restrict_mem measurableSet_Ioc).mono (fun y _ => ?_))
      dsimp [g0]
      split_ifs with habs
      · have hy_pair := abs_lt.mp habs
        have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy_pair.1, hy_pair.2]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos h1y_pos]
        exact Real.rpow_le_one h1y_pos.le (by nlinarith [sq_nonneg y]) hw_pos.le
      · simp
    rw [hg0_Ioo (-1) 1 le_rfl (by norm_num) le_rfl,
      hg0_Ioo 0 1 (by norm_num) zero_le_one le_rfl,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg0_int (-1) 0 le_rfl (by norm_num) (by norm_num))
        (hg0_int 0 1 (by norm_num) zero_le_one le_rfl)]
    have hneg : (∫ y in (-1 : ℝ)..0, g0 y) = ∫ y in (0 : ℝ)..1, g0 y := by
      have hc := intervalIntegral.integral_comp_neg g0 (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      dsimp [g0]; simp
    rw [hneg]; ring
  have hbeta_eq :
      2 * (∫ y in Ioo (0 : ℝ) 1, (((1 - y ^ 2 : ℝ)) : ℂ) ^ w) =
        Complex.betaIntegral (1 / 2 : ℂ) (w + 1) := by
    let gB : ℝ → ℂ := fun x =>
      if 0 < x ∧ x < 1 then
        (x : ℂ) ^ ((1 / 2 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((w + 1) - 1)
      else 0
    have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := (0 : ℝ)) (b := 1)
      (f := fun y : ℝ => y ^ 2) (f' := fun y : ℝ => 2 * y) (g := gB)
      (by fun_prop)
      (fun y _ => by simpa using hasDerivAt_pow 2 y)
      (fun y hy => by
        rw [min_eq_left zero_le_one] at hy
        exact mul_nonneg (by norm_num) hy.1.le)
    simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow] at hsub
    have hlhs :
        (∫ y in (0 : ℝ)..1, (2 * y) • (gB ∘ fun u : ℝ => u ^ 2) y) =
          2 * ∫ y in Ioo (0 : ℝ) 1, (((1 - y ^ 2 : ℝ)) : ℂ) ^ w := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
      have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy.1
      have hy2_lt1 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
      change ((2 * y : ℝ) : ℂ) * gB (y ^ 2) = 2 * (((1 - y ^ 2 : ℝ)) : ℂ) ^ w
      dsimp [gB]
      rw [ite_eq_left ⟨hy2_pos, hy2_lt1⟩]
      have hy_pow : (((y ^ 2 : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) - 1) = ((y : ℂ))⁻¹ := by
        have hreal : (y ^ 2) ^ (-(1 : ℝ) / 2) = y⁻¹ := by
          rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.1.le]
          push_cast
          rw [show (2 : ℝ) * (-(1 : ℝ) / 2) = -1 by ring, Real.rpow_neg_one]
        have hexp : ((1 / 2 : ℂ) - 1) = ((-(1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hexp, ← ofReal_cpow hy2_pos.le, hreal, ofReal_inv]
      have hy_ne : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.1.ne'
      rw [hy_pow, show (w + 1) - 1 = w by ring]
      push_cast
      field_simp [hy_ne]
    have hrhs : (∫ x in (0 : ℝ)..1, gB x) = Complex.betaIntegral (1 / 2 : ℂ) (w + 1) := by
      unfold Complex.betaIntegral
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
      have hcond : 0 < x ∧ x < 1 := ⟨hx.1, hx.2⟩
      dsimp [gB]; rw [ite_eq_left hcond]
    rwa [hlhs, hrhs] at hsub
  rw [heven_split, hbeta_eq]
  have hG_rel := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (1 / 2 : ℂ)) (t := w + 1)
    (by simp) (by simp; linarith)
  have harg_sum : (1 / 2 : ℂ) + (w + 1) = w + (3 / 2 : ℂ) := by ring
  rw [harg_sum, Complex.Gamma_one_half_eq] at hG_rel
  have hG32_ne : Gamma (w + (3 / 2 : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; norm_num; linarith)
  have hsqrt_pi_eq : ((Real.pi : ℂ) ^ ((1 / 2 : ℂ))) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  rw [hsqrt_pi_eq] at hG_rel
  have hbeta_val :
      Complex.betaIntegral (1 / 2 : ℂ) (w + 1) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ)) := by
    apply mul_left_cancel₀ hG32_ne
    rw [← hG_rel, mul_div_cancel₀ _ hG32_ne]
  rw [hbeta_val]
  have hsqrt_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_sq : (Real.pi : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 := by
    have : Real.pi = (Real.sqrt Real.pi) ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
    conv_lhs => rw [this]
    push_cast; rfl
  rw [hpi_sq]
  field_simp [hsqrt_ne, hG32_ne]

/-- Inductive recurrence `m → m + 1` (`m ≥ 1`) for the `thetaArch` Beta/Chebyshev integral via
direct differentiation on `(-1, 1)`. -/
private lemma thetaArch_succ_mellin_integral_eq {m : ℕ} (hm : 1 ≤ m) {w : ℂ}
    (hw : (1 : ℝ) / 2 ≤ w.re) :
    (∫ y in Ioo (-1 : ℝ) 1,
        thetaArch (m + 1) y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) =
      (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
        ((((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) + w)) *
        ∫ y in Ioo (-1 : ℝ) 1,
          thetaArch m y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) := by
  let z_fn : ℝ → ℂ := fun y => (y : ℂ) + I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)
  let zb_fn : ℝ → ℂ := fun y => (y : ℂ) - I * ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun y =>
    if |y| < 1 then
      (I / (2 * (Real.pi : ℂ))) * ((z_fn y) ^ (2 * m) - (zb_fn y) ^ (2 * m)) *
        (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w + (1 / 2 : ℂ))
    else 0
  let F' : ℝ → ℂ := fun y =>
    -((((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) + w) *
        (thetaArch (m + 1) y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) +
      (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) *
        (thetaArch m y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))))
  have hderiv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    let s : ℝ := Real.sqrt (1 - y ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1y_pos
    have hs_ne_c : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs_pos.ne'
    have h1y_ne_c : (((1 - y ^ 2 : ℝ)) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1y_pos.ne'
    have hd_1y : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * y) y := by
      have h0 := (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)
      exact (h0.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall (fun _ => rfl))
    have hd_sqrt : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2)) (-y / s) y := by
      have h0 := (Real.hasDerivAt_sqrt h1y_pos.ne').comp y hd_1y
      refine h0.congr_deriv ?_
      dsimp [s]; field_simp [hs_pos.ne']
    have hd_z : HasDerivAt z_fn (-I * z_fn y / (s : ℂ)) y := by
      have h0 : HasDerivAt z_fn ((1 : ℂ) + I * ((-y / s : ℝ) : ℂ)) y :=
        (((Complex.ofRealCLM.hasDerivAt (x := y)).add
          ((hd_sqrt.ofReal_comp).const_mul I)).congr_of_eventuallyEq
          (Eventually.of_forall (fun _ => rfl)))
      refine h0.congr_deriv ?_
      dsimp [z_fn, s]
      push_cast
      apply mul_right_cancel₀ hs_ne_c
      calc (1 + I * (-(y : ℂ) / (s : ℂ))) * (s : ℂ)
          = (s : ℂ) - I * (y : ℂ) := by field_simp [hs_ne_c]; ring
        _ = -I * ((y : ℂ) + I * (s : ℂ)) := by
            calc (s : ℂ) - I * (y : ℂ) = -(I ^ 2) * (s : ℂ) - I * (y : ℂ) := by rw [I_sq]; ring
              _ = -I * ((y : ℂ) + I * (s : ℂ)) := by ring
        _ = (-I * ((y : ℂ) + I * (s : ℂ)) / (s : ℂ)) * (s : ℂ) := by
            rw [div_mul_cancel₀ _ hs_ne_c]
    have hd_zb : HasDerivAt zb_fn (I * zb_fn y / (s : ℂ)) y := by
      have h0 : HasDerivAt zb_fn ((1 : ℂ) - I * ((-y / s : ℝ) : ℂ)) y :=
        (((Complex.ofRealCLM.hasDerivAt (x := y)).sub
          ((hd_sqrt.ofReal_comp).const_mul I)).congr_of_eventuallyEq
          (Eventually.of_forall (fun _ => rfl)))
      refine h0.congr_deriv ?_
      dsimp [zb_fn, s]
      push_cast
      apply mul_right_cancel₀ hs_ne_c
      calc (1 - I * (-(y : ℂ) / (s : ℂ))) * (s : ℂ)
          = (s : ℂ) + I * (y : ℂ) := by field_simp [hs_ne_c]; ring
        _ = I * ((y : ℂ) - I * (s : ℂ)) := by
            calc (s : ℂ) + I * (y : ℂ) = -(I ^ 2) * (s : ℂ) + I * (y : ℂ) := by rw [I_sq]; ring
              _ = I * ((y : ℂ) - I * (s : ℂ)) := by ring
        _ = (I * ((y : ℂ) - I * (s : ℂ)) / (s : ℂ)) * (s : ℂ) := by
            rw [div_mul_cancel₀ _ hs_ne_c]
    have h2m_sub : 2 * m - 1 + 1 = 2 * m := by omega
    have hd_zpow :
        HasDerivAt (fun u : ℝ => (z_fn u) ^ (2 * m) - (zb_fn u) ^ (2 * m))
          ((-(2 * (m : ℂ) * I) / (s : ℂ)) * ((z_fn y) ^ (2 * m) + (zb_fn y) ^ (2 * m))) y := by
      have h1 := ((hd_z.pow (2 * m)).sub (hd_zb.pow (2 * m))).congr_of_eventuallyEq
        (Eventually.of_forall (fun _ => rfl))
      refine h1.congr_deriv ?_
      have hzp : (z_fn y) ^ (2 * m - 1) * (-I * z_fn y / (s : ℂ)) =
          (-I / (s : ℂ)) * ((z_fn y) ^ (2 * m)) := by
        calc (z_fn y) ^ (2 * m - 1) * (-I * z_fn y / (s : ℂ))
            = (-I / (s : ℂ)) * ((z_fn y) ^ (2 * m - 1) * z_fn y) := by ring
          _ = (-I / (s : ℂ)) * ((z_fn y) ^ (2 * m)) := by rw [← pow_succ, h2m_sub]
      have hzbp : (zb_fn y) ^ (2 * m - 1) * (I * zb_fn y / (s : ℂ)) =
          (I / (s : ℂ)) * ((zb_fn y) ^ (2 * m)) := by
        calc (zb_fn y) ^ (2 * m - 1) * (I * zb_fn y / (s : ℂ))
            = (I / (s : ℂ)) * ((zb_fn y) ^ (2 * m - 1) * zb_fn y) := by ring
          _ = (I / (s : ℂ)) * ((zb_fn y) ^ (2 * m)) := by rw [← pow_succ, h2m_sub]
      rw [mul_assoc ((2 * m : ℕ) : ℂ), mul_assoc ((2 * m : ℕ) : ℂ), hzp, hzbp]
      push_cast; ring
    have hd_cpow :
        HasDerivAt (fun u : ℝ => (((1 - u ^ 2 : ℝ)) : ℂ) ^ (w + (1 / 2 : ℂ)))
          (-2 * (w + (1 / 2 : ℂ)) * (y : ℂ) *
            (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) y := by
      have hd_log : HasDerivAt (fun u : ℝ => Real.log (1 - u ^ 2)) ((-2 * y) / (1 - y ^ 2)) y :=
        hd_1y.log h1y_pos.ne'
      have hd_exp : HasDerivAt
          (fun u : ℝ => Complex.exp (((Real.log (1 - u ^ 2) : ℝ) : ℂ) * (w + (1 / 2 : ℂ))))
          (Complex.exp (((Real.log (1 - y ^ 2) : ℝ) : ℂ) * (w + (1 / 2 : ℂ))) *
            ((((-2 * y) / (1 - y ^ 2) : ℝ) : ℂ) * (w + (1 / 2 : ℂ)))) y :=
        ((hd_log.ofReal_comp).mul_const (w + (1 / 2 : ℂ))).cexp
      have hev : (fun u : ℝ => Complex.exp (((Real.log (1 - u ^ 2) : ℝ) : ℂ) * (w + (1 / 2 : ℂ)))) =ᶠ[𝓝 y]
          (fun u : ℝ => (((1 - u ^ 2 : ℝ)) : ℂ) ^ (w + (1 / 2 : ℂ))) := by
        refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) (fun u hu => ?_)
        have hu_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu_pos.ne'), ← ofReal_log hu_pos.le]
      refine (hd_exp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      have hpow_split :
          Complex.exp (((Real.log (1 - y ^ 2) : ℝ) : ℂ) * (w + (1 / 2 : ℂ))) =
            ((((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) * (((1 - y ^ 2 : ℝ)) : ℂ) := by
        have h1 : (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) =
            Complex.exp (((Real.log (1 - y ^ 2) : ℝ) : ℂ) * (w - (1 / 2 : ℂ))) := by
          rw [cpow_def_of_ne_zero h1y_ne_c, ← ofReal_log h1y_pos.le]
        have h2 : (((1 - y ^ 2 : ℝ)) : ℂ) = Complex.exp (((Real.log (1 - y ^ 2) : ℝ) : ℂ)) := by
          rw [← ofReal_exp, Real.exp_log h1y_pos]
        rw [h1, h2, ← Complex.exp_add]
        congr 1; ring
      rw [hpow_split, ofReal_div]
      field_simp [h1y_ne_c]
      push_cast; ring
    let rawF : ℝ → ℂ := fun u =>
      ((I / (2 * (Real.pi : ℂ))) * ((z_fn u) ^ (2 * m) - (zb_fn u) ^ (2 * m))) *
        (((1 - u ^ 2 : ℝ)) : ℂ) ^ (w + (1 / 2 : ℂ))
    have hd_raw : HasDerivAt rawF (F' y) y := by
      have hprod := (hd_zpow.const_mul (I / (2 * (Real.pi : ℂ)))).mul hd_cpow
      refine hprod.congr_deriv ?_
      have hs_sq : (s : ℂ) ^ 2 = (((1 - y ^ 2 : ℝ)) : ℂ) := by
        dsimp [s]
        have : s ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1y_pos.le
        exact_mod_cast this
      have hcpow_split :
          (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w + (1 / 2 : ℂ)) =
            ((s : ℂ) ^ 2) * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) := by
        rw [hs_sq, show w + (1 / 2 : ℂ) = 1 + (w - (1 / 2 : ℂ)) by ring,
          cpow_add _ _ h1y_ne_c, cpow_one]
      have hzzb : z_fn y * zb_fn y = 1 := by
        dsimp [z_fn, zb_fn]
        change ((y : ℂ) + I * (s : ℂ)) * ((y : ℂ) - I * (s : ℂ)) = 1
        calc ((y : ℂ) + I * (s : ℂ)) * ((y : ℂ) - I * (s : ℂ))
            = (y : ℂ) ^ 2 - (I ^ 2) * ((s : ℂ) ^ 2) := by ring
          _ = (y : ℂ) ^ 2 + (((1 - y ^ 2 : ℝ)) : ℂ) := by rw [I_sq, hs_sq]; ring
          _ = 1 := by push_cast; ring
      have hz_add : z_fn y + zb_fn y = 2 * (y : ℂ) := by
        dsimp [z_fn, zb_fn]; ring
      have hz_sub : z_fn y - zb_fn y = 2 * I * (s : ℂ) := by
        dsimp [z_fn, zb_fn]; ring
      have hz_m1 : (z_fn y) ^ (2 * m) = (z_fn y) ^ (2 * m - 1) * z_fn y := by
        rw [← pow_succ, h2m_sub]
      have hzb_m1 : (zb_fn y) ^ (2 * m) = (zb_fn y) ^ (2 * m - 1) * zb_fn y := by
        rw [← pow_succ, h2m_sub]
      have hz_inv : (z_fn y) ^ (2 * m) * zb_fn y = (z_fn y) ^ (2 * m - 1) := by
        rw [hz_m1, mul_assoc, hzzb, mul_one]
      have hzb_inv : (zb_fn y) ^ (2 * m) * z_fn y = (zb_fn y) ^ (2 * m - 1) := by
        rw [hzb_m1, mul_assoc, mul_comm (zb_fn y) (z_fn y), hzzb, mul_one]
      have hcheb_diff :
          ((z_fn y) ^ (2 * m + 1) - (zb_fn y) ^ (2 * m + 1)) -
            ((z_fn y) ^ (2 * m - 1) - (zb_fn y) ^ (2 * m - 1)) =
            2 * I * (s : ℂ) * ((z_fn y) ^ (2 * m) + (zb_fn y) ^ (2 * m)) := by
        rw [← hz_inv, ← hzb_inv, pow_succ (z_fn y) (2 * m), pow_succ (zb_fn y) (2 * m), ← hz_sub]
        ring
      have hcheb_sum :
          ((z_fn y) ^ (2 * m + 1) - (zb_fn y) ^ (2 * m + 1)) +
            ((z_fn y) ^ (2 * m - 1) - (zb_fn y) ^ (2 * m - 1)) =
            2 * (y : ℂ) * ((z_fn y) ^ (2 * m) - (zb_fn y) ^ (2 * m)) := by
        rw [← hz_inv, ← hzb_inv, pow_succ (z_fn y) (2 * m), pow_succ (zb_fn y) (2 * m), ← hz_add]
        ring
      dsimp [F']
      unfold thetaArch
      rw [ite_eq_left hy_abs, ite_eq_left hy_abs, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      change _ =
        -((((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) + w) *
          ((I / (2 * (Real.pi : ℂ))) * ((z_fn y) ^ (2 * m + 1) - (zb_fn y) ^ (2 * m + 1)) *
            (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) +
        (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) *
          ((I / (2 * (Real.pi : ℂ))) * ((z_fn y) ^ (2 * m - 1) - (zb_fn y) ^ (2 * m - 1)) *
            (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))))
      rw [hcpow_split]
      have hs_cancel :
          (-(2 * (m : ℂ) * I) / (s : ℂ)) * ((z_fn y) ^ (2 * m) + (zb_fn y) ^ (2 * m)) *
            (((s : ℂ) ^ 2) * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) =
            -(m : ℂ) * (2 * I * (s : ℂ) * ((z_fn y) ^ (2 * m) + (zb_fn y) ^ (2 * m))) *
              (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) := by
        field_simp [hs_ne_c]
      rw [mul_assoc (I / (2 * (Real.pi : ℂ))), hs_cancel, ← hcheb_diff]
      have hy_term :
          ((z_fn y) ^ (2 * m) - (zb_fn y) ^ (2 * m)) *
            (-2 * (w + (1 / 2 : ℂ)) * (y : ℂ) * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) =
            -(w + (1 / 2 : ℂ)) * (2 * (y : ℂ) * ((z_fn y) ^ (2 * m) - (zb_fn y) ^ (2 * m))) *
              (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) := by
        ring
      rw [mul_assoc (I / (2 * (Real.pi : ℂ))) ((z_fn y) ^ (2 * m) - (zb_fn y) ^ (2 * m)),
        hy_term, ← hcheb_sum]
      push_cast; ring
    refine hd_raw.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
    dsimp [F, rawF]
    rw [ite_eq_left (abs_lt.mpr hu)]
  have hF_norm_le : ∀ y ∈ Ioo (-1 : ℝ) 1,
      ‖F y‖ ≤ (Real.pi)⁻¹ * ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2)) := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    dsimp [F]
    rw [ite_eq_left hy_abs, norm_mul, norm_mul, norm_div, Complex.norm_I,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_cpow_eq_rpow_re_of_pos h1y_pos]
    have hre : (w + (1 / 2 : ℂ)).re = w.re + (1 : ℝ) / 2 := by simp
    rw [hre]
    have hz1 : ‖z_fn y‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      have hns : Complex.normSq (z_fn y) = 1 := by
        dsimp [z_fn]; simp [Complex.normSq_apply, Real.mul_self_sqrt h1y_pos.le]; ring
      rw [hns, Real.sqrt_one]
    have hzb1 : ‖zb_fn y‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      have hns : Complex.normSq (zb_fn y) = 1 := by
        dsimp [zb_fn]; simp [Complex.normSq_apply, Real.mul_self_sqrt h1y_pos.le]; ring
      rw [hns, Real.sqrt_one]
    have hdiff_le : ‖(z_fn y) ^ (2 * m) - (zb_fn y) ^ (2 * m)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow, hz1, hzb1]; norm_num
    calc (1 / (2 * Real.pi)) * ‖(z_fn y) ^ (2 * m) - (zb_fn y) ^ (2 * m)‖ *
          ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2))
        ≤ (1 / (2 * Real.pi)) * 2 * ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) (by positivity)
      _ = (Real.pi)⁻¹ * ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2)) := by
          field_simp [Real.pi_pos.ne']
  have hexp_pos : 0 < w.re + (1 : ℝ) / 2 := by linarith
  have hlim_left : Tendsto F (nhdsWithin (-1 : ℝ) (Ioi (-1 : ℝ))) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun y : ℝ => (Real.pi)⁻¹ * ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with y hy
      exact hF_norm_le y hy
    · have hc : Continuous (fun y : ℝ =>
          (Real.pi)⁻¹ * ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2))) :=
        continuous_const.mul ((Continuous.rpow_const (by fun_prop)) (fun _ => Or.inr hexp_pos.le))
      have h0 : (Real.pi)⁻¹ * ((1 - (-1 : ℝ) ^ 2) ^ (w.re + (1 : ℝ) / 2)) = 0 := by
        norm_num [Real.zero_rpow hexp_pos.ne']
      rw [← h0]
      exact (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
  have hlim_right : Tendsto F (nhdsWithin (1 : ℝ) (Iio (1 : ℝ))) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun y : ℝ => (Real.pi)⁻¹ * ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2))) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with y hy
      exact hF_norm_le y hy
    · have hc : Continuous (fun y : ℝ =>
          (Real.pi)⁻¹ * ((1 - y ^ 2) ^ (w.re + (1 : ℝ) / 2))) :=
        continuous_const.mul ((Continuous.rpow_const (by fun_prop)) (fun _ => Or.inr hexp_pos.le))
      have h0 : (Real.pi)⁻¹ * ((1 - (1 : ℝ) ^ 2) ^ (w.re + (1 : ℝ) / 2)) = 0 := by
        norm_num [Real.zero_rpow hexp_pos.ne']
      rw [← h0]
      exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hIm1 := integrableOn_thetaArch_cpow (m + 1) hw
  have hIm := integrableOn_thetaArch_cpow m hw
  have hF'_Ioo : IntegrableOn F' (Ioo (-1 : ℝ) 1) :=
    (hIm1.const_mul _).add (hIm.const_mul _)
  have hF'_int : IntervalIntegrable F' volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact hF'_Ioo
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (-1 : ℝ) < 1) hderiv hF'_int hlim_left hlim_right
  rw [sub_zero, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at hftc
  dsimp [F'] at hftc
  rw [integral_add (hIm1.const_mul _) (hIm.const_mul _),
    integral_const_mul, integral_const_mul] at hftc
  have hden_ne : ((((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) + w) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  apply mul_left_cancel₀ hden_ne
  rw [← mul_assoc, mul_div_cancel₀ _ hden_ne]
  linear_combination -hftc

/-- Exact closed form of the `thetaArch κ` Mellin integral for all `κ ≥ 2` and `1 / 2 ≤ w.re`. -/
theorem thetaArch_mellin_integral_eq {κ : ℕ} (hκ : 2 ≤ κ) {w : ℂ} (hw : (1 : ℝ) / 2 ≤ w.re) :
    (∫ y in Ioo (-1 : ℝ) 1,
        thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) =
      ((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
        (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) *
        (((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)⁻¹) *
        ∏ m ∈ Finset.Ico 2 κ,
          (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
            ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, κ = r + 2 := ⟨κ - 2, by omega⟩
  induction r with
  | zero =>
      simp only [zero_add, Finset.Ico_self, Finset.prod_empty, mul_one]
      rw [thetaArch_succ_mellin_integral_eq le_rfl hw, thetaArch_one_mellin_integral_eq hw]
      push_cast
      have hden_ne : ((3 / 2 : ℂ) + w) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this; linarith
      have hsqrt_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hG_ne : Gamma (w + (3 / 2 : ℂ)) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; norm_num; linarith)
      have h12 : ((1 : ℂ) - 1 / 2 - w) = -(w - (1 / 2 : ℂ)) := by ring
      have h32 : ((1 : ℂ) + 1 / 2 + w) = (3 / 2 : ℂ) + w := by ring
      have h22 : ((2 : ℂ) - 1 / 2 + w) = (3 / 2 : ℂ) + w := by ring
      rw [h12, h32, h22]
      field_simp [hden_ne, hsqrt_ne, hG_ne]
  | succ r ih =>
      have hm_ge1 : 1 ≤ r + 2 := by omega
      have hm_ge2 : 2 ≤ r + 2 := by omega
      rw [show r + 1 + 2 = (r + 2) + 1 by omega,
        thetaArch_succ_mellin_integral_eq hm_ge1 hw, ih hm_ge2,
        Finset.prod_Ico_succ_top hm_ge2]
      have h1 : (((((r + 2 : ℕ) : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) + w) =
          ((((((r + 2) + 1 : ℕ) : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w) := by
        push_cast; ring
      rw [h1]
      have hden1_ne : ((((((r + 2) + 1 : ℕ) : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
        have : (3 : ℝ) ≤ (((r + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ (r + 2) + 1)
        linarith
      have hden2_ne : (((((r + 2 : ℕ) : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w) ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this
        have : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast hm_ge2
        linarith
      field_simp [hden1_ne, hden2_ne]

/-! ## 4. Double $(f, l)$ Fubini Collapse & Vertical Contour Shift for All Theta-Split Kernels -/

private lemma tendsto_finset_prod_range_atTop :
    Tendsto (fun N : ℕ => (Finset.range N) ×ˢ (Finset.range N)) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr (fun S => ?_)
  refine ⟨(S.sup fun p : ℕ × ℕ => max p.1 p.2) + 1, fun M hM p hp => ?_⟩
  have hle : max p.1 p.2 ≤ S.sup fun q : ℕ × ℕ => max q.1 q.2 :=
    Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp
  have h1 : p.1 ≤ max p.1 p.2 := le_max_left _ _
  have h2 : p.2 ≤ max p.1 p.2 := le_max_right _ _
  exact Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

private lemma splitThetaZeroModeKernel_exp_eq_profile (x : ℝ → ℝ) (κ l f n : ℕ)
    (hl : 1 ≤ l) (hf : 1 ≤ f) (hn : 1 ≤ n) :
    splitThetaZeroModeKernel (fun y => Real.exp (x y)) κ l f n =
      ∫ y in Ioo (-1 : ℝ) 1,
        thetaArch κ y *
          (splitGammaProfile (x y)
            (Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2))) : ℂ) := by
  unfold splitThetaZeroModeKernel
  refine setIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
  congr 1
  have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlf_pos : (0 : ℝ) < ((l * f ^ 2 : ℕ) : ℝ) := by
    have : 0 < l * f ^ 2 := mul_pos (by omega) (pow_pos (by omega) 2)
    exact_mod_cast this
  let Z : ℝ := Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2))
  have hZ_pos : 0 < Z := by dsimp [Z]; positivity
  change _ = (splitGammaProfile (x y) Z : ℂ)
  unfold splitGammaProfile
  rw [ite_eq_left hZ_pos]
  congr 1
  have hexp1 : (Real.exp (x y)) ^ 2 * Z = Real.exp (2 * x y) * Z := by
    rw [sq, ← Real.exp_add, two_mul]
  have hexp2 : Z / (Real.exp (x y)) ^ 2 = Real.exp (-2 * x y) * Z := by
    have : ((Real.exp (x y)) ^ 2)⁻¹ = Real.exp (-2 * x y) := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]
      congr 1; ring
    rw [div_eq_inv_mul, this]
  have hsqrtZ :
      Real.sqrt Real.pi * ((l * f ^ 2 : ℕ) : ℝ) / (2 * (Real.sqrt (n : ℝ) * Real.sqrt (1 - y ^ 2))) =
        Real.sqrt Z := by
    dsimp [Z]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul Real.pi_pos.le,
      Real.sqrt_sq hlf_pos.le,
      show (4 : ℝ) * (n : ℝ) * (1 - y ^ 2) = (2 : ℝ) ^ 2 * ((n : ℝ) * (1 - y ^ 2)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul hn_pos.le]
  rw [Real.sqrt_mul hn_pos.le, hexp1, hexp2, hsqrtZ]

/-- Absolute convergence of `splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n` for any
function `x : ℝ → ℝ` uniformly bounded on `(-1, 1)`. -/
theorem summable_splitEllipticDominantSummand_of_bdd (κ n : ℕ) (hn : 1 ≤ n)
    {x : ℝ → ℝ} {X : ℝ} (_hX : 0 ≤ X)
    (hx_bdd : ∀ y ∈ Ioo (-1 : ℝ) 1, |x y| ≤ X) :
    Summable (splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let c_n : ℝ := Real.exp (-2 * X) * Real.pi / (4 * (n : ℝ))
  have hcn_pos : 0 < c_n := by dsimp [c_n]; positivity
  let C_tot : ℝ := (4 * Real.sqrt (n : ℝ) * (1 + Real.exp X)) / (Real.pi * c_n)
  have hsum_l : Summable (fun b : ℕ => ((b + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) := by
    have h0 : Summable (fun b : ℕ => (b : ℝ) ^ (-(3 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr h0
  have hsum_f : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ (-(5 : ℝ))) := by
    have h0 : Summable (fun a : ℕ => (a : ℝ) ^ (-(5 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr h0
  have hmaj : Summable (fun p : ℕ × ℕ =>
      C_tot * ((((p.1 + 1 : ℕ) : ℝ) ^ (-(5 : ℝ))) * (((p.2 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))))) :=
    (hsum_f.mul_of_nonneg hsum_l (fun _ => by positivity) (fun _ => by positivity)).mul_left C_tot
  refine Summable.of_norm_bounded hmaj (fun p => ?_)
  let f := p.1 + 1
  let l := p.2 + 1
  have hf_pos : (0 : ℝ) < (f : ℝ) := by dsimp [f]; positivity
  have hl_pos : (0 : ℝ) < (l : ℝ) := by dsimp [l]; positivity
  have hlf_pos : (0 : ℝ) < ((l * f ^ 2 : ℕ) : ℝ) := by
    have : 0 < l * f ^ 2 := mul_pos (by dsimp [l]; omega) (pow_pos (by dsimp [f]; omega) 2)
    exact_mod_cast this
  unfold splitEllipticDominantSummand
  change ‖((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) *
      ((klZero l f n : ℂ) /
        (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ)) *
      splitThetaZeroModeKernel (fun y => Real.exp (x y)) κ l f n‖ ≤
    C_tot * (((f : ℝ) ^ (-(5 : ℝ))) * ((l : ℝ) ^ (-(3 : ℝ))))
  have hden_nn : 0 ≤ Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hlf_pos.le _) (Real.sqrt_nonneg _)
  rw [norm_mul, norm_mul, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt (n : ℝ) / 2),
    Complex.norm_real, Real.norm_of_nonneg hden_nn]
  have hkl_le : ‖(klZero l f n : ℂ)‖ ≤ 4 * (l : ℝ) * ((f : ℝ) ^ 2) := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_klZero_le l f n
  have hden_eq :
      Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) =
        ((l : ℝ) ^ 2) * ((f : ℝ) ^ 3) := by
    change (((l * f ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt (l : ℝ) =
      ((l : ℝ) ^ 2) * ((f : ℝ) ^ 3)
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hl_pos.le (sq_nonneg (f : ℝ)),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast (f : ℝ) 2, ← Real.rpow_mul hf_pos.le]
    push_cast
    have hl2 : ((l : ℝ) ^ ((3 : ℝ) / 2)) * ((l : ℝ) ^ ((1 : ℝ) / 2)) = (l : ℝ) ^ 2 := by
      rw [← Real.rpow_add hl_pos, show (3 : ℝ) / 2 + (1 : ℝ) / 2 = (2 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hf3 : (f : ℝ) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) = (f : ℝ) ^ 3 := by
      rw [show (2 : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hf3]
    calc (((l : ℝ) ^ ((3 : ℝ) / 2)) * ((f : ℝ) ^ 3)) * ((l : ℝ) ^ ((1 : ℝ) / 2))
        = (((l : ℝ) ^ ((3 : ℝ) / 2)) * ((l : ℝ) ^ ((1 : ℝ) / 2))) * ((f : ℝ) ^ 3) := by ring
      _ = ((l : ℝ) ^ 2) * ((f : ℝ) ^ 3) := by rw [hl2]
  have hkern_le :
      ‖splitThetaZeroModeKernel (fun y => Real.exp (x y)) κ l f n‖ ≤
        (2 * (1 + Real.exp X)) / (Real.pi * c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4)) := by
    rw [splitThetaZeroModeKernel_exp_eq_profile x κ l f n (by dsimp [l]; omega)
      (by dsimp [f]; omega) hn]
    let B_const : ℝ :=
      (Real.pi)⁻¹ * ((1 + Real.exp X) / (c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4)))
    have hpt_le : ∀ y ∈ Ioo (-1 : ℝ) 1,
        ‖thetaArch κ y *
            (splitGammaProfile (x y)
              (Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2))) : ℂ)‖ ≤
          B_const := by
      intro y hy
      have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1y_le1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      let Z : ℝ := Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2))
      have hZ_pos : 0 < Z := by dsimp [Z]; positivity
      obtain ⟨hnn, hle_exp⟩ := splitGammaProfile_nonneg_and_le_exp (hx_bdd y hy) hZ_pos
      have hu_ge : c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4) ≤ Real.exp (-2 * X) * Z := by
        have hden_le : 4 * (n : ℝ) * (1 - y ^ 2) ≤ 4 * (n : ℝ) := by nlinarith
        have hZ_ge : Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ)) ≤ Z :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
        have hlf_sq : ((l * f ^ 2 : ℕ) : ℝ) ^ 2 = ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4) := by
          push_cast; ring
        calc c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4)
            = Real.exp (-2 * X) * (Real.pi * (((l : ℝ) ^ 2) * ((f : ℝ) ^ 4)) / (4 * (n : ℝ))) := by
                dsimp [c_n]; ring
          _ = Real.exp (-2 * X) * (Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ))) := by
                rw [hlf_sq]
          _ ≤ Real.exp (-2 * X) * Z :=
                mul_le_mul_of_nonneg_left hZ_ge (Real.exp_pos (-2 * X)).le
      have hu_pos : 0 < c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4) := by positivity
      have hexp_inv :
          Real.exp (-Real.exp (-2 * X) * Z) ≤
            1 / (c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4)) := by
        have h1 : Real.exp (-Real.exp (-2 * X) * Z) ≤
            Real.exp (-(c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4))) :=
          Real.exp_le_exp.mpr (by linarith)
        refine h1.trans ?_
        rw [Real.exp_neg, one_div]
        refine inv_anti₀ hu_pos ?_
        have := Real.add_one_le_exp (c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4))
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      calc ‖thetaArch κ y‖ * splitGammaProfile (x y) Z
          ≤ (Real.pi)⁻¹ * ((1 + Real.exp X) * Real.exp (-Real.exp (-2 * X) * Z)) :=
            mul_le_mul (norm_thetaArch_le κ y) hle_exp hnn (by positivity)
        _ ≤ (Real.pi)⁻¹ * ((1 + Real.exp X) * (1 / (c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_inv (by positivity)) (by positivity)
        _ = B_const := by dsimp [B_const]; ring
    have hnorm_int := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioo (-1 : ℝ) 1) (C := B_const)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) hpt_le
    rw [Real.volume_real_Ioo, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at hnorm_int
    refine hnorm_int.trans ?_
    dsimp [B_const]
    field_simp [Real.pi_pos.ne', hcn_pos.ne', hl_pos.ne', hf_pos.ne']
    exact le_rfl
  rw [hden_eq]
  have hpre_le :
      ‖(klZero l f n : ℂ)‖ / (((l : ℝ) ^ 2) * ((f : ℝ) ^ 3)) ≤
        4 / ((l : ℝ) * (f : ℝ)) := by
    calc ‖(klZero l f n : ℂ)‖ / (((l : ℝ) ^ 2) * ((f : ℝ) ^ 3))
        ≤ (4 * (l : ℝ) * ((f : ℝ) ^ 2)) / (((l : ℝ) ^ 2) * ((f : ℝ) ^ 3)) :=
          div_le_div_of_nonneg_right hkl_le (by positivity)
      _ = 4 / ((l : ℝ) * (f : ℝ)) := by field_simp [hl_pos.ne', hf_pos.ne']
  calc (Real.sqrt (n : ℝ) / 2) * (‖(klZero l f n : ℂ)‖ / (((l : ℝ) ^ 2) * ((f : ℝ) ^ 3))) *
        ‖splitThetaZeroModeKernel (fun y => Real.exp (x y)) κ l f n‖
      ≤ (Real.sqrt (n : ℝ) / 2) * (4 / ((l : ℝ) * (f : ℝ))) *
          ((2 * (1 + Real.exp X)) / (Real.pi * c_n * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4))) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hpre_le (by positivity))
          hkern_le (norm_nonneg _) (by positivity)
    _ = C_tot * (((f : ℝ) ^ (-(5 : ℝ))) * ((l : ℝ) ^ (-(3 : ℝ)))) := by
        dsimp [C_tot]
        rw [show (f : ℝ) ^ (-(5 : ℝ)) = ((f : ℝ) ^ 5)⁻¹ by
              rw [Real.rpow_neg hf_pos.le, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast],
          show (l : ℝ) ^ (-(3 : ℝ)) = ((l : ℝ) ^ 3)⁻¹ by
              rw [Real.rpow_neg hl_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]]
        field_simp [Real.pi_pos.ne', hcn_pos.ne', hl_pos.ne', hf_pos.ne']

/-- Inner `(f, l)` summability for any constant positive split `A > 0`. -/
theorem summable_splitEllipticDominantSummand_const (κ : ℕ) {A : ℝ} (hA : 0 < A)
    (n : ℕ) (hn : 1 ≤ n) :
    Summable (splitEllipticDominantSummand (fun _ => A) κ n) := by
  have hfn : (fun _ : ℝ => A) = fun y : ℝ => Real.exp ((fun _ : ℝ => Real.log A) y) := by
    funext _; exact (Real.exp_log hA).symm
  rw [hfn]
  exact summable_splitEllipticDominantSummand_of_bdd κ n hn (abs_nonneg (Real.log A))
    (fun _ _ => le_rfl)

/-- Inner `(f, l)` summability for Warade's unit split `A = 1`. -/
theorem summable_ellipticDominantSummand (κ n : ℕ) (hn : 1 ≤ n) :
    Summable (ellipticDominantSummand κ n) := by
  have h := summable_splitEllipticDominantSummand_const κ zero_lt_one n hn
  exact h.congr (fun p => splitEllipticDominantSummand_const_one κ n p)

/-- Termwise `(y, t)` Fubini identity along `Re(w) = 1` for each `(f, l)` summand of
`splitEllipticDominantZeroMode`. -/
private lemma splitEllipticDominantSummand_eq_line_one_integral
    (κ n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ) {C_M : ℝ}
    (hM_bnd : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ,
      ‖(((4 * (1 + I * (t : ℂ)) - 1) * Gamma ((1 + I * (t : ℂ)) + (1 / 2 : ℂ))) /
          (2 * (1 + I * (t : ℂ)) * ((1 + I * (t : ℂ)) - (1 / 2 : ℂ)))) *
        G_split (x y) (1 + I * (t : ℂ))‖ ≤ C_M * ((1 + |t|) ^ (-(3 : ℝ) / 2)))
    (hM_joint_cont : Continuous (fun q : ℝ × ℝ =>
      (((4 * (1 + I * (q.2 : ℂ)) - 1) * Gamma ((1 + I * (q.2 : ℂ)) + (1 / 2 : ℂ))) /
          (2 * (1 + I * (q.2 : ℂ)) * ((1 + I * (q.2 : ℂ)) - (1 / 2 : ℂ)))) *
        G_split (x q.1) (1 + I * (q.2 : ℂ))))
    (p : ℕ × ℕ) :
    let w_fn : ℝ → ℂ := fun t => 1 + I * (t : ℂ)
    let M_kern : ℝ → ℝ → ℂ := fun x₀ t =>
      (((4 * w_fn t - 1) * Gamma (w_fn t + (1 / 2 : ℂ))) /
        (2 * w_fn t * (w_fn t - (1 / 2 : ℂ)))) * G_split x₀ (w_fn t)
    let J_x : ℝ → ℂ := fun t =>
      ∫ y in Ioo (-1 : ℝ) 1,
        thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w_fn t - (1 / 2 : ℂ)) *
          M_kern (x y) t
    let A_arch : ℝ → ℂ := fun t =>
      (1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
        ((Real.pi : ℂ) ^ (-w_fn t)) * ((4 : ℂ) ^ (w_fn t)) *
        ((n : ℂ) ^ (w_fn t)) * J_x t
    let c_arith : ℕ × ℕ → ℂ → ℂ := fun q w =>
      (klZero (q.2 + 1) (q.1 + 1) n : ℂ) /
        ((((q.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * w)) * (((q.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * w)))
    splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n p =
      (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, A_arch t * c_arith p (w_fn t) := by
  intro w_fn M_kern J_x A_arch c_arith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let f := p.1 + 1
  let l := p.2 + 1
  have hf1 : 1 ≤ f := by dsimp [f]; omega
  have hl1 : 1 ≤ l := by dsimp [l]; omega
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf1
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
  have hlf_pos : (0 : ℝ) < ((l * f ^ 2 : ℕ) : ℝ) := by
    have : 0 < l * f ^ 2 := mul_pos hl1 (pow_pos hf1 2)
    exact_mod_cast this
  unfold splitEllipticDominantSummand
  change ((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) *
      ((klZero l f n : ℂ) /
        (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ)) *
      splitThetaZeroModeKernel (fun y => Real.exp (x y)) κ l f n = _
  rw [splitThetaZeroModeKernel_exp_eq_profile x κ l f n hl1 hf1 hn]
  -- Apply splitGammaProfile_eq_vertical_integral inside the y-integral and swap y and t
  let Z_y : ℝ → ℝ := fun y =>
    Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ) * (1 - y ^ 2))
  let Ψ : ℝ × ℝ → ℂ := fun q =>
    thetaArch κ q.1 *
      (((Z_y q.1 : ℂ) ^ ((1 / 2 : ℂ) - w_fn q.2)) * M_kern (x q.1) q.2)
  have hkern_fub :
      (∫ y in Ioo (-1 : ℝ) 1, thetaArch κ y * (splitGammaProfile (x y) (Z_y y) : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ∫ y in Ioo (-1 : ℝ) 1, Ψ (y, t) := by
    have hinner : ∀ y ∈ Ioo (-1 : ℝ) 1,
        thetaArch κ y * (splitGammaProfile (x y) (Z_y y) : ℂ) =
          (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, Ψ (y, t) := by
      intro y hy
      have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hZ_pos : 0 < Z_y y := by dsimp [Z_y]; positivity
      rw [splitGammaProfile_eq_vertical_integral (x y) hZ_pos]
      rw [← mul_assoc, mul_comm (thetaArch κ y) (1 / (2 * (Real.pi : ℂ))), mul_assoc,
        ← integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
    congr 1
    let μ_y : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    have hΨ_meas : AEStronglyMeasurable Ψ (μ_y.prod volume) := by
      have hprod_res : μ_y.prod volume =
          (volume.prod volume).restrict ((Ioo (-1 : ℝ) 1) ×ˢ (univ : Set ℝ)) := by
        conv_lhs => rw [← Measure.restrict_univ (μ := volume)]
        exact Measure.prod_restrict (Ioo (-1 : ℝ) 1) univ
      rw [hprod_res]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod MeasurableSet.univ)
      refine continuousOn_of_forall_continuousAt (fun q hq => ?_)
      have hy : q.1 ∈ Ioo (-1 : ℝ) 1 := hq.1
      have h1y_pos : 0 < 1 - q.1 ^ 2 := by nlinarith [hy.1, hy.2]
      have hZ_pos : 0 < Z_y q.1 := by dsimp [Z_y]; positivity
      have hth : ContinuousAt (fun r : ℝ × ℝ => thetaArch κ r.1) q := by
        let raw : ℝ × ℝ → ℂ := fun r =>
          (I / (2 * (Real.pi : ℂ))) *
            ((((r.1 : ℂ) + I * ((Real.sqrt (1 - r.1 ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)) -
              (((r.1 : ℂ) - I * ((Real.sqrt (1 - r.1 ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)))
        exact (by dsimp [raw]; fun_prop : ContinuousAt raw q).congr
          (Filter.eventuallyEq_of_mem
            ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq) (fun r hr => by
              dsimp [raw]; unfold thetaArch
              rw [ite_eq_left (abs_lt.mpr hr.1)]))
      have hZ_cont : ContinuousAt (fun r : ℝ × ℝ => (Z_y r.1 : ℂ)) q := by
        refine continuous_ofReal.continuousAt.comp ?_
        dsimp [Z_y]
        exact continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.sub ((continuous_fst.pow 2).continuousAt)))
          (by positivity)
      have hcp : ContinuousAt (fun r : ℝ × ℝ => (Z_y r.1 : ℂ) ^ ((1 / 2 : ℂ) - w_fn r.2)) q :=
        ContinuousAt.cpow hZ_cont (by dsimp [w_fn]; fun_prop)
          (Complex.ofReal_mem_slitPlane.mpr hZ_pos)
      have hm : ContinuousAt (fun r : ℝ × ℝ => M_kern (x r.1) r.2) q :=
        hM_joint_cont.continuousAt
      exact hth.mul (hcp.mul hm)
    have hΨ_int : Integrable Ψ (μ_y.prod volume) := by
      let Z_min : ℝ := Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ))
      have hZmin_pos : 0 < Z_min := by dsimp [Z_min]; positivity
      let dom : ℝ × ℝ → ℝ := fun q =>
        ((Real.pi)⁻¹ * (Z_min ^ (-(1 : ℝ) / 2)) * C_M) *
          ((1 + |q.2|) ^ (-(3 : ℝ) / 2))
      have hdom_int : Integrable dom (μ_y.prod volume) :=
        (integrableOn_const
          (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mul_prod
          (integrable_one_add_abs_rpow_neg_three_halves)
      have hprod_res : μ_y.prod volume =
          (volume.prod volume).restrict ((Ioo (-1 : ℝ) 1) ×ˢ (univ : Set ℝ)) := by
        conv_lhs => rw [← Measure.restrict_univ (μ := volume)]
        exact Measure.prod_restrict (Ioo (-1 : ℝ) 1) univ
      refine Integrable.mono' hdom_int hΨ_meas ?_
      rw [hprod_res]
      refine (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono (fun q hq => ?_)
      have hy : q.1 ∈ Ioo (-1 : ℝ) 1 := hq.1
      have h1y_pos : 0 < 1 - q.1 ^ 2 := by nlinarith [hy.1, hy.2]
      have h1y_le1 : 1 - q.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.1]
      have hZ_ge : Z_min ≤ Z_y q.1 := by
        dsimp [Z_min, Z_y]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have hZ_pos : 0 < Z_y q.1 := lt_of_lt_of_le hZmin_pos hZ_ge
      dsimp [Ψ, dom]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZ_pos]
      have hre_exp : ((1 / 2 : ℂ) - w_fn q.2).re = -(1 : ℝ) / 2 := by
        dsimp [w_fn]; simp; norm_num
      rw [hre_exp]
      have hZ_rpow : (Z_y q.1) ^ (-(1 : ℝ) / 2) ≤ Z_min ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hZmin_pos hZ_ge (by norm_num)
      calc ‖thetaArch κ q.1‖ * (((Z_y q.1) ^ (-(1 : ℝ) / 2)) * ‖M_kern (x q.1) q.2‖)
          ≤ (Real.pi)⁻¹ *
              ((Z_min ^ (-(1 : ℝ) / 2)) * (C_M * ((1 + |q.2|) ^ (-(3 : ℝ) / 2)))) :=
            mul_le_mul (norm_thetaArch_le κ q.1)
              (mul_le_mul hZ_rpow (hM_bnd q.1 hy q.2) (norm_nonneg _)
                (Real.rpow_nonneg hZmin_pos.le _))
              (by positivity) (by positivity)
        _ = ((Real.pi)⁻¹ * (Z_min ^ (-(1 : ℝ) / 2)) * C_M) *
              ((1 + |q.2|) ^ (-(3 : ℝ) / 2)) := by ring
    exact integral_integral_swap hΨ_int
  rw [hkern_fub]
  have hpull_const :
      ((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) *
        ((klZero l f n : ℂ) /
          (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ)) *
        ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, ∫ y in Ioo (-1 : ℝ) 1, Ψ (y, t)) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) *
            ((klZero l f n : ℂ) /
              (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ))) *
            (∫ y in Ioo (-1 : ℝ) 1, Ψ (y, t)) := by
    rw [mul_left_comm _ (1 / (2 * (Real.pi : ℂ))) _, ← integral_const_mul]
  rw [hpull_const]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  dsimp only
  -- Factor Z_y y ^ (1/2 - w_fn t) into y-independent part and (1 - y^2)^(w_fn t - 1/2)
  let w : ℂ := w_fn t
  let Z_num : ℝ := Real.pi * ((l * f ^ 2 : ℕ) : ℝ) ^ 2 / (4 * (n : ℝ))
  have hZnum_pos : 0 < Z_num := by dsimp [Z_num]; positivity
  have hΨ_factor : ∀ y ∈ Ioo (-1 : ℝ) 1,
      Ψ (y, t) =
        ((Z_num : ℂ) ^ ((1 / 2 : ℂ) - w)) *
          (thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) * M_kern (x y) t) := by
    intro y hy
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hZy_eq : Z_y y = Z_num * ((1 - y ^ 2)⁻¹) := by
      dsimp [Z_y, Z_num]; field_simp [hn_pos.ne', h1y_pos.ne']
    have hpow :
        (Z_y y : ℂ) ^ ((1 / 2 : ℂ) - w) =
          ((Z_num : ℂ) ^ ((1 / 2 : ℂ) - w)) *
            ((((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) := by
      rw [hZy_eq, ofReal_mul,
        mul_cpow_ofReal_nonneg hZnum_pos.le (inv_pos.mpr h1y_pos).le]
      congr 1
      rw [ofReal_inv,
        cpow_def_of_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr h1y_pos.ne')),
        cpow_def_of_ne_zero (ofReal_ne_zero.mpr h1y_pos.ne'),
        ← ofReal_inv, ← ofReal_log (inv_pos.mpr h1y_pos).le,
        ← ofReal_log h1y_pos.le, Real.log_inv]
      congr 1; push_cast; ring
    dsimp [Ψ]
    change thetaArch κ y * (((Z_y y : ℂ) ^ ((1 / 2 : ℂ) - w)) * M_kern (x y) t) = _
    rw [hpow]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hΨ_factor, integral_const_mul]
  change (((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) *
      ((klZero l f n : ℂ) /
        (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ))) *
      (((Z_num : ℂ) ^ ((1 / 2 : ℂ) - w)) * J_x t) =
    A_arch t * c_arith p w
  -- Expand (Z_num : ℂ)^(1/2 - w) using positive real factors π, (l f^2)^2, 4, n
  have hZnum_cpow :
      (Z_num : ℂ) ^ ((1 / 2 : ℂ) - w) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) *
          ((l : ℂ) ^ (1 - 2 * w)) * ((f : ℂ) ^ (2 - 4 * w)) *
          ((1 / 2 : ℂ) * ((4 : ℂ) ^ w)) *
          ((((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) * ((n : ℂ) ^ w)) := by
    have hZn_prod : Z_num = Real.pi * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4) * ((4 : ℝ)⁻¹) * ((n : ℝ)⁻¹) := by
      dsimp [Z_num]; push_cast; field_simp [hn_pos.ne']
    have hexp_pos : ∀ {r : ℝ}, 0 < r → ∀ z : ℂ, (r : ℂ) ^ z = Complex.exp (((Real.log r : ℝ) : ℂ) * z) := by
      intro r hr z
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le]
    have hzn_pos' : 0 < Real.pi * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4) * (4 : ℝ)⁻¹ * (n : ℝ)⁻¹ := by
      positivity
    have hsqrt_pi : ((Real.sqrt Real.pi : ℝ) : ℂ) =
        Complex.exp (((Real.log Real.pi : ℝ) : ℂ) * (1 / 2 : ℂ)) := by
      have hr : Real.sqrt Real.pi = Real.exp (Real.log Real.pi * (1 / 2)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
      rw [hr, ofReal_exp]; push_cast; rfl
    have hsqrt_n_inv : (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) =
        Complex.exp (((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ))) := by
      have hr : (Real.sqrt (n : ℝ))⁻¹ = Real.exp (Real.log (n : ℝ) * (-1 / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hn_pos.le,
          Real.rpow_def_of_pos hn_pos]
        congr 1; ring
      rw [← ofReal_inv, hr, ofReal_exp]; push_cast; congr 1; ring
    have hhalf_4 : (1 / 2 : ℂ) =
        Complex.exp (((Real.log 4 : ℝ) : ℂ) * (-(1 / 2 : ℂ))) := by
      have h4 : Real.log 4 * (-1 / 2) = Real.log (1 / 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow, one_div, Real.log_inv]
        push_cast; ring
      have hr : (1 / 2 : ℝ) = Real.exp (Real.log 4 * (-1 / 2)) := by
        rw [h4, Real.exp_log (by norm_num)]
      calc (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ((Real.exp (Real.log 4 * (-1 / 2)) : ℝ) : ℂ) := by rw [← hr]
        _ = Complex.exp (((Real.log 4 : ℝ) : ℂ) * (-(1 / 2 : ℂ))) := by
              rw [ofReal_exp]; push_cast; congr 1; ring
    have hl_exp : (l : ℂ) ^ (1 - 2 * w) =
        Complex.exp (((Real.log (l : ℝ) : ℝ) : ℂ) * (1 - 2 * w)) := by
      rw [show (l : ℂ) = ((l : ℝ) : ℂ) by norm_cast, hexp_pos hl_pos]
    have hf_exp : (f : ℂ) ^ (2 - 4 * w) =
        Complex.exp (((Real.log (f : ℝ) : ℝ) : ℂ) * (2 - 4 * w)) := by
      rw [show (f : ℂ) = ((f : ℝ) : ℂ) by norm_cast, hexp_pos hf_pos]
    have h4_exp : (4 : ℂ) ^ w =
        Complex.exp (((Real.log 4 : ℝ) : ℂ) * w) := by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_cast, hexp_pos (by norm_num : (0 : ℝ) < 4)]
    have hn_exp : (n : ℂ) ^ w =
        Complex.exp (((Real.log (n : ℝ) : ℝ) : ℂ) * w) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, hexp_pos hn_pos]
    have hpi_exp : (Real.pi : ℂ) ^ (-w) =
        Complex.exp (((Real.log Real.pi : ℝ) : ℂ) * (-w)) := hexp_pos Real.pi_pos (-w)
    have hlhs_exp : (Z_num : ℂ) ^ ((1 / 2 : ℂ) - w) =
        Complex.exp (((Real.log (Real.pi * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4) * (4 : ℝ)⁻¹ * (n : ℝ)⁻¹) : ℝ) : ℂ) *
          ((1 / 2 : ℂ) - w)) := by
      rw [hZn_prod]; exact hexp_pos hzn_pos' ((1 / 2 : ℂ) - w)
    have hhalf4_mul :
        (1 / 2 : ℂ) * ((4 : ℂ) ^ w) =
          Complex.exp (((Real.log 4 : ℝ) : ℂ) * (-(1 / 2 : ℂ)) + ((Real.log 4 : ℝ) : ℂ) * w) := by
      rw [h4_exp, Complex.exp_add, ← hhalf_4]
    have hrhs_exp :
        ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) *
          ((l : ℂ) ^ (1 - 2 * w)) * ((f : ℂ) ^ (2 - 4 * w)) *
          ((1 / 2 : ℂ) * ((4 : ℂ) ^ w)) *
          ((((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) * ((n : ℂ) ^ w)) =
        Complex.exp
          ((((Real.log Real.pi : ℝ) : ℂ) * (1 / 2 : ℂ) +
            ((Real.log Real.pi : ℝ) : ℂ) * (-w) +
            ((Real.log (l : ℝ) : ℝ) : ℂ) * (1 - 2 * w) +
            ((Real.log (f : ℝ) : ℝ) : ℂ) * (2 - 4 * w)) +
            (((Real.log 4 : ℝ) : ℂ) * (-(1 / 2 : ℂ)) + ((Real.log 4 : ℝ) : ℂ) * w) +
            (((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ)) +
              ((Real.log (n : ℝ) : ℝ) : ℂ) * w)) := by
      rw [hhalf4_mul, hsqrt_pi, hpi_exp, hl_exp, hf_exp, hsqrt_n_inv, hn_exp]
      simp only [← Complex.exp_add]
    rw [hlhs_exp, hrhs_exp]
    congr 1
    have hlog_prod :
        Real.log (Real.pi * ((l : ℝ) ^ 2) * ((f : ℝ) ^ 4) * (4 : ℝ)⁻¹ * (n : ℝ)⁻¹) =
          Real.log Real.pi + 2 * Real.log (l : ℝ) + 4 * Real.log (f : ℝ) -
            Real.log 4 - Real.log (n : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul Real.pi_pos.ne' (by positivity),
        Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv]
      push_cast; ring
    rw [hlog_prod]; push_cast; ring
  have hden_lf :
      (((Real.rpow ((l * f ^ 2 : ℕ) : ℝ) ((3 : ℝ) / 2) * Real.sqrt (l : ℝ) : ℝ)) : ℂ) =
        ((l : ℂ) ^ 2) * ((f : ℂ) ^ 3) := by
    have hreal :
        (((l * f ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt (l : ℝ) =
          ((l : ℝ) ^ 2) * ((f : ℝ) ^ 3) := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow hl_pos.le (sq_nonneg (f : ℝ)),
        Real.sqrt_eq_rpow, ← Real.rpow_natCast (f : ℝ) 2, ← Real.rpow_mul hf_pos.le]
      have hl2 : ((l : ℝ) ^ ((3 : ℝ) / 2)) * ((l : ℝ) ^ ((1 : ℝ) / 2)) = (l : ℝ) ^ 2 := by
        rw [← Real.rpow_add hl_pos, show (3 : ℝ) / 2 + (1 : ℝ) / 2 = (2 : ℕ) by norm_num,
          Real.rpow_natCast]
      have hf3 : (f : ℝ) ^ (((2 : ℕ) : ℝ) * ((3 : ℝ) / 2)) = (f : ℝ) ^ 3 := by
        rw [show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hf3]
      calc (((l : ℝ) ^ ((3 : ℝ) / 2)) * ((f : ℝ) ^ 3)) * ((l : ℝ) ^ ((1 : ℝ) / 2))
          = (((l : ℝ) ^ ((3 : ℝ) / 2)) * ((l : ℝ) ^ ((1 : ℝ) / 2))) * ((f : ℝ) ^ 3) := by ring
        _ = ((l : ℝ) ^ 2) * ((f : ℝ) ^ 3) := by rw [hl2]
    change (((((l * f ^ 2 : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt (l : ℝ) : ℝ) : ℂ) = _
    rw [hreal]
    push_cast; rfl
  have hl_ne_c : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_ne_c : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl_pow_split :
      ((l : ℂ) ^ (1 - 2 * w)) * (((l : ℂ) ^ 2)⁻¹) = ((l : ℂ) ^ (1 + 2 * w))⁻¹ := by
    rw [← div_eq_mul_inv, ← cpow_natCast (l : ℂ) 2, ← cpow_sub _ _ hl_ne_c, ← cpow_neg]
    congr 1; push_cast; ring
  have hf_pow_split :
      ((f : ℂ) ^ (2 - 4 * w)) * (((f : ℂ) ^ 3)⁻¹) = ((f : ℂ) ^ (1 + 4 * w))⁻¹ := by
    rw [← div_eq_mul_inv, ← cpow_natCast (f : ℂ) 3, ← cpow_sub _ _ hf_ne_c, ← cpow_neg]
    congr 1; push_cast; ring
  have hsqrtn_ne : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
  have hsn : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) = 1 :=
    mul_inv_cancel₀ hsqrtn_ne
  rw [hZnum_cpow, hden_lf]
  have hcast_sn : ((Real.sqrt (n : ℝ) / 2 : ℝ) : ℂ) =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * (1 / 2 : ℂ) := by push_cast; ring
  rw [hcast_sn]
  have hrhs_fold :
      A_arch t * c_arith p w =
        ((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
          ((Real.pi : ℂ) ^ (-w)) * ((4 : ℂ) ^ w) * ((n : ℂ) ^ w) * J_x t) *
          ((klZero l f n : ℂ) * (((l : ℂ) ^ (1 + 2 * w))⁻¹) * (((f : ℂ) ^ (1 + 4 * w))⁻¹)) := by
    dsimp only [A_arch, c_arith, l, f, w]
    rw [div_eq_mul_inv (klZero (p.2 + 1) (p.1 + 1) n : ℂ),
      mul_inv (((p.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * w_fn t)) (((p.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * w_fn t)),
      ← mul_assoc (klZero (p.2 + 1) (p.1 + 1) n : ℂ)]
  have hlhs_fold :
      ((klZero l f n : ℂ) / (((l : ℂ) ^ 2) * ((f : ℂ) ^ 3))) =
        (klZero l f n : ℂ) * (((l : ℂ) ^ 2)⁻¹) * (((f : ℂ) ^ 3)⁻¹) := by
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  rw [hrhs_fold, hlhs_fold]
  revert hsn hl_pow_split hf_pow_split
  generalize ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ = sqni
  generalize ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = sqn
  generalize (((l : ℂ) ^ 2)⁻¹) = l2i
  generalize (((l : ℂ) ^ (1 + 2 * w))⁻¹) = l12i
  generalize ((l : ℂ) ^ (1 - 2 * w)) = l12
  generalize (((f : ℂ) ^ 3)⁻¹) = f3i
  generalize (((f : ℂ) ^ (1 + 4 * w))⁻¹) = f14i
  generalize ((f : ℂ) ^ (2 - 4 * w)) = f24
  generalize (klZero l f n : ℂ) = klv
  generalize ((Real.sqrt Real.pi : ℝ) : ℂ) = sqpi
  generalize ((Real.pi : ℂ) ^ (-w)) = piw
  generalize ((4 : ℂ) ^ w) = fourw
  generalize ((n : ℂ) ^ w) = nw
  generalize J_x t = Jval
  intro hl_s' hf_s' hsn'
  linear_combination
    ((1 / 4 : ℂ) * sqpi * piw * fourw * nw * Jval * klv * l12 * l2i * f24 * f3i) * hsn' +
    ((1 / 4 : ℂ) * sqpi * piw * fourw * nw * Jval * klv * f24 * f3i) * hl_s' +
    ((1 / 4 : ℂ) * sqpi * piw * fourw * nw * Jval * klv * l12i) * hf_s'

/-- Dominated-convergence interchange of `∑' p : ℕ × ℕ` and `∫ t : ℝ` along `Re(w) = 1`
using `tsum_klZero_double`. -/
private lemma splitEllipticDominantZeroMode_eq_target_line
    (κ n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ)
    (hsum_summand : Summable (splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n))
    (A_arch : ℝ → ℂ) (hA_int : Integrable A_arch)
    (hterm_eq : ∀ p : ℕ × ℕ,
      splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n p =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ, A_arch t *
            ((klZero (p.2 + 1) (p.1 + 1) n : ℂ) /
              ((((p.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * (1 + I * (t : ℂ)))) *
                (((p.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * (1 + I * (t : ℂ))))))) :
    splitEllipticDominantZeroMode (fun y => Real.exp (x y)) κ n =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          A_arch t *
            (4 * (riemannZeta (4 * (1 + I * (t : ℂ))) /
                riemannZeta (1 + 2 * (1 + I * (t : ℂ)))) *
              ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * (1 + I * (t : ℂ)))) := by
  let w_fn : ℝ → ℂ := fun t => 1 + I * (t : ℂ)
  let c_arith : ℕ × ℕ → ℂ → ℂ := fun p w =>
    (klZero (p.2 + 1) (p.1 + 1) n : ℂ) /
      ((((p.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * w)) * (((p.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * w)))
  let a_dom : ℕ × ℕ → ℝ := fun p =>
    4 * ((((p.2 + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) * (((p.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))))
  have ha_nonneg : ∀ p : ℕ × ℕ, 0 ≤ a_dom p := fun _ => by dsimp [a_dom]; positivity
  have ha_sum : Summable a_dom := by
    have hsum_l : Summable (fun b : ℕ => ((b + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
    have hsum_f : Summable (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))
    have hprod := hsum_f.mul_of_nonneg hsum_l (fun _ => by positivity) (fun _ => by positivity)
    exact (hprod.congr (fun p => mul_comm _ _)).mul_left 4
  have hc_bnd : ∀ p : ℕ × ℕ, ∀ t : ℝ, ‖c_arith p (w_fn t)‖ ≤ a_dom p := by
    intro p t
    dsimp [c_arith, a_dom]
    have hl_pos : (0 : ℝ) < (p.2 + 1 : ℕ) := by positivity
    have hf_pos : (0 : ℝ) < (p.1 + 1 : ℕ) := by positivity
    rw [norm_div, norm_mul,
      show (((p.2 + 1 : ℕ) : ℂ)) = (((p.2 + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
      show (((p.1 + 1 : ℕ) : ℂ)) = (((p.1 + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
      Complex.norm_cpow_eq_rpow_re_of_pos hl_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hf_pos]
    have hre1 : (1 + 2 * w_fn t).re = 3 := by dsimp [w_fn]; simp; norm_num
    have hre2 : (1 + 4 * w_fn t).re = 5 := by dsimp [w_fn]; simp; norm_num
    rw [hre1, hre2]
    have hkl : ‖(klZero (p.2 + 1) (p.1 + 1) n : ℂ)‖ ≤
        4 * ((p.2 + 1 : ℕ) : ℝ) * (((p.1 + 1 : ℕ) : ℝ) ^ 2) := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_klZero_le (p.2 + 1) (p.1 + 1) n
    calc ‖(klZero (p.2 + 1) (p.1 + 1) n : ℂ)‖ /
          ((((p.2 + 1 : ℕ) : ℝ) ^ (3 : ℝ)) * (((p.1 + 1 : ℕ) : ℝ) ^ (5 : ℝ)))
        ≤ (4 * ((p.2 + 1 : ℕ) : ℝ) * (((p.1 + 1 : ℕ) : ℝ) ^ 2)) /
          ((((p.2 + 1 : ℕ) : ℝ) ^ (3 : ℝ)) * (((p.1 + 1 : ℕ) : ℝ) ^ (5 : ℝ))) :=
          div_le_div_of_nonneg_right hkl (by positivity)
      _ = 4 * ((((p.2 + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) * (((p.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)))) := by
          have hl3 : ((p.2 + 1 : ℕ) : ℝ) ^ (3 : ℝ) = ((p.2 + 1 : ℕ) : ℝ) ^ 3 := by
            rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          have hf5 : ((p.1 + 1 : ℕ) : ℝ) ^ (5 : ℝ) = ((p.1 + 1 : ℕ) : ℝ) ^ 5 := by
            rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
          have hl_eq : ((p.2 + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) = (((p.2 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [Real.rpow_neg hl_pos.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          have hf_eq : ((p.1 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) = (((p.1 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
            rw [Real.rpow_neg hf_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
          rw [hl3, hf5, hl_eq, hf_eq]
          field_simp [hl_pos.ne', hf_pos.ne']
  have hc_cont : ∀ p : ℕ × ℕ, Continuous (fun t : ℝ => c_arith p (w_fn t)) := by
    intro p
    dsimp [c_arith]
    have hl_ne : (((p.2 + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf_ne : (((p.1 + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hl_c : Continuous (fun t : ℝ => (((p.2 + 1 : ℕ) : ℂ)) ^ (1 + 2 * w_fn t)) := by
      have hfn : (fun t : ℝ => (((p.2 + 1 : ℕ) : ℂ)) ^ (1 + 2 * w_fn t)) =
          fun t : ℝ => Complex.exp (Complex.log (((p.2 + 1 : ℕ) : ℂ)) * (1 + 2 * w_fn t)) := by
        funext t; exact cpow_def_of_ne_zero hl_ne _
      rw [hfn]; dsimp [w_fn]; fun_prop
    have hf_c : Continuous (fun t : ℝ => (((p.1 + 1 : ℕ) : ℂ)) ^ (1 + 4 * w_fn t)) := by
      have hfn : (fun t : ℝ => (((p.1 + 1 : ℕ) : ℂ)) ^ (1 + 4 * w_fn t)) =
          fun t : ℝ => Complex.exp (Complex.log (((p.1 + 1 : ℕ) : ℂ)) * (1 + 4 * w_fn t)) := by
        funext t; exact cpow_def_of_ne_zero hf_ne _
      rw [hfn]; dsimp [w_fn]; fun_prop
    refine continuous_const.div (hl_c.mul hf_c) (fun t => mul_ne_zero ?_ ?_)
    · rw [cpow_def_of_ne_zero hl_ne]; exact Complex.exp_ne_zero _
    · rw [cpow_def_of_ne_zero hf_ne]; exact Complex.exp_ne_zero _
  have hterm_int : ∀ p : ℕ × ℕ, Integrable (fun t : ℝ => A_arch t * c_arith p (w_fn t)) := by
    intro p
    refine Integrable.mono' (hA_int.norm.mul_const (a_dom p))
      (hA_int.aestronglyMeasurable.mul (hc_cont p).aestronglyMeasurable)
      (Eventually.of_forall (fun t => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc_bnd p t) (norm_nonneg _)
  let S_box : ℕ → Finset (ℕ × ℕ) := fun N => (Finset.range N) ×ˢ (Finset.range N)
  let F_part : ℕ → ℝ → ℂ := fun N t => ∑ p ∈ S_box N, A_arch t * c_arith p (w_fn t)
  let A_sum_tot : ℝ := ∑' p : ℕ × ℕ, a_dom p
  have hdom_tot : Integrable (fun t : ℝ => ‖A_arch t‖ * A_sum_tot) := hA_int.norm.mul_const A_sum_tot
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F_part N) volume :=
    fun N => Finset.aestronglyMeasurable_fun_sum (S_box N)
      (fun p _ => (hterm_int p).aestronglyMeasurable)
  have hF_dom : ∀ N : ℕ, ∀ᵐ t : ℝ, ‖F_part N t‖ ≤ ‖A_arch t‖ * A_sum_tot := by
    intro N
    refine Eventually.of_forall (fun t => ?_)
    calc ‖∑ p ∈ S_box N, A_arch t * c_arith p (w_fn t)‖
        ≤ ∑ p ∈ S_box N, ‖A_arch t * c_arith p (w_fn t)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ S_box N, ‖A_arch t‖ * a_dom p := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hc_bnd p t) (norm_nonneg _)
      _ = ‖A_arch t‖ * ∑ p ∈ S_box N, a_dom p := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖A_arch t‖ * A_sum_tot :=
          mul_le_mul_of_nonneg_left (ha_sum.sum_le_tsum (S_box N) (fun p _ => ha_nonneg p))
            (norm_nonneg _)
  let target_line : ℝ → ℂ := fun t =>
    A_arch t *
      (4 * (riemannZeta (4 * w_fn t) / riemannZeta (1 + 2 * w_fn t)) *
        ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w_fn t))
  have hpt_lim : ∀ t : ℝ, Tendsto (fun N : ℕ => F_part N t) atTop (𝓝 (target_line t)) := by
    intro t
    obtain ⟨hc_sum, hc_eq⟩ := tsum_klZero_double n hn (w := w_fn t)
      (by dsimp [w_fn]; simp; norm_num)
    have hmul_sum := hc_sum.hasSum.mul_left (A_arch t)
    have hcomp := hmul_sum.comp tendsto_finset_prod_range_atTop
    dsimp [target_line]
    rw [← hc_eq]
    exact hcomp
  have hdom_conv := tendsto_integral_of_dominated_convergence
    (fun t => ‖A_arch t‖ * A_sum_tot) hF_meas hdom_tot hF_dom (Eventually.of_forall hpt_lim)
  have hpart_lhs :
      Tendsto (fun N : ℕ =>
        ∑ p ∈ S_box N, splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n p) atTop
        (𝓝 (splitEllipticDominantZeroMode (fun y => Real.exp (x y)) κ n)) :=
    hsum_summand.hasSum.comp tendsto_finset_prod_range_atTop
  have hpart_rhs :
      Tendsto (fun N : ℕ =>
        ∑ p ∈ S_box N, splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n p) atTop
        (𝓝 ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, target_line t)) := by
    refine (hdom_conv.const_mul (1 / (2 * (Real.pi : ℂ)))).congr (fun N => ?_)
    dsimp [F_part]
    rw [integral_finsetSum (S_box N) (fun p _ => hterm_int p), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => (hterm_eq p).symm)
  exact tendsto_nhds_unique hpart_lhs hpart_rhs

/-- Master `Re(w) = 1` Mellin-Fubini identity for `splitEllipticDominantZeroMode` with any
continuous bounded log-split profile `x : ℝ → ℝ` on `(-1, 1)`. -/
private theorem splitEllipticDominantZeroMode_eq_line_one {κ : ℕ} (hκ : 2 ≤ κ)
    (n : ℕ) (hn : 1 ≤ n) {x : ℝ → ℝ} (hx_cont : Continuous x)
    {X : ℝ} (hX : 0 ≤ X) (hx_bdd : ∀ y ∈ Ioo (-1 : ℝ) 1, |x y| ≤ X) :
    splitEllipticDominantZeroMode (fun y => Real.exp (x y)) κ n =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ,
          (E_unit κ (1 + I * (t : ℂ)) +
            U_mellin (1 + I * (t : ℂ)) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
              gammaHalfRatio (1 + I * (t : ℂ)) * I_angle κ x (1 + I * (t : ℂ))) *
            ∑ e ∈ n.divisors,
              ((n : ℂ) ^ (1 + I * (t : ℂ))) * ((e : ℂ) ^ (-2 * (1 + I * (t : ℂ)))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨C_GD, hCGD_pos, hGD_bnd⟩ := exists_G_D_split_strip_bound 1 1 X hX
  obtain ⟨_, C_hi, M_gam, _, hChi_pos, _, hGam_bnds⟩ :=
    exists_gamma_strip_exp_bounds (a := (3 : ℝ) / 2) (b := (3 : ℝ) / 2) (by norm_num) le_rfl
  obtain ⟨C_tail, hCtail_pos, hCtail⟩ := exists_exp_neg_pi_half_le_rpow_neg_three_halves M_gam
  let w_fn : ℝ → ℂ := fun t => 1 + I * (t : ℂ)
  let M_kern : ℝ → ℝ → ℂ := fun x₀ t =>
    (((4 * w_fn t - 1) * Gamma (w_fn t + (1 / 2 : ℂ))) /
      (2 * w_fn t * (w_fn t - (1 / 2 : ℂ)))) * G_split x₀ (w_fn t)
  -- Uniform bound on M_kern (x y) t across y ∈ (-1, 1) and t ∈ ℝ
  let C_M : ℝ := 8 * C_hi * C_GD * C_tail
  have hCM_pos : 0 < C_M := by dsimp [C_M]; positivity
  have hM_bnd : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ t : ℝ,
      ‖M_kern (x y) t‖ ≤ C_M * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    intro y hy t
    let w : ℂ := w_fn t
    have hrat_le : ‖(4 * w - 1) / (2 * w * (w - (1 / 2 : ℂ)))‖ ≤ 8 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
      have hnum : ‖4 * w - 1‖ ≤ 4 * (1 + |t|) := by
        have : 4 * w - 1 = (3 : ℂ) + (4 : ℂ) * (I * (t : ℂ)) := by dsimp [w, w_fn]; ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        simp [Complex.norm_real]
        linarith [abs_nonneg t]
      have hden1 : (1 + |t|) / 2 ≤ ‖w‖ := by
        have h1 : (1 : ℝ) ≤ ‖w‖ := by
          have := Complex.abs_re_le_norm w; dsimp [w, w_fn] at this; simpa using this
        have h2 : |t| ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w; dsimp [w, w_fn] at this; simpa using this
        linarith
      have hden2 : (1 / 2 : ℝ) ≤ ‖w - (1 / 2 : ℂ)‖ := by
        have := Complex.abs_re_le_norm (w - (1 / 2 : ℂ))
        dsimp [w, w_fn] at this; simp at this; norm_num at this; linarith
      have hden : (1 + |t|) / 2 ≤ 2 * ‖w‖ * ‖w - (1 / 2 : ℂ)‖ := by
        nlinarith [abs_nonneg t, norm_nonneg w]
      calc ‖4 * w - 1‖ / (2 * ‖w‖ * ‖w - (1 / 2 : ℂ)‖)
          ≤ (4 * (1 + |t|)) / ((1 + |t|) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 8 := by
            have hp : 0 < 1 + |t| := by positivity
            field_simp [hp.ne']; norm_num
    have hGam : ‖Gamma (w + (1 / 2 : ℂ))‖ ≤
        C_hi * ((1 + |t|) ^ M_gam) * Real.exp (-(Real.pi / 2) * |t|) := by
      have h0 := (hGam_bnds (w + (1 / 2 : ℂ))
        (by dsimp [w, w_fn]; simp; norm_num) (by dsimp [w, w_fn]; simp; norm_num)).2
      have him : (w + (1 / 2 : ℂ)).im = t := by dsimp [w, w_fn]; simp
      rw [him] at h0
      exact h0
    have hG_le : ‖G_split (x y) w‖ ≤ C_GD :=
      (hGD_bnd (x y) w (hx_bdd y hy) (by dsimp [w, w_fn]; simp) (by dsimp [w, w_fn]; simp)).1
    have hre_form :
        M_kern (x y) t =
          ((4 * w - 1) / (2 * w * (w - (1 / 2 : ℂ)))) * Gamma (w + (1 / 2 : ℂ)) *
            G_split (x y) w := by
      dsimp [M_kern, w]; ring
    rw [hre_form, norm_mul, norm_mul]
    calc ‖(4 * w - 1) / (2 * w * (w - (1 / 2 : ℂ)))‖ * ‖Gamma (w + (1 / 2 : ℂ))‖ *
          ‖G_split (x y) w‖
        ≤ 8 * (C_hi * ((1 + |t|) ^ M_gam) * Real.exp (-(Real.pi / 2) * |t|)) * C_GD :=
          mul_le_mul (mul_le_mul hrat_le hGam (norm_nonneg _) (by positivity))
            hG_le (norm_nonneg _) (by positivity)
      _ = (8 * C_hi * C_GD) * (((1 + |t|) ^ M_gam) * Real.exp (-(Real.pi / 2) * |t|)) := by ring
      _ ≤ (8 * C_hi * C_GD) * (C_tail * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hCtail |t| (abs_nonneg t)) (by positivity)
      _ = C_M * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by dsimp [C_M]; ring
  -- Continuity of (y, t) ↦ G_split (x y) (w_fn t) via N_split away from w = 1/4
  have hG_joint_cont : Continuous (fun q : ℝ × ℝ => G_split (x q.1) (w_fn q.2)) := by
    have hfn : (fun q : ℝ × ℝ => G_split (x q.1) (w_fn q.2)) =
        fun q : ℝ × ℝ => N_split (x q.1) (w_fn q.2) / (2 * w_fn q.2 - (1 / 2 : ℂ)) := by
      funext q
      refine G_split_eq_div ?_
      intro h; have := congrArg Complex.re h; dsimp [w_fn] at this; simp at this; norm_num at this
    rw [hfn]
    refine Continuous.div ?_ (by dsimp [w_fn]; fun_prop) (fun q => ?_)
    · unfold N_split
      have hx_c : Continuous (fun q : ℝ × ℝ => ((x q.1 : ℝ) : ℂ)) :=
        continuous_ofReal.comp (hx_cont.comp continuous_fst)
      have hw_c : Continuous (fun q : ℝ × ℝ => w_fn q.2) := by dsimp [w_fn]; fun_prop
      exact (hw_c.mul (Complex.continuous_exp.comp (((continuous_const.sub (continuous_const.mul hw_c)).mul hx_c)))).add
        ((hw_c.sub continuous_const).mul (Complex.continuous_exp.comp ((continuous_const.mul hw_c).mul hx_c)))
    · intro h; have := congrArg Complex.re h; dsimp [w_fn] at this; simp at this; norm_num at this
  have hM_joint_cont : Continuous (fun q : ℝ × ℝ => M_kern (x q.1) q.2) := by
    have hfn : (fun q : ℝ × ℝ => M_kern (x q.1) q.2) =
        fun q : ℝ × ℝ =>
          (((4 * w_fn q.2 - 1) * Gamma (w_fn q.2 + (1 / 2 : ℂ))) /
            (2 * w_fn q.2 * (w_fn q.2 - (1 / 2 : ℂ)))) * G_split (x q.1) (w_fn q.2) := rfl
    have hgam_c : Continuous (fun t : ℝ => Gamma (w_fn t + (1 / 2 : ℂ))) := by
      refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hnot : ∀ m : ℕ, w_fn t + (1 / 2 : ℂ) ≠ -(m : ℂ) := by
        intro m hm; have := congrArg Complex.re hm; dsimp [w_fn] at this; simp at this; norm_num at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ContinuousAt.comp (g := Gamma) (f := fun u : ℝ => w_fn u + (1 / 2 : ℂ))
        (Complex.differentiableAt_Gamma _ hnot).continuousAt
        (by dsimp [w_fn]; fun_prop : Continuous (fun u : ℝ => w_fn u + (1 / 2 : ℂ))).continuousAt
    rw [hfn]
    refine Continuous.mul ?_ hG_joint_cont
    refine Continuous.div ?_ (by dsimp [w_fn]; fun_prop) (fun q => ?_)
    · exact (by dsimp [w_fn]; fun_prop : Continuous (fun q : ℝ × ℝ => 4 * w_fn q.2 - 1)).mul
        (hgam_c.comp continuous_snd)
    · refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_
      · intro h; have := congrArg Complex.re h; dsimp [w_fn] at this; simp at this
      · intro h; have := congrArg Complex.re h; dsimp [w_fn] at this; simp at this; norm_num at this
  -- Define the archimedean line integrand A_arch t (independent of p = (f - 1, l - 1))
  let J_x : ℝ → ℂ := fun t =>
    ∫ y in Ioo (-1 : ℝ) 1,
      thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w_fn t - (1 / 2 : ℂ)) *
        M_kern (x y) t
  let A_arch : ℝ → ℂ := fun t =>
    (1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
      ((Real.pi : ℂ) ^ (-w_fn t)) * ((4 : ℂ) ^ (w_fn t)) *
      ((n : ℂ) ^ (w_fn t)) * J_x t
  have hJx_cont_and_le : Continuous J_x ∧
      ∀ t : ℝ, ‖J_x t‖ ≤ (2 * (Real.pi)⁻¹ * C_M) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
    have hpt_le : ∀ t : ℝ, ∀ y ∈ Ioo (-1 : ℝ) 1,
        ‖thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w_fn t - (1 / 2 : ℂ)) * M_kern (x y) t‖ ≤
          ((Real.pi)⁻¹ * C_M) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
      intro t y hy
      have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1y_le1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1y_pos]
      have hexp_re : (w_fn t - (1 / 2 : ℂ)).re = (1 : ℝ) / 2 := by
        dsimp [w_fn]; simp; norm_num
      rw [hexp_re]
      have hrp : (1 - y ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one h1y_pos.le h1y_le1 (by norm_num)
      calc ‖thetaArch κ y‖ * ((1 - y ^ 2) ^ ((1 : ℝ) / 2)) * ‖M_kern (x y) t‖
          ≤ ((Real.pi)⁻¹ * 1) * (C_M * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
            mul_le_mul (mul_le_mul (norm_thetaArch_le κ y) hrp
                (Real.rpow_nonneg h1y_pos.le _) (by positivity))
              (hM_bnd y hy t) (norm_nonneg _) (by positivity)
        _ = ((Real.pi)⁻¹ * C_M) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by ring
    refine ⟨?_, fun t => ?_⟩
    · refine continuous_of_dominated (bound := fun _ : ℝ => (Real.pi)⁻¹ * C_M)
        (fun t => ?_) (fun t => ?_)
        (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        refine continuousOn_of_forall_continuousAt (fun y hy => ?_)
        have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hth : ContinuousAt (thetaArch κ) y := by
          let raw : ℝ → ℂ := fun u =>
            (I / (2 * (Real.pi : ℂ))) *
              ((((u : ℂ) + I * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)) -
                (((u : ℂ) - I * ((Real.sqrt (1 - u ^ 2) : ℝ) : ℂ)) ^ (2 * κ - 1)))
          exact (by dsimp [raw]; fun_prop : ContinuousAt raw y).congr
            (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) (fun u hu => by
              dsimp [raw]; unfold thetaArch
              rw [ite_eq_left (abs_lt.mpr hu)]))
        have hcp : ContinuousAt (fun u : ℝ => (((1 - u ^ 2 : ℝ)) : ℂ) ^ (w_fn t - (1 / 2 : ℂ))) y :=
          ContinuousAt.cpow
            (continuous_ofReal.comp (by fun_prop : Continuous (fun u : ℝ => 1 - u ^ 2))).continuousAt
            continuousAt_const (Complex.ofReal_mem_slitPlane.mpr h1y_pos)
        have hm : ContinuousAt (fun u : ℝ => M_kern (x u) t) y :=
          (hM_joint_cont.comp (Continuous.prodMk continuous_id continuous_const)).continuousAt
        exact (hth.mul hcp).mul hm
      · refine (ae_restrict_mem measurableSet_Ioo).mono (fun y hy => ?_)
        have hrp_le1 : ((1 + |t|) ^ (-(3 : ℝ) / 2)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)
        calc ‖thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w_fn t - (1 / 2 : ℂ)) * M_kern (x y) t‖
            ≤ ((Real.pi)⁻¹ * C_M) * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := hpt_le t y hy
          _ ≤ ((Real.pi)⁻¹ * C_M) * 1 :=
              mul_le_mul_of_nonneg_left hrp_le1 (by positivity)
          _ = (Real.pi)⁻¹ * C_M := mul_one _
      · refine (ae_restrict_mem measurableSet_Ioo).mono (fun y hy => ?_)
        have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
        have hcp : Continuous (fun t : ℝ => (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w_fn t - (1 / 2 : ℂ))) := by
          have hfn : (fun t : ℝ => (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w_fn t - (1 / 2 : ℂ))) =
              fun t : ℝ => Complex.exp (Complex.log (((1 - y ^ 2 : ℝ)) : ℂ) * (w_fn t - (1 / 2 : ℂ))) := by
            funext t; exact cpow_def_of_ne_zero (ofReal_ne_zero.mpr h1y_pos.ne') _
          rw [hfn]; dsimp [w_fn]; fun_prop
        have hm : Continuous (fun t : ℝ => M_kern (x y) t) :=
          hM_joint_cont.comp (Continuous.prodMk continuous_const continuous_id)
        exact (continuous_const.mul hcp).mul hm
    · have hnorm_int := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Ioo (-1 : ℝ) 1)
        (C := ((Real.pi)⁻¹ * C_M) * ((1 + |t|) ^ (-(3 : ℝ) / 2)))
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top) (hpt_le t)
      rw [Real.volume_real_Ioo, show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num,
        max_eq_left (by norm_num : (0 : ℝ) ≤ 2)] at hnorm_int
      refine hnorm_int.trans ?_
      linarith
  -- Termwise Fubini on Ioo (-1) 1 × ℝ for each p = (f - 1, l - 1)
  let c_arith : ℕ × ℕ → ℂ → ℂ := fun p w =>
    (klZero (p.2 + 1) (p.1 + 1) n : ℂ) /
      ((((p.2 + 1 : ℕ) : ℂ) ^ (1 + 2 * w)) * (((p.1 + 1 : ℕ) : ℂ) ^ (1 + 4 * w)))
  have hterm_eq : ∀ p : ℕ × ℕ,
      splitEllipticDominantSummand (fun y => Real.exp (x y)) κ n p =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, A_arch t * c_arith p (w_fn t) :=
    fun p => splitEllipticDominantSummand_eq_line_one_integral κ n hn x hM_bnd hM_joint_cont p
  -- Interchange ∑' p : ℕ × ℕ and ∫ t : ℝ via dominated convergence on S_N = range N ×ˢ range N
  have hA_cont : Continuous A_arch := by
    dsimp [A_arch]
    have hw_c : Continuous w_fn :=
      continuous_const.add (continuous_const.mul continuous_ofReal)
    have hpi_c : Continuous (fun t : ℝ => (Real.pi : ℂ) ^ (-w_fn t)) := by
      have hfn : (fun t : ℝ => (Real.pi : ℂ) ^ (-w_fn t)) =
          fun t : ℝ => Complex.exp (Complex.log (Real.pi : ℂ) * (-w_fn t)) := by
        funext t; exact cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne') _
      rw [hfn]; exact Complex.continuous_exp.comp (continuous_const.mul hw_c.neg)
    have h4_c : Continuous (fun t : ℝ => (4 : ℂ) ^ (w_fn t)) := by
      have hfn : (fun t : ℝ => (4 : ℂ) ^ (w_fn t)) =
          fun t : ℝ => Complex.exp (Complex.log (4 : ℂ) * (w_fn t)) := by
        funext t; exact cpow_def_of_ne_zero (by norm_num) _
      rw [hfn]; exact Complex.continuous_exp.comp (continuous_const.mul hw_c)
    have hn_c : Continuous (fun t : ℝ => (n : ℂ) ^ (w_fn t)) := by
      have hfn : (fun t : ℝ => (n : ℂ) ^ (w_fn t)) =
          fun t : ℝ => Complex.exp (Complex.log (n : ℂ) * (w_fn t)) := by
        funext t; exact cpow_def_of_ne_zero hn_ne_c _
      rw [hfn]; exact Complex.continuous_exp.comp (continuous_const.mul hw_c)
    exact (((((continuous_const.mul hpi_c).mul h4_c).mul hn_c)).mul hJx_cont_and_le.1)
  have hA_int : Integrable A_arch := by
    let C_A : ℝ := (1 / 4 : ℝ) * Real.sqrt Real.pi * ((Real.pi)⁻¹) * 4 * (n : ℝ) *
      (2 * (Real.pi)⁻¹ * C_M)
    have hA_bnd : ∀ t : ℝ, ‖A_arch t‖ ≤ C_A * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by
      intro t
      have hJt := hJx_cont_and_le.2 t
      dsimp only [A_arch]
      revert hJt
      generalize J_x t = Jval
      intro hJt
      have hn4 : ‖(4 : ℂ) ^ (w_fn t)‖ = 4 := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 4),
          show (w_fn t).re = 1 by dsimp [w_fn]; simp, Real.rpow_one]
      have hnn : ‖(n : ℂ) ^ (w_fn t)‖ = (n : ℝ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          show (w_fn t).re = 1 by dsimp [w_fn]; simp, Real.rpow_one]
      have hnpi : ‖(Real.pi : ℂ) ^ (-w_fn t)‖ = (Real.pi)⁻¹ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
          show (-w_fn t).re = -1 by dsimp [w_fn]; simp, Real.rpow_neg_one]
      have hn14 : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
      have hnsqpi : ‖((Real.sqrt Real.pi : ℝ) : ℂ)‖ = Real.sqrt Real.pi := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        hn14, hnsqpi, hnpi, hn4, hnn]
      calc (1 / 4 : ℝ) * Real.sqrt Real.pi * (Real.pi)⁻¹ * 4 * (n : ℝ) * ‖Jval‖
          ≤ (1 / 4 : ℝ) * Real.sqrt Real.pi * (Real.pi)⁻¹ * 4 * (n : ℝ) *
              ((2 * (Real.pi)⁻¹ * C_M) * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hJt (by positivity)
        _ = C_A * ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by dsimp [C_A]; ring
    obtain ⟨A_fn, hA_eq, hAf_cont, hAf_bnd⟩ :
        ∃ A_fn : ℝ → ℂ, A_fn = A_arch ∧ Continuous A_fn ∧
          ∀ t : ℝ, ‖A_fn t‖ ≤ C_A * ((1 + |t|) ^ (-(3 : ℝ) / 2)) :=
      ⟨A_arch, rfl, hA_cont, hA_bnd⟩
    rw [← hA_eq]
    exact Integrable.mono' (integrable_one_add_abs_rpow_neg_three_halves.const_mul C_A)
      hAf_cont.aestronglyMeasurable (Eventually.of_forall hAf_bnd)
  let target_line : ℝ → ℂ := fun t =>
    A_arch t *
      (4 * (riemannZeta (4 * w_fn t) / riemannZeta (1 + 2 * w_fn t)) *
        ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w_fn t))
  have hzero_eq :
      splitEllipticDominantZeroMode (fun y => Real.exp (x y)) κ n =
        (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, target_line t :=
    splitEllipticDominantZeroMode_eq_target_line κ n hn x
      (summable_splitEllipticDominantSummand_of_bdd κ n hn hX hx_bdd)
      A_arch hA_int hterm_eq
  rw [hzero_eq]
  congr 1
  -- Pointwise algebraic collapse of target_line t into E_unit + U * √π * gammaHalfRatio * I_angle
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  let w : ℂ := w_fn t
  have hw_re1 : w.re = 1 := by dsimp [w, w_fn]; simp
  have hw_pos : 0 < w.re := by linarith
  have hw_ge_half : (1 : ℝ) / 2 ≤ w.re := by linarith
  have hw4_ne1 : 4 * w ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hw_re1] at this
  have hw_ne0 : w ≠ 0 := by intro h; rw [h] at hw_pos; simp at hw_pos
  have hwm_half_ne : w - (1 / 2 : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hw_re1] at this; norm_num at this
  have h2wp1_ne : 2 * w + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hw_re1] at this; linarith
  have h4wm1_ne : 4 * w - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hw_re1] at this; norm_num at this
  -- Rewrite J_x t using G_split (x y) w = 1 + (w - 1/2) * D_split (x y) w
  have hJx_split :
      J_x t =
        (((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
          ((∫ y in Ioo (-1 : ℝ) 1,
              thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) +
            (w - (1 / 2 : ℂ)) * I_angle κ x w) := by
    dsimp [J_x, M_kern]
    change (∫ y in Ioo (-1 : ℝ) 1,
        thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) *
          ((((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
            G_split (x y) w)) = _
    have hpt : ∀ y ∈ Ioo (-1 : ℝ) 1,
        thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) *
          ((((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
            G_split (x y) w) =
        (((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
          ((thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) +
            (w - (1 / 2 : ℂ)) *
              (thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) *
                D_split (x y) w)) := by
      intro y _
      have hG : G_split (x y) w = 1 + (w - (1 / 2 : ℂ)) * D_split (x y) w := by
        linear_combination -(mul_D_split (x y) w)
      rw [hG]; ring
    have hint1 := integrableOn_thetaArch_cpow κ hw_ge_half
    have hint2 : IntegrableOn
        (fun y : ℝ =>
          thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ)) * D_split (x y) w)
        (Ioo (-1 : ℝ) 1) := by
      have hD_cont : Continuous (fun y : ℝ => D_split (x y) w) := by
        have hfn : (fun y : ℝ => D_split (x y) w) =
            fun y : ℝ => (G_split (x y) w - 1) / (w - (1 / 2 : ℂ)) := by
          funext y; exact D_split_eq_div (by intro h; exact hwm_half_ne (sub_eq_zero.mpr h))
        rw [hfn]
        refine Continuous.div ?_ continuous_const (fun _ => hwm_half_ne)
        have hgc : Continuous (fun y : ℝ => G_split (x y) w) :=
          hG_joint_cont.comp (Continuous.prodMk continuous_id continuous_const)
        exact hgc.sub continuous_const
      refine Integrable.mono' (hint1.norm.mul_const C_GD)
        (hint1.aestronglyMeasurable.mul (hD_cont.continuousOn.aestronglyMeasurable measurableSet_Ioo))
        ((ae_restrict_mem measurableSet_Ioo).mono (fun y hy => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hGD_bnd (x y) w (hx_bdd y hy) (by simp [hw_re1]) (by simp [hw_re1])).2)
        (norm_nonneg _)
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul]
    congr 1
    rw [integral_add hint1 (hint2.const_mul _), integral_const_mul]
    rfl
  -- Gamma ratio identity: Gamma (w + 1/2) / (2 * w) = (Gamma w / (2 * w + 1)) * gammaHalfRatio w
  have hGamma_ident :
      Gamma (w + (1 / 2 : ℂ)) / (2 * w) =
        (Gamma w / (2 * w + 1)) * gammaHalfRatio w := by
    rw [gammaHalfRatio_eq_div (by linarith : -1 < w.re)]
    have hG1 : Gamma (w + 1) = w * Gamma w := Complex.Gamma_add_one w hw_ne0
    have hwp_half_ne : w + (1 / 2 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [hw_re1] at this; norm_num at this
    have hG32 : Gamma (w + (3 / 2 : ℂ)) = (w + (1 / 2 : ℂ)) * Gamma (w + (1 / 2 : ℂ)) := by
      rw [show w + (3 / 2 : ℂ) = (w + (1 / 2 : ℂ)) + 1 by ring]
      exact Complex.Gamma_add_one _ hwp_half_ne
    have hGw_ne : Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_pos
    rw [hG1, hG32]
    revert hGw_ne
    generalize Gamma w = Gw
    generalize Gamma (w + (1 / 2 : ℂ)) = Gwh
    intro hGw
    field_simp [hw_ne0, h2wp1_ne, hGw]; try ring
  have hU_eq := U_mellin_eq_explicit hw_pos hw4_ne1
  have htheta_eq := thetaArch_mellin_integral_eq hκ hw_ge_half
  have hGrat_eq := gammaHalfRatio_eq_div (w := w) (by linarith)
  have hG1_ne : Gamma (w + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hw_re1])
  have hG32_ne : Gamma (w + (3 / 2 : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [hw_re1]; norm_num)
  have hsqrt_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  dsimp [target_line, A_arch]
  change ((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) *
        ((4 : ℂ) ^ w) * ((n : ℂ) ^ w) * J_x t) *
      (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)) *
        ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w)) =
    (E_unit κ w + U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w) *
      ∑ e ∈ n.divisors, ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))
  rw [← Finset.mul_sum, hJx_split, htheta_eq]
  -- Factor out ((n : ℂ) ^ w * ∑ e ∈ n.divisors, e ^ (-2 * w))
  let P_arch : ℂ :=
    (((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)⁻¹) *
      (∏ m ∈ Finset.Ico 2 κ,
        (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
          ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)))
  have hE_eq : E_unit κ w = U_mellin w * P_arch := by
    unfold E_unit; dsimp [P_arch]; ring
  rw [mul_assoc (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
      (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))))]
  change ((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) *
        ((4 : ℂ) ^ w) * ((n : ℂ) ^ w) *
        ((((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
          ((((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
              (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ)))) * P_arch +
            (w - (1 / 2 : ℂ)) * I_angle κ x w))) *
      (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)) *
        ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w)) =
    (E_unit κ w + U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w) *
      (((n : ℂ) ^ w) * ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w))
  have hcore :
      ((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) * ((4 : ℂ) ^ w) *
          ((((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
            (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) * P_arch +
              (w - (1 / 2 : ℂ)) * I_angle κ x w))) *
        (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w))) =
      E_unit κ w + U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w := by
    have hpre :
        ((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) * ((4 : ℂ) ^ w)) *
          (((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
          (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w))) =
        (U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w) / (w - (1 / 2 : ℂ)) := by
      have h1 :
          ((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ))) =
            ((4 * w - 1) * (Gamma (w + (1 / 2 : ℂ)) / (2 * w))) * ((w - (1 / 2 : ℂ))⁻¹) := by
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
        ring
      rw [h1, hGamma_ident, hU_eq]
      generalize (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)) = zrat
      generalize ((Real.sqrt Real.pi : ℝ) : ℂ) = sqpi
      generalize ((Real.pi : ℂ) ^ (-w)) = piw
      generalize ((4 : ℂ) ^ w) = fourw
      generalize Gamma w = Gw
      generalize gammaHalfRatio w = gr
      generalize ((2 * w + 1 : ℂ)) = d1
      generalize ((w - (1 / 2 : ℂ))) = d2
      generalize ((4 * w - 1 : ℂ)) = n4
      simp only [div_eq_mul_inv]
      ring
    calc ((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) * ((4 : ℂ) ^ w) *
            ((((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
              (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                  (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) * P_arch +
                (w - (1 / 2 : ℂ)) * I_angle κ x w))) *
          (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)))
        = (((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) * ((4 : ℂ) ^ w)) *
            (((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
            (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)))) *
            (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) * P_arch +
              (w - (1 / 2 : ℂ)) * I_angle κ x w) := by ring
      _ = ((U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w) / (w - (1 / 2 : ℂ))) *
            (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) * P_arch +
              (w - (1 / 2 : ℂ)) * I_angle κ x w) := by rw [hpre]
      _ = E_unit κ w +
            U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w := by
            rw [hE_eq, hGrat_eq]
            revert hwm_half_ne hsqrt_ne hG1_ne hG32_ne
            generalize (w - (1 / 2 : ℂ)) = dhalf
            generalize ((Real.sqrt Real.pi : ℝ) : ℂ) = sqpi
            generalize Gamma (w + 1) = G1
            generalize Gamma (w + (3 / 2 : ℂ)) = G32
            generalize P_arch = P
            generalize I_angle κ x w = Ival
            generalize U_mellin w = Uval
            intro h32 h1 hsq hdh
            field_simp [hdh, hsq, h1, h32]; try ring
  calc ((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) *
          ((4 : ℂ) ^ w) * ((n : ℂ) ^ w) *
          ((((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
            (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) * P_arch +
              (w - (1 / 2 : ℂ)) * I_angle κ x w))) *
        (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)) *
          ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w))
      = (((1 / 4 : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.pi : ℂ) ^ (-w)) * ((4 : ℂ) ^ w) *
          ((((4 * w - 1) * Gamma (w + (1 / 2 : ℂ))) / (2 * w * (w - (1 / 2 : ℂ)))) *
            (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
                (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) * P_arch +
              (w - (1 / 2 : ℂ)) * I_angle κ x w))) *
          (4 * (riemannZeta (4 * w) / riemannZeta (1 + 2 * w)))) *
          (((n : ℂ) ^ w) * ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w)) := by ring
    _ = (E_unit κ w +
          U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w * I_angle κ x w) *
          (((n : ℂ) ^ w) * ∑ e ∈ n.divisors, (e : ℂ) ^ (-2 * w)) := by rw [hcore]

/-- Helper shifting `∫ t, K(1 + I*t) * ∑_{e | n} n^(1 + I*t) * e^(-2*(1 + I*t))` to `Re(w) = 0`
for any holomorphic exponentially decaying kernel `K` on `mellinZeroFreeOpen`. -/
private lemma shift_divisor_integral_one_to_zero (n : ℕ) (hn : 1 ≤ n)
    {K : ℂ → ℂ} (hK_holo : AnalyticOnNhd ℂ K mellinZeroFreeOpen)
    (hK_decay : ∃ (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ) / 2 →
        ‖K w‖ ≤ C * ((1 + |w.im|) ^ B) * Real.exp (-(Real.pi / 2) * |w.im|)) :
    (∫ t : ℝ, K (I * (t : ℂ)) *
        ∑ e ∈ n.divisors,
          ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) =
      ∫ t : ℝ, K (1 + I * (t : ℂ)) *
        ∑ e ∈ n.divisors,
          ((n : ℂ) ^ (1 + I * (t : ℂ))) * ((e : ℂ) ^ (-2 * (1 + I * (t : ℂ)))) := by
  obtain ⟨C_K, B_K, hCK_pos, _, hK_bnd⟩ := hK_decay
  obtain ⟨C_tail, hCtail_pos, hCtail⟩ := exists_exp_neg_pi_half_le_rpow_neg_three_halves B_K
  let g : ℂ → ℂ := fun w =>
    K w * ∑ e ∈ n.divisors, ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_entire : Differentiable ℂ
      (fun w : ℂ => ∑ e ∈ n.divisors, ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))) := by
    have hfn : (fun w : ℂ => ∑ e ∈ n.divisors, ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))) =
        fun w : ℂ => ∑ e ∈ n.divisors.attach,
          Complex.exp (Complex.log (n : ℂ) * w) *
            Complex.exp (Complex.log (e.1 : ℂ) * (-2 * w)) := by
      funext w
      rw [← Finset.sum_attach n.divisors
        (fun e => ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w)))]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      have he_ne : (e.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors e.2).ne'
      rw [cpow_def_of_ne_zero hn_ne, cpow_def_of_ne_zero he_ne]
    rw [hfn]
    exact fun w => DifferentiableAt.fun_sum (fun e _ => by fun_prop)
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | w.re ∈ Icc 0 1} := by
    intro w hw
    have hmem : w ∈ mellinZeroFreeOpen := mem_mellinZeroFreeOpen_of_nonneg_re hw.1
    exact ((hK_holo w hmem).differentiableAt.mul (hdiv_entire w)).differentiableWithinAt
  have hdiv_bnd : ∀ w : ℂ, w.re ∈ Icc 0 1 →
      ‖∑ e ∈ n.divisors, ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))‖ ≤
        (n.divisors.card : ℝ) * (n : ℝ) := by
    intro w hw
    refine (norm_sum_le _ _).trans ?_
    calc ∑ e ∈ n.divisors, ‖((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))‖
        ≤ ∑ _e ∈ n.divisors, (n : ℝ) := by
          refine Finset.sum_le_sum (fun e he => ?_)
          have he_pos_nat : 1 ≤ e := Nat.pos_of_mem_divisors he
          have he_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos_nat
          rw [norm_mul,
            show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
            show (e : ℂ) = ((e : ℝ) : ℂ) by norm_cast,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos he_pos]
          have hn_le : (n : ℝ) ^ w.re ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hw.2
          have he_le : (e : ℝ) ^ (-2 * w).re ≤ 1 := by
            have hre_np : (-2 * w).re ≤ 0 := by simp; linarith [hw.1]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast he_pos_nat) hre_np
          calc ((n : ℝ) ^ w.re) * ((e : ℝ) ^ (-2 * w).re)
              ≤ (n : ℝ) * 1 := mul_le_mul hn_le he_le (Real.rpow_nonneg he_pos.le _) (by positivity)
            _ = (n : ℝ) := mul_one _
      _ = (n.divisors.card : ℝ) * (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  let C_g : ℝ := C_K * ((n.divisors.card : ℝ) * (n : ℝ)) * C_tail
  let M : ℝ → ℝ := fun t => C_g * ((1 + |t|) ^ (-(3 : ℝ) / 2))
  have hM_strip : ∀ t σ : ℝ, σ ∈ Icc 0 1 → ‖g ((σ : ℂ) + I * (t : ℂ))‖ ≤ M t := by
    intro t σ hσ
    let w : ℂ := (σ : ℂ) + I * (t : ℂ)
    have hw_re : w.re = σ := by dsimp [w]; simp
    have hw_im : w.im = t := by dsimp [w]; simp
    dsimp [g, M, C_g]
    rw [norm_mul]
    have hK_le := hK_bnd w (by rw [hw_re]; exact hσ.1) (by rw [hw_re]; linarith [hσ.2])
    rw [hw_im] at hK_le
    calc ‖K w‖ * ‖∑ e ∈ n.divisors, ((n : ℂ) ^ w) * ((e : ℂ) ^ (-2 * w))‖
        ≤ (C_K * ((1 + |t|) ^ B_K) * Real.exp (-(Real.pi / 2) * |t|)) *
            ((n.divisors.card : ℝ) * (n : ℝ)) :=
          mul_le_mul hK_le (hdiv_bnd w (by rw [hw_re]; exact hσ)) (norm_nonneg _) (by positivity)
      _ = (C_K * ((n.divisors.card : ℝ) * (n : ℝ))) *
            (((1 + |t|) ^ B_K) * Real.exp (-(Real.pi / 2) * |t|)) := by ring
      _ ≤ (C_K * ((n.divisors.card : ℝ) * (n : ℝ))) *
            (C_tail * ((1 + |t|) ^ (-(3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left (hCtail |t| (abs_nonneg t)) (by positivity)
      _ = C_K * ((n.divisors.card : ℝ) * (n : ℝ)) * C_tail *
            ((1 + |t|) ^ (-(3 : ℝ) / 2)) := by ring
  have hg_line_int : ∀ σ : ℝ, σ ∈ Icc 0 1 →
      Integrable (fun t : ℝ => g ((σ : ℂ) + I * (t : ℂ))) := by
    intro σ hσ
    have hcont : Continuous (fun t : ℝ => g ((σ : ℂ) + I * (t : ℂ))) := by
      refine continuous_iff_continuousAt.mpr (fun t => ?_)
      have hmem : ((σ : ℂ) + I * (t : ℂ)) ∈ mellinZeroFreeOpen :=
        mem_mellinZeroFreeOpen_of_nonneg_re (by simp; exact hσ.1)
      have hKc : ContinuousAt (fun u : ℝ => K ((σ : ℂ) + I * (u : ℂ))) t :=
        ContinuousAt.comp (g := K) (f := fun u : ℝ => (σ : ℂ) + I * (u : ℂ))
          (hK_holo _ hmem).continuousAt
          (by fun_prop : Continuous (fun u : ℝ => (σ : ℂ) + I * (u : ℂ))).continuousAt
      exact hKc.mul (hdiv_entire.continuous.comp (by fun_prop)).continuousAt
    exact Integrable.mono' (integrable_one_add_abs_rpow_neg_three_halves.const_mul C_g)
      hcont.aestronglyMeasurable (Eventually.of_forall (fun t => hM_strip t σ hσ))
  have h0_int : Integrable (fun t : ℝ => g (I * (t : ℂ))) := by
    simpa using hg_line_int 0 ⟨le_rfl, zero_le_one⟩
  have h1_int : Integrable (fun t : ℝ => g (((1 : ℝ) : ℂ) + I * (t : ℂ))) :=
    hg_line_int 1 ⟨zero_le_one, le_rfl⟩
  have hexp_eq : (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) := by ring
  have hM_top : Tendsto M atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + |t|) atTop atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 tendsto_abs_atTop_atTop
    have h2 : Tendsto (fun u : ℝ => u ^ (-((3 : ℝ) / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)
    have h3 := (h2.comp h1).const_mul C_g
    rw [mul_zero] at h3
    refine h3.congr (fun t => ?_)
    dsimp [M]; rw [hexp_eq]
  have hM_bot : Tendsto M atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + |t|) atBot atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 tendsto_abs_atBot_atTop
    have h2 : Tendsto (fun u : ℝ => u ^ (-((3 : ℝ) / 2))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 2)
    have h3 := (h2.comp h1).const_mul C_g
    rw [mul_zero] at h3
    refine h3.congr (fun t => ?_)
    dsimp [M]; rw [hexp_eq]
  have hshift := vertical_contour_shift g zero_le_one hg_diff h0_int h1_int
    M hM_strip hM_top hM_bot
  have h0_eq :
      (∫ t : ℝ, K (I * (t : ℂ)) *
          ∑ e ∈ n.divisors,
            ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ)))) =
        ∫ t : ℝ, g (I * (t : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only [g]
    congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [mul_assoc (-2 : ℂ) I (t : ℂ)]
  refine h0_eq.trans (hshift.trans ?_)
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  dsimp only [g]
  have h01 : ((1 : ℝ) : ℂ) + I * (t : ℂ) = 1 + I * (t : ℂ) := by push_cast; rfl
  rw [h01]

/-- Exact vertical Mellin–Barnes divisor-power integral representation of
`splitEllipticDominantZeroMode (fun _ => A) κ n` along `Re(w) = 0` for any constant positive
split `A > 0`, `κ ≥ 2`, and `n ≥ 1`. -/
theorem splitEllipticDominantZeroMode_const_eq_vertical_integral {κ : ℕ} (hκ : 2 ≤ κ)
    {A : ℝ} (hA : 0 < A) (n : ℕ) (hn : 1 ≤ n) :
    splitEllipticDominantZeroMode (fun _ => A) κ n =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t : ℝ, (E_unit κ (I * (t : ℂ)) * G_split (Real.log A) (I * (t : ℂ))) *
          ∑ e ∈ n.divisors,
            ((n : ℂ) ^ (I * (t : ℂ))) * ((e : ℂ) ^ (-2 * I * (t : ℂ))) := by
  let x₀ : ℝ := Real.log A
  have hfn : (fun _ : ℝ => A) = fun y : ℝ => Real.exp ((fun _ : ℝ => x₀) y) := by
    funext _; exact (Real.exp_log hA).symm
  rw [hfn]
  have hline1 := splitEllipticDominantZeroMode_eq_line_one hκ n hn
    continuous_const (abs_nonneg x₀) (fun _ _ => le_rfl)
  have hconst_kern : ∀ t : ℝ,
      E_unit κ (1 + I * (t : ℂ)) +
          U_mellin (1 + I * (t : ℂ)) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
            gammaHalfRatio (1 + I * (t : ℂ)) * I_angle κ (fun _ => x₀) (1 + I * (t : ℂ)) =
        E_unit κ (1 + I * (t : ℂ)) * G_split x₀ (1 + I * (t : ℂ)) := by
    intro t
    let w : ℂ := 1 + I * (t : ℂ)
    change E_unit κ w +
        U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * gammaHalfRatio w *
          I_angle κ (fun _ => x₀) w =
      E_unit κ w * G_split x₀ w
    have hw_ge_half : (1 : ℝ) / 2 ≤ w.re := by dsimp [w]; simp; norm_num
    have hw_gt_neg1 : -1 < w.re := by dsimp [w]; simp
    have hI : I_angle κ (fun _ => x₀) w =
        (∫ y in Ioo (-1 : ℝ) 1,
          thetaArch κ y * (((1 - y ^ 2 : ℝ)) : ℂ) ^ (w - (1 / 2 : ℂ))) * D_split x₀ w := by
      unfold I_angle
      rw [← integral_mul_const]
    rw [hI, thetaArch_mellin_integral_eq hκ hw_ge_half, gammaHalfRatio_eq_div hw_gt_neg1]
    have hG1_ne : Gamma (w + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by dsimp [w]; simp)
    have hG32_ne : Gamma (w + (3 / 2 : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by dsimp [w]; simp; norm_num)
    have hsqrt_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hG_rel : G_split x₀ w = 1 + (w - (1 / 2 : ℂ)) * D_split x₀ w := by
      linear_combination -(mul_D_split x₀ w)
    let P_arch : ℂ :=
      (((((κ : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)⁻¹) *
        (∏ m ∈ Finset.Ico 2 κ,
          (((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) - w) /
            ((((m : ℝ) - (1 / 2 : ℝ) : ℝ) : ℂ) + w)))
    have hE_eq : E_unit κ w = U_mellin w * P_arch := by
      unfold E_unit; dsimp [P_arch]; ring
    rw [mul_assoc (((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
        (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))))]
    change E_unit κ w +
        U_mellin w * ((Real.sqrt Real.pi : ℝ) : ℂ) * (Gamma (w + (3 / 2 : ℂ)) / Gamma (w + 1)) *
          ((((w - (1 / 2 : ℂ)) / ((Real.sqrt Real.pi : ℝ) : ℂ)) *
              (Gamma (w + 1) / Gamma (w + (3 / 2 : ℂ))) * P_arch) * D_split x₀ w) =
      E_unit κ w * G_split x₀ w
    rw [hG_rel, hE_eq]
    revert hsqrt_ne hG1_ne hG32_ne
    generalize ((Real.sqrt Real.pi : ℝ) : ℂ) = sqpi
    generalize Gamma (w + 1) = G1
    generalize Gamma (w + (3 / 2 : ℂ)) = G32
    generalize P_arch = P
    intro hsq h1 h32
    field_simp [hsq, h1, h32]
  rw [hline1]
  congr 1
  have hcongr1 :
      (∫ t : ℝ,
          (E_unit κ (1 + I * (t : ℂ)) +
            U_mellin (1 + I * (t : ℂ)) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
              gammaHalfRatio (1 + I * (t : ℂ)) * I_angle κ (fun _ => x₀) (1 + I * (t : ℂ))) *
            ∑ e ∈ n.divisors,
              ((n : ℂ) ^ (1 + I * (t : ℂ))) * ((e : ℂ) ^ (-2 * (1 + I * (t : ℂ))))) =
        ∫ t : ℝ,
          (E_unit κ (1 + I * (t : ℂ)) * G_split x₀ (1 + I * (t : ℂ))) *
            ∑ e ∈ n.divisors,
              ((n : ℂ) ^ (1 + I * (t : ℂ))) * ((e : ℂ) ^ (-2 * (1 + I * (t : ℂ)))) := by
    refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
    dsimp only
    rw [hconst_kern t]
  rw [hcongr1]
  have hholo : AnalyticOnNhd ℂ (fun w : ℂ => E_unit κ w * G_split x₀ w) mellinZeroFreeOpen :=
    fun w hw => (analyticOnNhd_E_unit hκ w hw).mul ((differentiable_G_split x₀).analyticAt w)
  exact (shift_divisor_integral_one_to_zero n hn hholo
    (exists_E_const_vertical_exp_decay hκ x₀)).symm


end

end TruthMines.Results.BeyondEndoscopySymPower
