module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.RotatingDegenerateHawkingRigidity.Defs

/-!
# Singular Radial Carleman Weight, `τ^{13/5}` Rotational Gain, and Transport ODE Estimate

Analytic Carleman core for Steps 2–4 of smooth Hawking local rigidity at a rotating
mean-degenerate (`κ = 0`) horizon (`Ω_rot ≠ 0`):

1. **Singular radial Carleman weight (`carlemanWeightPsi`)**:
   `ψ(t) = t - e^{t/2}` (`s = |r| = e^t → 0` as `t → -∞`), with first derivative
   `q(t) = ψ'(t) = 1 - (1/2) e^{t/2} ≥ 1/2` on `(-∞, 0]` and strict pseudoconvexity
   `q'(t) = ψ''(t) = -(1/4) e^{t/2} < 0`.
2. **Strict monotonicity gap (`carlemanWeightPsi_sub_ge_half`)**:
   `ψ(t₁) - ψ(t₂) ≥ (t₁ - t₂) / 2` for `t₂ ≤ t₁ ≤ 0`, driving exponential decay of outer-cutoff
   commutators as `τ → +∞`.
3. **Exact `τ^{13/5}` rotational-singular Carleman gain (`singular_radial_am_gm_gain`)**:
   for every `τ > 0`, `Ω_rot ≠ 0`, and `s > 0`,
   `τ Ω_rot² s⁻² + τ³ s^{1/2} ≥ 5 · 4^{-4/5} |Ω_rot|^{2/5} τ^{13/5}`.
   Because `13/5 > 2`, non-axisymmetric modes `(1 - Π) u` dominate all squared first-order
   errors `O(τ² ‖u‖²)` as `τ → +∞`.
4. **Weighted radial transport ODE Carleman inequality (`weighted_radial_ode_carleman_sq`)**:
   for any `C¹` vector-valued profile `u : ℝ → EuclideanSpace ℝ (Fin m)` vanishing at the
   endpoints `a ≤ b ≤ 0` and any `τ > 0`,
   `(τ² / 4) ∫_a^b ‖u(t)‖² dt ≤ ∫_a^b ‖u'(t) + τ q(t) u(t)‖² dt`.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral MeasureTheory Real Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-! ### 1. Singular radial Carleman weight `ψ(t) = t - e^{t / 2}` -/

/-- Singular radial Carleman weight `ψ(t) = t - e^{t / 2}` (`s = e^t`, `s^{1/2} = e^{t / 2}`). -/
def carlemanWeightPsi (t : ℝ) : ℝ :=
  t - Real.exp (t / 2)

/-- First derivative `q(t) = ψ'(t) = 1 - (1 / 2) e^{t / 2}`. -/
def carlemanWeightQ (t : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.exp (t / 2)

/-- Second derivative `q'(t) = ψ''(t) = -(1 / 4) e^{t / 2} < 0`. -/
def carlemanWeightQp (t : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.exp (t / 2)

lemma hasDerivAt_exp_half (t : ℝ) :
    HasDerivAt (fun z : ℝ => Real.exp (z / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
  have h1 : HasDerivAt (fun z : ℝ => z / 2) (1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).div_const (2 : ℝ)
  simpa [mul_comm] using h1.exp

lemma hasDerivAt_carlemanWeightPsi (t : ℝ) :
    HasDerivAt carlemanWeightPsi (carlemanWeightQ t) t := by
  unfold carlemanWeightPsi carlemanWeightQ
  exact (hasDerivAt_id t).sub (hasDerivAt_exp_half t)

lemma hasDerivAt_carlemanWeightQ (t : ℝ) :
    HasDerivAt carlemanWeightQ (carlemanWeightQp t) t := by
  unfold carlemanWeightQ carlemanWeightQp
  have h := (hasDerivAt_exp_half t).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun z : ℝ => (1 : ℝ) - (1 / 2 : ℝ) * Real.exp (z / 2))
      (0 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (t / 2))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub h
  convert h2 using 1
  ring

lemma carlemanWeightQp_neg (t : ℝ) : carlemanWeightQp t < 0 := by
  unfold carlemanWeightQp
  have hexp : 0 < Real.exp (t / 2) := Real.exp_pos _
  linarith

lemma carlemanWeightQ_ge_half {t : ℝ} (ht : t ≤ 0) :
    (1 / 2 : ℝ) ≤ carlemanWeightQ t := by
  unfold carlemanWeightQ
  have hle : Real.exp (t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma carlemanWeightQ_gt_half {t : ℝ} (ht : t < 0) :
    (1 / 2 : ℝ) < carlemanWeightQ t := by
  unfold carlemanWeightQ
  have hlt : Real.exp (t / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Quantitative monotonicity gap `ψ(t₁) - ψ(t₂) ≥ (t₁ - t₂) / 2` for `t₂ ≤ t₁ ≤ 0`. -/
theorem carlemanWeightPsi_sub_ge_half {t₁ t₂ : ℝ} (h21 : t₂ ≤ t₁) (h10 : t₁ ≤ 0) :
    (t₁ - t₂) / 2 ≤ carlemanWeightPsi t₁ - carlemanWeightPsi t₂ := by
  have hint_psi : IntervalIntegrable carlemanWeightQ volume t₂ t₁ := by
    apply Continuous.intervalIntegrable
    unfold carlemanWeightQ
    fun_prop
  have hftc : ∫ t in t₂..t₁, carlemanWeightQ t = carlemanWeightPsi t₁ - carlemanWeightPsi t₂ :=
    integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_carlemanWeightPsi t) hint_psi
  rw [← hftc]
  have hint_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume t₂ t₁ :=
    intervalIntegrable_const
  have hmono : ∫ t in t₂..t₁, (1 / 2 : ℝ) ≤ ∫ t in t₂..t₁, carlemanWeightQ t := by
    apply integral_mono_on h21 hint_const hint_psi
    intro t ht
    exact carlemanWeightQ_ge_half (le_trans ht.2 h10)
  have hconst_val : (∫ _ in t₂..t₁, (1 / 2 : ℝ)) = (t₁ - t₂) / 2 := by
    simp
    ring
  linarith

/-! ### 2. Exact `τ^{13/5}` rotational-singular AM-GM lower bound -/

/-- **5-term rotational-singular Carleman AM-GM inequality**: balancing the singular rotational
energy `τ Ω² s⁻²` from `⟨(B²)' u, u⟩` against the pseudoconvexity weight `τ³ s^{1/2}` from
`-4 τ³ q² q'` yields the uniform `s`-independent `τ^{13/5}` lower bound whenever `Ω ≠ 0`. -/
theorem singular_radial_am_gm_gain {τ Ω s : ℝ} (hτ : 0 < τ) (hΩ : Ω ≠ 0) (hs : 0 < s) :
    5 * (4 : ℝ) ^ (-(4 / 5 : ℝ)) * |Ω| ^ (2 / 5 : ℝ) * τ ^ (13 / 5 : ℝ) ≤
      τ * Ω ^ 2 * s ^ (-2 : ℝ) + τ ^ 3 * s ^ (1 / 2 : ℝ) := by
  have hΩabs : 0 < |Ω| := abs_pos.mpr hΩ
  have hΩ2 : 0 < Ω ^ 2 := sq_pos_of_ne_zero hΩ
  let A : ℝ := τ * Ω ^ 2 * s ^ (-2 : ℝ)
  let B : ℝ := τ ^ 3 * s ^ (1 / 2 : ℝ) / 4
  have hA : 0 ≤ A := by
     positivity
  have hB : 0 ≤ B := by
    positivity
  let w : Fin 2 → ℝ := ![(1 / 5 : ℝ), (4 / 5 : ℝ)]
  let z : Fin 2 → ℝ := ![A, B]
  have hw_nonneg : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i ∈ (univ : Finset (Fin 2)), w i = 1 := by
    simp [Fin.sum_univ_two, w]
    norm_num
  have hz_nonneg : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ z i := by
    intro i _
    fin_cases i <;> simp [z, hA, hB]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin 2)) w z
    hw_nonneg hw_sum hz_nonneg
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, w, z, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hamgm
  -- Multiply by 5: 5 * A^(1/5) * B^(4/5) ≤ A + 4 * B = τ Ω² s⁻² + τ³ s^(1/2)
  have hrhs : (1 / 5 : ℝ) * A + (4 / 5 : ℝ) * B = (A + 4 * B) / 5 := by ring
  have hAB : A + 4 * B = τ * Ω ^ 2 * s ^ (-2 : ℝ) + τ ^ 3 * s ^ (1 / 2 : ℝ) := by
    dsimp [A, B]; ring
  -- Evaluate A^(1/5) * B^(4/5)
  have hA_pow : A ^ (1 / 5 : ℝ) =
      τ ^ (1 / 5 : ℝ) * |Ω| ^ (2 / 5 : ℝ) * s ^ (-(2 / 5 : ℝ)) := by
    dsimp [A]
    have hs_pos : 0 < s ^ (-2 : ℝ) := Real.rpow_pos_of_pos hs (-2 : ℝ)
    rw [Real.mul_rpow (mul_nonneg hτ.le hΩ2.le) hs_pos.le,
        Real.mul_rpow hτ.le hΩ2.le,
        ← Real.rpow_mul hs.le]
    have hΩ_sq : (Ω ^ 2) ^ (1 / 5 : ℝ) = |Ω| ^ (2 / 5 : ℝ) := by
      rw [← sq_abs Ω, ← Real.rpow_natCast |Ω| 2, ← Real.rpow_mul hΩabs.le]
      norm_num
    rw [hΩ_sq]
    ring_nf
  have hB_pow : B ^ (4 / 5 : ℝ) =
      τ ^ (12 / 5 : ℝ) * s ^ (2 / 5 : ℝ) * (4 : ℝ) ^ (-(4 / 5 : ℝ)) := by
    dsimp [B]
    have hdiv : τ ^ 3 * s ^ (1 / 2 : ℝ) / 4 =
        (τ ^ 3 * s ^ (1 / 2 : ℝ)) * (4 : ℝ)⁻¹ := by ring
    rw [hdiv]
    have hs_half : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs (1 / 2 : ℝ)
    have hτ3 : 0 < τ ^ 3 := pow_pos hτ 3
    rw [Real.mul_rpow (mul_nonneg hτ3.le hs_half.le) (by norm_num),
        Real.mul_rpow hτ3.le hs_half.le,
        ← Real.rpow_natCast τ 3, ← Real.rpow_mul hτ.le,
        ← Real.rpow_mul hs.le,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hprod : A ^ (1 / 5 : ℝ) * B ^ (4 / 5 : ℝ) =
      (4 : ℝ) ^ (-(4 / 5 : ℝ)) * |Ω| ^ (2 / 5 : ℝ) * τ ^ (13 / 5 : ℝ) := by
    rw [hA_pow, hB_pow]
    have hs_cancel : s ^ (-(2 / 5 : ℝ)) * s ^ (2 / 5 : ℝ) = 1 := by
      rw [← Real.rpow_add hs]
      norm_num
    have hτ_comb : τ ^ (1 / 5 : ℝ) * τ ^ (12 / 5 : ℝ) = τ ^ (13 / 5 : ℝ) := by
      rw [← Real.rpow_add hτ]
      norm_num
    calc (τ ^ (1 / 5 : ℝ) * |Ω| ^ (2 / 5 : ℝ) * s ^ (-(2 / 5 : ℝ))) *
          (τ ^ (12 / 5 : ℝ) * s ^ (2 / 5 : ℝ) * (4 : ℝ) ^ (-(4 / 5 : ℝ)))
        = (4 : ℝ) ^ (-(4 / 5 : ℝ)) * |Ω| ^ (2 / 5 : ℝ) *
            (τ ^ (1 / 5 : ℝ) * τ ^ (12 / 5 : ℝ)) *
            (s ^ (-(2 / 5 : ℝ)) * s ^ (2 / 5 : ℝ)) := by ring
      _ = (4 : ℝ) ^ (-(4 / 5 : ℝ)) * |Ω| ^ (2 / 5 : ℝ) * τ ^ (13 / 5 : ℝ) := by
            rw [hτ_comb, hs_cancel, mul_one]
  rw [hprod, hrhs, hAB] at hamgm
  linarith

/-! ### 3. Weighted radial transport ODE Carleman estimate (Step 4) -/

/-- **Pointwise radial transport Carleman identity and lower bound**: for any differentiable scalar
component `u : ℝ → ℝ` with derivative `u'` at `t ≤ 0` and any `τ > 0`,
`(τ² / 4) u(t)² ≤ (u'(t) + τ q(t) u(t))² - d/dt (τ q(t) u(t)²)`. -/
lemma pointwise_radial_ode_carleman_scalar {u : ℝ → ℝ} {u' τ t : ℝ}
    (hτ : 0 < τ) (ht : t ≤ 0) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun z => τ * carlemanWeightQ z * (u z) ^ 2)
        (τ * carlemanWeightQp t * (u t) ^ 2 + 2 * τ * carlemanWeightQ t * u t * u') t ∧
      (τ ^ 2 / 4) * (u t) ^ 2 ≤
        (u' + τ * carlemanWeightQ t * u t) ^ 2 -
          (τ * carlemanWeightQp t * (u t) ^ 2 + 2 * τ * carlemanWeightQ t * u t * u') := by
  have hq := hasDerivAt_carlemanWeightQ t
  have hu2 : HasDerivAt (fun z => (u z) ^ 2) (2 * u t * u') t := by
    have hmul : HasDerivAt (fun z => u z * u z) (u' * u t + u t * u') t := hu.mul hu
    have hfn : (fun z => (u z) ^ 2) = fun z => u z * u z := by ext z; ring
    rw [hfn]
    convert hmul using 1
    ring
  have hprod : HasDerivAt (fun z => (τ * carlemanWeightQ z) * (u z) ^ 2)
      ((τ * carlemanWeightQp t) * (u t) ^ 2 + (τ * carlemanWeightQ t) * (2 * u t * u')) t :=
    (hq.const_mul τ).mul hu2
  refine ⟨?_, ?_⟩
  · convert hprod using 1; ring
  · have hq_half : (1 / 2 : ℝ) ≤ carlemanWeightQ t := carlemanWeightQ_ge_half ht
    have hq_sq : (1 / 4 : ℝ) ≤ (carlemanWeightQ t) ^ 2 := by nlinarith
    have hqp_neg : carlemanWeightQp t < 0 := carlemanWeightQp_neg t
    have hnonneg : 0 ≤ u' ^ 2 := sq_nonneg u'
    have hqp_term : 0 ≤ τ * (-carlemanWeightQp t) * (u t) ^ 2 :=
      mul_nonneg (mul_nonneg hτ.le (by linarith)) (sq_nonneg (u t))
    have hq_term : τ ^ 2 * (1 / 4 : ℝ) * (u t) ^ 2 ≤
        τ ^ 2 * (carlemanWeightQ t) ^ 2 * (u t) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_sq (sq_nonneg τ))
        (sq_nonneg (u t))
    linarith [show (u' + τ * carlemanWeightQ t * u t) ^ 2 -
        (τ * carlemanWeightQp t * (u t) ^ 2 + 2 * τ * carlemanWeightQ t * u t * u') =
        u' ^ 2 + τ ^ 2 * (carlemanWeightQ t) ^ 2 * (u t) ^ 2 +
          τ * (-carlemanWeightQp t) * (u t) ^ 2 by ring]

/-- **Integral radial transport ODE Carleman inequality**: for any `C¹` scalar component `u : ℝ → ℝ`
with continuous derivative `u'` vanishing at endpoints `a ≤ b ≤ 0` and any `τ > 0`,
`(τ² / 4) ∫_a^b u(t)² dt ≤ ∫_a^b (u'(t) + τ q(t) u(t))² dt`. -/
theorem weighted_radial_ode_carleman_scalar {u u' : ℝ → ℝ} {a b τ : ℝ}
    (hab : a ≤ b) (hb0 : b ≤ 0) (hτ : 0 < τ)
    (hu_cont : Continuous u) (hu'_cont : Continuous u')
    (hu_deriv : ∀ t ∈ uIcc a b, HasDerivAt u (u' t) t)
    (hua : u a = 0) (hub : u b = 0) :
    (τ ^ 2 / 4) * (∫ t in a..b, (u t) ^ 2) ≤
      ∫ t in a..b, (u' t + τ * carlemanWeightQ t * u t) ^ 2 := by
  have hq_cont : Continuous carlemanWeightQ := by
    unfold carlemanWeightQ; fun_prop
  have hqp_cont : Continuous carlemanWeightQp := by
    unfold carlemanWeightQp; fun_prop
  let Bderiv : ℝ → ℝ := fun t =>
    τ * carlemanWeightQp t * (u t) ^ 2 + 2 * τ * carlemanWeightQ t * u t * u' t
  have hB_int : IntervalIntegrable Bderiv volume a b := by
    apply Continuous.intervalIntegrable
    dsimp [Bderiv]; fun_prop
  have hB_ftc : (∫ t in a..b, Bderiv t) = 0 := by
    have h := integral_eq_sub_of_hasDerivAt
      (f := fun z => τ * carlemanWeightQ z * (u z) ^ 2)
      (f' := Bderiv)
      (fun t ht => by
        have ht_le : t ≤ 0 := by
          rw [uIcc_of_le hab] at ht
          exact le_trans ht.2 hb0
        exact (pointwise_radial_ode_carleman_scalar hτ ht_le (hu_deriv t ht)).1)
      hB_int
    rw [h, hua, hub]
    ring
  have hint_lhs : IntervalIntegrable (fun t => (τ ^ 2 / 4) * (u t) ^ 2) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint_rhs_sub : IntervalIntegrable
      (fun t => (u' t + τ * carlemanWeightQ t * u t) ^ 2 - Bderiv t) volume a b := by
    apply Continuous.intervalIntegrable
    dsimp [Bderiv]; fun_prop
  have hint_rhs : IntervalIntegrable
      (fun t => (u' t + τ * carlemanWeightQ t * u t) ^ 2) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hmono : (∫ t in a..b, (τ ^ 2 / 4) * (u t) ^ 2) ≤
      ∫ t in a..b, ((u' t + τ * carlemanWeightQ t * u t) ^ 2 - Bderiv t) := by
    apply integral_mono_on hab hint_lhs hint_rhs_sub
    intro t ht
    have ht_uIcc : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ht
    exact (pointwise_radial_ode_carleman_scalar hτ (le_trans ht.2 hb0)
      (hu_deriv t ht_uIcc)).2
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [intervalIntegral.integral_sub hint_rhs hB_int, hB_ftc, sub_zero] at hmono
  exact hmono

/-! ### 4. `S¹` Zero-Mean Pointwise Oscillation and Wirtinger–Poincaré Inequality (`0 sorry`) -/

lemma sq_integral_le_two_pi_integral_sq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) ^ 2 ≤
      (2 * Real.pi) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ) ^ 2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let J := ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
  let I := ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ) ^ 2
  let c := J / (2 * Real.pi)
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (g θ - c) ^ 2 :=
    intervalIntegral.integral_nonneg hpi.le (fun _ _ => sq_nonneg _)
  have hint_sq : IntervalIntegrable (fun θ => (g θ) ^ 2) volume (0 : ℝ) (2 * Real.pi) :=
    (hg.pow 2).intervalIntegrable _ _
  have hint_lin : IntervalIntegrable (fun θ => (2 * c) * g θ) volume (0 : ℝ) (2 * Real.pi) :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hint_sub : IntervalIntegrable (fun θ => (g θ) ^ 2 - (2 * c) * g θ) volume
      (0 : ℝ) (2 * Real.pi) := hint_sq.sub hint_lin
  have hexpand : (fun θ : ℝ => (g θ - c) ^ 2) =
      fun θ : ℝ => ((g θ) ^ 2 - (2 * c) * g θ) + c ^ 2 := by
    ext θ; ring
  rw [hexpand, intervalIntegral.integral_add hint_sub intervalIntegrable_const,
      intervalIntegral.integral_sub hint_sq hint_lin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
  change 0 ≤ I - (2 * c) * J + (2 * Real.pi - 0) • (c ^ 2) at hnonneg
  simp only [smul_eq_mul, sub_zero] at hnonneg
  have hmul : 0 ≤ (2 * Real.pi) * (I - (2 * c) * J + (2 * Real.pi) * c ^ 2) :=
    mul_nonneg hpi.le hnonneg
  have hsimp : (2 * Real.pi) * (I - (2 * c) * J + (2 * Real.pi) * c ^ 2) =
      (2 * Real.pi) * I - J ^ 2 := by
    dsimp [c]
    field_simp [hpi.ne']
    ring
  linarith

/-- **Pointwise `S¹` zero-mean oscillation bound (`0 sorry`)**: for any `C¹` function `f : ℝ → ℝ`
with `∫_0^{2π} f(θ) dθ = 0` and any `φ ∈ [0, 2π]`,
`(f φ)² ≤ 2π ∫_0^{2π} (f' ξ)² dξ`. -/
theorem zero_mean_pointwise_sq_le_two_pi_integral_deriv_sq {f f' : ℝ → ℝ}
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_deriv : ∀ ξ ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt f (f' ξ) ξ)
    (hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0)
    {φ : ℝ} (hφ : φ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    (f φ) ^ 2 ≤ (2 * Real.pi) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (f' ξ) ^ 2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let M := ∫ ξ in (0 : ℝ)..(2 * Real.pi), |f' ξ|
  have habs_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      |f b - f a| ≤ M := by
    intro a b ha0 hab hb2
    have hftc : ∫ ξ in a..b, f' ξ = f b - f a := by
      apply integral_eq_sub_of_hasDerivAt
      · intro ξ hξ
        rw [uIcc_of_le hab] at hξ
        exact hf_deriv ξ ⟨le_trans ha0 hξ.1, le_trans hξ.2 hb2⟩
      · exact hf'_cont.intervalIntegrable _ _
    rw [← hftc]
    have h1 : |∫ ξ in a..b, f' ξ| ≤ ∫ ξ in a..b, |f' ξ| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    have hint_abs : ∀ u v : ℝ, IntervalIntegrable (fun ξ => |f' ξ|) volume u v :=
      fun u v => hf'_cont.abs.intervalIntegrable u v
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := b)
      (hint_abs 0 a) (hint_abs a b)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := b)
      (c := 2 * Real.pi) (hint_abs 0 b) (hint_abs b (2 * Real.pi))
    have h0a : 0 ≤ ∫ ξ in (0 : ℝ)..a, |f' ξ| :=
      intervalIntegral.integral_nonneg ha0 (fun _ _ => abs_nonneg _)
    have hb2p : 0 ≤ ∫ ξ in b..(2 * Real.pi), |f' ξ| :=
      intervalIntegral.integral_nonneg hb2 (fun _ _ => abs_nonneg _)
    dsimp [M]
    linarith
  have hdiff_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), |f φ - f θ| ≤ M := by
    intro θ hθ
    rcases le_total θ φ with hθφ | hφθ
    · exact habs_int θ φ hθ.1 hθφ hφ.2
    · rw [abs_sub_comm]
      exact habs_int φ θ hφ.1 hφθ hθ.2
  have hsub_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f φ - f θ) = (2 * Real.pi) * f φ := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hf_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const, hmean]
    simp [smul_eq_mul]
  have habs_val : |(2 * Real.pi) * f φ| ≤ (2 * Real.pi) * M := by
    rw [← hsub_int]
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (f φ - f θ)|
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |f φ - f θ| :=
          intervalIntegral.abs_integral_le_integral_abs hpi.le
      _ ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), M := by
          apply integral_mono_on hpi.le
          · exact (continuous_const.sub hf_cont).abs.intervalIntegrable _ _
          · exact intervalIntegrable_const
          · exact hdiff_le
      _ = (2 * Real.pi) * M := by simp [smul_eq_mul]
  have hf_le_M : |f φ| ≤ M := by
    rw [abs_mul, abs_of_pos hpi] at habs_val
    exact le_of_mul_le_mul_left habs_val hpi
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) hf_le_M
  have hsq_M : (f φ) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (f φ)]
    nlinarith [abs_nonneg (f φ), hf_le_M]
  have hcs := sq_integral_le_two_pi_integral_sq hf'_cont.abs
  have habs_sq : (fun θ : ℝ => |f' θ| ^ 2) = fun θ : ℝ => (f' θ) ^ 2 := by
    ext θ; exact sq_abs (f' θ)
  rw [habs_sq] at hcs
  exact le_trans hsq_M hcs

/-- **Wirtinger–Poincaré `S¹` zero-mean inequality (`0 sorry`)**: for any `C¹` function `f : ℝ → ℝ`
with `∫_0^{2π} f(θ) dθ = 0`,
`∫_0^{2π} f(φ)² dφ ≤ 4 π² ∫_0^{2π} f'(φ)² dφ`. -/
theorem wirtinger_poincare_zero_mean_two_pi {f f' : ℝ → ℝ}
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_deriv : ∀ ξ ∈ Icc (0 : ℝ) (2 * Real.pi), HasDerivAt f (f' ξ) ξ)
    (hmean : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 0) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ) ^ 2) ≤
      4 * Real.pi ^ 2 * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (f' ξ) ^ 2 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let C := (2 * Real.pi) * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (f' ξ) ^ 2
  have hmono : (∫ φ in (0 : ℝ)..(2 * Real.pi), (f φ) ^ 2) ≤
      ∫ _ in (0 : ℝ)..(2 * Real.pi), C := by
    apply integral_mono_on hpi.le ((hf_cont.pow 2).intervalIntegrable _ _) intervalIntegrable_const
    intro φ hφ
    exact zero_mean_pointwise_sq_le_two_pi_integral_deriv_sq hf_cont hf'_cont hf_deriv hmean hφ
  have hrhs : (∫ _ in (0 : ℝ)..(2 * Real.pi), C) =
      4 * Real.pi ^ 2 * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (f' ξ) ^ 2 := by
    simp [C, smul_eq_mul]
    ring
  linarith

/-! ### 5. Parametric Differentiation and 3D Divergence Cancellation on `[a, b] × [-1, 1] × [0, 2π]` -/

lemma hasDerivAt_parametric_int_of_continuous {F F' : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hderiv : ∀ x t : ℝ, HasDerivAt (fun z => F z t) (F' x t) x)
    (b₁ b₂ x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in b₁..b₂, F x t) (∫ t in b₁..b₂, F' x₀ t) x₀ := by
  let K : Set (ℝ × ℝ) := Metric.closedBall x₀ 1 ×ˢ uIcc b₁ b₂
  have hK : IsCompact K := (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall x₀ 1)
    (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun x =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable b₁ b₂)
    ((hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht x hx =>
      hM (x, t) ⟨hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ x _ => hderiv x t)).2

/-- **3D divergence integral vanishing (`0 sorry`)**: on `[a, b] × [-1, 1] × [0, 2π]`, any jointly
continuous flux triple `(F_t, F_y, F_φ)` vanishing at `t = a, b` and at the poles `y = ±1`, and
`2π`-periodic in `φ`, integrates to `0`. -/
theorem triple_integral_divergence_eq_zero {a b : ℝ}
    {Ft Fy Fp dFt dFy dFp : ℝ → ℝ → ℝ → ℝ}
    (hFt_cont : Continuous fun p : ℝ × ℝ × ℝ => Ft p.1 p.2.1 p.2.2)
    (hFy_cont : Continuous fun p : ℝ × ℝ × ℝ => Fy p.1 p.2.1 p.2.2)
    (hdFt_cont : Continuous fun p : ℝ × ℝ × ℝ => dFt p.1 p.2.1 p.2.2)
    (hdFy_cont : Continuous fun p : ℝ × ℝ × ℝ => dFy p.1 p.2.1 p.2.2)
    (hdFp_cont : Continuous fun p : ℝ × ℝ × ℝ => dFp p.1 p.2.1 p.2.2)
    (hFt_deriv : ∀ t y φ : ℝ, HasDerivAt (fun z => Ft z y φ) (dFt t y φ) t)
    (hFy_deriv : ∀ t y φ : ℝ, HasDerivAt (fun z => Fy t z φ) (dFy t y φ) y)
    (hFp_deriv : ∀ t y φ : ℝ, HasDerivAt (fun z => Fp t y z) (dFp t y φ) φ)
    (hFt_bdry : ∀ y φ : ℝ, Ft a y φ = 0 ∧ Ft b y φ = 0)
    (hFy_bdry : ∀ t φ : ℝ, Fy t (-1) φ = 0 ∧ Fy t 1 φ = 0)
    (hFp_per : ∀ t y : ℝ, Fp t y (2 * Real.pi) = Fp t y 0) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (dFt t y φ + dFy t y φ + dFp t y φ)) = 0 := by
  -- 1. Inner φ-integral of dFp vanishes identically
  have h_int_p : ∀ t y : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), dFp t y φ) = 0 := by
    intro t y
    have hc : Continuous (fun φ => dFp t y φ) :=
      hdFp_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    rw [integral_eq_sub_of_hasDerivAt (fun φ _ => hFp_deriv t y φ) (hc.intervalIntegrable _ _),
        hFp_per t y, sub_self]
  -- 2. Middle y-integral of (∫ φ, dFy) vanishes identically
  have h_int_y : ∀ t : ℝ,
      (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ) = 0 := by
    intro t
    have hFy_t : Continuous (Function.uncurry (Fy t)) :=
      hFy_cont.comp (continuous_const.prodMk continuous_id)
    have hdFy_t : Continuous (Function.uncurry (dFy t)) :=
      hdFy_cont.comp (continuous_const.prodMk continuous_id)
    have hderiv_y : ∀ y : ℝ,
        HasDerivAt (fun z => ∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t z φ)
          (∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ) y :=
      fun y => hasDerivAt_parametric_int_of_continuous hFy_t hdFy_t (hFy_deriv t) 0 (2 * Real.pi) y
    have hcont_dy : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ) :=
      continuous_parametric_intervalIntegral_of_continuous' hdFy_t 0 (2 * Real.pi)
    rw [integral_eq_sub_of_hasDerivAt (fun y _ => hderiv_y y) (hcont_dy.intervalIntegrable _ _)]
    simp [(hFy_bdry t _).1, (hFy_bdry t _).2]
  -- 3. Outer t-integral of (∫ y, ∫ φ, dFt) vanishes identically
  have h_int_t :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) = 0 := by
    let Gt : ℝ → ℝ → ℝ := fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), Ft t y φ
    let dGt : ℝ → ℝ → ℝ := fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ
    have hFt_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => Ft p.1 p.2) := by
      have h : (Function.uncurry fun p : ℝ × ℝ => Ft p.1 p.2) =
          fun q : (ℝ × ℝ) × ℝ => Ft q.1.1 q.1.2 q.2 := rfl
      rw [h]
      exact hFt_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    have hdFt_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => dFt p.1 p.2) := by
      have h : (Function.uncurry fun p : ℝ × ℝ => dFt p.1 p.2) =
          fun q : (ℝ × ℝ) × ℝ => dFt q.1.1 q.1.2 q.2 := rfl
      rw [h]
      exact hdFt_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    have hGt_cont : Continuous (Function.uncurry Gt) :=
      continuous_parametric_intervalIntegral_of_continuous' hFt_pair 0 (2 * Real.pi)
    have hdGt_cont : Continuous (Function.uncurry dGt) :=
      continuous_parametric_intervalIntegral_of_continuous' hdFt_pair 0 (2 * Real.pi)
    have hGt_deriv : ∀ t y : ℝ, HasDerivAt (fun z => Gt z y) (dGt t y) t := by
      intro t y
      have hc1 : Continuous (Function.uncurry fun z φ => Ft z y φ) :=
        hFt_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      have hc2 : Continuous (Function.uncurry fun z φ => dFt z y φ) :=
        hdFt_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      exact hasDerivAt_parametric_int_of_continuous hc1 hc2 (fun z φ => hFt_deriv z y φ)
        0 (2 * Real.pi) t
    have hderiv_t : ∀ t : ℝ,
        HasDerivAt (fun z => ∫ y in (-1 : ℝ)..1, Gt z y)
          (∫ y in (-1 : ℝ)..1, dGt t y) t :=
      fun t => hasDerivAt_parametric_int_of_continuous hGt_cont hdGt_cont hGt_deriv (-1) 1 t
    have hcont_dt : Continuous (fun t => ∫ y in (-1 : ℝ)..1, dGt t y) :=
      continuous_parametric_intervalIntegral_of_continuous' hdGt_cont (-1) 1
    change (∫ t in a..b, ∫ y in (-1 : ℝ)..1, dGt t y) = 0
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_t t) (hcont_dt.intervalIntegrable _ _)]
    have hGa : ∀ y : ℝ, Gt a y = 0 := fun y => by simp [Gt, (hFt_bdry y _).1]
    have hGb : ∀ y : ℝ, Gt b y = 0 := fun y => by simp [Gt, (hFt_bdry y _).2]
    simp [hGa, hGb]
  -- Combine all three terms
  have hinner : ∀ t y : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (dFt t y φ + dFy t y φ + dFp t y φ)) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) +
          (∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ) := by
    intro t y
    have c1 : IntervalIntegrable (dFt t y) volume 0 (2 * Real.pi) :=
      (hdFt_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have c2 : IntervalIntegrable (dFy t y) volume 0 (2 * Real.pi) :=
      (hdFy_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have c3 : IntervalIntegrable (dFp t y) volume 0 (2 * Real.pi) :=
      (hdFp_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (c1.add c2) c3, intervalIntegral.integral_add c1 c2,
        h_int_p t y, add_zero]
  simp_rw [hinner]
  have hmid : ∀ t : ℝ,
      (∫ y in (-1 : ℝ)..1,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) +
         (∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ))) =
        ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ := by
    intro t
    have hdFt_t : Continuous (Function.uncurry (dFt t)) :=
      hdFt_cont.comp (continuous_const.prodMk continuous_id)
    have hdFy_t : Continuous (Function.uncurry (dFy t)) :=
      hdFy_cont.comp (continuous_const.prodMk continuous_id)
    have c1 : IntervalIntegrable (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) volume (-1) 1 :=
      (continuous_parametric_intervalIntegral_of_continuous' hdFt_t 0 (2 * Real.pi)).intervalIntegrable _ _
    have c2 : IntervalIntegrable (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ) volume (-1) 1 :=
      (continuous_parametric_intervalIntegral_of_continuous' hdFy_t 0 (2 * Real.pi)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add c1 c2, h_int_y t, add_zero]
  simp_rw [hmid]
  exact h_int_t

/-! ### 6. Two-Sided (`σ_side² = 1`) 3D Perturbed Singular Wave Carleman Estimate (`0 sorry`) -/

/-- Second derivative `q''(t) = -(1 / 8) e^{t / 2}` of `carlemanWeightQ`. -/
def carlemanWeightQpp (t : ℝ) : ℝ :=
  -(1 / 8 : ℝ) * Real.exp (t / 2)

/-- Third derivative `q'''(t) = -(1 / 16) e^{t / 2}` of `carlemanWeightQ`. -/
def carlemanWeightQppp (t : ℝ) : ℝ :=
  -(1 / 16 : ℝ) * Real.exp (t / 2)

lemma hasDerivAt_carlemanWeightQp (t : ℝ) :
    HasDerivAt carlemanWeightQp (carlemanWeightQpp t) t := by
  unfold carlemanWeightQp carlemanWeightQpp
  convert (hasDerivAt_exp_half t).const_mul (-(1 / 4 : ℝ)) using 1
  ring

lemma hasDerivAt_carlemanWeightQpp (t : ℝ) :
    HasDerivAt carlemanWeightQpp (carlemanWeightQppp t) t := by
  unfold carlemanWeightQpp carlemanWeightQppp
  convert (hasDerivAt_exp_half t).const_mul (-(1 / 8 : ℝ)) using 1
  ring

lemma carlemanWeightQ_le_one (t : ℝ) : carlemanWeightQ t ≤ 1 := by
  unfold carlemanWeightQ
  have h : 0 < Real.exp (t / 2) := Real.exp_pos _
  linarith

/-- Two-sided singular axial drift `β(t) = -σ_side Ω_rot e^{-t} - k` (`σ_side ∈ {-1, 1}` for
`r = σ_side e^t` on either side of `H`). -/
def twoSidedAxialDrift (σ_side Ω_rot k t : ℝ) : ℝ :=
  -σ_side * Ω_rot * Real.exp (-t) - k

/-- Derivative `β'(t) = σ_side Ω_rot e^{-t}` of `twoSidedAxialDrift`. -/
def twoSidedAxialDriftDeriv (σ_side Ω_rot t : ℝ) : ℝ :=
  σ_side * Ω_rot * Real.exp (-t)

lemma hasDerivAt_twoSidedAxialDrift (σ_side Ω_rot k t : ℝ) :
    HasDerivAt (twoSidedAxialDrift σ_side Ω_rot k) (twoSidedAxialDriftDeriv σ_side Ω_rot t) t := by
  unfold twoSidedAxialDrift twoSidedAxialDriftDeriv
  have hneg : HasDerivAt (fun z : ℝ => -z) (-1 : ℝ) t := (hasDerivAt_id t).neg
  have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
    simpa [mul_comm] using hneg.exp
  have hmul := hexp.const_mul (-σ_side * Ω_rot)
  convert hmul.sub_const k using 1
  ring

/-- **Uniform two-sided (`σ_side² = 1`) axial drift Carleman bounds (`0 sorry`)**: on both sides
`r = +e^t > 0` (`σ_side = 1`) and `r = -e^t < 0` (`σ_side = -1`) of `H`, whenever `t ≤ 0`,
`|k| ≤ K₀` (`0 < K₀`), and `e^t ≤ |Ω_rot| / (4 K₀)`, one has `-4 τ q(t) β(t) β'(t) ≥ (3/2) τ Ω_rot² e^{-2t}`
and `β(t)² ≤ 2 Ω_rot² e^{-2t}` with constants independent of `σ_side`. -/
theorem twoSidedAxialDrift_carleman_bounds {σ_side Ω_rot k K₀ τ t : ℝ}
    (hσ : σ_side ^ 2 = 1) (hK₀ : 0 < K₀) (hk : |k| ≤ K₀)
    (hτ : 0 < τ) (ht0 : t ≤ 0) (ht_small : Real.exp t ≤ |Ω_rot| / (4 * K₀)) :
    (3 / 2 : ℝ) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) ≤
      -4 * τ * carlemanWeightQ t * twoSidedAxialDrift σ_side Ω_rot k t *
        twoSidedAxialDriftDeriv σ_side Ω_rot t ∧
    (twoSidedAxialDrift σ_side Ω_rot k t) ^ 2 ≤
      2 * Ω_rot ^ 2 * Real.exp (-2 * t) := by
  have hexp_cancel : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_2t : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; ring_nf
  have hK_le : K₀ ≤ |Ω_rot| * Real.exp (-t) / 4 := by
    have h1' := (le_div_iff₀ (by positivity : 0 < 4 * K₀)).mp ht_small
    have h1 : 4 * K₀ * Real.exp t ≤ |Ω_rot| := by linarith
    have h2 : (4 * K₀ * Real.exp t) * Real.exp (-t) ≤ |Ω_rot| * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : (4 * K₀ * Real.exp t) * Real.exp (-t) = 4 * K₀ := by
      calc (4 * K₀ * Real.exp t) * Real.exp (-t)
          = 4 * K₀ * (Real.exp t * Real.exp (-t)) := by ring
        _ = 4 * K₀ := by rw [hexp_cancel, mul_one]
    linarith
  have hσ_abs : |σ_side| = 1 := by
    have h1 : |σ_side| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ_side, h1]
  have hcross_abs : |σ_side * k * Ω_rot * Real.exp (-t)| ≤
      (1 / 4 : ℝ) * Ω_rot ^ 2 * Real.exp (-2 * t) := by
    rw [abs_mul, abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |k| * |Ω_rot| * Real.exp (-t) ≤
        (|Ω_rot| * Real.exp (-t) / 4) * |Ω_rot| * Real.exp (-t) := by
      have hk' : |k| ≤ |Ω_rot| * Real.exp (-t) / 4 := le_trans hk hK_le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk' (abs_nonneg _)) (Real.exp_pos _).le
    have h2 : (|Ω_rot| * Real.exp (-t) / 4) * |Ω_rot| * Real.exp (-t) =
        (1 / 4 : ℝ) * Ω_rot ^ 2 * Real.exp (-2 * t) := by
      calc (|Ω_rot| * Real.exp (-t) / 4) * |Ω_rot| * Real.exp (-t)
          = (1 / 4 : ℝ) * |Ω_rot| ^ 2 * (Real.exp (-t) * Real.exp (-t)) := by ring
        _ = (1 / 4 : ℝ) * Ω_rot ^ 2 * Real.exp (-2 * t) := by rw [sq_abs, hexp_2t]
    linarith
  have hbb' : -twoSidedAxialDrift σ_side Ω_rot k t * twoSidedAxialDriftDeriv σ_side Ω_rot t =
      Ω_rot ^ 2 * Real.exp (-2 * t) + σ_side * k * Ω_rot * Real.exp (-t) := by
    unfold twoSidedAxialDrift twoSidedAxialDriftDeriv
    calc -(-σ_side * Ω_rot * Real.exp (-t) - k) * (σ_side * Ω_rot * Real.exp (-t))
        = σ_side ^ 2 * Ω_rot ^ 2 * (Real.exp (-t) * Real.exp (-t)) +
            σ_side * k * Ω_rot * Real.exp (-t) := by ring
      _ = Ω_rot ^ 2 * Real.exp (-2 * t) + σ_side * k * Ω_rot * Real.exp (-t) := by
            rw [hσ, hexp_2t]; ring
  have hbb'_lb : (3 / 4 : ℝ) * Ω_rot ^ 2 * Real.exp (-2 * t) ≤
      -twoSidedAxialDrift σ_side Ω_rot k t * twoSidedAxialDriftDeriv σ_side Ω_rot t := by
    have hneg := neg_le_of_abs_le hcross_abs
    linarith
  refine ⟨?_, ?_⟩
  · have hq : (1 / 2 : ℝ) ≤ carlemanWeightQ t := carlemanWeightQ_ge_half ht0
    have hprod : 4 * τ * (1 / 2 : ℝ) * ((3 / 4 : ℝ) * Ω_rot ^ 2 * Real.exp (-2 * t)) ≤
        4 * τ * carlemanWeightQ t *
          (-twoSidedAxialDrift σ_side Ω_rot k t * twoSidedAxialDriftDeriv σ_side Ω_rot t) := by
      have h4τq : 4 * τ * (1 / 2 : ℝ) ≤ 4 * τ * carlemanWeightQ t := by nlinarith
      exact mul_le_mul h4τq hbb'_lb (by positivity) (by nlinarith [hq, hτ])
    linarith
  · have habs_b : |twoSidedAxialDrift σ_side Ω_rot k t| ≤
        (5 / 4 : ℝ) * |Ω_rot| * Real.exp (-t) := by
      unfold twoSidedAxialDrift
      have h1 : |-σ_side * Ω_rot * Real.exp (-t) - k| ≤
          |-σ_side * Ω_rot * Real.exp (-t)| + |k| := abs_sub _ _
      have h2 : |-σ_side * Ω_rot * Real.exp (-t)| = |Ω_rot| * Real.exp (-t) := by
        rw [abs_mul, abs_mul, abs_neg, hσ_abs, one_mul, abs_of_pos (Real.exp_pos _)]
      linarith [hk, hK_le]
    have hsq_b : (twoSidedAxialDrift σ_side Ω_rot k t) ^ 2 ≤
        ((5 / 4 : ℝ) * |Ω_rot| * Real.exp (-t)) ^ 2 := by
      rw [← sq_abs (twoSidedAxialDrift σ_side Ω_rot k t)]
      nlinarith [abs_nonneg (twoSidedAxialDrift σ_side Ω_rot k t), habs_b]
    have hrhs_b : ((5 / 4 : ℝ) * |Ω_rot| * Real.exp (-t)) ^ 2 =
        (25 / 16 : ℝ) * Ω_rot ^ 2 * Real.exp (-2 * t) := by
      calc ((5 / 4 : ℝ) * |Ω_rot| * Real.exp (-t)) ^ 2
          = (25 / 16 : ℝ) * |Ω_rot| ^ 2 * (Real.exp (-t) * Real.exp (-t)) := by ring
        _ = (25 / 16 : ℝ) * Ω_rot ^ 2 * Real.exp (-2 * t) := by rw [sq_abs, hexp_2t]
    have hnonneg_e : 0 ≤ Ω_rot ^ 2 * Real.exp (-2 * t) := by positivity
    linarith

/-- Explicit rotational Carleman gain constant
`c_rot(Ω_rot) = (5 / 8) · 4^{-4/5} · (|Ω_rot| / (√2 π))^{2/5} > 0` uniform on both sides of `H`. -/
def singularWaveCarlemanRotConst (Ω_rot : ℝ) : ℝ :=
  (5 / 8 : ℝ) * (4 : ℝ) ^ (-(4 / 5 : ℝ)) *
    (|Ω_rot| / (Real.sqrt 2 * Real.pi)) ^ (2 / 5 : ℝ)

lemma singularWaveCarlemanRotConst_pos {Ω_rot : ℝ} (hΩ : Ω_rot ≠ 0) :
    0 < singularWaveCarlemanRotConst Ω_rot := by
  unfold singularWaveCarlemanRotConst
  have hΩabs : 0 < |Ω_rot| := abs_pos.mpr hΩ
  positivity

/-- Smooth `C²` zero-`S¹`-mean 3D collar test profile on `[a, b] × [-1, 1] × [0, 2π]`
(representing any frame component of `e^{-τ ψ(t)} χ(t) ((1 - Π) W)(t, y, φ)` on either side of
`H`). -/
structure C2ZeroMeanWaveProfile3D (a b : ℝ) where
  v : ℝ → ℝ → ℝ → ℝ
  vt : ℝ → ℝ → ℝ → ℝ
  vy : ℝ → ℝ → ℝ → ℝ
  vp : ℝ → ℝ → ℝ → ℝ
  vtt : ℝ → ℝ → ℝ → ℝ
  vty : ℝ → ℝ → ℝ → ℝ
  vtp : ℝ → ℝ → ℝ → ℝ
  vyy : ℝ → ℝ → ℝ → ℝ
  vyp : ℝ → ℝ → ℝ → ℝ
  vpp : ℝ → ℝ → ℝ → ℝ
  cont_v : Continuous fun p : ℝ × ℝ × ℝ => v p.1 p.2.1 p.2.2
  cont_vt : Continuous fun p : ℝ × ℝ × ℝ => vt p.1 p.2.1 p.2.2
  cont_vy : Continuous fun p : ℝ × ℝ × ℝ => vy p.1 p.2.1 p.2.2
  cont_vp : Continuous fun p : ℝ × ℝ × ℝ => vp p.1 p.2.1 p.2.2
  cont_vtt : Continuous fun p : ℝ × ℝ × ℝ => vtt p.1 p.2.1 p.2.2
  cont_vty : Continuous fun p : ℝ × ℝ × ℝ => vty p.1 p.2.1 p.2.2
  cont_vtp : Continuous fun p : ℝ × ℝ × ℝ => vtp p.1 p.2.1 p.2.2
  cont_vyy : Continuous fun p : ℝ × ℝ × ℝ => vyy p.1 p.2.1 p.2.2
  cont_vyp : Continuous fun p : ℝ × ℝ × ℝ => vyp p.1 p.2.1 p.2.2
  cont_vpp : Continuous fun p : ℝ × ℝ × ℝ => vpp p.1 p.2.1 p.2.2
  deriv_v_t : ∀ t y φ, HasDerivAt (fun z => v z y φ) (vt t y φ) t
  deriv_v_y : ∀ t y φ, HasDerivAt (fun z => v t z φ) (vy t y φ) y
  deriv_v_p : ∀ t y φ, HasDerivAt (fun z => v t y z) (vp t y φ) φ
  deriv_vt_t : ∀ t y φ, HasDerivAt (fun z => vt z y φ) (vtt t y φ) t
  deriv_vt_y : ∀ t y φ, HasDerivAt (fun z => vt t z φ) (vty t y φ) y
  deriv_vt_p : ∀ t y φ, HasDerivAt (fun z => vt t y z) (vtp t y φ) φ
  deriv_vy_t : ∀ t y φ, HasDerivAt (fun z => vy z y φ) (vty t y φ) t
  deriv_vy_y : ∀ t y φ, HasDerivAt (fun z => vy t z φ) (vyy t y φ) y
  deriv_vy_p : ∀ t y φ, HasDerivAt (fun z => vy t y z) (vyp t y φ) φ
  deriv_vp_t : ∀ t y φ, HasDerivAt (fun z => vp z y φ) (vtp t y φ) t
  deriv_vp_y : ∀ t y φ, HasDerivAt (fun z => vp t z φ) (vyp t y φ) y
  deriv_vp_p : ∀ t y φ, HasDerivAt (fun z => vp t y z) (vpp t y φ) φ
  bdry_a : ∀ y φ, v a y φ = 0 ∧ vt a y φ = 0 ∧ vy a y φ = 0 ∧ vp a y φ = 0
  bdry_b : ∀ y φ, v b y φ = 0 ∧ vt b y φ = 0 ∧ vy b y φ = 0 ∧ vp b y φ = 0
  per_v : ∀ t y, v t y (2 * Real.pi) = v t y 0
  per_vt : ∀ t y, vt t y (2 * Real.pi) = vt t y 0
  per_vy : ∀ t y, vy t y (2 * Real.pi) = vy t y 0
  per_vp : ∀ t y, vp t y (2 * Real.pi) = vp t y 0
  zero_mean : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1,
    ∫ φ in (0 : ℝ)..(2 * Real.pi), v t y φ = 0

/-- Gauge-covariant radial derivative `(D_t v)(t, y, φ) = ∂_t v + β(t) ∂_φ v` on a 3D collar
profile. -/
def collarWaveDt {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (σ_side Ω_rot k t y φ : ℝ) : ℝ :=
  P.vt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * P.vp t y φ

/-- Exact conjugated physical principal wave operator
`(e^{-τ ψ} (∂_t² + 2 β(t) ∂_t ∂_φ + ∂_y((1 - y²) ∂_y) + wp(y) ∂_φ²) e^{τ ψ} v)(t, y, φ)` on either
side `σ_side ∈ {-1, 1}` of `H`. -/
def conjugatedSingularWaveOp3D {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k τ t y φ : ℝ) : ℝ :=
  let q := carlemanWeightQ t
  let qp := carlemanWeightQp t
  let β := twoSidedAxialDrift σ_side Ω_rot k t
  P.vtt t y φ + 2 * τ * q * P.vt t y φ + (τ ^ 2 * q ^ 2 + τ * qp) * P.v t y φ +
    2 * β * (P.vtp t y φ + τ * q * P.vp t y φ) +
    (-2 * y * P.vy t y φ + (1 - y ^ 2) * P.vyy t y φ + wp y * P.vpp t y φ)

private lemma hda_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => f z + g z) (f' + g') x := hf.add hg

private lemma hda_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => f z - g z) (f' - g') x := hf.sub hg

private lemma hda_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun z => f z * g z) (f' * g x + f x * g') x := hf.mul hg

private lemma hda_cmul {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z => c * f z) (c * f') x := hf.const_mul c

private lemma hda_mulc {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun z => f z * c) (f' * c) x := hf.mul_const c

private lemma hda_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z => (f z) ^ 2) (2 * f x * f') x := by
  have hfn : (fun z => (f z) ^ 2) = fun z => f z * f z := by ext z; ring
  rw [hfn]
  convert hf.mul hf using 1
  ring

private lemma hda_cu {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z => (f z) ^ 3) (3 * (f x) ^ 2 * f') x := by
  have hfn : (fun z => (f z) ^ 3) = fun z => (f z) ^ 2 * f z := by ext z; ring
  rw [hfn]
  convert (hda_sq hf).mul hf using 1
  ring

private def collarWaveS {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k τ t y φ : ℝ) : ℝ :=
  P.vtt t y φ + 2 * twoSidedAxialDrift σ_side Ω_rot k t * P.vtp t y φ +
    twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ +
    τ ^ 2 * (carlemanWeightQ t) ^ 2 * P.v t y φ +
    (-2 * y * P.vy t y φ + (1 - y ^ 2) * P.vyy t y φ + wp y * P.vpp t y φ)

private def collarWaveA {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (σ_side Ω_rot k τ t y φ : ℝ) : ℝ :=
  2 * τ * carlemanWeightQ t * collarWaveDt P σ_side Ω_rot k t y φ +
    τ * carlemanWeightQp t * P.v t y φ

private def collarWaveFt {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k C_ang τ t y φ : ℝ) : ℝ :=
  let β := twoSidedAxialDrift σ_side Ω_rot k t
  let Dt := collarWaveDt P σ_side Ω_rot k t y φ
  2 * τ * carlemanWeightQ t * Dt ^ 2 +
  2 * τ * carlemanWeightQp t * P.v t y φ * Dt -
  τ * carlemanWeightQpp t * (P.v t y φ) ^ 2 +
  2 * τ ^ 3 * (carlemanWeightQ t) ^ 3 * (P.v t y φ) ^ 2 +
  (2 * τ * carlemanWeightQ t * β ^ 2 - 2 * τ * carlemanWeightQ t * wp y) * (P.vp t y φ) ^ 2 -
  2 * τ * carlemanWeightQ t * (1 - y ^ 2) * (P.vy t y φ) ^ 2 -
  C_ang * (P.v t y φ * Dt)

private def collarWaveFy {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (σ_side Ω_rot k C_ang τ t y φ : ℝ) : ℝ :=
  2 * (1 - y ^ 2) * P.vy t y φ * collarWaveA P σ_side Ω_rot k τ t y φ -
  C_ang * ((1 - y ^ 2) * P.v t y φ * P.vy t y φ)

private def collarWaveFp {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k C_ang τ t y φ : ℝ) : ℝ :=
  let β := twoSidedAxialDrift σ_side Ω_rot k t
  let Dt := collarWaveDt P σ_side Ω_rot k t y φ
  2 * τ * carlemanWeightQ t * β * Dt ^ 2 +
  2 * τ * carlemanWeightQp t * β * P.v t y φ * Dt -
  τ * carlemanWeightQpp t * β * (P.v t y φ) ^ 2 +
  2 * τ ^ 3 * (carlemanWeightQ t) ^ 3 * β * (P.v t y φ) ^ 2 +
  (-4 * τ * carlemanWeightQ t * β ^ 2 + 4 * τ * carlemanWeightQ t * wp y) *
    P.vp t y φ * P.vt t y φ +
  (-2 * τ * carlemanWeightQ t * β ^ 3 + 2 * τ * carlemanWeightQ t * wp y * β) *
    (P.vp t y φ) ^ 2 +
  (-2 * τ * carlemanWeightQp t * β ^ 2 + 2 * τ * carlemanWeightQp t * wp y) *
    P.vp t y φ * P.v t y φ -
  2 * τ * carlemanWeightQ t * β * (1 - y ^ 2) * (P.vy t y φ) ^ 2 -
  C_ang * (β * P.v t y φ * Dt + (wp y - β ^ 2) * P.v t y φ * P.vp t y φ)

private def collarWaveDFt {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k C_ang τ t y φ : ℝ) : ℝ :=
  let q := carlemanWeightQ t; let qp := carlemanWeightQp t
  let qpp := carlemanWeightQpp t; let qppp := carlemanWeightQppp t
  let β := twoSidedAxialDrift σ_side Ω_rot k t
  let βp := twoSidedAxialDriftDeriv σ_side Ω_rot t
  let Dt := collarWaveDt P σ_side Ω_rot k t y φ
  let Dtt := P.vtt t y φ + βp * P.vp t y φ + β * P.vtp t y φ
  (2 * τ * qp * Dt ^ 2 + 4 * τ * q * Dt * Dtt) +
  (2 * τ * qpp * P.v t y φ * Dt + 2 * τ * qp * P.vt t y φ * Dt +
   2 * τ * qp * P.v t y φ * Dtt) -
  (τ * qppp * (P.v t y φ) ^ 2 + 2 * τ * qpp * P.v t y φ * P.vt t y φ) +
  (6 * τ ^ 3 * q ^ 2 * qp * (P.v t y φ) ^ 2 +
   4 * τ ^ 3 * q ^ 3 * P.v t y φ * P.vt t y φ) +
  ((2 * τ * qp * β ^ 2 + 4 * τ * q * β * βp - 2 * τ * qp * wp y) * (P.vp t y φ) ^ 2 +
   2 * (2 * τ * q * β ^ 2 - 2 * τ * q * wp y) * P.vp t y φ * P.vtp t y φ) -
  (2 * τ * qp * (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
   4 * τ * q * (1 - y ^ 2) * P.vy t y φ * P.vty t y φ) -
  C_ang * (P.vt t y φ * Dt + P.v t y φ * Dtt)

private def collarWaveDFy {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (σ_side Ω_rot k C_ang τ t y φ : ℝ) : ℝ :=
  let β := twoSidedAxialDrift σ_side Ω_rot k t
  let A_op := collarWaveA P σ_side Ω_rot k τ t y φ
  let Ay := 2 * τ * carlemanWeightQ t * (P.vty t y φ + β * P.vyp t y φ) +
    τ * carlemanWeightQp t * P.vy t y φ
  (-4 * y * P.vy t y φ * A_op + 2 * (1 - y ^ 2) * P.vyy t y φ * A_op +
   2 * (1 - y ^ 2) * P.vy t y φ * Ay) -
  C_ang * (-2 * y * P.v t y φ * P.vy t y φ + (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
    (1 - y ^ 2) * P.v t y φ * P.vyy t y φ)

private def collarWaveDFp {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k C_ang τ t y φ : ℝ) : ℝ :=
  let q := carlemanWeightQ t; let qp := carlemanWeightQp t; let qpp := carlemanWeightQpp t
  let β := twoSidedAxialDrift σ_side Ω_rot k t
  let Dt := collarWaveDt P σ_side Ω_rot k t y φ
  let Dtp := P.vtp t y φ + β * P.vpp t y φ
  4 * τ * q * β * Dt * Dtp +
  (2 * τ * qp * β * P.vp t y φ * Dt + 2 * τ * qp * β * P.v t y φ * Dtp) -
  2 * τ * qpp * β * P.v t y φ * P.vp t y φ +
  4 * τ ^ 3 * q ^ 3 * β * P.v t y φ * P.vp t y φ +
  (-4 * τ * q * β ^ 2 + 4 * τ * q * wp y) *
    (P.vpp t y φ * P.vt t y φ + P.vp t y φ * P.vtp t y φ) +
  2 * (-2 * τ * q * β ^ 3 + 2 * τ * q * wp y * β) * P.vp t y φ * P.vpp t y φ +
  (-2 * τ * qp * β ^ 2 + 2 * τ * qp * wp y) *
    (P.vpp t y φ * P.v t y φ + (P.vp t y φ) ^ 2) -
  4 * τ * q * β * (1 - y ^ 2) * P.vy t y φ * P.vyp t y φ -
  C_ang * (β * P.vp t y φ * Dt + β * P.v t y φ * Dtp +
    (wp y - β ^ 2) * ((P.vp t y φ) ^ 2 + P.v t y φ * P.vpp t y φ))

private def collarWaveDiv3 {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k C_ang τ t y φ : ℝ) : ℝ :=
  collarWaveDFt P wp σ_side Ω_rot k C_ang τ t y φ +
  collarWaveDFy P σ_side Ω_rot k C_ang τ t y φ +
  collarWaveDFp P wp σ_side Ω_rot k C_ang τ t y φ

private def collarWaveEpt {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k C_pert C_ang τ t y φ : ℝ) : ℝ :=
  ((1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
    ((C_ang + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
      (C_ang ^ 2 / 2 + 4 * C_pert))) * (P.v t y φ) ^ 2 +
  (1 / 2 : ℝ) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
  ((τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
   (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
   (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
   wp y * (P.vp t y φ) ^ 2)

private lemma singular_wave_alg_div_identity {a b : ℝ} (P : C2ZeroMeanWaveProfile3D a b)
    (wp : ℝ → ℝ) (σ_side Ω_rot k C_ang τ t y φ : ℝ) :
    (collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ) ^ 2 -
      collarWaveDiv3 P wp σ_side Ω_rot k C_ang τ t y φ =
      (1 / 2 : ℝ) * (collarWaveS P wp σ_side Ω_rot k τ t y φ) ^ 2 +
      (1 / 2 : ℝ) * (collarWaveS P wp σ_side Ω_rot k τ t y φ + C_ang * P.v t y φ) ^ 2 +
      (collarWaveA P σ_side Ω_rot k τ t y φ) ^ 2 +
      (-4 * τ * carlemanWeightQp t * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 -
       4 * τ ^ 3 * (carlemanWeightQ t) ^ 2 * carlemanWeightQp t * (P.v t y φ) ^ 2 +
       τ * carlemanWeightQppp t * (P.v t y φ) ^ 2 -
       4 * τ * carlemanWeightQ t * twoSidedAxialDrift σ_side Ω_rot k t *
         twoSidedAxialDriftDeriv σ_side Ω_rot t * (P.vp t y φ) ^ 2) +
      C_ang * ((collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
        (1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2 -
        (twoSidedAxialDrift σ_side Ω_rot k t) ^ 2 * (P.vp t y φ) ^ 2 -
        τ ^ 2 * (carlemanWeightQ t) ^ 2 * (P.v t y φ) ^ 2) -
      (C_ang ^ 2 / 2) * (P.v t y φ) ^ 2 := by
  dsimp only [collarWaveDiv3, collarWaveS, collarWaveA, collarWaveDFt, collarWaveDFy,
    collarWaveDFp, collarWaveDt]
  ring

private lemma c3_add {f g : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p + g p) := hf.add hg

private lemma c3_sub {f g : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p - g p) := hf.sub hg

private lemma c3_mul {f g : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p * g p) := hf.mul hg

private lemma c3_cmul (c : ℝ) {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun p => c * f p) := continuous_const.mul hf

private lemma c3_mulc {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Continuous (fun p => f p * c) := hf.mul continuous_const

private lemma c3_pow {f : ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (fun p => (f p) ^ n) := hf.pow n

private lemma singular_wave_flux_cont_and_div_zero {a b : ℝ}
    (P : C2ZeroMeanWaveProfile3D a b) {wp : ℝ → ℝ}
    (hwp_cont : Continuous wp) (σ_side Ω_rot k C_ang τ : ℝ) :
    (Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDiv3 P wp σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2) ∧
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      collarWaveDiv3 P wp σ_side Ω_rot k C_ang τ t y φ) = 0 := by
  have hq_c : Continuous fun p : ℝ × ℝ × ℝ => carlemanWeightQ p.1 :=
    (by unfold carlemanWeightQ; fun_prop : Continuous carlemanWeightQ).comp continuous_fst
  have hqp_c : Continuous fun p : ℝ × ℝ × ℝ => carlemanWeightQp p.1 :=
    (by unfold carlemanWeightQp; fun_prop : Continuous carlemanWeightQp).comp continuous_fst
  have hqpp_c : Continuous fun p : ℝ × ℝ × ℝ => carlemanWeightQpp p.1 :=
    (by unfold carlemanWeightQpp; fun_prop : Continuous carlemanWeightQpp).comp continuous_fst
  have hqppp_c : Continuous fun p : ℝ × ℝ × ℝ => carlemanWeightQppp p.1 :=
    (by unfold carlemanWeightQppp; fun_prop : Continuous carlemanWeightQppp).comp continuous_fst
  have hβ_c : Continuous fun p : ℝ × ℝ × ℝ => twoSidedAxialDrift σ_side Ω_rot k p.1 :=
    (by unfold twoSidedAxialDrift; fun_prop :
      Continuous (twoSidedAxialDrift σ_side Ω_rot k)).comp continuous_fst
  have hβp_c : Continuous fun p : ℝ × ℝ × ℝ => twoSidedAxialDriftDeriv σ_side Ω_rot p.1 :=
    (by unfold twoSidedAxialDriftDeriv; fun_prop :
      Continuous (twoSidedAxialDriftDeriv σ_side Ω_rot)).comp continuous_fst
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hwy_c : Continuous fun p : ℝ × ℝ × ℝ => 1 - p.2.1 ^ 2 :=
    c3_sub continuous_const (c3_pow cy3 2)
  have hwp_c : Continuous fun p : ℝ × ℝ × ℝ => wp p.2.1 := hwp_cont.comp cy3
  have hDt_c : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDt P σ_side Ω_rot k p.1 p.2.1 p.2.2 :=
    c3_add P.cont_vt (c3_mul hβ_c P.cont_vp)
  have hA_c : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveA P σ_side Ω_rot k τ p.1 p.2.1 p.2.2 :=
    c3_add (c3_mul (c3_cmul (2 * τ) hq_c) hDt_c) (c3_mul (c3_cmul τ hqp_c) P.cont_v)
  have hFt_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveFt P wp σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2 := by
    dsimp only [collarWaveFt]
    have h1 := c3_add (c3_mul (c3_cmul (2 * τ) hq_c) (c3_pow hDt_c 2))
      (c3_mul (c3_mul (c3_cmul (2 * τ) hqp_c) P.cont_v) hDt_c)
    have h2 := c3_mul (c3_cmul τ hqpp_c) (c3_pow P.cont_v 2)
    have h3 := c3_mul (c3_cmul (2 * τ ^ 3) (c3_pow hq_c 3)) (c3_pow P.cont_v 2)
    have h4 := c3_mul (c3_sub (c3_mul (c3_cmul (2 * τ) hq_c) (c3_pow hβ_c 2))
      (c3_mul (c3_cmul (2 * τ) hq_c) hwp_c)) (c3_pow P.cont_vp 2)
    have h5 := c3_mul (c3_mul (c3_cmul (2 * τ) hq_c) hwy_c) (c3_pow P.cont_vy 2)
    have h6 := c3_cmul C_ang (c3_mul P.cont_v hDt_c)
    exact c3_sub (c3_sub (c3_add (c3_add (c3_sub h1 h2) h3) h4) h5) h6
  have hFy_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveFy P σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2 :=
    c3_sub (c3_mul (c3_mul (c3_cmul 2 hwy_c) P.cont_vy) hA_c)
      (c3_cmul C_ang (c3_mul (c3_mul hwy_c P.cont_v) P.cont_vy))
  have hdFt_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDFt P wp σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2 := by
    dsimp only [collarWaveDFt]
    have hDtt_c := c3_add (c3_add P.cont_vtt (c3_mul hβp_c P.cont_vp)) (c3_mul hβ_c P.cont_vtp)
    have t1 := c3_add (c3_mul (c3_cmul (2 * τ) hqp_c) (c3_pow hDt_c 2))
      (c3_mul (c3_mul (c3_cmul (4 * τ) hq_c) hDt_c) hDtt_c)
    have t2 := c3_add (c3_add (c3_mul (c3_mul (c3_cmul (2 * τ) hqpp_c) P.cont_v) hDt_c)
      (c3_mul (c3_mul (c3_cmul (2 * τ) hqp_c) P.cont_vt) hDt_c))
      (c3_mul (c3_mul (c3_cmul (2 * τ) hqp_c) P.cont_v) hDtt_c)
    have t3 := c3_add (c3_mul (c3_cmul τ hqppp_c) (c3_pow P.cont_v 2))
      (c3_mul (c3_mul (c3_cmul (2 * τ) hqpp_c) P.cont_v) P.cont_vt)
    have t4 := c3_add (c3_mul (c3_mul (c3_cmul (6 * τ ^ 3) (c3_pow hq_c 2)) hqp_c) (c3_pow P.cont_v 2))
      (c3_mul (c3_mul (c3_cmul (4 * τ ^ 3) (c3_pow hq_c 3)) P.cont_v) P.cont_vt)
    have cb1 := c3_sub (c3_add (c3_mul (c3_cmul (2 * τ) hqp_c) (c3_pow hβ_c 2))
      (c3_mul (c3_mul (c3_cmul (4 * τ) hq_c) hβ_c) hβp_c))
      (c3_mul (c3_cmul (2 * τ) hqp_c) hwp_c)
    have cb2 := c3_sub (c3_mul (c3_cmul (2 * τ) hq_c) (c3_pow hβ_c 2))
      (c3_mul (c3_cmul (2 * τ) hq_c) hwp_c)
    have t5 := c3_add (c3_mul cb1 (c3_pow P.cont_vp 2))
      (c3_mul (c3_mul (c3_cmul 2 cb2) P.cont_vp) P.cont_vtp)
    have t6 := c3_add (c3_mul (c3_mul (c3_cmul (2 * τ) hqp_c) hwy_c) (c3_pow P.cont_vy 2))
      (c3_mul (c3_mul (c3_mul (c3_cmul (4 * τ) hq_c) hwy_c) P.cont_vy) P.cont_vty)
    have t7 := c3_cmul C_ang (c3_add (c3_mul P.cont_vt hDt_c) (c3_mul P.cont_v hDtt_c))
    exact c3_sub (c3_sub (c3_add (c3_add (c3_sub (c3_add t1 t2) t3) t4) t5) t6) t7
  have hdFy_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDFy P σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2 := by
    dsimp only [collarWaveDFy]
    have hAy_c := c3_add (c3_mul (c3_cmul (2 * τ) hq_c) (c3_add P.cont_vty (c3_mul hβ_c P.cont_vyp)))
      (c3_mul (c3_cmul τ hqp_c) P.cont_vy)
    have u1 := c3_add (c3_add (c3_mul (c3_mul (c3_cmul (-4) cy3) P.cont_vy) hA_c)
      (c3_mul (c3_mul (c3_cmul 2 hwy_c) P.cont_vyy) hA_c))
      (c3_mul (c3_mul (c3_cmul 2 hwy_c) P.cont_vy) hAy_c)
    have u2 := c3_cmul C_ang (c3_add (c3_add (c3_mul (c3_mul (c3_cmul (-2) cy3) P.cont_v) P.cont_vy)
      (c3_mul hwy_c (c3_pow P.cont_vy 2)))
      (c3_mul (c3_mul hwy_c P.cont_v) P.cont_vyy))
    exact c3_sub u1 u2
  have hdFp_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDFp P wp σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2 := by
    dsimp only [collarWaveDFp]
    have hDtp_c := c3_add P.cont_vtp (c3_mul hβ_c P.cont_vpp)
    have w1 := c3_mul (c3_mul (c3_mul (c3_cmul (4 * τ) hq_c) hβ_c) hDt_c) hDtp_c
    have w2 := c3_add (c3_mul (c3_mul (c3_mul (c3_cmul (2 * τ) hqp_c) hβ_c) P.cont_vp) hDt_c)
      (c3_mul (c3_mul (c3_mul (c3_cmul (2 * τ) hqp_c) hβ_c) P.cont_v) hDtp_c)
    have w3 := c3_mul (c3_mul (c3_mul (c3_cmul (2 * τ) hqpp_c) hβ_c) P.cont_v) P.cont_vp
    have w4 := c3_mul (c3_mul (c3_mul (c3_cmul (4 * τ ^ 3) (c3_pow hq_c 3)) hβ_c) P.cont_v) P.cont_vp
    have c4 := c3_add (c3_mul (c3_cmul (-4 * τ) hq_c) (c3_pow hβ_c 2))
      (c3_mul (c3_cmul (4 * τ) hq_c) hwp_c)
    have w5 := c3_mul c4 (c3_add (c3_mul P.cont_vpp P.cont_vt) (c3_mul P.cont_vp P.cont_vtp))
    have c6 := c3_add (c3_mul (c3_cmul (-2 * τ) hq_c) (c3_pow hβ_c 3))
      (c3_mul (c3_mul (c3_cmul (2 * τ) hq_c) hwp_c) hβ_c)
    have w6 := c3_mul (c3_mul (c3_cmul 2 c6) P.cont_vp) P.cont_vpp
    have c7 := c3_add (c3_mul (c3_cmul (-2 * τ) hqp_c) (c3_pow hβ_c 2))
      (c3_mul (c3_cmul (2 * τ) hqp_c) hwp_c)
    have w7 := c3_mul c7 (c3_add (c3_mul P.cont_vpp P.cont_v) (c3_pow P.cont_vp 2))
    have w8 := c3_mul (c3_mul (c3_mul (c3_mul (c3_cmul (4 * τ) hq_c) hβ_c) hwy_c) P.cont_vy) P.cont_vyp
    have w9 := c3_cmul C_ang (c3_add (c3_add (c3_mul (c3_mul hβ_c P.cont_vp) hDt_c)
      (c3_mul (c3_mul hβ_c P.cont_v) hDtp_c))
      (c3_mul (c3_sub hwp_c (c3_pow hβ_c 2)) (c3_add (c3_pow P.cont_vp 2) (c3_mul P.cont_v P.cont_vpp))))
    exact c3_sub (c3_sub (c3_add (c3_add (c3_add (c3_add (c3_sub (c3_add w1 w2) w3) w4) w5) w6) w7) w8) w9
  have hFt_deriv : ∀ t y φ : ℝ,
      HasDerivAt (fun z => collarWaveFt P wp σ_side Ω_rot k C_ang τ z y φ)
        (collarWaveDFt P wp σ_side Ω_rot k C_ang τ t y φ) t := by
    intro t y φ
    have hq := hasDerivAt_carlemanWeightQ t
    have hqp := hasDerivAt_carlemanWeightQp t
    have hqpp := hasDerivAt_carlemanWeightQpp t
    have hβ := hasDerivAt_twoSidedAxialDrift σ_side Ω_rot k t
    have hv := P.deriv_v_t t y φ
    have hvt := P.deriv_vt_t t y φ
    have hvy := P.deriv_vy_t t y φ
    have hvp := P.deriv_vp_t t y φ
    have hDt : HasDerivAt (fun z => collarWaveDt P σ_side Ω_rot k z y φ)
        (P.vtt t y φ + twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ +
          twoSidedAxialDrift σ_side Ω_rot k t * P.vtp t y φ) t := by
      dsimp [collarWaveDt]
      convert hda_add hvt (hda_mul hβ hvp) using 1
      ring
    dsimp [collarWaveFt, collarWaveDFt]
    have d1 := hda_add (hda_mul (hda_cmul (2 * τ) hq) (hda_sq hDt))
      (hda_mul (hda_mul (hda_cmul (2 * τ) hqp) hv) hDt)
    have d2 := hda_mul (hda_cmul τ hqpp) (hda_sq hv)
    have d3 := hda_mul (hda_cmul (2 * τ ^ 3) (hda_cu hq)) (hda_sq hv)
    have d4 := hda_mul (hda_sub (hda_mul (hda_cmul (2 * τ) hq) (hda_sq hβ))
      (hda_mulc (hda_cmul (2 * τ) hq) (wp y))) (hda_sq hvp)
    have d5 := hda_mul (hda_mulc (hda_cmul (2 * τ) hq) (1 - y ^ 2)) (hda_sq hvy)
    have d6 := hda_cmul C_ang (hda_mul hv hDt)
    convert hda_sub (hda_sub (hda_add (hda_add (hda_sub d1 d2) d3) d4) d5) d6 using 1
    ring
  have hFy_deriv : ∀ t y φ : ℝ,
      HasDerivAt (fun z => collarWaveFy P σ_side Ω_rot k C_ang τ t z φ)
        (collarWaveDFy P σ_side Ω_rot k C_ang τ t y φ) y := by
    intro t y φ
    have hv := P.deriv_v_y t y φ
    have hvt := P.deriv_vt_y t y φ
    have hvy := P.deriv_vy_y t y φ
    have hvp := P.deriv_vp_y t y φ
    have hid : HasDerivAt (fun z : ℝ => z) 1 y := hasDerivAt_id y
    have hwy : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
      convert hda_sub (hasDerivAt_const y (1 : ℝ)) (hda_sq hid) using 1
      ring
    have hA : HasDerivAt (fun z => collarWaveA P σ_side Ω_rot k τ t z φ)
        (2 * τ * carlemanWeightQ t *
          (P.vty t y φ + twoSidedAxialDrift σ_side Ω_rot k t * P.vyp t y φ) +
          τ * carlemanWeightQp t * P.vy t y φ) y := by
      dsimp [collarWaveA, collarWaveDt]
      convert hda_add
        (hda_cmul (2 * τ * carlemanWeightQ t)
          (hda_add hvt (hda_cmul (twoSidedAxialDrift σ_side Ω_rot k t) hvp)))
        (hda_cmul (τ * carlemanWeightQp t) hv) using 1
    dsimp [collarWaveFy, collarWaveDFy]
    have d1 := hda_mul (hda_mul (hda_cmul 2 hwy) hvy) hA
    have d2 := hda_cmul C_ang (hda_mul (hda_mul hwy hv) hvy)
    convert hda_sub d1 d2 using 1
    ring
  have hFp_deriv : ∀ t y φ : ℝ,
      HasDerivAt (fun z => collarWaveFp P wp σ_side Ω_rot k C_ang τ t y z)
        (collarWaveDFp P wp σ_side Ω_rot k C_ang τ t y φ) φ := by
    intro t y φ
    have hv := P.deriv_v_p t y φ
    have hvt := P.deriv_vt_p t y φ
    have hvy := P.deriv_vy_p t y φ
    have hvp := P.deriv_vp_p t y φ
    let β := twoSidedAxialDrift σ_side Ω_rot k t
    have hDt : HasDerivAt (fun z => collarWaveDt P σ_side Ω_rot k t y z)
        (P.vtp t y φ + β * P.vpp t y φ) φ := by
      dsimp [collarWaveDt, β]
      exact hda_add hvt (hda_cmul β hvp)
    dsimp [collarWaveFp, collarWaveDFp]
    have d1 := hda_cmul (2 * τ * carlemanWeightQ t * β) (hda_sq hDt)
    have d2 := hda_mul (hda_cmul (2 * τ * carlemanWeightQp t * β) hv) hDt
    have d3 := hda_cmul (τ * carlemanWeightQpp t * β) (hda_sq hv)
    have d4 := hda_cmul (2 * τ ^ 3 * (carlemanWeightQ t) ^ 3 * β) (hda_sq hv)
    have d5 := hda_mul
      (hda_cmul (-4 * τ * carlemanWeightQ t * β ^ 2 + 4 * τ * carlemanWeightQ t * wp y) hvp) hvt
    have d6 := hda_cmul
      (-2 * τ * carlemanWeightQ t * β ^ 3 + 2 * τ * carlemanWeightQ t * wp y * β) (hda_sq hvp)
    have d7 := hda_mul
      (hda_cmul (-2 * τ * carlemanWeightQp t * β ^ 2 + 2 * τ * carlemanWeightQp t * wp y) hvp) hv
    have d8 := hda_cmul (2 * τ * carlemanWeightQ t * β * (1 - y ^ 2)) (hda_sq hvy)
    have d9 := hda_cmul C_ang
      (hda_add (hda_mul (hda_cmul β hv) hDt) (hda_mul (hda_cmul (wp y - β ^ 2) hv) hvp))
    convert hda_sub (hda_sub (hda_add (hda_add (hda_add (hda_add (hda_sub (hda_add d1 d2) d3) d4) d5) d6) d7) d8) d9 using 1
    dsimp [β]
    ring
  have hFt_bdry : ∀ y φ : ℝ,
      collarWaveFt P wp σ_side Ω_rot k C_ang τ a y φ = 0 ∧
      collarWaveFt P wp σ_side Ω_rot k C_ang τ b y φ = 0 := by
    intro y φ
    rcases P.bdry_a y φ with ⟨va, vta, vya, vpa⟩
    rcases P.bdry_b y φ with ⟨vb, vtb, vyb, vpb⟩
    refine ⟨?_, ?_⟩ <;> dsimp [collarWaveFt, collarWaveDt]
    · rw [va, vta, vya, vpa]; ring
    · rw [vb, vtb, vyb, vpb]; ring
  have hFy_bdry : ∀ t φ : ℝ,
      collarWaveFy P σ_side Ω_rot k C_ang τ t (-1) φ = 0 ∧
      collarWaveFy P σ_side Ω_rot k C_ang τ t 1 φ = 0 := by
    intro t φ
    refine ⟨?_, ?_⟩ <;> dsimp [collarWaveFy] <;> ring
  have hFp_per : ∀ t y : ℝ,
      collarWaveFp P wp σ_side Ω_rot k C_ang τ t y (2 * Real.pi) =
      collarWaveFp P wp σ_side Ω_rot k C_ang τ t y 0 := by
    intro t y
    dsimp [collarWaveFp, collarWaveDt]
    rw [P.per_v t y, P.per_vt t y, P.per_vy t y, P.per_vp t y]
  refine ⟨c3_add (c3_add hdFt_cont hdFy_cont) hdFp_cont, ?_⟩
  exact triple_integral_divergence_eq_zero hFt_cont hFy_cont hdFt_cont hdFy_cont hdFp_cont
    hFt_deriv hFy_deriv hFp_deriv hFt_bdry hFy_bdry hFp_per

private lemma singular_wave_pointwise_carleman_lower_bound {a b : ℝ}
    (P : C2ZeroMeanWaveProfile3D a b)
    {wp : ℝ → ℝ} {L_op R_1 : ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert τ t y φ : ℝ}
    (hb0 : b ≤ 0) (hσ : σ_side ^ 2 = 1)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀) (hCp : 0 ≤ C_pert)
    (hwp_nonneg : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ)
    (ht : t ∈ Icc a b) (hy : y ∈ Icc (-1 : ℝ) 1)
    (h_op_pt : |conjugatedSingularWaveOp3D P wp σ_side Ω_rot k τ t y φ| ≤
      |L_op t y φ| + |R_1 t y φ|)
    (h_R1_pt : (R_1 t y φ) ^ 2 ≤ C_pert *
      ((collarWaveDt P σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * P.v t y φ) ^ 2 +
       Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
       (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
       wp y * (P.vp t y φ) ^ 2 +
       (P.v t y φ) ^ 2)) :
    collarWaveEpt P wp σ_side Ω_rot k C_pert (8 * C_pert + 2) τ t y φ ≤
      4 * (L_op t y φ) ^ 2 -
        collarWaveDiv3 P wp σ_side Ω_rot k (8 * C_pert + 2) τ t y φ := by
  have hτ_pos : 0 < τ := by linarith
  have ht0 : t ≤ 0 := le_trans ht.2 hb0
  have ht_small : Real.exp t ≤ |Ω_rot| / (4 * K₀) :=
    le_trans (Real.exp_le_exp.mpr ht.2) hb_small
  have hq_half : (1 / 2 : ℝ) ≤ carlemanWeightQ t := carlemanWeightQ_ge_half ht0
  have hq_one : carlemanWeightQ t ≤ 1 := carlemanWeightQ_le_one t
  have hexp_half_le : Real.exp (t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_half_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hwy_nonneg : 0 ≤ 1 - y ^ 2 := by
    have h1 : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
    rw [h1]
    exact mul_nonneg (by linarith only [hy.2]) (by linarith only [hy.1])
  have hwp_y : 0 ≤ wp y := hwp_nonneg y hy
  have hdrift := twoSidedAxialDrift_carleman_bounds hσ hK₀ hk hτ_pos ht0 ht_small
  have hop_eq :
      collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ =
        conjugatedSingularWaveOp3D P wp σ_side Ω_rot k τ t y φ +
          twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ := by
    dsimp [collarWaveS, collarWaveA, collarWaveDt, conjugatedSingularWaveOp3D]
    ring
  have habs_SA :
      |collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ| ≤
        |L_op t y φ| + |R_1 t y φ| + |twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ| := by
    rw [hop_eq]
    have h1 := abs_add_le (conjugatedSingularWaveOp3D P wp σ_side Ω_rot k τ t y φ)
      (twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ)
    linarith
  have hβp_sq :
      (twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ) ^ 2 =
        Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 := by
    unfold twoSidedAxialDriftDeriv
    have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
      rw [← Real.exp_add]; ring_nf
    calc (σ_side * Ω_rot * Real.exp (-t) * P.vp t y φ) ^ 2
        = σ_side ^ 2 * Ω_rot ^ 2 * (Real.exp (-t) * Real.exp (-t)) * (P.vp t y φ) ^ 2 := by ring
      _ = Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 := by rw [hσ, hexp2]; ring
  have hSA_ub :
      (collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ) ^ 2 ≤
        4 * (L_op t y φ) ^ 2 + 4 * (R_1 t y φ) ^ 2 +
          2 * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) := by
    have h1 :
        (collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ) ^ 2 ≤
          (|L_op t y φ| + |R_1 t y φ| +
            |twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ|) ^ 2 := by
      rw [← sq_abs (collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ)]
      have hnn := abs_nonneg (collarWaveS P wp σ_side Ω_rot k τ t y φ +
        collarWaveA P σ_side Ω_rot k τ t y φ)
      have hdiff :
          (|L_op t y φ| + |R_1 t y φ| +
            |twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ|) ^ 2 -
          |collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ| ^ 2 =
          (|L_op t y φ| + |R_1 t y φ| +
            |twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ| -
            |collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ|) *
          (|L_op t y φ| + |R_1 t y φ| +
            |twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ| +
            |collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ|) := by ring
      have hprod := mul_nonneg (sub_nonneg.mpr habs_SA)
        (by linarith only [hnn, habs_SA] :
          0 ≤ |L_op t y φ| + |R_1 t y φ| +
            |twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ| +
            |collarWaveS P wp σ_side Ω_rot k τ t y φ + collarWaveA P σ_side Ω_rot k τ t y φ|)
      linarith only [hdiff, hprod]
    have h3sq : ∀ x₁ x₂ x₃ : ℝ, (x₁ + x₂ + x₃) ^ 2 ≤ 4 * x₁ ^ 2 + 4 * x₂ ^ 2 + 2 * x₃ ^ 2 := by
      intro x₁ x₂ x₃
      have hpos : 0 ≤ (x₁ - x₂) ^ 2 + 2 * (x₁ - x₃ / 2) ^ 2 + 2 * (x₂ - x₃ / 2) ^ 2 := by
        positivity
      linarith only [hpos]
    have h2 := h3sq |L_op t y φ| |R_1 t y φ|
      |twoSidedAxialDriftDeriv σ_side Ω_rot t * P.vp t y φ|
    rw [sq_abs, sq_abs, sq_abs, hβp_sq] at h2
    linarith only [h1, h2]
  have hq2_le : (carlemanWeightQ t) ^ 2 ≤ 1 := by
    have h1 : 1 - (carlemanWeightQ t) ^ 2 = (1 - carlemanWeightQ t) * (1 + carlemanWeightQ t) := by ring
    have hprod := mul_nonneg
      (by linarith only [hq_one] : 0 ≤ 1 - carlemanWeightQ t)
      (by linarith only [hq_half] : 0 ≤ 1 + carlemanWeightQ t)
    linarith only [h1, hprod]
  have hq2_ge : (1 / 4 : ℝ) ≤ (carlemanWeightQ t) ^ 2 := by
    have h1 : (carlemanWeightQ t) ^ 2 - (1 / 4 : ℝ) =
        (carlemanWeightQ t - 1 / 2) * (carlemanWeightQ t + 1 / 2) := by ring
    have hprod := mul_nonneg
      (by linarith only [hq_half] : 0 ≤ carlemanWeightQ t - 1 / 2)
      (by linarith only [hq_half] : 0 ≤ carlemanWeightQ t + 1 / 2)
    linarith only [h1, hprod]
  have hR1_ub : 4 * (R_1 t y φ) ^ 2 ≤
      8 * C_pert * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
      8 * C_pert * τ ^ 2 * (P.v t y φ) ^ 2 +
      4 * C_pert * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) +
      4 * C_pert * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) +
      4 * C_pert * (P.v t y φ) ^ 2 := by
    have hdt_q :
        (collarWaveDt P σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * P.v t y φ) ^ 2 ≤
          2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 + 2 * (τ ^ 2 * (P.v t y φ) ^ 2) := by
      have hcs :
          (collarWaveDt P σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * P.v t y φ) ^ 2 ≤
            2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
              2 * (τ * carlemanWeightQ t * P.v t y φ) ^ 2 := by
        have hsq := sq_nonneg (collarWaveDt P σ_side Ω_rot k t y φ -
          τ * carlemanWeightQ t * P.v t y φ)
        linarith
      have hqv : (τ * carlemanWeightQ t * P.v t y φ) ^ 2 ≤ τ ^ 2 * (P.v t y φ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hq2_le
          (by positivity : 0 ≤ τ ^ 2 * (P.v t y φ) ^ 2)
        have hrw : (τ * carlemanWeightQ t * P.v t y φ) ^ 2 =
            τ ^ 2 * (P.v t y φ) ^ 2 * (carlemanWeightQ t) ^ 2 := by ring
        linarith
      linarith
    have hm1 := mul_le_mul_of_nonneg_left h_R1_pt (by norm_num : (0 : ℝ) ≤ 4)
    have hm2 := mul_le_mul_of_nonneg_left hdt_q (by positivity : 0 ≤ 4 * C_pert)
    have hdist :
        4 * (C_pert * ((2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
          2 * (τ ^ 2 * (P.v t y φ) ^ 2)) +
          Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
          (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
          wp y * (P.vp t y φ) ^ 2 +
          (P.v t y φ) ^ 2)) =
        8 * C_pert * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
        8 * C_pert * τ ^ 2 * (P.v t y φ) ^ 2 +
        4 * C_pert * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) +
        4 * C_pert * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) +
        4 * C_pert * (P.v t y φ) ^ 2 := by ring
    linarith only [hm1, hm2, hdist]
  have hA_lb :
      (1 / 2 : ℝ) * (τ ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2) -
        (1 / 16 : ℝ) * (τ ^ 2 * (P.v t y φ) ^ 2) ≤
        (collarWaveA P σ_side Ω_rot k τ t y φ) ^ 2 := by
    dsimp [collarWaveA]
    have h1 :
        2 * τ ^ 2 * (carlemanWeightQ t) ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 -
          τ ^ 2 * (carlemanWeightQp t) ^ 2 * (P.v t y φ) ^ 2 ≤
          (2 * τ * carlemanWeightQ t * collarWaveDt P σ_side Ω_rot k t y φ +
            τ * carlemanWeightQp t * P.v t y φ) ^ 2 := by
      have hsq := sq_nonneg (τ * carlemanWeightQ t * collarWaveDt P σ_side Ω_rot k t y φ +
        τ * carlemanWeightQp t * P.v t y φ)
      have hrw :
          (2 * τ * carlemanWeightQ t * collarWaveDt P σ_side Ω_rot k t y φ +
            τ * carlemanWeightQp t * P.v t y φ) ^ 2 -
          (2 * τ ^ 2 * (carlemanWeightQ t) ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 -
            τ ^ 2 * (carlemanWeightQp t) ^ 2 * (P.v t y φ) ^ 2) =
          2 * (τ * carlemanWeightQ t * collarWaveDt P σ_side Ω_rot k t y φ +
            τ * carlemanWeightQp t * P.v t y φ) ^ 2 := by ring
      linarith only [hsq, hrw]
    have hqp2 : (carlemanWeightQp t) ^ 2 ≤ (1 / 16 : ℝ) := by
      unfold carlemanWeightQp
      have h1 : (1 / 16 : ℝ) - (-(1 / 4 : ℝ) * Real.exp (t / 2)) ^ 2 =
          (1 / 16 : ℝ) * (1 - Real.exp (t / 2)) * (1 + Real.exp (t / 2)) := by ring
      have hprod := mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)
          (by linarith only [hexp_half_le] : 0 ≤ 1 - Real.exp (t / 2)))
        (by linarith only [hexp_half_pos] : 0 ≤ 1 + Real.exp (t / 2))
      linarith only [h1, hprod]
    have h2 : (1 / 2 : ℝ) * (τ ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2) ≤
        2 * τ ^ 2 * (carlemanWeightQ t) ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hq2_ge
        (by positivity : 0 ≤ 2 * τ ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2)
      linarith
    have h3 : τ ^ 2 * (carlemanWeightQp t) ^ 2 * (P.v t y φ) ^ 2 ≤
        (1 / 16 : ℝ) * (τ ^ 2 * (P.v t y φ) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hqp2 (by positivity : 0 ≤ τ ^ 2 * (P.v t y φ) ^ 2)
      linarith
    linarith only [h1, h2, h3]
  have h_vp_comb :
      ((1 / 2 : ℝ) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
       (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
       4 * C_pert * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) +
       2 * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2)) +
      (8 * C_pert + 2) * ((twoSidedAxialDrift σ_side Ω_rot k t) ^ 2 * (P.vp t y φ) ^ 2) ≤
      -4 * τ * carlemanWeightQ t * twoSidedAxialDrift σ_side Ω_rot k t *
        twoSidedAxialDriftDeriv σ_side Ω_rot t * (P.vp t y φ) ^ 2 := by
    have hb1 :
        (8 * C_pert + 2) * ((twoSidedAxialDrift σ_side Ω_rot k t) ^ 2 * (P.vp t y φ) ^ 2) ≤
          (2 * (8 * C_pert + 2)) * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdrift.2 (sq_nonneg (P.vp t y φ)))
        (by positivity : 0 ≤ 8 * C_pert + 2)
      linarith
    have hb2 :
        ((3 / 2 : ℝ) * τ) * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) ≤
          -4 * τ * carlemanWeightQ t * twoSidedAxialDrift σ_side Ω_rot k t *
            twoSidedAxialDriftDeriv σ_side Ω_rot t * (P.vp t y φ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hdrift.1 (sq_nonneg (P.vp t y φ))
      linarith
    have hb3 :
        ((1 / 2 : ℝ) * τ + (τ / 4) + 4 * C_pert + 2 + 2 * (8 * C_pert + 2)) *
          (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) ≤
          ((3 / 2 : ℝ) * τ) * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [hCp, hτ_lin]
    have hrew :
        ((1 / 2 : ℝ) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
         (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
         4 * C_pert * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) +
         2 * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2)) +
         (2 * (8 * C_pert + 2)) * (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) =
        ((1 / 2 : ℝ) * τ + (τ / 4) + 4 * C_pert + 2 + 2 * (8 * C_pert + 2)) *
          (Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2) := by ring
    linarith only [hb1, hb2, hb3, hrew]
  have h_Dt_comb :
      (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
        8 * C_pert * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 ≤
        (1 / 2 : ℝ) * (τ ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2) +
        (8 * C_pert + 2) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 -
        4 * τ * carlemanWeightQp t * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 := by
    have hBulk_Dt : 0 ≤ -4 * τ * carlemanWeightQp t * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 := by
      unfold carlemanWeightQp
      have hrw : -4 * τ * (-(1 / 4 : ℝ) * Real.exp (t / 2)) *
          (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 =
          τ * Real.exp (t / 2) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 := by ring
      rw [hrw]; positivity
    have hC_Dt : 0 ≤ (8 * C_pert + 2) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 := by positivity
    have hm : ((τ ^ 2 / 4) + 8 * C_pert) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 ≤
        ((1 / 2 : ℝ) * τ ^ 2) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hτ_ge : 8 ≤ τ := by linarith only [hCp, hτ_lin]
      have h1 : (1 / 2 : ℝ) * τ ^ 2 - ((τ ^ 2 / 4) + 8 * C_pert) =
          (1 / 4 : ℝ) * (τ - 8) * (τ + 8) + (1 / 4 : ℝ) * (64 - 32 * C_pert) := by ring
      have hτ2 : 32 * C_pert ≤ 8 * τ := by
        have h32 : 32 * C_pert ≤ τ := by linarith only [hCp, hτ_lin]
        linarith only [h32, hτ_ge]
      have hsq_diff : (1 / 2 : ℝ) * τ ^ 2 - ((τ ^ 2 / 4) + 8 * C_pert) =
          (1 / 4 : ℝ) * τ * (τ - 32 * C_pert) + (1 / 4 : ℝ) * 32 * C_pert * (τ - 1) := by ring
      have hp1 := mul_nonneg (by linarith only [hτ_ge] : (0 : ℝ) ≤ (1 / 4 : ℝ) * τ)
        (by linarith only [hCp, hτ_lin] : 0 ≤ τ - 32 * C_pert)
      have hp2 := mul_nonneg (by linarith only [hCp] : (0 : ℝ) ≤ (1 / 4 : ℝ) * 32 * C_pert)
        (by linarith only [hτ_ge] : 0 ≤ τ - 1)
      linarith only [hsq_diff, hp1, hp2]
    have hrw1 :
        ((τ ^ 2 / 4) + 8 * C_pert) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 =
        (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
        8 * C_pert * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 := by ring
    have hrw2 :
        ((1 / 2 : ℝ) * τ ^ 2) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 =
        (1 / 2 : ℝ) * (τ ^ 2 * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2) := by ring
    linarith only [hBulk_Dt, hC_Dt, hm, hrw1, hrw2]
  have h_ang_comb :
      ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) +
        4 * C_pert * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) ≤
        (8 * C_pert + 2) * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) := by
    have hm :
        (1 + 4 * C_pert) * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) ≤
          (8 * C_pert + 2) * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [hCp]
    have hrw :
        (1 + 4 * C_pert) * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) =
        ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) +
          4 * C_pert * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) := by ring
    linarith only [hm, hrw]
  have h_v_comb :
      ((1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
        (((8 * C_pert + 2) + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
          ((8 * C_pert + 2) ^ 2 / 2 + 4 * C_pert))) * (P.v t y φ) ^ 2 +
      (1 / 16 : ℝ) * (τ ^ 2 * (P.v t y φ) ^ 2) +
      8 * C_pert * τ ^ 2 * (P.v t y φ) ^ 2 +
      4 * C_pert * (P.v t y φ) ^ 2 +
      (8 * C_pert + 2) * (τ ^ 2 * (carlemanWeightQ t) ^ 2 * (P.v t y φ) ^ 2) +
      ((8 * C_pert + 2) ^ 2 / 2) * (P.v t y φ) ^ 2 ≤
      -4 * τ ^ 3 * (carlemanWeightQ t) ^ 2 * carlemanWeightQp t * (P.v t y φ) ^ 2 +
      τ * carlemanWeightQppp t * (P.v t y φ) ^ 2 := by
    have hBulk_q :
        (1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) * (P.v t y φ) ^ 2 ≤
          -4 * τ ^ 3 * (carlemanWeightQ t) ^ 2 * carlemanWeightQp t * (P.v t y φ) ^ 2 := by
      unfold carlemanWeightQp
      have hm := mul_le_mul_of_nonneg_right hq2_ge
        (by positivity : 0 ≤ τ ^ 3 * Real.exp (t / 2) * (P.v t y φ) ^ 2)
      linarith
    have hBulk_qppp :
        -(1 / 16 : ℝ) * τ * (P.v t y φ) ^ 2 ≤
          τ * carlemanWeightQppp t * (P.v t y φ) ^ 2 := by
      unfold carlemanWeightQppp
      have hm := mul_le_mul_of_nonneg_right hexp_half_le
        (by positivity : 0 ≤ (1 / 16 : ℝ) * τ * (P.v t y φ) ^ 2)
      linarith
    have hCang_q :
        (8 * C_pert + 2) * (τ ^ 2 * (carlemanWeightQ t) ^ 2 * (P.v t y φ) ^ 2) ≤
          (8 * C_pert + 2) * τ ^ 2 * (P.v t y φ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hq2_le
        (by positivity : 0 ≤ (8 * C_pert + 2) * τ ^ 2 * (P.v t y φ) ^ 2)
      linarith
    have hrew :
        ((1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
          (((8 * C_pert + 2) + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
            ((8 * C_pert + 2) ^ 2 / 2 + 4 * C_pert))) * (P.v t y φ) ^ 2 +
        (1 / 16 : ℝ) * (τ ^ 2 * (P.v t y φ) ^ 2) +
        8 * C_pert * τ ^ 2 * (P.v t y φ) ^ 2 +
        4 * C_pert * (P.v t y φ) ^ 2 +
        (8 * C_pert + 2) * τ ^ 2 * (P.v t y φ) ^ 2 +
        ((8 * C_pert + 2) ^ 2 / 2) * (P.v t y φ) ^ 2 =
        (1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) * (P.v t y φ) ^ 2 -
          (1 / 16 : ℝ) * τ * (P.v t y φ) ^ 2 := by ring
    linarith only [hBulk_q, hBulk_qppp, hCang_q, hrew]
  have hS1_nonneg : 0 ≤ (1 / 2 : ℝ) * (collarWaveS P wp σ_side Ω_rot k τ t y φ) ^ 2 := by
    positivity
  have hS2_nonneg :
      0 ≤ (1 / 2 : ℝ) * (collarWaveS P wp σ_side Ω_rot k τ t y φ +
        (8 * C_pert + 2) * P.v t y φ) ^ 2 := by positivity
  have halg := singular_wave_alg_div_identity P wp σ_side Ω_rot k (8 * C_pert + 2) τ t y φ
  have halg_dist :
      (8 * C_pert + 2) * ((collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
        (1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2 -
        (twoSidedAxialDrift σ_side Ω_rot k t) ^ 2 * (P.vp t y φ) ^ 2 -
        τ ^ 2 * (carlemanWeightQ t) ^ 2 * (P.v t y φ) ^ 2) =
      (8 * C_pert + 2) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
      (8 * C_pert + 2) * ((1 - y ^ 2) * (P.vy t y φ) ^ 2 + wp y * (P.vp t y φ) ^ 2) -
      (8 * C_pert + 2) * ((twoSidedAxialDrift σ_side Ω_rot k t) ^ 2 * (P.vp t y φ) ^ 2) -
      (8 * C_pert + 2) * (τ ^ 2 * (carlemanWeightQ t) ^ 2 * (P.v t y φ) ^ 2) := by ring
  dsimp only [collarWaveEpt]
  linarith only [hSA_ub, hR1_ub, halg, halg_dist, hA_lb, hS1_nonneg, hS2_nonneg,
    h_vp_comb, h_Dt_comb, h_ang_comb, h_v_comb]

private lemma triple_integral_mono_of_phi_and_pt {a b : ℝ} (hab : a ≤ b)
    {G E R : ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
    (hE : Continuous fun p : ℝ × ℝ × ℝ => E p.1 p.2.1 p.2.2)
    (hR : Continuous fun p : ℝ × ℝ × ℝ => R p.1 p.2.1 p.2.2)
    (hphi : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), E t y φ)
    (hpt : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      E t y φ ≤ R t y φ) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) ≤
      ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ := by
  have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hG_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => G p.1 p.2) := by
    have h : (Function.uncurry fun p : ℝ × ℝ => G p.1 p.2) =
        fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2 := rfl
    rw [h]
    exact hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hR_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => R p.1 p.2) := by
    have h : (Function.uncurry fun p : ℝ × ℝ => R p.1 p.2) =
        fun q : (ℝ × ℝ) × ℝ => R q.1.1 q.1.2 q.2 := rfl
    rw [h]
    exact hR.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hGp_c : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hG_pair 0 (2 * Real.pi)
  have hRp_c : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hR_pair 0 (2 * Real.pi)
  have hGt_c : Continuous (fun t => ∫ y in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hGp_c (-1) 1
  have hRt_c : Continuous (fun t => ∫ y in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hRp_c (-1) 1
  apply integral_mono_on hab (hGt_c.intervalIntegrable _ _) (hRt_c.intervalIntegrable _ _)
  intro t ht
  have hGp_t : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    hGp_c.comp (continuous_const.prodMk continuous_id)
  have hRp_t : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    hRp_c.comp (continuous_const.prodMk continuous_id)
  apply integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (hGp_t.intervalIntegrable _ _) (hRp_t.intervalIntegrable _ _)
  intro y hy
  refine le_trans (hphi t ht y hy) ?_
  apply integral_mono_on hpi_le
    ((hE.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((hR.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
  intro φ hφ
  exact hpt t ht y hy φ hφ

private lemma triple_integral_four_sq_sub_of_zero {a b : ℝ}
    {L D : ℝ → ℝ → ℝ → ℝ}
    (hL : Continuous fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2)
    (hD : Continuous fun p : ℝ × ℝ × ℝ => D p.1 p.2.1 p.2.2)
    (hD_zero : (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) = 0) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (4 * (L t y φ) ^ 2 - D t y φ)) =
    4 * ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2 := by
  have h4L : Continuous fun p : ℝ × ℝ × ℝ => 4 * (L p.1 p.2.1 p.2.2) ^ 2 :=
    c3_cmul 4 (c3_pow hL 2)
  have hL2 : Continuous fun p : ℝ × ℝ × ℝ => (L p.1 p.2.1 p.2.2) ^ 2 := c3_pow hL 2
  have hD_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => D p.1 p.2) := by
    have h : (Function.uncurry fun p : ℝ × ℝ => D p.1 p.2) =
        fun q : (ℝ × ℝ) × ℝ => D q.1.1 q.1.2 q.2 := rfl
    rw [h]
    exact hD.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hL2_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => (L p.1 p.2) ^ 2) := by
    have h : (Function.uncurry fun p : ℝ × ℝ => (L p.1 p.2) ^ 2) =
        fun q : (ℝ × ℝ) × ℝ => (L q.1.1 q.1.2 q.2) ^ 2 := rfl
    rw [h]
    exact hL2.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have h1 : ∀ t y : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (4 * (L t y φ) ^ 2 - D t y φ)) =
        4 * (∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) -
          (∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) := by
    intro t y
    have i4L : IntervalIntegrable (fun φ => 4 * (L t y φ) ^ 2) volume 0 (2 * Real.pi) :=
      (h4L.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have iD : IntervalIntegrable (fun φ => D t y φ) volume 0 (2 * Real.pi) :=
      (hD.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i4L iD, intervalIntegral.integral_const_mul]
  simp_rw [h1]
  have hL2_p : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) :=
    continuous_parametric_intervalIntegral_of_continuous' hL2_pair 0 (2 * Real.pi)
  have hD_p : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hD_pair 0 (2 * Real.pi)
  have h2 : ∀ t : ℝ,
      (∫ y in (-1 : ℝ)..1,
        (4 * (∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) -
          (∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ))) =
        4 * (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) -
          (∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) := by
    intro t
    have hL_y : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) :=
      hL2_p.comp (continuous_const.prodMk continuous_id)
    have hD_y : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
      hD_p.comp (continuous_const.prodMk continuous_id)
    have i4L_y : IntervalIntegrable
        (fun y => 4 * ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) volume (-1) 1 :=
      (hL_y.intervalIntegrable _ _).const_mul 4
    have iD_y : IntervalIntegrable
        (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) volume (-1) 1 :=
      hD_y.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i4L_y iD_y, intervalIntegral.integral_const_mul]
  simp_rw [h2]
  have hL2_t : Continuous (fun t =>
      ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) :=
    continuous_parametric_intervalIntegral_of_continuous' hL2_p (-1) 1
  have hD_t : Continuous (fun t =>
      ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hD_p (-1) 1
  have i4L_t : IntervalIntegrable
      (fun t => 4 * ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2)
      volume a b :=
    (hL2_t.intervalIntegrable _ _).const_mul 4
  have iD_t : IntervalIntegrable
      (fun t => ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ)
      volume a b :=
    hD_t.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub i4L_t iD_t,
    intervalIntegral.integral_const_mul, hD_zero, sub_zero]

/-- **Two-Sided (`σ_side² = 1`) 3D Perturbed Singular Wave Carleman Theorem (`0 sorry`)**:
Let `P : C2ZeroMeanWaveProfile3D a b` be any `C²` zero-`S¹`-mean collar wave profile supported in
`t ∈ [a, b]` (`a ≤ b ≤ 0`), `σ_side ∈ {-1, 1}` (`σ_side² = 1`, covering both `r = +e^t > 0` and
`r = -e^t < 0`), `Ω_rot ≠ 0`, `|k| ≤ K₀` (`K₀ > 0`), `wp : ℝ → ℝ` continuous with `wp ≥ 0` on
`[-1, 1]`, and `L_op, R_1 : ℝ → ℝ → ℝ → ℝ` continuous such that pointwise on
`[a, b] × [-1, 1] × [0, 2π]`:
* `|conjugatedSingularWaveOp3D P wp σ_side Ω_rot k τ t y φ| ≤ |L_op t y φ| + |R_1 t y φ|`, and
* `(R_1 t y φ)² ≤ C_pert * ((D_t v + τ q(t) v)² + Ω_rot² e^{-2t} v_φ² + (1 - y²) v_y² + wp(y) v_φ² + v²)`
  (`0 ≤ C_pert`, absorbing arbitrary `O(1)` first-order radial, axial, and spherical bundle-connection
  variable-coefficient remainders).

Then for every `b` with `e^b ≤ |Ω_rot| / (4 K₀)` and every `τ` above an explicit `σ_side`-independent
threshold (`τ ≥ 16 C_pert + 4 (8 C_pert + 2) + 8` and
`c_rot(Ω_rot) τ^{13/5} ≥ (2 (8 C_pert + 2) + (8 C_pert + 2)² + 2) τ²`),
`∫_a^b ∫_{-1}^1 ∫_0^{2π} (c_rot(Ω_rot) τ^{13/5} v² + (τ²/4) D_t² + (τ/4) Ω_rot² e^{-2t} v_φ² + (1 - y²) v_y² + wp(y) v_φ²) ≤ 4 ∫_a^b ∫_{-1}^1 ∫_0^{2π} L_op²`
holds with **identical uniform constants on both sides `σ_side = +1` and `σ_side = -1` of `H`**. -/
theorem weighted_two_sided_singular_wave_carleman_3d {a b : ℝ}
    (P : C2ZeroMeanWaveProfile3D a b)
    {wp : ℝ → ℝ} {L_op R_1 : ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert τ : ℝ}
    (hab : a ≤ b) (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀) (hCp : 0 ≤ C_pert)
    (hwp_cont : Continuous wp) (hwp_nonneg : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp y)
    (hLop_cont : Continuous fun p : ℝ × ℝ × ℝ => L_op p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ)
    (hτ_rot : (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2) * τ ^ 2 ≤
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ))
    (h_op_le : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |conjugatedSingularWaveOp3D P wp σ_side Ω_rot k τ t y φ| ≤
        |L_op t y φ| + |R_1 t y φ|)
    (h_R1_le : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_1 t y φ) ^ 2 ≤ C_pert *
        ((collarWaveDt P σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * P.v t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
         (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
         wp y * (P.vp t y φ) ^ 2 +
         (P.v t y φ) ^ 2)) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (P.v t y φ) ^ 2 +
       (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
       (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
       (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
       wp y * (P.vp t y φ) ^ 2)) ≤
    4 * ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (L_op t y φ) ^ 2 := by
  have hτ_pos : 0 < τ := by linarith
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let C_ang : ℝ := 8 * C_pert + 2
  rcases singular_wave_flux_cont_and_div_zero P hwp_cont σ_side Ω_rot k C_ang τ with
    ⟨hDiv_cont, h_div_zero⟩
  have hβ_c : Continuous fun p : ℝ × ℝ × ℝ => twoSidedAxialDrift σ_side Ω_rot k p.1 :=
    (by unfold twoSidedAxialDrift; fun_prop :
      Continuous (twoSidedAxialDrift σ_side Ω_rot k)).comp continuous_fst
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hwy_c : Continuous fun p : ℝ × ℝ × ℝ => 1 - p.2.1 ^ 2 :=
    c3_sub continuous_const (c3_pow cy3 2)
  have hwp_c : Continuous fun p : ℝ × ℝ × ℝ => wp p.2.1 := hwp_cont.comp cy3
  have hDt_c : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDt P σ_side Ω_rot k p.1 p.2.1 p.2.2 :=
    c3_add P.cont_vt (c3_mul hβ_c P.cont_vp)
  have hexp_m2t_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hexp_half_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (p.1 / 2) :=
    Real.continuous_exp.comp (continuous_fst.div_const 2)
  have hL_goal_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (P.v p.1 p.2.1 p.2.2) ^ 2 +
       (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k p.1 p.2.1 p.2.2) ^ 2 +
       (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * p.1) * (P.vp p.1 p.2.1 p.2.2) ^ 2 +
       (1 - p.2.1 ^ 2) * (P.vy p.1 p.2.1 p.2.2) ^ 2 +
       wp p.2.1 * (P.vp p.1 p.2.1 p.2.2) ^ 2 :=
    c3_add (c3_add (c3_add (c3_add
      (c3_cmul (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) (c3_pow P.cont_v 2))
      (c3_cmul (τ ^ 2 / 4) (c3_pow hDt_c 2)))
      (c3_mul (c3_cmul ((τ / 4) * Ω_rot ^ 2) hexp_m2t_c) (c3_pow P.cont_vp 2)))
      (c3_mul hwy_c (c3_pow P.cont_vy 2)))
      (c3_mul hwp_c (c3_pow P.cont_vp 2))
  have hE_pt_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveEpt P wp σ_side Ω_rot k C_pert C_ang τ p.1 p.2.1 p.2.2 := by
    dsimp only [collarWaveEpt]
    exact c3_add (c3_add
      (c3_mul (c3_sub (c3_cmul ((1 / 4 : ℝ) * τ ^ 3) hexp_half_c) continuous_const)
        (c3_pow P.cont_v 2))
      (c3_mul (c3_cmul ((1 / 2 : ℝ) * τ * Ω_rot ^ 2) hexp_m2t_c) (c3_pow P.cont_vp 2)))
      (c3_add (c3_add (c3_add
        (c3_cmul (τ ^ 2 / 4) (c3_pow hDt_c 2))
        (c3_mul (c3_cmul ((τ / 4) * Ω_rot ^ 2) hexp_m2t_c) (c3_pow P.cont_vp 2)))
        (c3_mul hwy_c (c3_pow P.cont_vy 2)))
        (c3_mul hwp_c (c3_pow P.cont_vp 2)))
  have hRHS_cont : Continuous fun p : ℝ × ℝ × ℝ =>
      4 * (L_op p.1 p.2.1 p.2.2) ^ 2 -
        collarWaveDiv3 P wp σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2 :=
    c3_sub (c3_cmul 4 (c3_pow hLop_cont 2)) hDiv_cont
  have h_phi_ineq : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (P.v t y φ) ^ 2 +
         (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
         (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
         (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
         wp y * (P.vp t y φ) ^ 2)) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        collarWaveEpt P wp σ_side Ω_rot k C_pert C_ang τ t y φ := by
    intro t ht y hy
    have hv_c : Continuous (P.v t y) :=
      P.cont_v.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hvp_c : Continuous (P.vp t y) :=
      P.cont_vp.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hwirt := wirtinger_poincare_zero_mean_two_pi hv_c hvp_c
      (fun φ _ => P.deriv_v_p t y φ) (P.zero_mean t ht y hy)
    let Ω_eff : ℝ := |Ω_rot| / (Real.sqrt 2 * Real.pi)
    have hΩ_eff_ne : Ω_eff ≠ 0 := by
      dsimp [Ω_eff]
      have hΩabs : 0 < |Ω_rot| := abs_pos.mpr hΩ
      positivity
    have hs_pos : 0 < Real.exp t := Real.exp_pos t
    have hamgm := singular_radial_am_gm_gain hτ_pos hΩ_eff_ne hs_pos
    have hΩ_eff_abs : |Ω_eff| = |Ω_rot| / (Real.sqrt 2 * Real.pi) :=
      abs_of_pos (by dsimp [Ω_eff]; have := abs_pos.mpr hΩ; positivity)
    have hΩ_eff_sq : Ω_eff ^ 2 = Ω_rot ^ 2 / (2 * Real.pi ^ 2) := by
      dsimp [Ω_eff]
      rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
    have hs_m2 : (Real.exp t) ^ (-2 : ℝ) = Real.exp (-2 * t) := by
      rw [← Real.exp_mul]; ring_nf
    have hs_half : (Real.exp t) ^ (1 / 2 : ℝ) = Real.exp (t / 2) := by
      rw [← Real.exp_mul]; ring_nf
    rw [hΩ_eff_abs, hΩ_eff_sq, hs_m2, hs_half] at hamgm
    have hamgm_quarter :
        2 * singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) ≤
          (1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) +
            (1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) := by
      unfold singularWaveCarlemanRotConst
      have hrew1 :
          2 * ((5 / 8 : ℝ) * (4 : ℝ) ^ (-(4 / 5 : ℝ)) *
            (|Ω_rot| / (Real.sqrt 2 * Real.pi)) ^ (2 / 5 : ℝ)) * τ ^ (13 / 5 : ℝ) =
          (1 / 4 : ℝ) * ((5 * (4 : ℝ) ^ (-(4 / 5 : ℝ)) *
            (|Ω_rot| / (Real.sqrt 2 * Real.pi)) ^ (2 / 5 : ℝ)) * τ ^ (13 / 5 : ℝ)) := by ring
      have hrew2 :
          (1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) +
            (1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) =
          (1 / 4 : ℝ) * ((Ω_rot ^ 2 / (2 * Real.pi ^ 2)) * τ * Real.exp (-2 * t) +
            τ ^ 3 * Real.exp (t / 2)) := by ring
      linarith only [hamgm, hrew1, hrew2]
    have hτ_ge1 : 1 ≤ τ := by linarith only [hCp, hτ_lin]
    have hneg_v_le :
        (C_ang + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
          (C_ang ^ 2 / 2 + 4 * C_pert) ≤
        singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) := by
      have h1 : (C_ang + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
          (C_ang ^ 2 / 2 + 4 * C_pert) ≤
          (2 * C_ang + C_ang ^ 2 + 2) * τ ^ 2 := by
        dsimp [C_ang]; nlinarith [hCp, hτ_ge1]
      dsimp [C_ang] at h1
      linarith only [h1, hτ_rot]
    have hv_coeff_le :
        singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) ≤
          (1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) +
            ((1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
              ((C_ang + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
                (C_ang ^ 2 / 2 + 4 * C_pert))) := by
      linarith only [hamgm_quarter, hneg_v_le]
    let tail : ℝ → ℝ := fun φ =>
      (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
      (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
      (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
      wp y * (P.vp t y φ) ^ 2
    have htail_int : IntervalIntegrable tail volume 0 (2 * Real.pi) := by
      have hDt_p : Continuous (fun φ =>
          P.vt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * P.vp t y φ) :=
        (P.cont_vt.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).add
          (continuous_const.mul hvp_c)
      have hvy_p : Continuous (P.vy t y) :=
        P.cont_vy.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hc : Continuous tail :=
        ((((continuous_const.mul (hDt_p.pow 2)).add
          (continuous_const.mul (hvp_c.pow 2))).add
          (continuous_const.mul (hvy_p.pow 2))).add
          (continuous_const.mul (hvp_c.pow 2)))
      exact hc.intervalIntegrable _ _
    have hv2_int : IntervalIntegrable (fun φ => (P.v t y φ) ^ 2) volume 0 (2 * Real.pi) :=
      (hv_c.pow 2).intervalIntegrable _ _
    have hvp2_int : IntervalIntegrable (fun φ => (P.vp t y φ) ^ 2) volume 0 (2 * Real.pi) :=
      (hvp_c.pow 2).intervalIntegrable _ _
    have hL_split :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (P.v t y φ) ^ 2 +
           (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
           (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
           (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
           wp y * (P.vp t y φ) ^ 2)) =
        (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.v t y φ) ^ 2) +
        (∫ φ in (0 : ℝ)..(2 * Real.pi), tail φ) := by
      have hfn :
          (fun φ =>
            singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (P.v t y φ) ^ 2 +
             (τ ^ 2 / 4) * (collarWaveDt P σ_side Ω_rot k t y φ) ^ 2 +
             (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P.vp t y φ) ^ 2 +
             (1 - y ^ 2) * (P.vy t y φ) ^ 2 +
             wp y * (P.vp t y φ) ^ 2) =
          (fun φ =>
            (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) * (P.v t y φ) ^ 2 +
              tail φ) := by
        ext φ; dsimp [tail]; ring
      rw [hfn, intervalIntegral.integral_add (hv2_int.const_mul _) htail_int,
          intervalIntegral.integral_const_mul]
    let cv_E : ℝ := (1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
      ((C_ang + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
        (C_ang ^ 2 / 2 + 4 * C_pert))
    let cvp_E : ℝ := (1 / 2 : ℝ) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)
    have hE_split :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          collarWaveEpt P wp σ_side Ω_rot k C_pert C_ang τ t y φ) =
        cv_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.v t y φ) ^ 2) +
        cvp_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.vp t y φ) ^ 2) +
        (∫ φ in (0 : ℝ)..(2 * Real.pi), tail φ) := by
      have hfn :
          (fun φ => collarWaveEpt P wp σ_side Ω_rot k C_pert C_ang τ t y φ) =
          (fun φ => (cv_E * (P.v t y φ) ^ 2 + cvp_E * (P.vp t y φ) ^ 2) + tail φ) := by
        ext φ; dsimp [collarWaveEpt, tail, cv_E, cvp_E]
      rw [hfn, intervalIntegral.integral_add ((hv2_int.const_mul _).add (hvp2_int.const_mul _)) htail_int,
          intervalIntegral.integral_add (hv2_int.const_mul _) (hvp2_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hL_split, hE_split]
    have hv2_nonneg : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (P.v t y φ) ^ 2 :=
      intervalIntegral.integral_nonneg hpi_pos.le (fun _ _ => sq_nonneg _)
    have hwirt_scaled :
        ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.v t y φ) ^ 2) ≤
        cvp_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.vp t y φ) ^ 2) := by
      have hfac_nonneg : 0 ≤ (1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) := by
        positivity
      have hm := mul_le_mul_of_nonneg_left hwirt hfac_nonneg
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hident : ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)) *
          (4 * Real.pi ^ 2 * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (P.vp t y ξ) ^ 2) =
          cvp_E * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (P.vp t y ξ) ^ 2 := by
        dsimp [cvp_E]
        field_simp [hpi_ne]
        ring
      linarith only [hm, hident]
    have hcomb := mul_le_mul_of_nonneg_right hv_coeff_le hv2_nonneg
    have hcomb_exp :
        ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) + cv_E) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.v t y φ) ^ 2) =
        ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.v t y φ) ^ 2) +
        cv_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P.v t y φ) ^ 2) := by ring
    dsimp [cv_E] at hcomb_exp ⊢
    linarith only [hwirt_scaled, hcomb, hcomb_exp]
  have h_triple := triple_integral_mono_of_phi_and_pt hab
    hL_goal_cont hE_pt_cont hRHS_cont h_phi_ineq
    (fun t ht y hy φ hφ => singular_wave_pointwise_carleman_lower_bound P hb0 hσ hK₀ hk hCp
      hwp_nonneg hb_small hτ_lin ht hy (h_op_le t ht y hy φ hφ) (h_R1_le t ht y hy φ hφ))
  have h_eval := triple_integral_four_sq_sub_of_zero hLop_cont hDiv_cont h_div_zero
  exact le_trans h_triple (le_of_eq h_eval)

end TruthMines.RotatingDegenerateHawkingRigidity
