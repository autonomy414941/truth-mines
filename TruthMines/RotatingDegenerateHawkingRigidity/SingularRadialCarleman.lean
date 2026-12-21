module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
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

open Filter Finset intervalIntegral MeasureTheory Real Set
open scoped ContDiff Real Topology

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

/-! ### 7. Pole-Free `S²` Singular Wave Carleman Theorem via `C²` Belt Exhaustion (`0 sorry`) -/

/-- Quartic `C²` saturation profile `s(u)`: `u` for `u ≤ 0`, `u - u³ + (1/2) u⁴` on `(0, 1)`,
and `1 / 2` for `1 ≤ u`. Satisfies `s(0) = 0, s'(0) = 1, s''(0) = 0` and
`s(1) = 1/2, s'(1) = 0, s''(1) = 0`, with `0 ≤ s(u) ≤ 1/2` for all `u ≥ 0`. -/
def quarticSatC2 (u : ℝ) : ℝ :=
  if u ≤ 0 then u else if 1 ≤ u then 1 / 2 else u - u ^ 3 + (1 / 2 : ℝ) * u ^ 4

/-- First derivative `(1 - u)² (1 + 2 u)` (clamped to `1` on `(-∞, 0]` and `0` on `[1, ∞)`) of
`quarticSatC2`. -/
def quarticSatC2Deriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else 1 - 3 * u ^ 2 + 2 * u ^ 3

/-- Second derivative `-6 u (1 - u)` (clamped to `0` outside `(0, 1)`) of `quarticSatC2`. -/
def quarticSatC2Deriv2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else -6 * u + 6 * u ^ 2

lemma quarticSatC2_nonneg_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ quarticSatC2 u ∧ quarticSatC2 u ≤ 1 / 2 := by
  unfold quarticSatC2
  split_ifs with h0 h1
  · have hu0 : u = 0 := le_antisymm h0 hu
    rw [hu0]; norm_num
  · norm_num
  · have hu_pos : 0 < u := lt_of_not_ge h0
    have hu_lt1 : u < 1 := lt_of_not_ge h1
    have hnn : 0 ≤ u * (1 - u ^ 2) + (1 / 2 : ℝ) * u ^ 4 := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have h1mu2 : 0 ≤ 1 - u ^ 2 := by linarith
      positivity
    have hub : 0 ≤ (1 / 2 : ℝ) * (1 - u) ^ 3 * (1 + u) := by
      have h1mu : 0 ≤ 1 - u := by linarith
      positivity
    refine ⟨by linarith [show u - u ^ 3 + (1 / 2 : ℝ) * u ^ 4 =
                  u * (1 - u ^ 2) + (1 / 2 : ℝ) * u ^ 4 by ring],
            by linarith [show (1 / 2 : ℝ) - (u - u ^ 3 + (1 / 2 : ℝ) * u ^ 4) =
                  (1 / 2 : ℝ) * (1 - u) ^ 3 * (1 + u) by ring]⟩

lemma continuous_quarticSatC2 : Continuous quarticSatC2 := by
  have hp_c : Continuous fun u : ℝ => u - u ^ 3 + (1 / 2 : ℝ) * u ^ 4 := by fun_prop
  have h1 : Continuous fun u : ℝ => if 1 ≤ u then (1 / 2 : ℝ) else u - u ^ 3 + (1 / 2 : ℝ) * u ^ 4 :=
    Continuous.if_le continuous_const hp_c continuous_const continuous_id (fun u hu => by
      subst hu; ring)
  exact Continuous.if_le continuous_id h1 continuous_id continuous_const (fun u hu => by
    subst hu; norm_num)

lemma continuous_quarticSatC2Deriv : Continuous quarticSatC2Deriv := by
  have hp_c : Continuous fun u : ℝ => 1 - 3 * u ^ 2 + 2 * u ^ 3 := by fun_prop
  have h1 : Continuous fun u : ℝ => if 1 ≤ u then (0 : ℝ) else 1 - 3 * u ^ 2 + 2 * u ^ 3 :=
    Continuous.if_le continuous_const hp_c continuous_const continuous_id (fun u hu => by
      subst hu; ring)
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const (fun u hu => by
    subst hu; norm_num)

lemma continuous_quarticSatC2Deriv2 : Continuous quarticSatC2Deriv2 := by
  have hp_c : Continuous fun u : ℝ => -6 * u + 6 * u ^ 2 := by fun_prop
  have h1 : Continuous fun u : ℝ => if 1 ≤ u then (0 : ℝ) else -6 * u + 6 * u ^ 2 :=
    Continuous.if_le continuous_const hp_c continuous_const continuous_id (fun u hu => by
      subst hu; ring)
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const (fun u hu => by
    subst hu; norm_num)

private lemma tendsto_cmul_abs_zero_src (C : ℝ) :
    Tendsto (fun t : ℝ => C * |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => C * |t|) := continuous_const.mul continuous_abs
  have ht := hc.tendsto (0 : ℝ)
  simp only [abs_zero, mul_zero] at ht
  exact ht.mono_left nhdsWithin_le_nhds

lemma hasDerivAt_quarticSatC2 (u : ℝ) :
    HasDerivAt quarticSatC2 (quarticSatC2Deriv u) u := by
  by_cases hu_neg : u < 0
  · have hev : quarticSatC2 =ᶠ[nhds u] fun x => x := by
      filter_upwards [Iio_mem_nhds hu_neg] with x (hx : x < 0)
      unfold quarticSatC2; simp [le_of_lt hx]
    have hval : quarticSatC2Deriv u = 1 := by unfold quarticSatC2Deriv; simp [le_of_lt hu_neg]
    rw [hval]; exact (hasDerivAt_id u).congr_of_eventuallyEq hev
  · by_cases hu_gt1 : 1 < u
    · have hev : quarticSatC2 =ᶠ[nhds u] fun _ => (1 / 2 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu_gt1] with x (hx : 1 < x)
        unfold quarticSatC2
        have hn0 : ¬ (x ≤ 0) := by linarith
        simp [hn0, le_of_lt hx]
      have hval : quarticSatC2Deriv u = 0 := by
        unfold quarticSatC2Deriv
        have hn0 : ¬ (u ≤ 0) := by linarith
        simp [hn0, le_of_lt hu_gt1]
      rw [hval]; exact (hasDerivAt_const u (1 / 2 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hu0 : u = 0
      · subst hu0
        have hval : quarticSatC2Deriv 0 = 1 := by unfold quarticSatC2Deriv; norm_num
        rw [hval]
        have hsub : HasDerivAt (fun x => quarticSatC2 x - x) 0 0 := by
          rw [hasDerivAt_iff_tendsto_slope_zero]
          have h0_val : quarticSatC2 0 - 0 = 0 := by unfold quarticSatC2; norm_num
          have hquad : ∀ t : ℝ, |quarticSatC2 t - t| ≤ 2 * t ^ 2 := by
            intro t
            unfold quarticSatC2
            split_ifs with h0 h1
            · simp; positivity
            · have ht1 : 1 ≤ t := h1
              have hle : |1 / 2 - t| ≤ 2 * t ^ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
              exact hle
            · have ht0 : 0 < t := lt_of_not_ge h0
              have ht1 : t < 1 := lt_of_not_ge h1
              have hrew : t - t ^ 3 + (1 / 2 : ℝ) * t ^ 4 - t = -t ^ 3 * (1 - t / 2) := by ring
              rw [hrew, abs_mul, abs_neg, abs_of_pos (pow_pos ht0 3), abs_of_pos (by linarith)]
              nlinarith [sq_nonneg t]
          refine squeeze_zero_norm' ?_ (tendsto_cmul_abs_zero_src 2)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := ht
          simp only [zero_add, h0_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t|⁻¹ * |quarticSatC2 t - t|
              ≤ |t|⁻¹ * (2 * t ^ 2) :=
                  mul_le_mul_of_nonneg_left (hquad t) (inv_nonneg.mpr (abs_nonneg t))
            _ = 2 * |t| := by
                  rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht_ne]
        simpa using (hsub.fun_add (hasDerivAt_id (0 : ℝ)))
      · by_cases hu1 : u = 1
        · subst hu1
          have hval : quarticSatC2Deriv 1 = 0 := by unfold quarticSatC2Deriv; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have h1_val : quarticSatC2 1 = 1 / 2 := by unfold quarticSatC2; norm_num
          have hquad1 : ∀ t : ℝ, |quarticSatC2 (1 + t) - 1 / 2| ≤ 2 * t ^ 2 := by
            intro t
            unfold quarticSatC2
            split_ifs with h0 h1
            · have ht_le : t ≤ -1 := by linarith
              exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            · norm_num; positivity
            · have ht0 : -1 < t := by linarith [lt_of_not_ge h0]
              have ht1 : t < 0 := by linarith [lt_of_not_ge h1]
              have hrew : (1 + t) - (1 + t) ^ 3 + (1 / 2 : ℝ) * (1 + t) ^ 4 - 1 / 2 =
                  t ^ 3 * (1 + t / 2) := by ring
              rw [hrew]
              have ht3_neg : t ^ 3 ≤ 0 := by
                have h2 : 0 ≤ t ^ 2 := sq_nonneg t
                nlinarith
              have hfac_pos : 0 ≤ 1 + t / 2 := by linarith
              have hprod_nonpos : t ^ 3 * (1 + t / 2) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg ht3_neg hfac_pos
              have hprod_lb : -(2 * t ^ 2) ≤ t ^ 3 * (1 + t / 2) := by
                have hdiff : t ^ 3 * (1 + t / 2) - (-(2 * t ^ 2)) =
                    t ^ 2 * (2 + t + t ^ 2 / 2) := by ring
                have hpos2 : 0 ≤ 2 + t + t ^ 2 / 2 := by nlinarith [sq_nonneg t]
                nlinarith [sq_nonneg t]
              exact abs_le.mpr ⟨hprod_lb, le_trans hprod_nonpos (by positivity)⟩
          refine squeeze_zero_norm' ?_ (tendsto_cmul_abs_zero_src 2)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := ht
          simp only [h1_val, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t|⁻¹ * |quarticSatC2 (1 + t) - 1 / 2|
              ≤ |t|⁻¹ * (2 * t ^ 2) :=
                  mul_le_mul_of_nonneg_left (hquad1 t) (inv_nonneg.mpr (abs_nonneg t))
            _ = 2 * |t| := by
                  rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht_ne]
        · have hu_pos : 0 < u := lt_of_le_of_ne (le_of_not_gt hu_neg) (Ne.symm hu0)
          have hu_lt1 : u < 1 := lt_of_le_of_ne (le_of_not_gt hu_gt1) hu1
          have hev : quarticSatC2 =ᶠ[nhds u] fun x => x - x ^ 3 + (1 / 2 : ℝ) * x ^ 4 := by
            filter_upwards [Ioo_mem_nhds hu_pos hu_lt1] with x hx
            unfold quarticSatC2; simp [not_le.mpr hx.1, not_le.mpr hx.2]
          have hpoly : HasDerivAt (fun x : ℝ => x - x ^ 3 + (1 / 2 : ℝ) * x ^ 4)
              (1 - 3 * u ^ 2 + 2 * u ^ 3) u := by
            have hd1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
            have hd3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
              simpa using hasDerivAt_pow 3 u
            have hd4 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 4)
                ((1 / 2 : ℝ) * (4 * u ^ 3)) u := by
              simpa using (hasDerivAt_pow 4 u).const_mul (1 / 2 : ℝ)
            exact ((hd1.fun_sub hd3).fun_add hd4).congr_deriv (by ring)
          have hval : quarticSatC2Deriv u = 1 - 3 * u ^ 2 + 2 * u ^ 3 := by
            unfold quarticSatC2Deriv; simp [not_le.mpr hu_pos, not_le.mpr hu_lt1]
          rw [hval]; exact hpoly.congr_of_eventuallyEq hev

lemma hasDerivAt_quarticSatC2Deriv (u : ℝ) :
    HasDerivAt quarticSatC2Deriv (quarticSatC2Deriv2 u) u := by
  by_cases hu_neg : u < 0
  · have hev : quarticSatC2Deriv =ᶠ[nhds u] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu_neg] with x (hx : x < 0)
      unfold quarticSatC2Deriv; simp [le_of_lt hx]
    have hval : quarticSatC2Deriv2 u = 0 := by unfold quarticSatC2Deriv2; simp [le_of_lt hu_neg]
    rw [hval]; exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hu_gt1 : 1 < u
    · have hev : quarticSatC2Deriv =ᶠ[nhds u] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu_gt1] with x (hx : 1 < x)
        unfold quarticSatC2Deriv
        have hn0 : ¬ (x ≤ 0) := by linarith
        simp [hn0, le_of_lt hx]
      have hval : quarticSatC2Deriv2 u = 0 := by
        unfold quarticSatC2Deriv2
        have hn0 : ¬ (u ≤ 0) := by linarith
        simp [hn0, le_of_lt hu_gt1]
      rw [hval]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hu0 : u = 0
      · subst hu0
        have hval : quarticSatC2Deriv2 0 = 0 := by unfold quarticSatC2Deriv2; norm_num
        rw [hval, hasDerivAt_iff_tendsto_slope_zero]
        have h0_val : quarticSatC2Deriv 0 = 1 := by unfold quarticSatC2Deriv; norm_num
        have hquad : ∀ t : ℝ, |quarticSatC2Deriv t - 1| ≤ 5 * t ^ 2 := by
          intro t
          unfold quarticSatC2Deriv
          split_ifs with h0 h1
          · norm_num; positivity
          · have ht1 : 1 ≤ t := h1
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          · have ht0 : 0 < t := lt_of_not_ge h0
            have ht1 : t < 1 := lt_of_not_ge h1
            exact abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
        refine squeeze_zero_norm' ?_ (tendsto_cmul_abs_zero_src 5)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        simp only [zero_add, h0_val, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        calc |t|⁻¹ * |quarticSatC2Deriv t - 1|
            ≤ |t|⁻¹ * (5 * t ^ 2) :=
                mul_le_mul_of_nonneg_left (hquad t) (inv_nonneg.mpr (abs_nonneg t))
          _ = 5 * |t| := by
                rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht_ne]
      · by_cases hu1 : u = 1
        · subst hu1
          have hval : quarticSatC2Deriv2 1 = 0 := by unfold quarticSatC2Deriv2; norm_num
          rw [hval, hasDerivAt_iff_tendsto_slope_zero]
          have h1_val : quarticSatC2Deriv 1 = 0 := by unfold quarticSatC2Deriv; norm_num
          have hquad1 : ∀ t : ℝ, |quarticSatC2Deriv (1 + t)| ≤ 5 * t ^ 2 := by
            intro t
            unfold quarticSatC2Deriv
            split_ifs with h0 h1
            · have ht_le : t ≤ -1 := by linarith
              exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            · norm_num; positivity
            · have ht0 : -1 < t := by linarith [lt_of_not_ge h0]
              have ht1 : t < 0 := by linarith [lt_of_not_ge h1]
              have hrew : 1 - 3 * (1 + t) ^ 2 + 2 * (1 + t) ^ 3 = t ^ 2 * (3 + 2 * t) := by ring
              rw [hrew]
              exact abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
          refine squeeze_zero_norm' ?_ (tendsto_cmul_abs_zero_src 5)
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : t ≠ 0 := ht
          simp only [h1_val, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          calc |t|⁻¹ * |quarticSatC2Deriv (1 + t)|
              ≤ |t|⁻¹ * (5 * t ^ 2) :=
                  mul_le_mul_of_nonneg_left (hquad1 t) (inv_nonneg.mpr (abs_nonneg t))
            _ = 5 * |t| := by
                  rw [← sq_abs t]; field_simp [abs_ne_zero.mpr ht_ne]
        · have hu_pos : 0 < u := lt_of_le_of_ne (le_of_not_gt hu_neg) (Ne.symm hu0)
          have hu_lt1 : u < 1 := lt_of_le_of_ne (le_of_not_gt hu_gt1) hu1
          have hev : quarticSatC2Deriv =ᶠ[nhds u] fun x => 1 - 3 * x ^ 2 + 2 * x ^ 3 := by
            filter_upwards [Ioo_mem_nhds hu_pos hu_lt1] with x hx
            unfold quarticSatC2Deriv; simp [not_le.mpr hx.1, not_le.mpr hx.2]
          have hpoly : HasDerivAt (fun x : ℝ => 1 - 3 * x ^ 2 + 2 * x ^ 3)
              (-6 * u + 6 * u ^ 2) u := by
            have hd2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * u)) u := by
              simpa using (hasDerivAt_pow 2 u).const_mul 3
            have hd3 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * u ^ 2)) u := by
              simpa using (hasDerivAt_pow 3 u).const_mul 2
            exact (((hasDerivAt_const u (1 : ℝ)).fun_sub hd2).fun_add hd3).congr_deriv (by ring)
          have hval : quarticSatC2Deriv2 u = -6 * u + 6 * u ^ 2 := by
            unfold quarticSatC2Deriv2; simp [not_le.mpr hu_pos, not_le.mpr hu_lt1]
          rw [hval]; exact hpoly.congr_of_eventuallyEq hev

/-- Smooth `C²` right-saturation `y ↦ (1 - ε) + ε s((y - (1 - ε)) / ε)`. -/
def clampRightC2 (ε y : ℝ) : ℝ :=
  (1 - ε) + ε * quarticSatC2 ((y - (1 - ε)) / ε)

def clampRightC2Deriv (ε y : ℝ) : ℝ :=
  quarticSatC2Deriv ((y - (1 - ε)) / ε)

def clampRightC2Deriv2 (ε y : ℝ) : ℝ :=
  (1 / ε) * quarticSatC2Deriv2 ((y - (1 - ε)) / ε)

/-- Smooth `C²` left-saturation `z ↦ -(1 - ε) - ε s((-(1 - ε) - z) / ε)`. -/
def clampLeftC2 (ε z : ℝ) : ℝ :=
  -(1 - ε) - ε * quarticSatC2 ((-(1 - ε) - z) / ε)

def clampLeftC2Deriv (ε z : ℝ) : ℝ :=
  quarticSatC2Deriv ((-(1 - ε) - z) / ε)

def clampLeftC2Deriv2 (ε z : ℝ) : ℝ :=
  -(1 / ε) * quarticSatC2Deriv2 ((-(1 - ε) - z) / ε)

/-- Two-sided `C²` belt clamp `clampBeltC2 ε = clampLeftC2 ε ∘ clampRightC2 ε` (`0 < ε < 1/2`):
maps `ℝ` into `[-(1 - ε/2), 1 - ε/2] ⊂ (-1, 1)` and equals `id` (with `deriv = 1`, `deriv2 = 0`)
everywhere on `[-(1 - ε), 1 - ε]`. -/
def clampBeltC2 (ε y : ℝ) : ℝ :=
  clampLeftC2 ε (clampRightC2 ε y)

def clampBeltC2Deriv (ε y : ℝ) : ℝ :=
  clampLeftC2Deriv ε (clampRightC2 ε y) * clampRightC2Deriv ε y

def clampBeltC2Deriv2 (ε y : ℝ) : ℝ :=
  clampLeftC2Deriv2 ε (clampRightC2 ε y) * (clampRightC2Deriv ε y) ^ 2 +
    clampLeftC2Deriv ε (clampRightC2 ε y) * clampRightC2Deriv2 ε y

lemma continuous_clampBeltC2 (ε : ℝ) : Continuous (clampBeltC2 ε) := by
  have hr : Continuous (clampRightC2 ε) :=
    continuous_const.add (continuous_const.mul
      (continuous_quarticSatC2.comp ((continuous_id.sub continuous_const).div_const ε)))
  have hl : Continuous (clampLeftC2 ε) :=
    continuous_const.sub (continuous_const.mul
      (continuous_quarticSatC2.comp ((continuous_const.sub continuous_id).div_const ε)))
  exact hl.comp hr

lemma continuous_clampBeltC2Deriv (ε : ℝ) : Continuous (clampBeltC2Deriv ε) := by
  have hr : Continuous (clampRightC2 ε) :=
    continuous_const.add (continuous_const.mul
      (continuous_quarticSatC2.comp ((continuous_id.sub continuous_const).div_const ε)))
  have hrd : Continuous (clampRightC2Deriv ε) :=
    continuous_quarticSatC2Deriv.comp ((continuous_id.sub continuous_const).div_const ε)
  have hld : Continuous (clampLeftC2Deriv ε) :=
    continuous_quarticSatC2Deriv.comp ((continuous_const.sub continuous_id).div_const ε)
  exact (hld.comp hr).mul hrd

lemma continuous_clampBeltC2Deriv2 (ε : ℝ) : Continuous (clampBeltC2Deriv2 ε) := by
  have hr : Continuous (clampRightC2 ε) :=
    continuous_const.add (continuous_const.mul
      (continuous_quarticSatC2.comp ((continuous_id.sub continuous_const).div_const ε)))
  have hrd : Continuous (clampRightC2Deriv ε) :=
    continuous_quarticSatC2Deriv.comp ((continuous_id.sub continuous_const).div_const ε)
  have hrd2 : Continuous (clampRightC2Deriv2 ε) :=
    continuous_const.mul (continuous_quarticSatC2Deriv2.comp
      ((continuous_id.sub continuous_const).div_const ε))
  have hld : Continuous (clampLeftC2Deriv ε) :=
    continuous_quarticSatC2Deriv.comp ((continuous_const.sub continuous_id).div_const ε)
  have hld2 : Continuous (clampLeftC2Deriv2 ε) :=
    continuous_const.mul (continuous_quarticSatC2Deriv2.comp
      ((continuous_const.sub continuous_id).div_const ε))
  exact ((hld2.comp hr).mul (hrd.pow 2)).add ((hld.comp hr).mul hrd2)

lemma hasDerivAt_clampBeltC2 {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (clampBeltC2 ε) (clampBeltC2Deriv ε y) y ∧
    HasDerivAt (clampBeltC2Deriv ε) (clampBeltC2Deriv2 ε y) y := by
  have hε_ne : ε ≠ 0 := hε.ne'
  have hr_d : ∀ x : ℝ, HasDerivAt (clampRightC2 ε) (clampRightC2Deriv ε x) x := fun x => by
    have hin : HasDerivAt (fun w : ℝ => (w - (1 - ε)) / ε) (1 / ε) x :=
      ((hasDerivAt_id x).sub_const (1 - ε)).div_const ε
    have hc : HasDerivAt (fun w : ℝ => quarticSatC2 ((w - (1 - ε)) / ε))
        (quarticSatC2Deriv ((x - (1 - ε)) / ε) * (1 / ε)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_quarticSatC2 ((x - (1 - ε)) / ε)).comp x hin
    unfold clampRightC2 clampRightC2Deriv
    exact ((hasDerivAt_const x (1 - ε)).fun_add (hc.const_mul ε)).congr_deriv
      (by field_simp [hε_ne]; ring)
  have hr_d2 : ∀ x : ℝ, HasDerivAt (clampRightC2Deriv ε) (clampRightC2Deriv2 ε x) x := fun x => by
    have hin : HasDerivAt (fun w : ℝ => (w - (1 - ε)) / ε) (1 / ε) x :=
      ((hasDerivAt_id x).sub_const (1 - ε)).div_const ε
    have hc : HasDerivAt (fun w : ℝ => quarticSatC2Deriv ((w - (1 - ε)) / ε))
        (quarticSatC2Deriv2 ((x - (1 - ε)) / ε) * (1 / ε)) x := by
      simpa only [Function.comp_def] using
        (hasDerivAt_quarticSatC2Deriv ((x - (1 - ε)) / ε)).comp x hin
    unfold clampRightC2Deriv clampRightC2Deriv2
    exact hc.congr_deriv (by ring)
  have hl_d : ∀ z : ℝ, HasDerivAt (clampLeftC2 ε) (clampLeftC2Deriv ε z) z := fun z => by
    have hin : HasDerivAt (fun w : ℝ => (-(1 - ε) - w) / ε) ((-1) / ε) z :=
      (((hasDerivAt_const z (-(1 - ε))).fun_sub (hasDerivAt_id z)).div_const ε).congr_deriv (by ring)
    have hc : HasDerivAt (fun w : ℝ => quarticSatC2 ((-(1 - ε) - w) / ε))
        (quarticSatC2Deriv ((-(1 - ε) - z) / ε) * ((-1) / ε)) z := by
      simpa only [Function.comp_def] using
        (hasDerivAt_quarticSatC2 ((-(1 - ε) - z) / ε)).comp z hin
    unfold clampLeftC2 clampLeftC2Deriv
    exact ((hasDerivAt_const z (-(1 - ε))).fun_sub (hc.const_mul ε)).congr_deriv
      (by field_simp [hε_ne]; ring)
  have hl_d2 : ∀ z : ℝ, HasDerivAt (clampLeftC2Deriv ε) (clampLeftC2Deriv2 ε z) z := fun z => by
    have hin : HasDerivAt (fun w : ℝ => (-(1 - ε) - w) / ε) ((-1) / ε) z :=
      (((hasDerivAt_const z (-(1 - ε))).fun_sub (hasDerivAt_id z)).div_const ε).congr_deriv (by ring)
    have hc : HasDerivAt (fun w : ℝ => quarticSatC2Deriv ((-(1 - ε) - w) / ε))
        (quarticSatC2Deriv2 ((-(1 - ε) - z) / ε) * ((-1) / ε)) z := by
      simpa only [Function.comp_def] using
        (hasDerivAt_quarticSatC2Deriv ((-(1 - ε) - z) / ε)).comp z hin
    unfold clampLeftC2Deriv clampLeftC2Deriv2
    exact hc.congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · unfold clampBeltC2 clampBeltC2Deriv
    simpa only [Function.comp_def] using (hl_d (clampRightC2 ε y)).comp y (hr_d y)
  · unfold clampBeltC2Deriv clampBeltC2Deriv2
    have hcomp : HasDerivAt (fun w => clampLeftC2Deriv ε (clampRightC2 ε w))
        (clampLeftC2Deriv2 ε (clampRightC2 ε y) * clampRightC2Deriv ε y) y := by
      simpa only [Function.comp_def] using (hl_d2 (clampRightC2 ε y)).comp y (hr_d y)
    exact (hcomp.fun_mul (hr_d2 y)).congr_deriv (by ring)

lemma clampBeltC2_properties {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    (∀ y : ℝ, clampBeltC2 ε y ∈ Icc (-(1 - ε / 2)) (1 - ε / 2)) ∧
    (∀ y : ℝ, clampBeltC2 ε y ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ y ∈ Icc (-(1 - ε)) (1 - ε),
      clampBeltC2 ε y = y ∧
      clampBeltC2Deriv ε y = 1 ∧
      clampBeltC2Deriv2 ε y = 0) := by
  have hε_ne : ε ≠ 0 := hε0.ne'
  have hrange : ∀ y : ℝ, clampBeltC2 ε y ∈ Icc (-(1 - ε / 2)) (1 - ε / 2) := by
    intro y
    unfold clampBeltC2
    by_cases hyR : y ≤ 1 - ε
    · have hle0 : (y - (1 - ε)) / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le
      have hr_eq : clampRightC2 ε y = y := by
        unfold clampRightC2 quarticSatC2
        simp only [hle0, ↓reduceIte]
        field_simp [hε_ne]; ring
      rw [hr_eq]
      by_cases hyL : -(1 - ε) ≤ y
      · have hle0' : (-(1 - ε) - y) / ε ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le
        have hl_eq : clampLeftC2 ε y = y := by
          unfold clampLeftC2 quarticSatC2
          simp only [hle0', ↓reduceIte]
          field_simp [hε_ne]; ring
        rw [hl_eq]
        exact ⟨by linarith, by linarith⟩
      · have hge0' : 0 ≤ (-(1 - ε) - y) / ε :=
          div_nonneg (by linarith) hε0.le
        have hb := quarticSatC2_nonneg_bounds hge0'
        unfold clampLeftC2
        exact ⟨by nlinarith [hb.2], by nlinarith [hb.1]⟩
    · have hge0 : 0 ≤ (y - (1 - ε)) / ε := div_nonneg (by linarith) hε0.le
      have hb := quarticSatC2_nonneg_bounds hge0
      have hr_bds : 1 - ε ≤ clampRightC2 ε y ∧ clampRightC2 ε y ≤ 1 - ε / 2 := by
        unfold clampRightC2
        exact ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
      have hle0' : (-(1 - ε) - clampRightC2 ε y) / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hr_bds.1]) hε0.le
      have hl_eq : clampLeftC2 ε (clampRightC2 ε y) = clampRightC2 ε y := by
        unfold clampLeftC2 quarticSatC2
        simp only [hle0', ↓reduceIte]
        field_simp [hε_ne]; ring
      rw [hl_eq]
      exact ⟨by linarith [hr_bds.1], hr_bds.2⟩
  refine ⟨hrange, fun y => ⟨by linarith [(hrange y).1], by linarith [(hrange y).2]⟩, ?_⟩
  intro y hy
  have hleR : (y - (1 - ε)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hy.2]) hε0.le
  have hr_eq : clampRightC2 ε y = y := by
    unfold clampRightC2 quarticSatC2; simp only [hleR, ↓reduceIte]; field_simp [hε_ne]; ring
  have hrd_eq : clampRightC2Deriv ε y = 1 := by
    unfold clampRightC2Deriv quarticSatC2Deriv; simp only [hleR, ↓reduceIte]
  have hrd2_eq : clampRightC2Deriv2 ε y = 0 := by
    unfold clampRightC2Deriv2 quarticSatC2Deriv2; simp only [hleR, ↓reduceIte]; ring
  have hleL : (-(1 - ε) - y) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hy.1]) hε0.le
  have hl_eq : clampLeftC2 ε y = y := by
    unfold clampLeftC2 quarticSatC2; simp only [hleL, ↓reduceIte]; field_simp [hε_ne]; ring
  have hld_eq : clampLeftC2Deriv ε y = 1 := by
    unfold clampLeftC2Deriv quarticSatC2Deriv; simp only [hleL, ↓reduceIte]
  have hld2_eq : clampLeftC2Deriv2 ε y = 0 := by
    unfold clampLeftC2Deriv2 quarticSatC2Deriv2; simp only [hleL, ↓reduceIte]; ring
  refine ⟨by unfold clampBeltC2; rw [hr_eq, hl_eq],
          by unfold clampBeltC2Deriv; rw [hr_eq, hrd_eq, hld_eq]; ring,
          by unfold clampBeltC2Deriv2; rw [hr_eq, hrd_eq, hrd2_eq, hld_eq, hld2_eq]; ring⟩


/-- **3D divergence theorem on an interior spherical belt `[a, b] × [y₁, y₂] × [0, 2π]` (`0 sorry`)**:
when `Ft` vanishes at `t = a, b` and `Fp` is `2π`-periodic in `φ`, only the meridian boundary flux
`∫_a^b (∫_0^{2π} Fy(t, y₂, φ) dφ - ∫_0^{2π} Fy(t, y₁, φ) dφ) dt` remains. -/
theorem triple_integral_divergence_on_belt {a b y₁ y₂ : ℝ}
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
    (hFp_per : ∀ t y : ℝ, Fp t y (2 * Real.pi) = Fp t y 0) :
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (dFt t y φ + dFy t y φ + dFp t y φ)) =
    ∫ t in a..b,
      ((∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₂ φ) -
       (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₁ φ)) := by
  have h_int_p : ∀ t y : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), dFp t y φ) = 0 := by
    intro t y
    have hc : Continuous (fun φ => dFp t y φ) :=
      hdFp_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    rw [integral_eq_sub_of_hasDerivAt (fun φ _ => hFp_deriv t y φ) (hc.intervalIntegrable _ _),
        hFp_per t y, sub_self]
  have h_int_y : ∀ t : ℝ,
      (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ) =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₂ φ) -
        (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₁ φ) := by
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
    exact integral_eq_sub_of_hasDerivAt (fun y _ => hderiv_y y) (hcont_dy.intervalIntegrable _ _)
  have h_int_t :
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) = 0 := by
    let Gt : ℝ → ℝ → ℝ := fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), Ft t y φ
    let dGt : ℝ → ℝ → ℝ := fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ
    have hFt_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => Ft p.1 p.2) :=
      hFt_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    have hdFt_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => dFt p.1 p.2) :=
      hdFt_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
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
        HasDerivAt (fun z => ∫ y in y₁..y₂, Gt z y)
          (∫ y in y₁..y₂, dGt t y) t :=
      fun t => hasDerivAt_parametric_int_of_continuous hGt_cont hdGt_cont hGt_deriv y₁ y₂ t
    have hcont_dt : Continuous (fun t => ∫ y in y₁..y₂, dGt t y) :=
      continuous_parametric_intervalIntegral_of_continuous' hdGt_cont y₁ y₂
    change (∫ t in a..b, ∫ y in y₁..y₂, dGt t y) = 0
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_t t) (hcont_dt.intervalIntegrable _ _)]
    have hGa : ∀ y : ℝ, Gt a y = 0 := fun y => by simp [Gt, (hFt_bdry y _).1]
    have hGb : ∀ y : ℝ, Gt b y = 0 := fun y => by simp [Gt, (hFt_bdry y _).2]
    simp [hGa, hGb]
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
      (∫ y in y₁..y₂,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) +
         (∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ))) =
        (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) +
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₂ φ) -
         (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₁ φ)) := by
    intro t
    have hdFt_t : Continuous (Function.uncurry (dFt t)) :=
      hdFt_cont.comp (continuous_const.prodMk continuous_id)
    have hdFy_t : Continuous (Function.uncurry (dFy t)) :=
      hdFy_cont.comp (continuous_const.prodMk continuous_id)
    have c1 : IntervalIntegrable (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) volume y₁ y₂ :=
      (continuous_parametric_intervalIntegral_of_continuous' hdFt_t 0 (2 * Real.pi)).intervalIntegrable _ _
    have c2 : IntervalIntegrable (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), dFy t y φ) volume y₁ y₂ :=
      (continuous_parametric_intervalIntegral_of_continuous' hdFy_t 0 (2 * Real.pi)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add c1 c2, h_int_y t]
  simp_rw [hmid]
  have hdFt_pair2 : Continuous (Function.uncurry fun p : ℝ × ℝ => dFt p.1 p.2) :=
    hdFt_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hc_t1 : Continuous (fun t => ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous'
      (continuous_parametric_intervalIntegral_of_continuous' hdFt_pair2 0 (2 * Real.pi)) y₁ y₂
  have hc_fy2 : Continuous (fun t => ∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₂ φ) := by
    have hp : Continuous (Function.uncurry fun t φ => Fy t y₂ φ) :=
      hFy_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact continuous_parametric_intervalIntegral_of_continuous' hp 0 (2 * Real.pi)
  have hc_fy1 : Continuous (fun t => ∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₁ φ) := by
    have hp : Continuous (Function.uncurry fun t φ => Fy t y₁ φ) :=
      hFy_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact continuous_parametric_intervalIntegral_of_continuous' hp 0 (2 * Real.pi)
  have hadd_f :
      (∫ t in a..b,
        ((∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) +
         ((∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₂ φ) -
          (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₁ φ)))) =
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ) +
      (∫ t in a..b,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₂ φ) -
         (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₁ φ))) :=
    intervalIntegral.integral_add
      (f := fun t => ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), dFt t y φ)
      (g := fun t => (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₂ φ) -
                     (∫ φ in (0 : ℝ)..(2 * Real.pi), Fy t y₁ φ))
      (hc_t1.intervalIntegrable a b) ((hc_fy2.sub hc_fy1).intervalIntegrable a b)
  rw [hadd_f, h_int_t, zero_add]

/-- Pole-free smooth `S²` zero-`S¹`-mean 3D collar wave profile on `[a, b] × [-1, 1] × [0, 2π]`
for an axisymmetric spherical metric with inverse azimuthal weight `wp₀(y) / (1 - y²)`
(`wp₀` continuous and `≥ 0` on `[-1, 1]`):
`(v, vt, vp, vtt, vtp, vpp)`, unit-frame derivatives `(vy_norm, vp_norm)`, and the weighted
spherical Laplacian `v_ang_lap` are globally continuous across the entire closed box (including both
poles `y = ±1`), while coordinate `y`-derivatives `(vy, vty, vyy, vyp)` are `C⁰` / differentiable on
the open belt `y ∈ (-1, 1)`. -/
structure C2SphereZeroMeanWaveProfile3D (a b : ℝ) (wp₀ : ℝ → ℝ) where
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
  vy_norm : ℝ → ℝ → ℝ → ℝ
  vp_norm : ℝ → ℝ → ℝ → ℝ
  v_ang_lap : ℝ → ℝ → ℝ → ℝ
  cont_v : Continuous fun p : ℝ × ℝ × ℝ => v p.1 p.2.1 p.2.2
  cont_vt : Continuous fun p : ℝ × ℝ × ℝ => vt p.1 p.2.1 p.2.2
  cont_vp : Continuous fun p : ℝ × ℝ × ℝ => vp p.1 p.2.1 p.2.2
  cont_vtt : Continuous fun p : ℝ × ℝ × ℝ => vtt p.1 p.2.1 p.2.2
  cont_vtp : Continuous fun p : ℝ × ℝ × ℝ => vtp p.1 p.2.1 p.2.2
  cont_vpp : Continuous fun p : ℝ × ℝ × ℝ => vpp p.1 p.2.1 p.2.2
  cont_vy_norm : Continuous fun p : ℝ × ℝ × ℝ => vy_norm p.1 p.2.1 p.2.2
  cont_vp_norm : Continuous fun p : ℝ × ℝ × ℝ => vp_norm p.1 p.2.1 p.2.2
  cont_v_ang_lap : Continuous fun p : ℝ × ℝ × ℝ => v_ang_lap p.1 p.2.1 p.2.2
  contOn_vy : ContinuousOn (fun p : ℝ × ℝ × ℝ => vy p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vty : ContinuousOn (fun p : ℝ × ℝ × ℝ => vty p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vyy : ContinuousOn (fun p : ℝ × ℝ × ℝ => vyy p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vyp : ContinuousOn (fun p : ℝ × ℝ × ℝ => vyp p.1 p.2.1 p.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  deriv_v_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => v z y φ) (vt t y φ) t
  deriv_v_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => v t z φ) (vy t y φ) y
  deriv_v_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => v t y z) (vp t y φ) φ
  deriv_vt_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vt z y φ) (vtt t y φ) t
  deriv_vt_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vt t z φ) (vty t y φ) y
  deriv_vt_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vt t y z) (vtp t y φ) φ
  deriv_vy_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vy z y φ) (vty t y φ) t
  deriv_vy_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vy t z φ) (vyy t y φ) y
  deriv_vy_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vy t y z) (vyp t y φ) φ
  deriv_vp_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vp z y φ) (vtp t y φ) t
  deriv_vp_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vp t z φ) (vyp t y φ) y
  deriv_vp_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ, HasDerivAt (fun z => vp t y z) (vpp t y φ) φ
  vy_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    vy_norm t y φ = Real.sqrt (1 - y ^ 2) * vy t y φ
  vp_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    vp t y φ = Real.sqrt (1 - y ^ 2) * vp_norm t y φ
  ang_lap_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    v_ang_lap t y φ =
      -2 * y * vy t y φ + (1 - y ^ 2) * vyy t y φ + (wp₀ y / (1 - y ^ 2)) * vpp t y φ
  bdry_a : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    v a y φ = 0 ∧ vt a y φ = 0 ∧ vy a y φ = 0 ∧ vp a y φ = 0
  bdry_b : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    v b y φ = 0 ∧ vt b y φ = 0 ∧ vy b y φ = 0 ∧ vp b y φ = 0
  per_v : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, v t y (2 * Real.pi) = v t y 0
  per_vt : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, vt t y (2 * Real.pi) = vt t y 0
  per_vy : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, vy t y (2 * Real.pi) = vy t y 0
  per_vp : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, vp t y (2 * Real.pi) = vp t y 0
  zero_mean : ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1,
    ∫ φ in (0 : ℝ)..(2 * Real.pi), v t y φ = 0

/-- Gauge-covariant radial derivative `(D_t v)(t, y, φ) = ∂_t v + β(t) ∂_φ v` on a pole-free `S²`
wave profile. -/
def collarSphereWaveDt {a b : ℝ} {wp₀ : ℝ → ℝ}
    (S : C2SphereZeroMeanWaveProfile3D a b wp₀)
    (σ_side Ω_rot k t y φ : ℝ) : ℝ :=
  S.vt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * S.vp t y φ

/-- Exact conjugated physical principal wave operator on a pole-free `S²` wave profile
`(e^{-τ ψ} (∂_t² + 2 β(t) ∂_t ∂_φ + L_{S², wp₀}) e^{τ ψ} v)(t, y, φ)`. -/
def conjugatedSphereSingularWaveOp3D {a b : ℝ} {wp₀ : ℝ → ℝ}
    (S : C2SphereZeroMeanWaveProfile3D a b wp₀)
    (σ_side Ω_rot k τ t y φ : ℝ) : ℝ :=
  let q := carlemanWeightQ t
  let qp := carlemanWeightQp t
  let β := twoSidedAxialDrift σ_side Ω_rot k t
  S.vtt t y φ + 2 * τ * q * S.vt t y φ + (τ ^ 2 * q ^ 2 + τ * qp) * S.v t y φ +
    2 * β * (S.vtp t y φ + τ * q * S.vp t y φ) + S.v_ang_lap t y φ

/-- Clamped global `C2ZeroMeanWaveProfile3D a b` `P_ε(t, y, φ) = S(t, clampBeltC2 ε y, φ)`
agreeing identically (up to order 2) with `S` on `[a, b] × [-(1 - ε), 1 - ε] × [0, 2π]`
(`0 sorry`). -/
def mkClampedWaveProfile3D {a b : ℝ} {wp₀ : ℝ → ℝ}
    (S : C2SphereZeroMeanWaveProfile3D a b wp₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    C2ZeroMeanWaveProfile3D a b :=
  let c : ℝ → ℝ := clampBeltC2 ε
  let c' : ℝ → ℝ := clampBeltC2Deriv ε
  let c'' : ℝ → ℝ := clampBeltC2Deriv2 ε
  have hc_prop := clampBeltC2_properties hε0 hε_half
  have hc_in : ∀ y : ℝ, c y ∈ Ioo (-1 : ℝ) 1 := hc_prop.2.1
  have hc_d : ∀ y : ℝ, HasDerivAt c (c' y) y := fun y => (hasDerivAt_clampBeltC2 hε0 y).1
  have hc'_d : ∀ y : ℝ, HasDerivAt c' (c'' y) y := fun y => (hasDerivAt_clampBeltC2 hε0 y).2
  let map3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, c p.2.1, p.2.2)
  have hmap3_c : Continuous map3 :=
    continuous_fst.prodMk
      (((continuous_clampBeltC2 ε).comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
  have hmap3_in : MapsTo map3 univ {p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo (-1 : ℝ) 1} :=
    fun p _ => hc_in p.2.1
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hc_c3 : Continuous fun p : ℝ × ℝ × ℝ => c' p.2.1 :=
    (continuous_clampBeltC2Deriv ε).comp cy3
  have hc''_c3 : Continuous fun p : ℝ × ℝ × ℝ => c'' p.2.1 :=
    (continuous_clampBeltC2Deriv2 ε).comp cy3
  have hvy_c : Continuous fun p : ℝ × ℝ × ℝ => S.vy p.1 (c p.2.1) p.2.2 :=
    S.contOn_vy.comp_continuous hmap3_c fun p => hmap3_in (mem_univ p)
  have hvty_c : Continuous fun p : ℝ × ℝ × ℝ => S.vty p.1 (c p.2.1) p.2.2 :=
    S.contOn_vty.comp_continuous hmap3_c fun p => hmap3_in (mem_univ p)
  have hvyy_c : Continuous fun p : ℝ × ℝ × ℝ => S.vyy p.1 (c p.2.1) p.2.2 :=
    S.contOn_vyy.comp_continuous hmap3_c fun p => hmap3_in (mem_univ p)
  have hvyp_c : Continuous fun p : ℝ × ℝ × ℝ => S.vyp p.1 (c p.2.1) p.2.2 :=
    S.contOn_vyp.comp_continuous hmap3_c fun p => hmap3_in (mem_univ p)
  { v := fun t y φ => S.v t (c y) φ
    vt := fun t y φ => S.vt t (c y) φ
    vy := fun t y φ => c' y * S.vy t (c y) φ
    vp := fun t y φ => S.vp t (c y) φ
    vtt := fun t y φ => S.vtt t (c y) φ
    vty := fun t y φ => c' y * S.vty t (c y) φ
    vtp := fun t y φ => S.vtp t (c y) φ
    vyy := fun t y φ => c'' y * S.vy t (c y) φ + (c' y) ^ 2 * S.vyy t (c y) φ
    vyp := fun t y φ => c' y * S.vyp t (c y) φ
    vpp := fun t y φ => S.vpp t (c y) φ
    cont_v := S.cont_v.comp hmap3_c
    cont_vt := S.cont_vt.comp hmap3_c
    cont_vy := hc_c3.mul hvy_c
    cont_vp := S.cont_vp.comp hmap3_c
    cont_vtt := S.cont_vtt.comp hmap3_c
    cont_vty := hc_c3.mul hvty_c
    cont_vtp := S.cont_vtp.comp hmap3_c
    cont_vyy := (hc''_c3.mul hvy_c).add ((hc_c3.pow 2).mul hvyy_c)
    cont_vyp := hc_c3.mul hvyp_c
    cont_vpp := S.cont_vpp.comp hmap3_c
    deriv_v_t := fun t y φ => S.deriv_v_t t (c y) (hc_in y) φ
    deriv_v_y := fun t y φ => by
      have hc1 := (S.deriv_v_y t (c y) (hc_in y) φ).comp y (hc_d y)
      simpa only [Function.comp_def, mul_comm] using hc1
    deriv_v_p := fun t y φ => S.deriv_v_p t (c y) (hc_in y) φ
    deriv_vt_t := fun t y φ => S.deriv_vt_t t (c y) (hc_in y) φ
    deriv_vt_y := fun t y φ => by
      have hc1 := (S.deriv_vt_y t (c y) (hc_in y) φ).comp y (hc_d y)
      simpa only [Function.comp_def, mul_comm] using hc1
    deriv_vt_p := fun t y φ => S.deriv_vt_p t (c y) (hc_in y) φ
    deriv_vy_t := fun t y φ => (S.deriv_vy_t t (c y) (hc_in y) φ).const_mul (c' y)
    deriv_vy_y := fun t y φ => by
      have hcomp : HasDerivAt (fun z => S.vy t (c z) φ) (S.vyy t (c y) φ * c' y) y := by
        simpa only [Function.comp_def] using (S.deriv_vy_y t (c y) (hc_in y) φ).comp y (hc_d y)
      exact ((hc'_d y).fun_mul hcomp).congr_deriv (by ring)
    deriv_vy_p := fun t y φ => (S.deriv_vy_p t (c y) (hc_in y) φ).const_mul (c' y)
    deriv_vp_t := fun t y φ => S.deriv_vp_t t (c y) (hc_in y) φ
    deriv_vp_y := fun t y φ => by
      have hc1 := (S.deriv_vp_y t (c y) (hc_in y) φ).comp y (hc_d y)
      simpa only [Function.comp_def, mul_comm] using hc1
    deriv_vp_p := fun t y φ => S.deriv_vp_p t (c y) (hc_in y) φ
    bdry_a := fun y φ => by
      rcases S.bdry_a (c y) (hc_in y) φ with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by rw [h3, mul_zero], h4⟩
    bdry_b := fun y φ => by
      rcases S.bdry_b (c y) (hc_in y) φ with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, by rw [h3, mul_zero], h4⟩
    per_v := fun t y => S.per_v t (c y) (hc_in y)
    per_vt := fun t y => S.per_vt t (c y) (hc_in y)
    per_vy := fun t y => by rw [S.per_vy t (c y) (hc_in y)]
    per_vp := fun t y => S.per_vp t (c y) (hc_in y)
    zero_mean := fun t ht y _ => S.zero_mean t ht (c y) (hc_in y) }


/-- Direct `rfl` projections for `mkClampedWaveProfile3D` (`0 sorry`). -/
lemma mkClampedWaveProfile3D_on_belt {a b : ℝ} {wp₀ : ℝ → ℝ}
    (S : C2SphereZeroMeanWaveProfile3D a b wp₀)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (t : ℝ) {y : ℝ} (hy : y ∈ Icc (-(1 - ε)) (1 - ε)) (φ : ℝ) :
    let P := mkClampedWaveProfile3D S hε0 hε_half
    P.v t y φ = S.v t y φ ∧
    P.vt t y φ = S.vt t y φ ∧
    P.vy t y φ = S.vy t y φ ∧
    P.vp t y φ = S.vp t y φ ∧
    P.vtt t y φ = S.vtt t y φ ∧
    P.vty t y φ = S.vty t y φ ∧
    P.vtp t y φ = S.vtp t y φ ∧
    P.vyy t y φ = S.vyy t y φ ∧
    P.vyp t y φ = S.vyp t y φ ∧
    P.vpp t y φ = S.vpp t y φ := by
  have hc := (clampBeltC2_properties hε0 hε_half).2.2 y hy
  dsimp [mkClampedWaveProfile3D]
  rw [hc.1, hc.2.1, hc.2.2]
  refine ⟨rfl, rfl, one_mul _, rfl, rfl, one_mul _, rfl, ?_, one_mul _, rfl⟩
  ring

private lemma le_of_le_add_mul_sqrt_two_eps {A B M : ℝ} (hM : 0 ≤ M)
    (h : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), A ≤ B + M * Real.sqrt (2 * ε)) :
    A ≤ B := by
  by_contra hlt
  have hd : 0 < A - B := sub_pos.mpr (lt_of_not_ge hlt)
  let ε : ℝ := min (1 / 4) (((A - B) / (2 * (M + 1))) ^ 2 / 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h2ε_le : 2 * ε ≤ ((A - B) / (2 * (M + 1))) ^ 2 := by
    have h1 : ε ≤ ((A - B) / (2 * (M + 1))) ^ 2 / 2 := min_le_right _ _
    linarith
  have hsqrt_le : Real.sqrt (2 * ε) ≤ (A - B) / (2 * (M + 1)) := by
    calc Real.sqrt (2 * ε)
        ≤ Real.sqrt (((A - B) / (2 * (M + 1))) ^ 2) := Real.sqrt_le_sqrt h2ε_le
      _ = (A - B) / (2 * (M + 1)) := Real.sqrt_sq (by positivity)
  have hm : M * Real.sqrt (2 * ε) ≤ (M + 1) * ((A - B) / (2 * (M + 1))) :=
    mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
  have hhalf : (M + 1) * ((A - B) / (2 * (M + 1))) = (A - B) / 2 := by
    field_simp [show (M + 1 : ℝ) ≠ 0 by positivity]
  have hε_ineq := h ε ⟨hε0, hε_half⟩
  linarith

private lemma singular_wave_flux_on_belt {a b y₁ y₂ : ℝ}
    (P : C2ZeroMeanWaveProfile3D a b) {wp : ℝ → ℝ}
    (hwp_cont : Continuous wp) (σ_side Ω_rot k C_ang τ : ℝ) :
    (Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveFy P σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2) ∧
    (Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDiv3 P wp σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2) ∧
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      collarWaveDiv3 P wp σ_side Ω_rot k C_ang τ t y φ) =
    ∫ t in a..b,
      ((∫ φ in (0 : ℝ)..(2 * Real.pi), collarWaveFy P σ_side Ω_rot k C_ang τ t y₂ φ) -
       (∫ φ in (0 : ℝ)..(2 * Real.pi), collarWaveFy P σ_side Ω_rot k C_ang τ t y₁ φ)) := by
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
    dsimp [β]; ring
  have hFt_bdry : ∀ y φ : ℝ,
      collarWaveFt P wp σ_side Ω_rot k C_ang τ a y φ = 0 ∧
      collarWaveFt P wp σ_side Ω_rot k C_ang τ b y φ = 0 := by
    intro y φ
    rcases P.bdry_a y φ with ⟨va, vta, vya, vpa⟩
    rcases P.bdry_b y φ with ⟨vb, vtb, vyb, vpb⟩
    refine ⟨?_, ?_⟩ <;> dsimp [collarWaveFt, collarWaveDt]
    · rw [va, vta, vya, vpa]; ring
    · rw [vb, vtb, vyb, vpb]; ring
  have hFp_per : ∀ t y : ℝ,
      collarWaveFp P wp σ_side Ω_rot k C_ang τ t y (2 * Real.pi) =
      collarWaveFp P wp σ_side Ω_rot k C_ang τ t y 0 := by
    intro t y
    dsimp [collarWaveFp, collarWaveDt]
    rw [P.per_v t y, P.per_vt t y, P.per_vy t y, P.per_vp t y]
  refine ⟨hFy_cont, c3_add (c3_add hdFt_cont hdFy_cont) hdFp_cont, ?_⟩
  exact triple_integral_divergence_on_belt hFt_cont hFy_cont hdFt_cont hdFy_cont hdFp_cont
    hFt_deriv hFy_deriv hFp_deriv hFt_bdry hFp_per

private lemma belt_triple_integral_mono {a b y₁ y₂ : ℝ}
    (hab : a ≤ b) (hy12 : y₁ ≤ y₂)
    {G E R : ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
    (hE : Continuous fun p : ℝ × ℝ × ℝ => E p.1 p.2.1 p.2.2)
    (hR : Continuous fun p : ℝ × ℝ × ℝ => R p.1 p.2.1 p.2.2)
    (hphi : ∀ t ∈ Icc a b, ∀ y ∈ Icc y₁ y₂,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi), E t y φ)
    (hpt : ∀ t ∈ Icc a b, ∀ y ∈ Icc y₁ y₂, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      E t y φ ≤ R t y φ) :
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) ≤
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) := by
  have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hG_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => G p.1 p.2) :=
    hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hR_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => R p.1 p.2) :=
    hR.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hGp_c : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hG_pair 0 (2 * Real.pi)
  have hRp_c : Continuous (Function.uncurry fun t y =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hR_pair 0 (2 * Real.pi)
  have hGt_c : Continuous (fun t => ∫ y in y₁..y₂,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hGp_c y₁ y₂
  have hRt_c : Continuous (fun t => ∫ y in y₁..y₂,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hRp_c y₁ y₂
  apply integral_mono_on hab (hGt_c.intervalIntegrable _ _) (hRt_c.intervalIntegrable _ _)
  intro t ht
  have hGp_t : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    hGp_c.comp (continuous_const.prodMk continuous_id)
  have hRp_t : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    hRp_c.comp (continuous_const.prodMk continuous_id)
  apply integral_mono_on hy12 (hGp_t.intervalIntegrable _ _) (hRp_t.intervalIntegrable _ _)
  intro y hy
  refine le_trans (hphi t ht y hy) ?_
  apply integral_mono_on hpi_le
    ((hE.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    ((hR.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
  intro φ hφ
  exact hpt t ht y hy φ hφ

private lemma belt_triple_integral_four_sq_sub {a b y₁ y₂ : ℝ}
    {L D : ℝ → ℝ → ℝ → ℝ}
    (hL : Continuous fun p : ℝ × ℝ × ℝ => L p.1 p.2.1 p.2.2)
    (hD : Continuous fun p : ℝ × ℝ × ℝ => D p.1 p.2.1 p.2.2) :
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (4 * (L t y φ) ^ 2 - D t y φ)) =
    4 * (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) -
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) := by
  have h4L : Continuous fun p : ℝ × ℝ × ℝ => 4 * (L p.1 p.2.1 p.2.2) ^ 2 :=
    c3_cmul 4 (c3_pow hL 2)
  have hL2 : Continuous fun p : ℝ × ℝ × ℝ => (L p.1 p.2.1 p.2.2) ^ 2 := c3_pow hL 2
  have hD_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => D p.1 p.2) :=
    hD.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hL2_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => (L p.1 p.2) ^ 2) :=
    hL2.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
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
      (∫ y in y₁..y₂,
        (4 * (∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) -
          (∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ))) =
        4 * (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) -
          (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) := by
    intro t
    have hL_y : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) :=
      hL2_p.comp (continuous_const.prodMk continuous_id)
    have hD_y : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
      hD_p.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub ((hL_y.intervalIntegrable _ _).const_mul 4)
          (hD_y.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
  simp_rw [h2]
  have hL2_t : Continuous (fun t =>
      ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L t y φ) ^ 2) :=
    continuous_parametric_intervalIntegral_of_continuous' hL2_p y₁ y₂
  have hD_t : Continuous (fun t =>
      ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hD_p y₁ y₂
  rw [intervalIntegral.integral_sub ((hL2_t.intervalIntegrable _ _).const_mul 4)
        (hD_t.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]

private lemma continuous_parametric_slice_y {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (y₀ : ℝ) :
    Continuous (fun t => ∫ φ in (0 : ℝ)..(2 * Real.pi), F t y₀ φ) := by
  have hpair : Continuous (Function.uncurry fun t φ => F t y₀ φ) :=
    hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact continuous_parametric_intervalIntegral_of_continuous' hpair 0 (2 * Real.pi)

private lemma continuous_slice_ty {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) (t₀ y₀ : ℝ) :
    Continuous (fun φ => F t₀ y₀ φ) :=
  hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

private lemma full_triple_integral_le_belt_add_caps {a b ε M_G : ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    (hab : a ≤ b) (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hG_cont : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
    (hG_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      G t y φ ≤ M_G) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) ≤
      (∫ t in a..b, ∫ y in (-(1 - ε))..(1 - ε), ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) +
        4 * Real.pi * (b - a) * M_G * ε := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  let y₁ : ℝ := -(1 - ε)
  let y₂ : ℝ := 1 - ε
  have hy12 : y₁ ≤ y₂ := by dsimp [y₁, y₂]; linarith
  have hm1_y1 : -1 ≤ y₁ := by dsimp [y₁]; linarith
  have hy2_1 : y₂ ≤ 1 := by dsimp [y₂]; linarith
  let FG : ℝ → ℝ → ℝ := fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ
  have hG_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => G p.1 p.2) := by
    have h : (Function.uncurry fun p : ℝ × ℝ => G p.1 p.2) =
        fun q : (ℝ × ℝ) × ℝ => G q.1.1 q.1.2 q.2 := rfl
    rw [h]
    exact hG_cont.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hFG_c : Continuous (Function.uncurry FG) :=
    continuous_parametric_intervalIntegral_of_continuous' hG_pair 0 (2 * Real.pi)
  have hFG_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, FG t y ≤ 2 * Real.pi * M_G := by
    intro t ht y hy
    have hc : 2 * Real.pi * M_G = ∫ _φ in (0 : ℝ)..(2 * Real.pi), M_G := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hc]
    exact integral_mono_on hpi_pos.le
      ((continuous_slice_ty hG_cont t y).intervalIntegrable _ _)
      intervalIntegrable_const fun φ hφ => hG_ub t ht y hy φ hφ
  have hFG_t_full : Continuous (fun t => ∫ y in (-1 : ℝ)..1, FG t y) :=
    continuous_parametric_intervalIntegral_of_continuous' hFG_c (-1) 1
  have hFG_t_belt : Continuous (fun t => ∫ y in y₁..y₂, FG t y) :=
    continuous_parametric_intervalIntegral_of_continuous' hFG_c y₁ y₂
  have hrhs_eq :
      (∫ t in a..b, ∫ y in y₁..y₂, FG t y) + 4 * Real.pi * (b - a) * M_G * ε =
        ∫ t in a..b, ((∫ y in y₁..y₂, FG t y) + 4 * Real.pi * M_G * ε) := by
    rw [intervalIntegral.integral_add (hFG_t_belt.intervalIntegrable a b) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    ring
  change (∫ t in a..b, ∫ y in (-1 : ℝ)..1, FG t y) ≤
    (∫ t in a..b, ∫ y in y₁..y₂, FG t y) + 4 * Real.pi * (b - a) * M_G * ε
  rw [hrhs_eq]
  apply integral_mono_on hab (hFG_t_full.intervalIntegrable a b)
    ((hFG_t_belt.intervalIntegrable a b).add intervalIntegrable_const)
  intro t ht
  have hFG_y : Continuous (FG t) := hFG_c.comp (continuous_const.prodMk continuous_id)
  have hi : ∀ u v : ℝ, IntervalIntegrable (FG t) volume u v := fun u v => hFG_y.intervalIntegrable u v
  have hsp :
      (∫ y in (-1 : ℝ)..1, FG t y) =
        (∫ y in (-1 : ℝ)..y₁, FG t y) + (∫ y in y₁..y₂, FG t y) + (∫ y in y₂..1, FG t y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) y₂) (hi y₂ 1),
        ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) y₁) (hi y₁ y₂)]
  have hcap1 : (∫ y in (-1 : ℝ)..y₁, FG t y) ≤ 2 * Real.pi * M_G * ε := by
    have hc : 2 * Real.pi * M_G * ε = ∫ _y in (-1 : ℝ)..y₁, (2 * Real.pi * M_G) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [y₁]; ring
    rw [hc]
    exact integral_mono_on hm1_y1 (hi (-1) y₁) intervalIntegrable_const
      fun y hy => hFG_ub t ht y ⟨hy.1, le_trans hy.2 (le_trans hy12 hy2_1)⟩
  have hcap2 : (∫ y in y₂..1, FG t y) ≤ 2 * Real.pi * M_G * ε := by
    have hc : 2 * Real.pi * M_G * ε = ∫ _y in y₂..1, (2 * Real.pi * M_G) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [y₂]; ring
    rw [hc]
    exact integral_mono_on hy2_1 (hi y₂ 1) intervalIntegrable_const
      fun y hy => hFG_ub t ht y ⟨le_trans hm1_y1 (le_trans hy12 hy.1), hy.2⟩
  linarith only [hsp, hcap1, hcap2]

/-- **Pole-Free `S²` Two-Sided (`σ_side² = 1`) 3D Perturbed Singular Wave Carleman Theorem
(`0 sorry`)**:
Proves the full `[a, b] × [-1, 1] × [0, 2π]` singular radial Carleman inequality for any pole-free
`S²` profile `S : C2SphereZeroMeanWaveProfile3D a b wp₀` (`wp₀` continuous and `≥ 0` on `[-1, 1]`,
representing the singular spherical azimuthal weight `wp₀(y) / (1 - y²)` without requiring `vy` or
`vyy` to be finite at the poles `y = ±1`), via interior `C²`-clamped belt integration on
`[-(1 - ε), 1 - ε]` where the meridian boundary flux vanishes as `O(√ε)` as `ε → 0⁺`. -/
theorem weighted_two_sided_sphere_singular_wave_carleman_3d {a b : ℝ} {wp₀ : ℝ → ℝ}
    (S : C2SphereZeroMeanWaveProfile3D a b wp₀)
    {L_op R_1 : ℝ → ℝ → ℝ → ℝ}
    {σ_side Ω_rot k K₀ C_pert τ : ℝ}
    (hab : a ≤ b) (hb0 : b ≤ 0)
    (hσ : σ_side ^ 2 = 1) (hΩ : Ω_rot ≠ 0)
    (hK₀ : 0 < K₀) (hk : |k| ≤ K₀) (hCp : 0 ≤ C_pert)
    (hwp₀_cont : Continuous wp₀) (hwp₀_nonneg : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp₀ y)
    (hLop_cont : Continuous fun p : ℝ × ℝ × ℝ => L_op p.1 p.2.1 p.2.2)
    (hb_small : Real.exp b ≤ |Ω_rot| / (4 * K₀))
    (hτ_lin : 16 * C_pert + 4 * (8 * C_pert + 2) + 8 ≤ τ)
    (hτ_rot : (2 * (8 * C_pert + 2) + (8 * C_pert + 2) ^ 2 + 2) * τ ^ 2 ≤
      singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ))
    (h_op_le : ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |conjugatedSphereSingularWaveOp3D S σ_side Ω_rot k τ t y φ| ≤
        |L_op t y φ| + |R_1 t y φ|)
    (h_R1_le : ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (R_1 t y φ) ^ 2 ≤ C_pert *
        ((collarSphereWaveDt S σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * S.v t y φ) ^ 2 +
         Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vp t y φ) ^ 2 +
         (S.vy_norm t y φ) ^ 2 +
         wp₀ y * (S.vp_norm t y φ) ^ 2 +
         (S.v t y φ) ^ 2)) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (S.v t y φ) ^ 2 +
       (τ ^ 2 / 4) * (collarSphereWaveDt S σ_side Ω_rot k t y φ) ^ 2 +
       (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vp t y φ) ^ 2 +
       (S.vy_norm t y φ) ^ 2 +
       wp₀ y * (S.vp_norm t y φ) ^ 2)) ≤
    4 * ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      (L_op t y φ) ^ 2 := by
  have hτ_pos : 0 < τ := by linarith only [hCp, hτ_lin]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let C_ang : ℝ := 8 * C_pert + 2
  -- Define global continuous LHS integrand G_S and meridian flux factor B_fy
  let G_S : ℝ → ℝ → ℝ → ℝ := fun t y φ =>
    singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (S.v t y φ) ^ 2 +
    (τ ^ 2 / 4) * (collarSphereWaveDt S σ_side Ω_rot k t y φ) ^ 2 +
    (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vp t y φ) ^ 2 +
    (S.vy_norm t y φ) ^ 2 +
    wp₀ y * (S.vp_norm t y φ) ^ 2
  let B_fy : ℝ → ℝ → ℝ → ℝ := fun t y φ =>
    |S.vy_norm t y φ| *
      |2 * (2 * τ * carlemanWeightQ t * collarSphereWaveDt S σ_side Ω_rot k t y φ +
            τ * carlemanWeightQp t * S.v t y φ) -
       C_ang * S.v t y φ|
  have hβ_c : Continuous fun p : ℝ × ℝ × ℝ => twoSidedAxialDrift σ_side Ω_rot k p.1 :=
    (by unfold twoSidedAxialDrift; fun_prop :
      Continuous (twoSidedAxialDrift σ_side Ω_rot k)).comp continuous_fst
  have hq_c : Continuous fun p : ℝ × ℝ × ℝ => carlemanWeightQ p.1 :=
    (by unfold carlemanWeightQ; fun_prop : Continuous carlemanWeightQ).comp continuous_fst
  have hqp_c : Continuous fun p : ℝ × ℝ × ℝ => carlemanWeightQp p.1 :=
    (by unfold carlemanWeightQp; fun_prop : Continuous carlemanWeightQp).comp continuous_fst
  have cy3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hexp_m2t_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hSDt_c : Continuous fun p : ℝ × ℝ × ℝ =>
      collarSphereWaveDt S σ_side Ω_rot k p.1 p.2.1 p.2.2 :=
    c3_add S.cont_vt (c3_mul hβ_c S.cont_vp)
  have hGS_cont : Continuous fun p : ℝ × ℝ × ℝ => G_S p.1 p.2.1 p.2.2 :=
    c3_add (c3_add (c3_add (c3_add
      (c3_cmul (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) (c3_pow S.cont_v 2))
      (c3_cmul (τ ^ 2 / 4) (c3_pow hSDt_c 2)))
      (c3_mul (c3_cmul ((τ / 4) * Ω_rot ^ 2) hexp_m2t_c) (c3_pow S.cont_vp 2)))
      (c3_pow S.cont_vy_norm 2))
      (c3_mul (hwp₀_cont.comp cy3) (c3_pow S.cont_vp_norm 2))
  have hBfy_cont : Continuous fun p : ℝ × ℝ × ℝ => B_fy p.1 p.2.1 p.2.2 :=
    S.cont_vy_norm.abs.mul
      ((c3_sub
        (c3_cmul 2 (c3_add (c3_mul (c3_cmul (2 * τ) hq_c) hSDt_c)
          (c3_mul (c3_cmul τ hqp_c) S.cont_v)))
        (c3_cmul C_ang S.cont_v)).abs)
  -- Uniform upper bounds M_G, M_B on compact box [a, b] × [-1, 1] × [0, 2π]
  let K_box : Set (ℝ × ℝ × ℝ) := Icc a b ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi))
  have hK_compact : IsCompact K_box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : K_box.Nonempty :=
    ⟨(a, (-1, 0)), ⟨le_rfl, hab⟩, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, hpi_pos.le⟩⟩
  obtain ⟨p_G, hpG_mem, hMG_max⟩ :=
    hK_compact.exists_isMaxOn hK_ne hGS_cont.continuousOn
  obtain ⟨p_B, hpB_mem, hMB_max⟩ :=
    hK_compact.exists_isMaxOn hK_ne hBfy_cont.continuousOn
  let M_G : ℝ := max 0 (G_S p_G.1 p_G.2.1 p_G.2.2)
  let M_B : ℝ := max 0 (B_fy p_B.1 p_B.2.1 p_B.2.2)
  have hMG_nn : 0 ≤ M_G := le_max_left _ _
  have hMB_nn : 0 ≤ M_B := le_max_left _ _
  have hGS_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      G_S t y φ ≤ M_G := by
    intro t ht y hy φ hφ
    have h1 : G_S t y φ ≤ G_S p_G.1 p_G.2.1 p_G.2.2 := @hMG_max (t, y, φ) ⟨ht, hy, hφ⟩
    exact le_trans h1 (le_max_right _ _)
  have hBfy_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      B_fy t y φ ≤ M_B := by
    intro t ht y hy φ hφ
    have h1 : B_fy t y φ ≤ B_fy p_B.1 p_B.2.1 p_B.2.2 := @hMB_max (t, y, φ) ⟨ht, hy, hφ⟩
    exact le_trans h1 (le_max_right _ _)
  let M_tot : ℝ := 4 * Real.pi * (b - a) * (M_G + M_B)
  have hMtot_nn : 0 ≤ M_tot :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) (add_nonneg hMG_nn hMB_nn)
  apply le_of_le_add_mul_sqrt_two_eps hMtot_nn
  intro ε hε
  rcases hε with ⟨hε0, hε_half⟩
  let y₁ : ℝ := -(1 - ε)
  let y₂ : ℝ := 1 - ε
  have hy12 : y₁ ≤ y₂ := by dsimp [y₁, y₂]; linarith
  have hm1_y1 : -1 ≤ y₁ := by dsimp [y₁]; linarith
  have hy2_1 : y₂ ≤ 1 := by dsimp [y₂]; linarith
  have hbelt_Ioo : ∀ y ∈ Icc y₁ y₂, y ∈ Ioo (-1 : ℝ) 1 :=
    fun y hy => ⟨by dsimp [y₁] at hy; linarith [hy.1], by dsimp [y₂] at hy; linarith [hy.2]⟩
  -- Construct C²-clamped wave profile P_ε (opaque via obtain) and smooth weight wp_ε
  obtain ⟨P_ε, hP_belt⟩ :
      ∃ P_ε : C2ZeroMeanWaveProfile3D a b,
        ∀ (t : ℝ) {y : ℝ}, y ∈ Icc y₁ y₂ → ∀ (φ : ℝ),
          P_ε.v t y φ = S.v t y φ ∧
          P_ε.vt t y φ = S.vt t y φ ∧
          P_ε.vy t y φ = S.vy t y φ ∧
          P_ε.vp t y φ = S.vp t y φ ∧
          P_ε.vtt t y φ = S.vtt t y φ ∧
          P_ε.vty t y φ = S.vty t y φ ∧
          P_ε.vtp t y φ = S.vtp t y φ ∧
          P_ε.vyy t y φ = S.vyy t y φ ∧
          P_ε.vyp t y φ = S.vyp t y φ ∧
          P_ε.vpp t y φ = S.vpp t y φ :=
    ⟨mkClampedWaveProfile3D S hε0 hε_half,
     fun t {_} hy φ => mkClampedWaveProfile3D_on_belt S hε0 hε_half t hy φ⟩
  let wp_ε : ℝ → ℝ := fun y => wp₀ (clampBeltC2 ε y) / (1 - (clampBeltC2 ε y) ^ 2)
  have hc_prop := clampBeltC2_properties hε0 hε_half
  have hden_pos : ∀ y : ℝ, 0 < 1 - (clampBeltC2 ε y) ^ 2 := by
    intro y
    have hb := hc_prop.2.1 y
    nlinarith [hb.1, hb.2]
  have hwpε_cont : Continuous wp_ε :=
    (hwp₀_cont.comp (continuous_clampBeltC2 ε)).div
      (continuous_const.sub ((continuous_clampBeltC2 ε).pow 2))
      (fun y => (hden_pos y).ne')
  have hwpε_nn : ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ wp_ε y := fun y _ => by
    have hb := hc_prop.2.1 y
    exact div_nonneg (hwp₀_nonneg (clampBeltC2 ε y) ⟨hb.1.le, hb.2.le⟩) (hden_pos y).le
  -- Agreement of G_S and P_ε energy density on the belt y ∈ [y₁, y₂]
  have hbelt_ang : ∀ t : ℝ, ∀ y ∈ Icc y₁ y₂, ∀ φ : ℝ,
      (1 - y ^ 2) * (P_ε.vy t y φ) ^ 2 + wp_ε y * (P_ε.vp t y φ) ^ 2 =
        (S.vy_norm t y φ) ^ 2 + wp₀ y * (S.vp_norm t y φ) ^ 2 := by
    intro t y hy φ
    have hy_o := hbelt_Ioo y hy
    have h1my2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy_o.1, hy_o.2]
    have hP_eq := hP_belt t hy φ
    have hc_eq := (hc_prop.2.2 y hy).1
    have hvy_n := S.vy_norm_eq t y hy_o φ
    have hvp_n := S.vp_norm_eq t y hy_o φ
    have hsq_sqrt : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1my2_pos.le
    dsimp only [wp_ε]
    rw [hP_eq.2.2.1, hP_eq.2.2.2.1, hc_eq, hvy_n, hvp_n, mul_pow, mul_pow, hsq_sqrt]
    field_simp [h1my2_pos.ne']
  have hFlux := singular_wave_flux_on_belt (y₁ := y₁) (y₂ := y₂) P_ε hwpε_cont
    σ_side Ω_rot k C_ang τ
  let L_goal_ε : ℝ → ℝ → ℝ → ℝ := fun t y φ =>
    singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ) * (P_ε.v t y φ) ^ 2 +
    (τ ^ 2 / 4) * (collarWaveDt P_ε σ_side Ω_rot k t y φ) ^ 2 +
    (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P_ε.vp t y φ) ^ 2 +
    (1 - y ^ 2) * (P_ε.vy t y φ) ^ 2 +
    wp_ε y * (P_ε.vp t y φ) ^ 2
  have hDtε_c : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveDt P_ε σ_side Ω_rot k p.1 p.2.1 p.2.2 :=
    c3_add P_ε.cont_vt (c3_mul hβ_c P_ε.cont_vp)
  have hwy_c : Continuous fun p : ℝ × ℝ × ℝ => 1 - p.2.1 ^ 2 :=
    c3_sub continuous_const (c3_pow cy3 2)
  have hLgoalε_c : Continuous fun p : ℝ × ℝ × ℝ => L_goal_ε p.1 p.2.1 p.2.2 :=
    c3_add (c3_add (c3_add (c3_add
      (c3_cmul (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) (c3_pow P_ε.cont_v 2))
      (c3_cmul (τ ^ 2 / 4) (c3_pow hDtε_c 2)))
      (c3_mul (c3_cmul ((τ / 4) * Ω_rot ^ 2) hexp_m2t_c) (c3_pow P_ε.cont_vp 2)))
      (c3_mul hwy_c (c3_pow P_ε.cont_vy 2)))
      (c3_mul (hwpε_cont.comp cy3) (c3_pow P_ε.cont_vp 2))
  have hEptε_c : Continuous fun p : ℝ × ℝ × ℝ =>
      collarWaveEpt P_ε wp_ε σ_side Ω_rot k C_pert C_ang τ p.1 p.2.1 p.2.2 := by
    dsimp only [collarWaveEpt]
    have hexp_half_c : Continuous fun p : ℝ × ℝ × ℝ => Real.exp (p.1 / 2) :=
      Real.continuous_exp.comp (continuous_fst.div_const 2)
    exact c3_add (c3_add
      (c3_mul (c3_sub (c3_cmul ((1 / 4 : ℝ) * τ ^ 3) hexp_half_c) continuous_const)
        (c3_pow P_ε.cont_v 2))
      (c3_mul (c3_cmul ((1 / 2 : ℝ) * τ * Ω_rot ^ 2) hexp_m2t_c) (c3_pow P_ε.cont_vp 2)))
      (c3_add (c3_add (c3_add
        (c3_cmul (τ ^ 2 / 4) (c3_pow hDtε_c 2))
        (c3_mul (c3_cmul ((τ / 4) * Ω_rot ^ 2) hexp_m2t_c) (c3_pow P_ε.cont_vp 2)))
        (c3_mul hwy_c (c3_pow P_ε.cont_vy 2)))
        (c3_mul (hwpε_cont.comp cy3) (c3_pow P_ε.cont_vp 2)))
  have hRHSε_c : Continuous fun p : ℝ × ℝ × ℝ =>
      4 * (L_op p.1 p.2.1 p.2.2) ^ 2 -
        collarWaveDiv3 P_ε wp_ε σ_side Ω_rot k C_ang τ p.1 p.2.1 p.2.2 :=
    c3_sub (c3_cmul 4 (c3_pow hLop_cont 2)) hFlux.2.1
  -- φ-integral Wirtinger + AM-GM step on the belt y ∈ [y₁, y₂]
  have h_phi_ineq : ∀ t ∈ Icc a b, ∀ y ∈ Icc y₁ y₂,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), L_goal_ε t y φ) ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          collarWaveEpt P_ε wp_ε σ_side Ω_rot k C_pert C_ang τ t y φ := by
    intro t ht y hy
    have ht0 : t ≤ 0 := le_trans ht.2 hb0
    have hv_c : Continuous (P_ε.v t y) :=
      P_ε.cont_v.comp ((continuous_const : Continuous fun _ : ℝ => t).prodMk
        ((continuous_const : Continuous fun _ : ℝ => y).prodMk continuous_id))
    have hvp_c : Continuous (P_ε.vp t y) :=
      P_ε.cont_vp.comp ((continuous_const : Continuous fun _ : ℝ => t).prodMk
        ((continuous_const : Continuous fun _ : ℝ => y).prodMk continuous_id))
    have hwirt := wirtinger_poincare_zero_mean_two_pi hv_c hvp_c
      (fun φ _ => P_ε.deriv_v_p t y φ)
      (P_ε.zero_mean t ht y ⟨le_trans hm1_y1 hy.1, le_trans hy.2 hy2_1⟩)
    have hΩ_eff_ne : |Ω_rot| / (Real.sqrt 2 * Real.pi) ≠ 0 :=
      div_ne_zero (abs_pos.mpr hΩ).ne' (by positivity)
    have hamgm := singular_radial_am_gm_gain hτ_pos hΩ_eff_ne (Real.exp_pos t)
    have hΩ_eff_abs : |(|Ω_rot| / (Real.sqrt 2 * Real.pi))| = |Ω_rot| / (Real.sqrt 2 * Real.pi) :=
      abs_of_pos (div_pos (abs_pos.mpr hΩ) (by positivity))
    have hΩ_eff_sq : (|Ω_rot| / (Real.sqrt 2 * Real.pi)) ^ 2 = Ω_rot ^ 2 / (2 * Real.pi ^ 2) := by
      rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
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
      (τ ^ 2 / 4) * (collarWaveDt P_ε σ_side Ω_rot k t y φ) ^ 2 +
      (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P_ε.vp t y φ) ^ 2 +
      (1 - y ^ 2) * (P_ε.vy t y φ) ^ 2 +
      wp_ε y * (P_ε.vp t y φ) ^ 2
    have htail_c : Continuous tail := by
      dsimp only [tail]
      have hDt_p : Continuous (collarWaveDt P_ε σ_side Ω_rot k t y) :=
        hDtε_c.comp ((continuous_const : Continuous fun _ : ℝ => t).prodMk
          ((continuous_const : Continuous fun _ : ℝ => y).prodMk continuous_id))
      have hvy_p : Continuous (P_ε.vy t y) :=
        P_ε.cont_vy.comp ((continuous_const : Continuous fun _ : ℝ => t).prodMk
          ((continuous_const : Continuous fun _ : ℝ => y).prodMk continuous_id))
      exact ((((hDt_p.pow 2).const_mul _).add
        ((hvp_c.pow 2).const_mul _)).add
        ((hvy_p.pow 2).const_mul _)).add
        ((hvp_c.pow 2).const_mul _)
    have htail_int : IntervalIntegrable tail volume 0 (2 * Real.pi) :=
      htail_c.intervalIntegrable _ _
    have hv2_int : IntervalIntegrable (fun φ => (P_ε.v t y φ) ^ 2) volume 0 (2 * Real.pi) :=
      (hv_c.pow 2).intervalIntegrable _ _
    have hvp2_int : IntervalIntegrable (fun φ => (P_ε.vp t y φ) ^ 2) volume 0 (2 * Real.pi) :=
      (hvp_c.pow 2).intervalIntegrable _ _
    have hL_split :
        (∫ φ in (0 : ℝ)..(2 * Real.pi), L_goal_ε t y φ) =
        (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.v t y φ) ^ 2) +
        (∫ φ in (0 : ℝ)..(2 * Real.pi), tail φ) := by
      have hfn : (fun φ => L_goal_ε t y φ) =
          (fun φ => (singularWaveCarlemanRotConst Ω_rot * τ ^ (13 / 5 : ℝ)) *
            (P_ε.v t y φ) ^ 2 + tail φ) := by
        ext φ; dsimp [L_goal_ε, tail]; ring
      rw [hfn, intervalIntegral.integral_add (hv2_int.const_mul _) htail_int,
          intervalIntegral.integral_const_mul]
    let cv_E : ℝ := (1 / 4 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
      ((C_ang + 8 * C_pert + (1 / 16 : ℝ)) * τ ^ 2 + (1 / 16 : ℝ) * τ +
        (C_ang ^ 2 / 2 + 4 * C_pert))
    let cvp_E : ℝ := (1 / 2 : ℝ) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)
    have hE_split :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          collarWaveEpt P_ε wp_ε σ_side Ω_rot k C_pert C_ang τ t y φ) =
        cv_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.v t y φ) ^ 2) +
        cvp_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.vp t y φ) ^ 2) +
        (∫ φ in (0 : ℝ)..(2 * Real.pi), tail φ) := by
      have hfn :
          (fun φ => collarWaveEpt P_ε wp_ε σ_side Ω_rot k C_pert C_ang τ t y φ) =
          (fun φ => (cv_E * (P_ε.v t y φ) ^ 2 + cvp_E * (P_ε.vp t y φ) ^ 2) + tail φ) := by
        ext φ; dsimp [collarWaveEpt, tail, cv_E, cvp_E]
      rw [hfn, intervalIntegral.integral_add
            ((hv2_int.const_mul _).add (hvp2_int.const_mul _)) htail_int,
          intervalIntegral.integral_add (hv2_int.const_mul _) (hvp2_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hL_split, hE_split]
    have hv2_nn : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.v t y φ) ^ 2 :=
      intervalIntegral.integral_nonneg hpi_pos.le (fun _ _ => sq_nonneg _)
    have hwirt_scaled :
        ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.v t y φ) ^ 2) ≤
        cvp_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.vp t y φ) ^ 2) := by
      have hc_nn : 0 ≤ (1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) := by positivity
      have hm := mul_le_mul_of_nonneg_left hwirt hc_nn
      have hident : ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)) *
          (4 * Real.pi ^ 2 * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (P_ε.vp t y ξ) ^ 2) =
          cvp_E * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (P_ε.vp t y ξ) ^ 2 := by
        dsimp [cvp_E]; field_simp [Real.pi_ne_zero]; ring
      linarith only [hm, hident]
    have hcomb := mul_le_mul_of_nonneg_right hv_coeff_le hv2_nn
    have hcomb_exp :
        ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t) + cv_E) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.v t y φ) ^ 2) =
        ((1 / (8 * Real.pi ^ 2)) * τ * Ω_rot ^ 2 * Real.exp (-2 * t)) *
          (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.v t y φ) ^ 2) +
        cv_E * (∫ φ in (0 : ℝ)..(2 * Real.pi), (P_ε.v t y φ) ^ 2) := by ring
    dsimp [cv_E] at hcomb_exp ⊢
    linarith only [hwirt_scaled, hcomb, hcomb_exp]
  -- Pointwise Carleman lower bound on the belt y ∈ [y₁, y₂]
  have h_pt_belt : ∀ t ∈ Icc a b, ∀ y ∈ Icc y₁ y₂, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      collarWaveEpt P_ε wp_ε σ_side Ω_rot k C_pert C_ang τ t y φ ≤
        4 * (L_op t y φ) ^ 2 -
          collarWaveDiv3 P_ε wp_ε σ_side Ω_rot k C_ang τ t y φ := by
    intro t ht y hy φ hφ
    have hy_o := hbelt_Ioo y hy
    have hy_c : y ∈ Icc (-1 : ℝ) 1 := ⟨hy_o.1.le, hy_o.2.le⟩
    have hP_eq := hP_belt t hy φ
    have hc_eq := (hc_prop.2.2 y hy).1
    have hop_match :
        conjugatedSingularWaveOp3D P_ε wp_ε σ_side Ω_rot k τ t y φ =
          conjugatedSphereSingularWaveOp3D S σ_side Ω_rot k τ t y φ := by
      unfold conjugatedSingularWaveOp3D conjugatedSphereSingularWaveOp3D
      dsimp only [wp_ε]
      rw [hP_eq.1, hP_eq.2.1, hP_eq.2.2.1, hP_eq.2.2.2.1, hP_eq.2.2.2.2.1,
          hP_eq.2.2.2.2.2.2.1, hP_eq.2.2.2.2.2.2.2.1, hP_eq.2.2.2.2.2.2.2.2.2,
          hc_eq, S.ang_lap_eq t y hy_o φ]
    have hDt_match :
        collarWaveDt P_ε σ_side Ω_rot k t y φ =
          collarSphereWaveDt S σ_side Ω_rot k t y φ := by
      unfold collarWaveDt collarSphereWaveDt
      rw [hP_eq.2.1, hP_eq.2.2.2.1]
    have hR1_belt :
        (R_1 t y φ) ^ 2 ≤ C_pert *
          ((collarWaveDt P_ε σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * P_ε.v t y φ) ^ 2 +
           Ω_rot ^ 2 * Real.exp (-2 * t) * (P_ε.vp t y φ) ^ 2 +
           (1 - y ^ 2) * (P_ε.vy t y φ) ^ 2 +
           wp_ε y * (P_ε.vp t y φ) ^ 2 +
           (P_ε.v t y φ) ^ 2) := by
      have hang := hbelt_ang t y hy φ
      have h1 := h_R1_le t ht y hy_o φ hφ
      have hv_eq : P_ε.v t y φ = S.v t y φ := hP_eq.1
      have hvp_eq : P_ε.vp t y φ = S.vp t y φ := hP_eq.2.2.2.1
      rw [hDt_match, hv_eq]
      have hsum_eq :
          (collarSphereWaveDt S σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * S.v t y φ) ^ 2 +
            Ω_rot ^ 2 * Real.exp (-2 * t) * (P_ε.vp t y φ) ^ 2 +
            (1 - y ^ 2) * (P_ε.vy t y φ) ^ 2 +
            wp_ε y * (P_ε.vp t y φ) ^ 2 +
            (S.v t y φ) ^ 2 =
          (collarSphereWaveDt S σ_side Ω_rot k t y φ + τ * carlemanWeightQ t * S.v t y φ) ^ 2 +
            Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vp t y φ) ^ 2 +
            (S.vy_norm t y φ) ^ 2 +
            wp₀ y * (S.vp_norm t y φ) ^ 2 +
            (S.v t y φ) ^ 2 := by
        have hvp2 : Ω_rot ^ 2 * Real.exp (-2 * t) * (P_ε.vp t y φ) ^ 2 =
            Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vp t y φ) ^ 2 := by rw [hvp_eq]
        linarith only [hang, hvp2]
      rw [hsum_eq]
      exact h1
    have hop_belt :
        |conjugatedSingularWaveOp3D P_ε wp_ε σ_side Ω_rot k τ t y φ| ≤
          |L_op t y φ| + |R_1 t y φ| := by
      rw [hop_match]
      exact h_op_le t ht y hy_o φ hφ
    exact singular_wave_pointwise_carleman_lower_bound P_ε hb0 hσ hK₀ hk hCp
      hwpε_nn hb_small hτ_lin ht hy_c hop_belt hR1_belt
  have h_belt_ineq := belt_triple_integral_mono hab hy12
    hLgoalε_c hEptε_c hRHSε_c h_phi_ineq h_pt_belt
  rw [belt_triple_integral_four_sq_sub hLop_cont hFlux.2.1, hFlux.2.2] at h_belt_ineq
  -- Match belt LHS integral of L_goal_ε to belt LHS integral of G_S
  have hGS_belt_eq :
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), L_goal_ε t y φ) =
        ∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), G_S t y φ := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hy12] at hy
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hP_eq := hP_belt t hy φ
    have hv_eq : P_ε.v t y φ = S.v t y φ := hP_eq.1
    have hvt_eq : P_ε.vt t y φ = S.vt t y φ := hP_eq.2.1
    have hvp_eq : P_ε.vp t y φ = S.vp t y φ := hP_eq.2.2.2.1
    have hang := hbelt_ang t y hy φ
    dsimp only [L_goal_ε, G_S, collarWaveDt, collarSphereWaveDt]
    rw [hv_eq, hvt_eq]
    have hvp2 : (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (P_ε.vp t y φ) ^ 2 =
        (τ / 4) * Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vp t y φ) ^ 2 := by rw [hvp_eq]
    have hdt2 : (τ ^ 2 / 4) * (S.vt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * P_ε.vp t y φ) ^ 2 =
        (τ ^ 2 / 4) * (S.vt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * S.vp t y φ) ^ 2 := by
      rw [hvp_eq]
    linarith only [hang, hvp2, hdt2]
  rw [hGS_belt_eq] at h_belt_ineq
  -- Bound meridian boundary flux |-∫_a^b (∫ Fy(y₂) - ∫ Fy(y₁))| ≤ 4π (b - a) M_B √(2 ε)
  have hFy_pt_ub : ∀ t ∈ Icc a b, ∀ y ∈ ({y₁, y₂} : Set ℝ), ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |collarWaveFy P_ε σ_side Ω_rot k C_ang τ t y φ| ≤ M_B * Real.sqrt (2 * ε) := by
    intro t ht y hy_end φ hφ
    have hy_belt : y ∈ Icc y₁ y₂ := by
      rcases hy_end with rfl | rfl
      · exact ⟨le_rfl, hy12⟩
      · exact ⟨hy12, le_rfl⟩
    have hy_o := hbelt_Ioo y hy_belt
    have h1my2_le : 1 - y ^ 2 ≤ 2 * ε := by
      rcases hy_end with rfl | rfl <;> (dsimp [y₁, y₂]; nlinarith [sq_nonneg ε])
    have h1my2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy_o.1, hy_o.2]
    have hP_eq := hP_belt t hy_belt φ
    have hvy_n := S.vy_norm_eq t y hy_o φ
    have hfactor :
        (1 - y ^ 2) * P_ε.vy t y φ = Real.sqrt (1 - y ^ 2) * S.vy_norm t y φ := by
      rw [hP_eq.2.2.1, hvy_n]
      calc (1 - y ^ 2) * S.vy t y φ
          = (Real.sqrt (1 - y ^ 2)) ^ 2 * S.vy t y φ := by rw [Real.sq_sqrt h1my2_pos.le]
        _ = Real.sqrt (1 - y ^ 2) * (Real.sqrt (1 - y ^ 2) * S.vy t y φ) := by ring
    have hFy_rew :
        collarWaveFy P_ε σ_side Ω_rot k C_ang τ t y φ =
          Real.sqrt (1 - y ^ 2) * (S.vy_norm t y φ *
            (2 * (2 * τ * carlemanWeightQ t * collarSphereWaveDt S σ_side Ω_rot k t y φ +
                  τ * carlemanWeightQp t * S.v t y φ) -
             C_ang * S.v t y φ)) := by
      unfold collarWaveFy collarWaveA collarWaveDt collarSphereWaveDt
      have h1 :
          2 * (1 - y ^ 2) * P_ε.vy t y φ *
              (2 * τ * carlemanWeightQ t *
                (P_ε.vt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * P_ε.vp t y φ) +
               τ * carlemanWeightQp t * P_ε.v t y φ) -
            C_ang * ((1 - y ^ 2) * P_ε.v t y φ * P_ε.vy t y φ) =
          ((1 - y ^ 2) * P_ε.vy t y φ) *
            (2 * (2 * τ * carlemanWeightQ t *
                (P_ε.vt t y φ + twoSidedAxialDrift σ_side Ω_rot k t * P_ε.vp t y φ) +
               τ * carlemanWeightQp t * P_ε.v t y φ) -
             C_ang * P_ε.v t y φ) := by ring
      rw [h1, hfactor, hP_eq.1, hP_eq.2.1, hP_eq.2.2.2.1]
      ring
    rw [hFy_rew, abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr h1my2_pos)]
    calc Real.sqrt (1 - y ^ 2) * (|S.vy_norm t y φ| *
            |2 * (2 * τ * carlemanWeightQ t * collarSphereWaveDt S σ_side Ω_rot k t y φ +
                  τ * carlemanWeightQp t * S.v t y φ) - C_ang * S.v t y φ|)
        ≤ Real.sqrt (2 * ε) * M_B :=
          mul_le_mul (Real.sqrt_le_sqrt h1my2_le)
            (hBfy_ub t ht y ⟨hy_o.1.le, hy_o.2.le⟩ φ hφ) (by positivity) (Real.sqrt_nonneg _)
      _ = M_B * Real.sqrt (2 * ε) := mul_comm _ _
  have hFy_int_lb :
      -(4 * Real.pi * (b - a) * M_B * Real.sqrt (2 * ε)) ≤
        ∫ t in a..b,
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), collarWaveFy P_ε σ_side Ω_rot k C_ang τ t y₂ φ) -
           (∫ φ in (0 : ℝ)..(2 * Real.pi), collarWaveFy P_ε σ_side Ω_rot k C_ang τ t y₁ φ)) := by
    have hc_fy2 := continuous_parametric_slice_y hFlux.1 y₂
    have hc_fy1 := continuous_parametric_slice_y hFlux.1 y₁
    have hconst :
        -(4 * Real.pi * (b - a) * M_B * Real.sqrt (2 * ε)) =
          ∫ _t in a..b, (-(4 * Real.pi * M_B * Real.sqrt (2 * ε))) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst]
    apply integral_mono_on hab intervalIntegrable_const
      ((hc_fy2.intervalIntegrable a b).sub (hc_fy1.intervalIntegrable a b))
    intro t ht
    have hφ2 :
        -(2 * Real.pi * M_B * Real.sqrt (2 * ε)) ≤
          ∫ φ in (0 : ℝ)..(2 * Real.pi), collarWaveFy P_ε σ_side Ω_rot k C_ang τ t y₂ φ := by
      have hc : -(2 * Real.pi * M_B * Real.sqrt (2 * ε)) =
          ∫ _φ in (0 : ℝ)..(2 * Real.pi), (-(M_B * Real.sqrt (2 * ε))) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      rw [hc]
      exact integral_mono_on hpi_pos.le intervalIntegrable_const
        ((continuous_slice_ty hFlux.1 t y₂).intervalIntegrable _ _)
        fun φ hφ => neg_le_of_abs_le (hFy_pt_ub t ht y₂ (Or.inr rfl) φ hφ)
    have hφ1 :
        (∫ φ in (0 : ℝ)..(2 * Real.pi), collarWaveFy P_ε σ_side Ω_rot k C_ang τ t y₁ φ) ≤
          2 * Real.pi * M_B * Real.sqrt (2 * ε) := by
      have hc : 2 * Real.pi * M_B * Real.sqrt (2 * ε) =
          ∫ _φ in (0 : ℝ)..(2 * Real.pi), (M_B * Real.sqrt (2 * ε)) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      rw [hc]
      exact integral_mono_on hpi_pos.le
        ((continuous_slice_ty hFlux.1 t y₁).intervalIntegrable _ _)
        intervalIntegrable_const
        fun φ hφ => le_of_abs_le (hFy_pt_ub t ht y₁ (Or.inl rfl) φ hφ)
    linarith only [hφ1, hφ2]
  -- Bound RHS belt integral of L_op² by full [-1, 1] integral of L_op²
  have hLop_belt_le :
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L_op t y φ) ^ 2) ≤
        ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), (L_op t y φ) ^ 2 := by
    let FL : ℝ → ℝ → ℝ := fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), (L_op t y φ) ^ 2
    have hL2_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => fun φ => (L_op p.1 p.2 φ) ^ 2) :=
      (hLop_cont.pow 2).comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
    have hFL_c : Continuous (Function.uncurry FL) :=
      continuous_parametric_intervalIntegral_of_continuous' hL2_pair 0 (2 * Real.pi)
    have hFL_nn : ∀ t y : ℝ, 0 ≤ FL t y := fun t y =>
      intervalIntegral.integral_nonneg hpi_pos.le fun φ _ => sq_nonneg _
    have hFL_t_belt : Continuous (fun t => ∫ y in y₁..y₂, FL t y) :=
      continuous_parametric_intervalIntegral_of_continuous' hFL_c y₁ y₂
    have hFL_t_full : Continuous (fun t => ∫ y in (-1 : ℝ)..1, FL t y) :=
      continuous_parametric_intervalIntegral_of_continuous' hFL_c (-1) 1
    apply integral_mono_on hab (hFL_t_belt.intervalIntegrable _ _) (hFL_t_full.intervalIntegrable _ _)
    intro t _
    have hFL_y : Continuous (FL t) := hFL_c.comp (continuous_const.prodMk continuous_id)
    have hi : ∀ u v : ℝ, IntervalIntegrable (FL t) volume u v := fun u v => hFL_y.intervalIntegrable u v
    have hsp :
        (∫ y in (-1 : ℝ)..1, FL t y) =
          (∫ y in (-1 : ℝ)..y₁, FL t y) + (∫ y in y₁..y₂, FL t y) + (∫ y in y₂..1, FL t y) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) y₂) (hi y₂ 1),
          ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) y₁) (hi y₁ y₂)]
    have h1 : 0 ≤ ∫ y in (-1 : ℝ)..y₁, FL t y :=
      intervalIntegral.integral_nonneg hm1_y1 fun y _ => hFL_nn t y
    have h3 : 0 ≤ ∫ y in y₂..1, FL t y :=
      intervalIntegral.integral_nonneg hy2_1 fun y _ => hFL_nn t y
    linarith only [hsp, h1, h3]
  -- Bound full [-1, 1] LHS integral of G_S by belt integral + 4π (b - a) M_G ε
  have hGS_full_le :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), G_S t y φ) ≤
        (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), G_S t y φ) +
          4 * Real.pi * (b - a) * M_G * ε :=
    full_triple_integral_le_belt_add_caps hab hε0 hε_half hGS_cont hGS_ub
  -- Note ε ≤ √(2 ε) for 0 < ε < 1/2 since ε² ≤ 2 ε
  have hε_le_sqrt : ε ≤ Real.sqrt (2 * ε) :=
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0.le).symm
      _ ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt (by nlinarith only [hε0, hε_half])
  have hMG_eps :
      4 * Real.pi * (b - a) * M_G * ε ≤ 4 * Real.pi * (b - a) * M_G * Real.sqrt (2 * ε) :=
    mul_le_mul_of_nonneg_left hε_le_sqrt
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) hMG_nn)
  have hMtot_expand :
      M_tot * Real.sqrt (2 * ε) =
        4 * Real.pi * (b - a) * M_G * Real.sqrt (2 * ε) +
        4 * Real.pi * (b - a) * M_B * Real.sqrt (2 * ε) := by
    dsimp [M_tot]; ring
  linarith only [h_belt_ineq, hFy_int_lb, hLop_belt_le, hGS_full_le, hMG_eps, hMtot_expand]

end TruthMines.RotatingDegenerateHawkingRigidity
