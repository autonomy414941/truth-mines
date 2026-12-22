module

public import Mathlib.Analysis.Calculus.Deriv.Inv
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


/-! ### 8. Pole-Free 4D Variable-Coefficient (`(t, y, φ, ψ)`) Singular Wave Carleman Estimate (`0 sorry`) -/

/-- Axisymmetric stationary variable principal coefficients on `(-∞, b] × [-1, 1]` for the
`S¹`-averaged boosted Gaussian null metric `ḡ = Π_Z g` off the horizon (`r_fn = σ_side e^t`),
after normalizing the `∂_t²` coefficient `a₁₁(t, y) = 1 + O(e^t)` to `1`. -/
structure VarCoeffSphereWaveCoeffs (b : ℝ) where
  σ_side : ℝ
  Ω_rot : ℝ
  K₀ : ℝ
  K_var : ℝ
  k_var : ℝ → ℝ → ℝ
  k_t : ℝ → ℝ → ℝ
  k_y : ℝ → ℝ → ℝ
  ayy : ℝ → ℝ → ℝ
  ayy_t : ℝ → ℝ → ℝ
  ayy_y : ℝ → ℝ → ℝ
  ayp : ℝ → ℝ → ℝ
  ayp_t : ℝ → ℝ → ℝ
  ayp_y : ℝ → ℝ → ℝ
  wp : ℝ → ℝ → ℝ
  wp_t : ℝ → ℝ → ℝ
  wp_y : ℝ → ℝ → ℝ
  cty : ℝ → ℝ → ℝ
  cty_t : ℝ → ℝ → ℝ
  cty_y : ℝ → ℝ → ℝ
  hσ : σ_side ^ 2 = 1
  hΩ : Ω_rot ≠ 0
  hK₀ : 1 ≤ K₀
  hKv : 1 ≤ K_var
  cont_k : Continuous (Function.uncurry k_var)
  cont_kt : Continuous (Function.uncurry k_t)
  cont_ky : Continuous (Function.uncurry k_y)
  cont_ayy : Continuous (Function.uncurry ayy)
  cont_ayyt : Continuous (Function.uncurry ayy_t)
  cont_ayyy : Continuous (Function.uncurry ayy_y)
  cont_ayp : Continuous (Function.uncurry ayp)
  cont_aypt : Continuous (Function.uncurry ayp_t)
  cont_aypy : Continuous (Function.uncurry ayp_y)
  cont_wp : Continuous (Function.uncurry wp)
  cont_wpt : Continuous (Function.uncurry wp_t)
  cont_wpy : Continuous (Function.uncurry wp_y)
  cont_cty : Continuous (Function.uncurry cty)
  cont_ctyt : Continuous (Function.uncurry cty_t)
  cont_ctyy : Continuous (Function.uncurry cty_y)
  deriv_k_t : ∀ t y : ℝ, HasDerivAt (fun z => k_var z y) (k_t t y) t
  deriv_k_y : ∀ t y : ℝ, HasDerivAt (fun z => k_var t z) (k_y t y) y
  deriv_ayy_t : ∀ t y : ℝ, HasDerivAt (fun z => ayy z y) (ayy_t t y) t
  deriv_ayy_y : ∀ t y : ℝ, HasDerivAt (fun z => ayy t z) (ayy_y t y) y
  deriv_ayp_t : ∀ t y : ℝ, HasDerivAt (fun z => ayp z y) (ayp_t t y) t
  deriv_ayp_y : ∀ t y : ℝ, HasDerivAt (fun z => ayp t z) (ayp_y t y) y
  deriv_wp_t : ∀ t y : ℝ, HasDerivAt (fun z => wp z y) (wp_t t y) t
  deriv_wp_y : ∀ t y : ℝ, HasDerivAt (fun z => wp t z) (wp_y t y) y
  deriv_cty_t : ∀ t y : ℝ, HasDerivAt (fun z => cty z y) (cty_t t y) t
  deriv_cty_y : ∀ t y : ℝ, HasDerivAt (fun z => cty t z) (cty_y t y) y
  bds_k : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
    |k_var t y| ≤ K₀ ∧ |k_t t y| ≤ K_var ∧ |k_y t y| ≤ K_var
  bds_ayy : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
    1 / 2 ≤ ayy t y ∧ ayy t y ≤ 2 ∧
    |ayy_t t y| ≤ K_var * Real.exp t ∧ |ayy_y t y| ≤ K_var
  bds_wp : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
    1 / 8 ≤ wp t y ∧ wp t y ≤ 2 ∧
    |wp_t t y| ≤ K_var * Real.exp t ∧ |wp_y t y| ≤ K_var
  bds_ayp : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
    |ayp t y| ≤ K_var * Real.exp t ∧
    |ayp_t t y| ≤ K_var * Real.exp t ∧
    |ayp_y t y| ≤ K_var * Real.exp t
  bds_cty : ∀ t ≤ b, ∀ y ∈ Icc (-1 : ℝ) 1,
    |cty t y| ≤ K_var * Real.exp t ∧
    |cty_t t y| ≤ K_var * Real.exp t ∧
    |cty_y t y| ≤ K_var * Real.exp t

/-- Variable-coefficient two-sided axial rotational drift
`β_var(t, y) = -σ_side Ω_rot e^{-t} - k_var(t, y)`. -/
def varAxialDrift {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) (t y : ℝ) : ℝ :=
  -C.σ_side * C.Ω_rot * Real.exp (-t) - C.k_var t y

/-- Time derivative `∂_t β_var(t, y) = σ_side Ω_rot e^{-t} - k_t(t, y)`. -/
def varAxialDriftDt {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) (t y : ℝ) : ℝ :=
  C.σ_side * C.Ω_rot * Real.exp (-t) - C.k_t t y

/-- Meridian derivative `∂_y β_var(t, y) = -k_y(t, y)`. -/
def varAxialDriftDy {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) (t y : ℝ) : ℝ :=
  -C.k_y t y

lemma hasDerivAt_varAxialDrift_t {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) (t y : ℝ) :
    HasDerivAt (fun z => varAxialDrift C z y) (varAxialDriftDt C t y) t := by
  unfold varAxialDrift varAxialDriftDt
  have hexp : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  convert (hexp.const_mul (-C.σ_side * C.Ω_rot)).sub (C.deriv_k_t t y) using 1
  ring

lemma hasDerivAt_varAxialDrift_y {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) (t y : ℝ) :
    HasDerivAt (fun z => varAxialDrift C t z) (varAxialDriftDy C t y) y := by
  unfold varAxialDrift varAxialDriftDy
  convert (hasDerivAt_const y (-C.σ_side * C.Ω_rot * Real.exp (-t))).fun_sub (C.deriv_k_y t y) using 1; ring

lemma continuous_varAxialDrift {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) :
    Continuous (Function.uncurry (varAxialDrift C)) := by
  unfold varAxialDrift
  exact ((continuous_const.mul (Real.continuous_exp.comp continuous_fst.neg)).sub C.cont_k)

lemma continuous_varAxialDriftDt {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) :
    Continuous (Function.uncurry (varAxialDriftDt C)) := by
  unfold varAxialDriftDt
  exact ((continuous_const.mul (Real.continuous_exp.comp continuous_fst.neg)).sub C.cont_kt)

lemma continuous_varAxialDriftDy {b : ℝ} (C : VarCoeffSphereWaveCoeffs b) :
    Continuous (Function.uncurry (varAxialDriftDy C)) := by
  unfold varAxialDriftDy
  exact C.cont_ky.neg

/-- Pole-free 4D `(t, y, φ, ψ)` test profile on `[a, b] × [-1, 1] × [0, 2π] × [0, 2π]`
for a variable-coefficient axisymmetric collar wave operator with co-rotating Killing-generator
phase `ψ = -Ω_rot v` (zero-mean and `2π`-periodic in `ψ` at every point of `S²`, including both
poles `y = ±1`). -/
structure C2VarCoeffSpherePhaseWaveProfile4D (a b : ℝ) (C : VarCoeffSphereWaveCoeffs b) where
  v : ℝ → ℝ → ℝ → ℝ → ℝ
  vt : ℝ → ℝ → ℝ → ℝ → ℝ
  vtt : ℝ → ℝ → ℝ → ℝ → ℝ
  vs : ℝ → ℝ → ℝ → ℝ → ℝ
  vts : ℝ → ℝ → ℝ → ℝ → ℝ
  vss : ℝ → ℝ → ℝ → ℝ → ℝ
  vy_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  vty_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  vp_norm : ℝ → ℝ → ℝ → ℝ → ℝ
  ang_div : ℝ → ℝ → ℝ → ℝ → ℝ
  vy : ℝ → ℝ → ℝ → ℝ → ℝ
  vty : ℝ → ℝ → ℝ → ℝ → ℝ
  vyy : ℝ → ℝ → ℝ → ℝ → ℝ
  vyp : ℝ → ℝ → ℝ → ℝ → ℝ
  vys : ℝ → ℝ → ℝ → ℝ → ℝ
  vp : ℝ → ℝ → ℝ → ℝ → ℝ
  vtp : ℝ → ℝ → ℝ → ℝ → ℝ
  vpp : ℝ → ℝ → ℝ → ℝ → ℝ
  vps : ℝ → ℝ → ℝ → ℝ → ℝ
  cont_v : Continuous fun p : ℝ × ℝ × ℝ × ℝ => v p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vt p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vtt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vtt p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vs : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vs p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vts : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vts p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vss : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vss p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vy_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vy_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vty_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vty_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_vp_norm : Continuous fun p : ℝ × ℝ × ℝ × ℝ => vp_norm p.1 p.2.1 p.2.2.1 p.2.2.2
  cont_ang_div : Continuous fun p : ℝ × ℝ × ℝ × ℝ => ang_div p.1 p.2.1 p.2.2.1 p.2.2.2
  contOn_vy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vy p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vty : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vty p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vyy : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vyy p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vyp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vyp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vys : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vys p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vtp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vtp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vpp : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vpp p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  contOn_vps : ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => vps p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.2.1 ∈ Ioo (-1 : ℝ) 1}
  deriv_v_t : ∀ t y φ ψ, HasDerivAt (fun z => v z y φ ψ) (vt t y φ ψ) t
  deriv_vt_t : ∀ t y φ ψ, HasDerivAt (fun z => vt z y φ ψ) (vtt t y φ ψ) t
  deriv_vs_t : ∀ t y φ ψ, HasDerivAt (fun z => vs z y φ ψ) (vts t y φ ψ) t
  deriv_vy_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vy z y φ ψ) (vty t y φ ψ) t
  deriv_vp_t : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vp z y φ ψ) (vtp t y φ ψ) t
  deriv_v_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => v t z φ ψ) (vy t y φ ψ) y
  deriv_vt_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vt t z φ ψ) (vty t y φ ψ) y
  deriv_vy_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vy t z φ ψ) (vyy t y φ ψ) y
  deriv_vp_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vp t z φ ψ) (vyp t y φ ψ) y
  deriv_vs_y : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vs t z φ ψ) (vys t y φ ψ) y
  deriv_v_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => v t y z ψ) (vp t y φ ψ) φ
  deriv_vt_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vt t y z ψ) (vtp t y φ ψ) φ
  deriv_vy_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vy t y z ψ) (vyp t y φ ψ) φ
  deriv_vp_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vp t y z ψ) (vpp t y φ ψ) φ
  deriv_vs_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vs t y z ψ) (vps t y φ ψ) φ
  deriv_v_s : ∀ t y φ ψ, HasDerivAt (fun z => v t y φ z) (vs t y φ ψ) ψ
  deriv_vt_s : ∀ t y φ ψ, HasDerivAt (fun z => vt t y φ z) (vts t y φ ψ) ψ
  deriv_vs_s : ∀ t y φ ψ, HasDerivAt (fun z => vs t y φ z) (vss t y φ ψ) ψ
  deriv_vy_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vy t y φ z) (vys t y φ ψ) ψ
  deriv_vp_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ, HasDerivAt (fun z => vp t y φ z) (vps t y φ ψ) ψ
  vy_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    vy_norm t y φ ψ = Real.sqrt (1 - y ^ 2) * vy t y φ ψ
  vty_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    vty_norm t y φ ψ = Real.sqrt (1 - y ^ 2) * vty t y φ ψ
  vp_norm_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    vp t y φ ψ = Real.sqrt (1 - y ^ 2) * vp_norm t y φ ψ
  ang_div_eq : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ ψ,
    ang_div t y φ ψ =
      (-2 * y * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) * vy t y φ ψ +
      (1 - y ^ 2) * C.ayy t y * vyy t y φ ψ +
      (-2 * y * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * vp t y φ ψ +
      2 * (1 - y ^ 2) * C.ayp t y * vyp t y φ ψ +
      (C.wp t y / (1 - y ^ 2)) * vpp t y φ ψ
  bdry_a : ∀ y φ ψ,
    v a y φ ψ = 0 ∧ vt a y φ ψ = 0 ∧ vy_norm a y φ ψ = 0 ∧ vp_norm a y φ ψ = 0 ∧ vs a y φ ψ = 0
  bdry_b : ∀ y φ ψ,
    v b y φ ψ = 0 ∧ vt b y φ ψ = 0 ∧ vy_norm b y φ ψ = 0 ∧ vp_norm b y φ ψ = 0 ∧ vs b y φ ψ = 0
  per_p : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ ψ,
    v t y (2 * Real.pi) ψ = v t y 0 ψ ∧
    vt t y (2 * Real.pi) ψ = vt t y 0 ψ ∧
    vy t y (2 * Real.pi) ψ = vy t y 0 ψ ∧
    vp t y (2 * Real.pi) ψ = vp t y 0 ψ ∧
    vs t y (2 * Real.pi) ψ = vs t y 0 ψ
  per_s : ∀ t, ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ,
    v t y φ (2 * Real.pi) = v t y φ 0 ∧
    vt t y φ (2 * Real.pi) = vt t y φ 0 ∧
    vy t y φ (2 * Real.pi) = vy t y φ 0 ∧
    vp t y φ (2 * Real.pi) = vp t y φ 0 ∧
    vs t y φ (2 * Real.pi) = vs t y φ 0
  zero_mean_s : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
    (∫ ψ in (0 : ℝ)..(2 * Real.pi), v t y φ ψ) = 0

/-- Globally pole-free radial-rotational-meridian derivative
`D_t v = v_t + β_var(t, y) v_ψ + √(1 - y²) c_ty(t, y) vy_norm`. -/
def collarVarWaveDt4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (t y φ ψ : ℝ) : ℝ :=
  S.vt t y φ ψ + varAxialDrift C t y * S.vs t y φ ψ +
    Real.sqrt (1 - y ^ 2) * C.cty t y * S.vy_norm t y φ ψ

/-- Globally pole-free Carleman-conjugated 4D variable-coefficient singular wave operator
`(e^{-τ ψ_carl} L_var (e^{τ ψ_carl} v))(t, y, φ, ψ)`. -/
def conjugatedVarSpherePhaseWaveOp4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (τ t y φ ψ : ℝ) : ℝ :=
  let q := carlemanWeightQ t
  let qp := carlemanWeightQp t
  let β := varAxialDrift C t y
  S.vtt t y φ ψ + 2 * τ * q * S.vt t y φ ψ + (τ ^ 2 * q ^ 2 + τ * qp) * S.v t y φ ψ +
    2 * β * (S.vts t y φ ψ + τ * q * S.vs t y φ ψ) +
    2 * Real.sqrt (1 - y ^ 2) * C.cty t y * (S.vty_norm t y φ ψ + τ * q * S.vy_norm t y φ ψ) +
    S.ang_div t y φ ψ


private lemma hasDerivAt_wpe_t {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    (t y : ℝ) :
    HasDerivAt (fun z => C.wp z y / (1 - y ^ 2)) (C.wp_t t y / (1 - y ^ 2)) t := by
  simpa [div_eq_mul_inv] using (C.deriv_wp_t t y).div_const (1 - y ^ 2)

private lemma hasDerivAt_wpe_y {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    (t : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z => C.wp t z / (1 - z ^ 2))
      (C.wp_y t y / (1 - y ^ 2) + 2 * y * C.wp t y / (1 - y ^ 2) ^ 2) y := by
  have hy2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hd_wy : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y)) using 1; ring
  have hinv : HasDerivAt (fun z : ℝ => (1 - z ^ 2)⁻¹) (-(-2 * y) / (1 - y ^ 2) ^ 2) y :=
    hd_wy.inv hy2
  have hfn : (fun z => C.wp t z / (1 - z ^ 2)) = fun z => C.wp t z * (1 - z ^ 2)⁻¹ := by
    ext z; rw [div_eq_mul_inv]
  rw [hfn]
  convert (C.deriv_wp_y t y).fun_mul hinv using 1
  field_simp [hy2]

def varWaveDtInt {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (t y φ ψ : ℝ) : ℝ :=
  S.vt t y φ ψ + varAxialDrift C t y * S.vs t y φ ψ + (1 - y ^ 2) * C.cty t y * S.vy t y φ ψ

private lemma varWaveDtInt_eq {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (t : ℝ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1)
    (φ ψ : ℝ) :
    varWaveDtInt S t y φ ψ = collarVarWaveDt4D S t y φ ψ := by
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  unfold varWaveDtInt collarVarWaveDt4D
  rw [S.vy_norm_eq t y hy φ ψ]
  have hsq : Real.sqrt (1 - y ^ 2) * (C.cty t y * (Real.sqrt (1 - y ^ 2) * S.vy t y φ ψ)) =
      (Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2)) * C.cty t y * S.vy t y φ ψ := by ring
  have hmul : Real.sqrt (1 - y ^ 2) * C.cty t y * (Real.sqrt (1 - y ^ 2) * S.vy t y φ ψ) =
      (1 - y ^ 2) * C.cty t y * S.vy t y φ ψ := by
    calc Real.sqrt (1 - y ^ 2) * C.cty t y * (Real.sqrt (1 - y ^ 2) * S.vy t y φ ψ)
        = (Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2)) * C.cty t y * S.vy t y φ ψ := by ring
      _ = (1 - y ^ 2) * C.cty t y * S.vy t y φ ψ := by rw [Real.mul_self_sqrt hy2]
  rw [hmul]

def varWaveQang4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (t y φ ψ : ℝ) : ℝ :=
  (1 - y ^ 2) * C.ayy t y * (S.vy t y φ ψ) ^ 2 +
  2 * (1 - y ^ 2) * C.ayp t y * S.vy t y φ ψ * S.vp t y φ ψ +
  (C.wp t y / (1 - y ^ 2)) * (S.vp t y φ ψ) ^ 2

def varWaveS4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (τ t y φ ψ : ℝ) : ℝ :=
  S.vtt t y φ ψ + 2 * varAxialDrift C t y * S.vts t y φ ψ +
  varAxialDriftDt C t y * S.vs t y φ ψ +
  2 * (1 - y ^ 2) * C.cty t y * S.vty t y φ ψ +
  τ ^ 2 * (carlemanWeightQ t) ^ 2 * S.v t y φ ψ +
  S.ang_div t y φ ψ

def varWaveA4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (τ t y φ ψ : ℝ) : ℝ :=
  2 * τ * carlemanWeightQ t * varWaveDtInt S t y φ ψ +
  2 * τ * carlemanWeightQp t * S.v t y φ ψ

def varWaveFt4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let q := carlemanWeightQ t
  let qp := carlemanWeightQp t
  let qpp := carlemanWeightQpp t
  let β := varAxialDrift C t y
  let ctye := (1 - y ^ 2) * C.cty t y
  let Dt := varWaveDtInt S t y φ ψ
  2 * τ * q * Dt ^ 2 +
  4 * τ * qp * S.v t y φ ψ * (Dt + β * S.vs t y φ ψ + ctye * S.vy t y φ ψ) -
  2 * τ * qpp * (S.v t y φ ψ) ^ 2 +
  2 * τ ^ 3 * q ^ 3 * (S.v t y φ ψ) ^ 2 +
  2 * τ * q * β ^ 2 * (S.vs t y φ ψ) ^ 2 +
  4 * τ * q * β * ctye * S.vy t y φ ψ * S.vs t y φ ψ +
  2 * τ * q * ctye ^ 2 * (S.vy t y φ ψ) ^ 2 -
  2 * τ * q * varWaveQang4D S t y φ ψ -
  C_ang * S.v t y φ ψ * Dt

def varWaveFy4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let q := carlemanWeightQ t
  let ayye := (1 - y ^ 2) * C.ayy t y
  let aype := (1 - y ^ 2) * C.ayp t y
  let ctye := (1 - y ^ 2) * C.cty t y
  let A := varWaveA4D S τ t y φ ψ
  2 * (ayye * S.vy t y φ ψ + aype * S.vp t y φ ψ) * A +
  2 * τ * q * ctye * ((S.vt t y φ ψ) ^ 2 + τ ^ 2 * q ^ 2 * (S.v t y φ ψ) ^ 2) -
  2 * τ * q * ctye * varWaveQang4D S t y φ ψ -
  C_ang * (S.v t y φ ψ * (ayye * S.vy t y φ ψ + aype * S.vp t y φ ψ) +
    ctye * S.v t y φ ψ * S.vt t y φ ψ)

def varWaveFp4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let aype := (1 - y ^ 2) * C.ayp t y
  let wpe := C.wp t y / (1 - y ^ 2)
  let A := varWaveA4D S τ t y φ ψ
  2 * (aype * S.vy t y φ ψ + wpe * S.vp t y φ ψ) * A -
  C_ang * S.v t y φ ψ * (aype * S.vy t y φ ψ + wpe * S.vp t y φ ψ)

def varWaveFs4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let q := carlemanWeightQ t
  let β := varAxialDrift C t y
  2 * τ * q * β * ((S.vt t y φ ψ) ^ 2 + τ ^ 2 * q ^ 2 * (S.v t y φ ψ) ^ 2) -
  2 * τ * q * β * varWaveQang4D S t y φ ψ -
  C_ang * β * S.v t y φ ψ * S.vt t y φ ψ

def varWaveDFt4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let wy := 1 - y ^ 2
  let q := carlemanWeightQ t; let qp := carlemanWeightQp t
  let qpp := carlemanWeightQpp t; let qppp := carlemanWeightQppp t
  let β := varAxialDrift C t y; let βt := varAxialDriftDt C t y
  let ctye := wy * C.cty t y; let ctyet := wy * C.cty_t t y
  let ayye := wy * C.ayy t y; let ayyet := wy * C.ayy_t t y
  let aype := wy * C.ayp t y; let aypet := wy * C.ayp_t t y
  let wpe := C.wp t y / wy; let wpet := C.wp_t t y / wy
  let v := S.v t y φ ψ; let vt := S.vt t y φ ψ; let vtt := S.vtt t y φ ψ
  let vy := S.vy t y φ ψ; let vty := S.vty t y φ ψ
  let vp := S.vp t y φ ψ; let vtp := S.vtp t y φ ψ
  let vs := S.vs t y φ ψ; let vts := S.vts t y φ ψ
  let Dt := vt + β * vs + ctye * vy
  let Dtt := vtt + βt * vs + β * vts + ctyet * vy + ctye * vty
  let Q := ayye * vy ^ 2 + 2 * aype * vy * vp + wpe * vp ^ 2
  let Qt := ayyet * vy ^ 2 + ayye * (2 * vy * vty) +
    2 * aypet * vy * vp + 2 * aype * (vty * vp + vy * vtp) +
    wpet * vp ^ 2 + wpe * (2 * vp * vtp)
  let Bsum := Dt + β * vs + ctye * vy
  let Bsumt := Dtt + βt * vs + β * vts + ctyet * vy + ctye * vty
  (2 * τ * qp * Dt ^ 2 + 2 * τ * q * (2 * Dt * Dtt)) +
  ((4 * τ * qpp * v + 4 * τ * qp * vt) * Bsum + 4 * τ * qp * v * Bsumt) -
  (2 * τ * qppp * v ^ 2 + 2 * τ * qpp * (2 * v * vt)) +
  (2 * τ ^ 3 * (3 * q ^ 2 * qp) * v ^ 2 + 2 * τ ^ 3 * q ^ 3 * (2 * v * vt)) +
  ((2 * τ * qp * β ^ 2 + 2 * τ * q * (2 * β * βt)) * vs ^ 2 +
    2 * τ * q * β ^ 2 * (2 * vs * vts)) +
  (((4 * τ * qp * β + 4 * τ * q * βt) * ctye + 4 * τ * q * β * ctyet) * (vy * vs) +
    4 * τ * q * β * ctye * (vty * vs + vy * vts)) +
  ((2 * τ * qp * ctye ^ 2 + 2 * τ * q * (2 * ctye * ctyet)) * vy ^ 2 +
    2 * τ * q * ctye ^ 2 * (2 * vy * vty)) -
  (2 * τ * qp * Q + 2 * τ * q * Qt) -
  (C_ang * vt * Dt + C_ang * v * Dtt)

def varWaveDFy4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let wy := 1 - y ^ 2; let wyp := -2 * y
  let q := carlemanWeightQ t; let qp := carlemanWeightQp t
  let β := varAxialDrift C t y; let βy := varAxialDriftDy C t y
  let ayye := wy * C.ayy t y; let ayyey := wyp * C.ayy t y + wy * C.ayy_y t y
  let aype := wy * C.ayp t y; let aypey := wyp * C.ayp t y + wy * C.ayp_y t y
  let ctye := wy * C.cty t y; let ctyey := wyp * C.cty t y + wy * C.cty_y t y
  let wpe := C.wp t y / wy
  let wpey := C.wp_y t y / wy + 2 * y * C.wp t y / wy ^ 2
  let v := S.v t y φ ψ; let vt := S.vt t y φ ψ
  let vy := S.vy t y φ ψ; let vty := S.vty t y φ ψ; let vyy := S.vyy t y φ ψ
  let vp := S.vp t y φ ψ; let vyp := S.vyp t y φ ψ
  let vs := S.vs t y φ ψ; let vys := S.vys t y φ ψ
  let Dt := vt + β * vs + ctye * vy
  let Dty := vty + βy * vs + β * vys + ctyey * vy + ctye * vyy
  let A := 2 * τ * q * Dt + 2 * τ * qp * v
  let Ay := 2 * τ * q * Dty + 2 * τ * qp * vy
  let F1 := ayye * vy + aype * vp
  let F1y := ayyey * vy + ayye * vyy + aypey * vp + aype * vyp
  let Q := ayye * vy ^ 2 + 2 * aype * vy * vp + wpe * vp ^ 2
  let Qy := ayyey * vy ^ 2 + ayye * (2 * vy * vyy) +
    2 * aypey * vy * vp + 2 * aype * (vyy * vp + vy * vyp) +
    wpey * vp ^ 2 + wpe * (2 * vp * vyp)
  let G := vt ^ 2 + τ ^ 2 * q ^ 2 * v ^ 2
  let Gy := 2 * vt * vty + τ ^ 2 * q ^ 2 * (2 * v * vy)
  (2 * F1y * A + 2 * F1 * Ay) +
  (2 * τ * q * ctyey * G + 2 * τ * q * ctye * Gy) -
  (2 * τ * q * ctyey * Q + 2 * τ * q * ctye * Qy) -
  C_ang * ((vy * F1 + v * F1y) + ((ctyey * v + ctye * vy) * vt + ctye * v * vty))

def varWaveDFp4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let wy := 1 - y ^ 2
  let q := carlemanWeightQ t; let qp := carlemanWeightQp t
  let β := varAxialDrift C t y
  let aype := wy * C.ayp t y
  let ctye := wy * C.cty t y
  let wpe := C.wp t y / wy
  let v := S.v t y φ ψ; let vt := S.vt t y φ ψ
  let vy := S.vy t y φ ψ; let vyp := S.vyp t y φ ψ
  let vp := S.vp t y φ ψ; let vtp := S.vtp t y φ ψ; let vpp := S.vpp t y φ ψ
  let vs := S.vs t y φ ψ; let vps := S.vps t y φ ψ
  let Dt := vt + β * vs + ctye * vy
  let Dtp := vtp + β * vps + ctye * vyp
  let A := 2 * τ * q * Dt + 2 * τ * qp * v
  let Ap := 2 * τ * q * Dtp + 2 * τ * qp * vp
  let F2 := aype * vy + wpe * vp
  let F2p := aype * vyp + wpe * vpp
  (2 * F2p * A + 2 * F2 * Ap) -
  ((C_ang * vp) * F2 + (C_ang * v) * F2p)

def varWaveDFs4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let wy := 1 - y ^ 2
  let q := carlemanWeightQ t
  let β := varAxialDrift C t y
  let ayye := wy * C.ayy t y
  let aype := wy * C.ayp t y
  let wpe := C.wp t y / wy
  let v := S.v t y φ ψ; let vt := S.vt t y φ ψ
  let vy := S.vy t y φ ψ; let vys := S.vys t y φ ψ
  let vp := S.vp t y φ ψ; let vps := S.vps t y φ ψ
  let vs := S.vs t y φ ψ; let vts := S.vts t y φ ψ
  let Qs := ayye * (2 * vy * vys) + 2 * aype * (vys * vp + vy * vps) + wpe * (2 * vp * vps)
  2 * τ * q * β * (2 * vt * vts + τ ^ 2 * q ^ 2 * (2 * v * vs)) -
  2 * τ * q * β * Qs -
  ((C_ang * β * vs) * vt + (C_ang * β * v) * vts)

def varWaveDiv4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  varWaveDFt4D S C_ang τ t y φ ψ +
  varWaveDFy4D S C_ang τ t y φ ψ +
  varWaveDFp4D S C_ang τ t y φ ψ +
  varWaveDFs4D S C_ang τ t y φ ψ

private lemma varcoeff_wave_alg_div_identity_4d {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t : ℝ)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    let s := Real.sqrt (1 - y ^ 2)
    let q := carlemanWeightQ t; let qp := carlemanWeightQp t
    let qpp := carlemanWeightQpp t; let qppp := carlemanWeightQppp t
    let β := varAxialDrift C t y; let βt := varAxialDriftDt C t y
    let βy := varAxialDriftDy C t y
    let ayy := C.ayy t y; let ayyt := C.ayy_t t y; let ayyy := C.ayy_y t y
    let ayp := C.ayp t y; let aypt := C.ayp_t t y; let aypy := C.ayp_y t y
    let wp := C.wp t y; let wpt := C.wp_t t y; let wpy := C.wp_y t y
    let cty := C.cty t y; let ctyt := C.cty_t t y; let ctyy := C.cty_y t y
    let v := S.v t y φ ψ
    let Dt := collarVarWaveDt4D S t y φ ψ
    let vs := S.vs t y φ ψ
    let vyn := S.vy_norm t y φ ψ
    let vpn := S.vp_norm t y φ ψ
    (varWaveS4D S τ t y φ ψ + varWaveA4D S τ t y φ ψ) ^ 2 -
      varWaveDiv4D S C_ang τ t y φ ψ =
      (1 / 2 : ℝ) * (varWaveS4D S τ t y φ ψ) ^ 2 +
      (1 / 2 : ℝ) * (varWaveS4D S τ t y φ ψ + C_ang * v) ^ 2 +
      (varWaveA4D S τ t y φ ψ) ^ 2 -
      (C_ang ^ 2 / 2) * v ^ 2 +
      (-C_ang * q ^ 2 * τ ^ 2 + 4 * cty * q ^ 3 * τ ^ 3 * y -
        2 * ctyy * q ^ 3 * s ^ 2 * τ ^ 3 - 2 * q ^ 2 * qp * τ ^ 3 + 2 * qppp * τ) * v ^ 2 +
      (C_ang + 4 * cty * q * τ * y - 2 * ctyy * q * s ^ 2 * τ - 6 * qp * τ) * Dt ^ 2 +
      (-C_ang * β ^ 2 + 4 * β ^ 2 * cty * q * τ * y - 2 * β ^ 2 * ctyy * q * s ^ 2 * τ +
        2 * β ^ 2 * qp * τ - 4 * β * βt * q * τ) * vs ^ 2 +
      (C_ang * ayy - C_ang * cty ^ 2 * s ^ 2 - 2 * ayy * ctyy * q * s ^ 2 * τ -
        2 * ayy * qp * τ + 2 * ayyt * q * τ + 2 * ayyy * cty * q * s ^ 2 * τ +
        4 * cty ^ 3 * q * s ^ 2 * τ * y - 2 * cty ^ 2 * ctyy * q * s ^ 4 * τ +
        2 * cty ^ 2 * qp * s ^ 2 * τ - 4 * cty * ctyt * q * s ^ 2 * τ) * vyn ^ 2 +
      (C_ang * wp + 2 * cty * q * s ^ 2 * τ * wpy + 2 * ctyy * q * s ^ 2 * τ * wp +
        2 * q * τ * wpt - 2 * qp * τ * wp) * vpn ^ 2 +
      (-2 * C_ang * cty * y + C_ang * ctyy * s ^ 2) * (v * Dt) +
      (2 * C_ang * β * cty * y - C_ang * β * ctyy * s ^ 2 -
        8 * β * qpp * τ - 4 * βt * qp * τ) * (v * vs) +
      (2 * C_ang * cty ^ 2 * s * y - C_ang * cty * ctyy * s ^ 3 + C_ang * ctyt * s -
        8 * cty * qpp * s * τ - 8 * ctyt * qp * s * τ) * (v * vyn) +
      (-8 * β * cty * q * τ * y + 4 * β * ctyy * q * s ^ 2 * τ) * (Dt * vs) +
      (-8 * cty ^ 2 * q * s * τ * y + 4 * cty * ctyy * q * s ^ 3 * τ -
        4 * ctyt * q * s * τ) * (Dt * vyn) +
      (-2 * C_ang * β * cty * s - 4 * ayy * βy * q * s * τ +
        8 * β * cty ^ 2 * q * s * τ * y - 4 * β * cty * ctyy * q * s ^ 3 * τ +
        4 * β * cty * qp * s * τ - 4 * β * ctyt * q * s * τ -
        4 * βt * cty * q * s * τ) * (vs * vyn) +
      (-4 * ayp * βy * q * s ^ 3 * τ) * (vs * vpn) +
      (2 * C_ang * ayp * s ^ 2 - 8 * ayp * cty * q * s ^ 2 * τ * y -
        4 * ayp * qp * s ^ 2 * τ + 4 * aypt * q * s ^ 2 * τ +
        4 * aypy * cty * q * s ^ 4 * τ) * (vyn * vpn) := by
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  have hvy_eq : S.vy t y φ ψ = S.vy_norm t y φ ψ / Real.sqrt (1 - y ^ 2) := by
    rw [S.vy_norm_eq t y hy φ ψ, mul_div_cancel_left₀ _ hs_pos.ne']
  have hvp_eq := S.vp_norm_eq t y hy φ ψ
  have hang_eq := S.ang_div_eq t y hy φ ψ
  dsimp only [varWaveDiv4D, varWaveS4D, varWaveA4D, varWaveDFt4D, varWaveDFy4D,
    varWaveDFp4D, varWaveDFs4D, varWaveDtInt, collarVarWaveDt4D, varWaveQang4D]
  rw [hang_eq, S.vy_norm_eq t y hy φ ψ, hvy_eq, hvp_eq]
  generalize Real.sqrt (1 - y ^ 2) = s at hs_pos hs_sq ⊢
  have hwy_eq : 1 - y ^ 2 = s ^ 2 := hs_sq.symm
  simp_rw [hwy_eq]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
  have hs4_ne : (s ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs2_ne
  field_simp [hs_ne, hs2_ne, hs4_ne]
  ring


private lemma varWaveFt4D_hasDerivAt {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t : ℝ)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    HasDerivAt (fun z => varWaveFt4D S C_ang τ z y φ ψ)
      (varWaveDFt4D S C_ang τ t y φ ψ) t := by
  have hq := hasDerivAt_carlemanWeightQ t
  have hqp := hasDerivAt_carlemanWeightQp t
  have hqpp := hasDerivAt_carlemanWeightQpp t
  have hβ := hasDerivAt_varAxialDrift_t C t y
  have hctye : HasDerivAt (fun z => (1 - y ^ 2) * C.cty z y) ((1 - y ^ 2) * C.cty_t t y) t :=
    (C.deriv_cty_t t y).const_mul (1 - y ^ 2)
  have hayye : HasDerivAt (fun z => (1 - y ^ 2) * C.ayy z y) ((1 - y ^ 2) * C.ayy_t t y) t :=
    (C.deriv_ayy_t t y).const_mul (1 - y ^ 2)
  have haype : HasDerivAt (fun z => (1 - y ^ 2) * C.ayp z y) ((1 - y ^ 2) * C.ayp_t t y) t :=
    (C.deriv_ayp_t t y).const_mul (1 - y ^ 2)
  have hwpe := hasDerivAt_wpe_t C t y
  have hv := S.deriv_v_t t y φ ψ
  have hvt := S.deriv_vt_t t y φ ψ
  have hvy := S.deriv_vy_t t y hy φ ψ
  have hvp := S.deriv_vp_t t y hy φ ψ
  have hvs := S.deriv_vs_t t y φ ψ
  have hDt : HasDerivAt (fun z => varWaveDtInt S z y φ ψ)
      (S.vtt t y φ ψ + varAxialDriftDt C t y * S.vs t y φ ψ + varAxialDrift C t y * S.vts t y φ ψ +
       (1 - y ^ 2) * C.cty_t t y * S.vy t y φ ψ + (1 - y ^ 2) * C.cty t y * S.vty t y φ ψ) t := by
    unfold varWaveDtInt
    convert (hvt.fun_add (hβ.fun_mul hvs)).fun_add (hctye.fun_mul hvy) using 1; ring
  have hQ : HasDerivAt (fun z => varWaveQang4D S z y φ ψ)
      (((1 - y ^ 2) * C.ayy_t t y) * (S.vy t y φ ψ) ^ 2 +
       ((1 - y ^ 2) * C.ayy t y) * (2 * S.vy t y φ ψ * S.vty t y φ ψ) +
       2 * ((1 - y ^ 2) * C.ayp_t t y) * S.vy t y φ ψ * S.vp t y φ ψ +
       2 * ((1 - y ^ 2) * C.ayp t y) * (S.vty t y φ ψ * S.vp t y φ ψ + S.vy t y φ ψ * S.vtp t y φ ψ) +
       (C.wp_t t y / (1 - y ^ 2)) * (S.vp t y φ ψ) ^ 2 +
       (C.wp t y / (1 - y ^ 2)) * (2 * S.vp t y φ ψ * S.vtp t y φ ψ)) t := by
    unfold varWaveQang4D
    have hvy2 : HasDerivAt (fun z => (S.vy z y φ ψ) ^ 2) (2 * S.vy t y φ ψ * S.vty t y φ ψ) t := by
      simpa [sq] using (hvy.fun_mul hvy).congr_deriv (by ring)
    have hvp2 : HasDerivAt (fun z => (S.vp z y φ ψ) ^ 2) (2 * S.vp t y φ ψ * S.vtp t y φ ψ) t := by
      simpa [sq] using (hvp.fun_mul hvp).congr_deriv (by ring)
    have hd1 := hayye.fun_mul hvy2
    have hd2 := ((haype.const_mul 2).fun_mul (hvy.fun_mul hvp))
    have hd3 := hwpe.fun_mul hvp2
    convert (hd1.fun_add hd2).fun_add hd3 using 1
    · ext z; ring
    · ring
  have hv2 : HasDerivAt (fun z => (S.v z y φ ψ) ^ 2) (2 * S.v t y φ ψ * S.vt t y φ ψ) t := by
    simpa [sq] using (hv.fun_mul hv).congr_deriv (by ring)
  have hvs2 : HasDerivAt (fun z => (S.vs z y φ ψ) ^ 2) (2 * S.vs t y φ ψ * S.vts t y φ ψ) t := by
    simpa [sq] using (hvs.fun_mul hvs).congr_deriv (by ring)
  have hvy2 : HasDerivAt (fun z => (S.vy z y φ ψ) ^ 2) (2 * S.vy t y φ ψ * S.vty t y φ ψ) t := by
    simpa [sq] using (hvy.fun_mul hvy).congr_deriv (by ring)
  have hDt2 : HasDerivAt (fun z => (varWaveDtInt S z y φ ψ) ^ 2)
      (2 * varWaveDtInt S t y φ ψ *
        (S.vtt t y φ ψ + varAxialDriftDt C t y * S.vs t y φ ψ + varAxialDrift C t y * S.vts t y φ ψ +
         (1 - y ^ 2) * C.cty_t t y * S.vy t y φ ψ + (1 - y ^ 2) * C.cty t y * S.vty t y φ ψ)) t := by
    simpa [sq] using (hDt.fun_mul hDt).congr_deriv (by ring)
  have hq3 : HasDerivAt (fun z => (carlemanWeightQ z) ^ 3)
      (3 * (carlemanWeightQ t) ^ 2 * carlemanWeightQp t) t := by
    have hq2 : HasDerivAt (fun z => (carlemanWeightQ z) ^ 2)
        (2 * carlemanWeightQ t * carlemanWeightQp t) t := by
      simpa [sq] using (hq.fun_mul hq).congr_deriv (by ring)
    have h3 : (fun z => (carlemanWeightQ z) ^ 3) = fun z => (carlemanWeightQ z) ^ 2 * carlemanWeightQ z := by
      ext z; ring
    rw [h3]; convert hq2.fun_mul hq using 1; ring
  have hβ2 : HasDerivAt (fun z => (varAxialDrift C z y) ^ 2)
      (2 * varAxialDrift C t y * varAxialDriftDt C t y) t := by
    simpa [sq] using (hβ.fun_mul hβ).congr_deriv (by ring)
  have hctye2 : HasDerivAt (fun z => ((1 - y ^ 2) * C.cty z y) ^ 2)
      (2 * ((1 - y ^ 2) * C.cty t y) * ((1 - y ^ 2) * C.cty_t t y)) t := by
    simpa [sq] using (hctye.fun_mul hctye).congr_deriv (by ring)
  have t1 := (hq.const_mul (2 * τ)).fun_mul hDt2
  have hBsum := (hDt.fun_add (hβ.fun_mul hvs)).fun_add (hctye.fun_mul hvy)
  have t2 := ((hqp.const_mul (4 * τ)).fun_mul hv).fun_mul hBsum
  have t3 := (hqpp.const_mul (2 * τ)).fun_mul hv2
  have t4 := (hq3.const_mul (2 * τ ^ 3)).fun_mul hv2
  have t5 := ((hq.const_mul (2 * τ)).fun_mul hβ2).fun_mul hvs2
  have t6 := (((hq.const_mul (4 * τ)).fun_mul hβ).fun_mul hctye).fun_mul (hvy.fun_mul hvs)
  have t7 := ((hq.const_mul (2 * τ)).fun_mul hctye2).fun_mul hvy2
  have t8 := (hq.const_mul (2 * τ)).fun_mul hQ
  have t9 := (hv.const_mul C_ang).fun_mul hDt
  unfold varWaveFt4D varWaveDFt4D
  convert (((((((t1.fun_add t2).fun_sub t3).fun_add t4).fun_add t5).fun_add t6).fun_add t7).fun_sub t8).fun_sub t9
    using 1
  · ext z; ring
  · dsimp only [varWaveDtInt, varWaveQang4D]; ring

private lemma varWaveFy4D_hasDerivAt {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t : ℝ)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    HasDerivAt (fun z => varWaveFy4D S C_ang τ t z φ ψ)
      (varWaveDFy4D S C_ang τ t y φ ψ) y := by
  have hwy : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_pow 2 y) using 1; ring
  have hayye : HasDerivAt (fun z => (1 - z ^ 2) * C.ayy t z)
      ((-2 * y) * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) y := hwy.fun_mul (C.deriv_ayy_y t y)
  have haype : HasDerivAt (fun z => (1 - z ^ 2) * C.ayp t z)
      ((-2 * y) * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) y := hwy.fun_mul (C.deriv_ayp_y t y)
  have hctye : HasDerivAt (fun z => (1 - z ^ 2) * C.cty t z)
      ((-2 * y) * C.cty t y + (1 - y ^ 2) * C.cty_y t y) y := hwy.fun_mul (C.deriv_cty_y t y)
  have hwpe := hasDerivAt_wpe_y C t hy
  have hβ := hasDerivAt_varAxialDrift_y C t y
  have hv := S.deriv_v_y t y hy φ ψ
  have hvt := S.deriv_vt_y t y hy φ ψ
  have hvy := S.deriv_vy_y t y hy φ ψ
  have hvp := S.deriv_vp_y t y hy φ ψ
  have hvs := S.deriv_vs_y t y hy φ ψ
  have hDt : HasDerivAt (fun z => varWaveDtInt S t z φ ψ)
      (S.vty t y φ ψ + varAxialDriftDy C t y * S.vs t y φ ψ + varAxialDrift C t y * S.vys t y φ ψ +
       ((-2 * y) * C.cty t y + (1 - y ^ 2) * C.cty_y t y) * S.vy t y φ ψ +
       (1 - y ^ 2) * C.cty t y * S.vyy t y φ ψ) y := by
    unfold varWaveDtInt
    convert (hvt.fun_add (hβ.fun_mul hvs)).fun_add (hctye.fun_mul hvy) using 1; ring
  have hA : HasDerivAt (fun z => varWaveA4D S τ t z φ ψ)
      (2 * τ * carlemanWeightQ t *
        (S.vty t y φ ψ + varAxialDriftDy C t y * S.vs t y φ ψ + varAxialDrift C t y * S.vys t y φ ψ +
         ((-2 * y) * C.cty t y + (1 - y ^ 2) * C.cty_y t y) * S.vy t y φ ψ +
         (1 - y ^ 2) * C.cty t y * S.vyy t y φ ψ) +
       2 * τ * carlemanWeightQp t * S.vy t y φ ψ) y := by
    unfold varWaveA4D
    exact (hDt.const_mul (2 * τ * carlemanWeightQ t)).fun_add
      (hv.const_mul (2 * τ * carlemanWeightQp t))
  have hF1 := (hayye.fun_mul hvy).fun_add (haype.fun_mul hvp)
  have hvy2 : HasDerivAt (fun z => (S.vy t z φ ψ) ^ 2) (2 * S.vy t y φ ψ * S.vyy t y φ ψ) y := by
    simpa [sq] using (hvy.fun_mul hvy).congr_deriv (by ring)
  have hvp2 : HasDerivAt (fun z => (S.vp t z φ ψ) ^ 2) (2 * S.vp t y φ ψ * S.vyp t y φ ψ) y := by
    simpa [sq] using (hvp.fun_mul hvp).congr_deriv (by ring)
  have hv2 : HasDerivAt (fun z => (S.v t z φ ψ) ^ 2) (2 * S.v t y φ ψ * S.vy t y φ ψ) y := by
    simpa [sq] using (hv.fun_mul hv).congr_deriv (by ring)
  have hvt2 : HasDerivAt (fun z => (S.vt t z φ ψ) ^ 2) (2 * S.vt t y φ ψ * S.vty t y φ ψ) y := by
    simpa [sq] using (hvt.fun_mul hvt).congr_deriv (by ring)
  have hQ : HasDerivAt (fun z => varWaveQang4D S t z φ ψ)
      (((-2 * y) * C.ayy t y + (1 - y ^ 2) * C.ayy_y t y) * (S.vy t y φ ψ) ^ 2 +
       ((1 - y ^ 2) * C.ayy t y) * (2 * S.vy t y φ ψ * S.vyy t y φ ψ) +
       2 * ((-2 * y) * C.ayp t y + (1 - y ^ 2) * C.ayp_y t y) * S.vy t y φ ψ * S.vp t y φ ψ +
       2 * ((1 - y ^ 2) * C.ayp t y) * (S.vyy t y φ ψ * S.vp t y φ ψ + S.vy t y φ ψ * S.vyp t y φ ψ) +
       (C.wp_y t y / (1 - y ^ 2) + 2 * y * C.wp t y / (1 - y ^ 2) ^ 2) * (S.vp t y φ ψ) ^ 2 +
       (C.wp t y / (1 - y ^ 2)) * (2 * S.vp t y φ ψ * S.vyp t y φ ψ)) y := by
    unfold varWaveQang4D
    convert ((hayye.fun_mul hvy2).fun_add ((haype.const_mul 2).fun_mul (hvy.fun_mul hvp))).fun_add
      (hwpe.fun_mul hvp2) using 1
    · ext z; ring
    · ring
  have hG := hvt2.fun_add (hv2.const_mul (τ ^ 2 * (carlemanWeightQ t) ^ 2))
  have u1 := (hF1.const_mul 2).fun_mul hA
  have u2 := (hctye.const_mul (2 * τ * carlemanWeightQ t)).fun_mul hG
  have u3 := (hctye.const_mul (2 * τ * carlemanWeightQ t)).fun_mul hQ
  have u4 := ((hv.fun_mul hF1).fun_add ((hctye.fun_mul hv).fun_mul hvt)).const_mul C_ang
  have hfn_fy : (fun z => varWaveFy4D S C_ang τ t z φ ψ) =
      fun z => ((2 * (((1 - z ^ 2) * C.ayy t z) * S.vy t z φ ψ + ((1 - z ^ 2) * C.ayp t z) * S.vp t z φ ψ)) *
          varWaveA4D S τ t z φ ψ +
        (2 * τ * carlemanWeightQ t * ((1 - z ^ 2) * C.cty t z)) *
          ((S.vt t z φ ψ) ^ 2 + (τ ^ 2 * (carlemanWeightQ t) ^ 2) * (S.v t z φ ψ) ^ 2) -
        (2 * τ * carlemanWeightQ t * ((1 - z ^ 2) * C.cty t z)) * varWaveQang4D S t z φ ψ) -
        C_ang * (S.v t z φ ψ * (((1 - z ^ 2) * C.ayy t z) * S.vy t z φ ψ + ((1 - z ^ 2) * C.ayp t z) * S.vp t z φ ψ) +
          (((1 - z ^ 2) * C.cty t z) * S.v t z φ ψ) * S.vt t z φ ψ) := by
    ext z; unfold varWaveFy4D; ring
  rw [hfn_fy]
  unfold varWaveDFy4D
  convert ((u1.fun_add u2).fun_sub u3).fun_sub u4 using 1
  dsimp only [varWaveA4D, varWaveDtInt, varWaveQang4D]; ring

private lemma varWaveFp4D_hasDerivAt {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t : ℝ)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    HasDerivAt (fun z => varWaveFp4D S C_ang τ t y z ψ)
      (varWaveDFp4D S C_ang τ t y φ ψ) φ := by
  have hv := S.deriv_v_p t y hy φ ψ
  have hvt := S.deriv_vt_p t y hy φ ψ
  have hvy := S.deriv_vy_p t y hy φ ψ
  have hvp := S.deriv_vp_p t y hy φ ψ
  have hvs := S.deriv_vs_p t y hy φ ψ
  have hDt : HasDerivAt (fun z => varWaveDtInt S t y z ψ)
      (S.vtp t y φ ψ + varAxialDrift C t y * S.vps t y φ ψ +
       (1 - y ^ 2) * C.cty t y * S.vyp t y φ ψ) φ := by
    unfold varWaveDtInt
    exact (hvt.fun_add (hvs.const_mul _)).fun_add (hvy.const_mul _)
  have hA : HasDerivAt (fun z => varWaveA4D S τ t y z ψ)
      (2 * τ * carlemanWeightQ t *
        (S.vtp t y φ ψ + varAxialDrift C t y * S.vps t y φ ψ +
         (1 - y ^ 2) * C.cty t y * S.vyp t y φ ψ) +
       2 * τ * carlemanWeightQp t * S.vp t y φ ψ) φ := by
    unfold varWaveA4D
    exact (hDt.const_mul _).fun_add (hv.const_mul _)
  have hF2 := (hvy.const_mul ((1 - y ^ 2) * C.ayp t y)).fun_add
    (hvp.const_mul (C.wp t y / (1 - y ^ 2)))
  have hfn_fp : (fun z => varWaveFp4D S C_ang τ t y z ψ) =
      fun z => (2 * (((1 - y ^ 2) * C.ayp t y) * S.vy t y z ψ + (C.wp t y / (1 - y ^ 2)) * S.vp t y z ψ)) *
          varWaveA4D S τ t y z ψ -
        (C_ang * S.v t y z ψ) * (((1 - y ^ 2) * C.ayp t y) * S.vy t y z ψ + (C.wp t y / (1 - y ^ 2)) * S.vp t y z ψ) := by
    ext z; unfold varWaveFp4D; ring
  rw [hfn_fp]
  unfold varWaveDFp4D
  convert ((hF2.const_mul 2).fun_mul hA).fun_sub ((hv.const_mul C_ang).fun_mul hF2) using 1
  dsimp only [varWaveA4D, varWaveDtInt]

private lemma varWaveFs4D_hasDerivAt {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t : ℝ)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    HasDerivAt (fun z => varWaveFs4D S C_ang τ t y φ z)
      (varWaveDFs4D S C_ang τ t y φ ψ) ψ := by
  have hv := S.deriv_v_s t y φ ψ
  have hvt := S.deriv_vt_s t y φ ψ
  have hvy := S.deriv_vy_s t y hy φ ψ
  have hvp := S.deriv_vp_s t y hy φ ψ
  have hv2 : HasDerivAt (fun z => (S.v t y φ z) ^ 2) (2 * S.v t y φ ψ * S.vs t y φ ψ) ψ := by
    simpa [sq] using (hv.fun_mul hv).congr_deriv (by ring)
  have hvt2 : HasDerivAt (fun z => (S.vt t y φ z) ^ 2) (2 * S.vt t y φ ψ * S.vts t y φ ψ) ψ := by
    simpa [sq] using (hvt.fun_mul hvt).congr_deriv (by ring)
  have hvy2 : HasDerivAt (fun z => (S.vy t y φ z) ^ 2) (2 * S.vy t y φ ψ * S.vys t y φ ψ) ψ := by
    simpa [sq] using (hvy.fun_mul hvy).congr_deriv (by ring)
  have hvp2 : HasDerivAt (fun z => (S.vp t y φ z) ^ 2) (2 * S.vp t y φ ψ * S.vps t y φ ψ) ψ := by
    simpa [sq] using (hvp.fun_mul hvp).congr_deriv (by ring)
  have hQ : HasDerivAt (fun z => varWaveQang4D S t y φ z)
      ((1 - y ^ 2) * C.ayy t y * (2 * S.vy t y φ ψ * S.vys t y φ ψ) +
       2 * (1 - y ^ 2) * C.ayp t y * (S.vys t y φ ψ * S.vp t y φ ψ + S.vy t y φ ψ * S.vps t y φ ψ) +
       (C.wp t y / (1 - y ^ 2)) * (2 * S.vp t y φ ψ * S.vps t y φ ψ)) ψ := by
    have hfn : (fun z => varWaveQang4D S t y φ z) =
        fun z => ((1 - y ^ 2) * C.ayy t y * (S.vy t y φ z) ^ 2 +
          (2 * (1 - y ^ 2) * C.ayp t y) * (S.vy t y φ z * S.vp t y φ z)) +
          (C.wp t y / (1 - y ^ 2)) * (S.vp t y φ z) ^ 2 := by
      ext z; unfold varWaveQang4D; ring
    rw [hfn]
    convert ((hvy2.const_mul _).fun_add ((hvy.fun_mul hvp).const_mul (2 * (1 - y ^ 2) * C.ayp t y))).fun_add
      (hvp2.const_mul _) using 1
  have w1 := (hvt2.fun_add (hv2.const_mul (τ ^ 2 * (carlemanWeightQ t) ^ 2))).const_mul
    (2 * τ * carlemanWeightQ t * varAxialDrift C t y)
  have w2 := hQ.const_mul (2 * τ * carlemanWeightQ t * varAxialDrift C t y)
  have w3 := (hv.const_mul (C_ang * varAxialDrift C t y)).fun_mul hvt
  have hfn : (fun z => varWaveFs4D S C_ang τ t y φ z) =
      fun z => (2 * τ * carlemanWeightQ t * varAxialDrift C t y) *
          ((S.vt t y φ z) ^ 2 + τ ^ 2 * (carlemanWeightQ t) ^ 2 * (S.v t y φ z) ^ 2) -
        (2 * τ * carlemanWeightQ t * varAxialDrift C t y) * varWaveQang4D S t y φ z -
        (C_ang * varAxialDrift C t y * S.v t y φ z) * S.vt t y φ z := by
    ext z; unfold varWaveFs4D; ring
  rw [hfn]
  unfold varWaveDFs4D
  convert (w1.fun_sub w2).fun_sub w3 using 1
  try ring

private lemma abs_mul_le_half_sq_add {a b : ℝ} : |a * b| ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
  rw [abs_mul]
  have h1 : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  have ha : |a| ^ 2 = a ^ 2 := sq_abs a
  have hb : |b| ^ 2 = b ^ 2 := sq_abs b
  linarith

private lemma varcoeff_drift_and_scale_bounds {b : ℝ} (C : VarCoeffSphereWaveCoeffs b)
    (hb0 : b ≤ 0)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    {t y : ℝ} (htb : t ≤ b) (hy : y ∈ Icc (-1 : ℝ) 1) :
    let eb2 := Real.exp (t / 2)
    let et := Real.exp t
    let emt := Real.exp (-t)
    let β := varAxialDrift C t y
    let βt := varAxialDriftDt C t y
    eb2 ≤ 1 / 1024 ∧
    C.K_var * eb2 ≤ 1 / 1024 ∧
    C.K_var ^ 2 * eb2 ≤ 1 / 1024 ∧
    C.K_var ^ 3 * eb2 ≤ 1 / 1024 ∧
    C.K_var * et ≤ (1 / 1024 : ℝ) * eb2 ∧
    C.K_var ^ 2 * et ≤ (1 / 1024 : ℝ) * eb2 ∧
    C.K_var ^ 3 * et ≤ (1 / 1024 : ℝ) * eb2 ∧
    C.K_var ≤ (1 / 1024 : ℝ) * (|C.Ω_rot| * emt) * Real.exp (t / 4) ∧
    |β| ≤ 2 * |C.Ω_rot| * emt ∧
    |βt| ≤ 2 * |C.Ω_rot| * emt ∧
    β ^ 2 ≤ 4 * C.Ω_rot ^ 2 * Real.exp (-2 * t) ∧
    βt ^ 2 ≤ 4 * C.Ω_rot ^ 2 * Real.exp (-2 * t) ∧
    (3 / 4 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) ≤ -β * βt := by
  intro eb2 et emt β βt
  have ht0 : t ≤ 0 := le_trans htb hb0
  have heb2_pos : 0 < eb2 := Real.exp_pos _
  have het_pos : 0 < et := Real.exp_pos _
  have hemt_pos : 0 < emt := Real.exp_pos _
  have heb2_le_b : eb2 ≤ Real.exp (b / 2) := Real.exp_le_exp.mpr (by linarith)
  have hKv1 : 1 ≤ C.K_var := C.hKv
  have hK01 : 1 ≤ C.K₀ := C.hK₀
  have hKv2 : C.K_var ≤ C.K_var ^ 2 := by nlinarith
  have hKv3 : C.K_var ^ 2 ≤ C.K_var ^ 3 := by nlinarith
  have hKv3_ge1 : 1 ≤ C.K_var ^ 3 := by nlinarith
  have h1024_pos : (0 : ℝ) < 1024 * C.K_var ^ 3 := by positivity
  have hKv3_eb2 : C.K_var ^ 3 * eb2 ≤ 1 / 1024 := by
    have h1 : eb2 ≤ 1 / (1024 * C.K_var ^ 3) := le_trans heb2_le_b hb_kv
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C.K_var ^ 3)
    have h3 : C.K_var ^ 3 * (1 / (1024 * C.K_var ^ 3)) = 1 / 1024 := by
      field_simp [show C.K_var ^ 3 ≠ 0 by positivity]
    rwa [h3] at h2
  have hKv2_eb2 : C.K_var ^ 2 * eb2 ≤ 1 / 1024 :=
    le_trans (mul_le_mul_of_nonneg_right hKv3 heb2_pos.le) hKv3_eb2
  have hKv1_eb2 : C.K_var * eb2 ≤ 1 / 1024 :=
    le_trans (mul_le_mul_of_nonneg_right hKv2 heb2_pos.le) hKv2_eb2
  have heb2_small : eb2 ≤ 1 / 1024 :=
    le_trans (by nlinarith [heb2_pos] : eb2 ≤ C.K_var * eb2) hKv1_eb2
  have het_eq : et = eb2 * eb2 := by
    dsimp [et, eb2]; rw [← Real.exp_add]; ring_nf
  have hKv1_et : C.K_var * et ≤ (1 / 1024 : ℝ) * eb2 := by
    rw [het_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKv1_eb2 heb2_pos.le
  have hKv2_et : C.K_var ^ 2 * et ≤ (1 / 1024 : ℝ) * eb2 := by
    rw [het_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKv2_eb2 heb2_pos.le
  have hKv3_et : C.K_var ^ 3 * et ≤ (1 / 1024 : ℝ) * eb2 := by
    rw [het_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hKv3_eb2 heb2_pos.le
  -- Bounds from hb_om
  have hΩ_pos : 0 < |C.Ω_rot| := abs_pos.mpr C.hΩ
  have hden_om_pos : 0 < 1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2) := by positivity
  have hom_prod : (C.K₀ + C.K_var ^ 2) * eb2 ≤ |C.Ω_rot| / 1024 := by
    have h1 : eb2 ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)) :=
      le_trans heb2_le_b hb_om
    have h2 : 1024 * (C.K₀ + C.K_var ^ 2) ≤ 1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2) := by
      nlinarith
    have h3 : |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)) ≤
        |C.Ω_rot| / (1024 * (C.K₀ + C.K_var ^ 2)) :=
      div_le_div_of_nonneg_left hΩ_pos.le (by positivity) h2
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h3)
      (by positivity : 0 ≤ C.K₀ + C.K_var ^ 2)
    have h5 : (C.K₀ + C.K_var ^ 2) * (|C.Ω_rot| / (1024 * (C.K₀ + C.K_var ^ 2))) =
        |C.Ω_rot| / 1024 := by
      field_simp [show C.K₀ + C.K_var ^ 2 ≠ 0 by positivity]
    rwa [h5] at h4
  have hKv_om_t4 : C.K_var ≤ (1 / 1024 : ℝ) * (|C.Ω_rot| * emt) * Real.exp (t / 4) := by
    have h1 : C.K_var * eb2 ≤ |C.Ω_rot| / 1024 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : C.K_var ≤ C.K₀ + C.K_var ^ 2)
        heb2_pos.le) hom_prod
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t / 2)).le
    have hcancel : C.K_var * eb2 * Real.exp (-t / 2) = C.K_var := by
      dsimp [eb2]; rw [mul_assoc, ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [hcancel] at hm
    have hexp_le : Real.exp (-t / 2) ≤ emt * Real.exp (t / 4) := by
      dsimp [emt]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hm2 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ |C.Ω_rot| / 1024)
    linarith
  have hK0Kv_emt : C.K₀ + C.K_var ≤ (1 / 1024 : ℝ) * (|C.Ω_rot| * emt) := by
    have h1 : (C.K₀ + C.K_var) * eb2 ≤ |C.Ω_rot| / 1024 :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith : C.K₀ + C.K_var ≤ C.K₀ + C.K_var ^ 2)
        heb2_pos.le) hom_prod
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t / 2)).le
    have hcancel : (C.K₀ + C.K_var) * eb2 * Real.exp (-t / 2) = C.K₀ + C.K_var := by
      dsimp [eb2]; rw [mul_assoc, ← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero, mul_one]
    rw [hcancel] at hm
    have hexp_le : Real.exp (-t / 2) ≤ emt := by
      dsimp [emt]; exact Real.exp_le_exp.mpr (by linarith)
    have hm2 := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ |C.Ω_rot| / 1024)
    linarith
  rcases C.bds_k t htb y hy with ⟨hk_abs, hkt_abs, _⟩
  have hσ_abs : |C.σ_side| = 1 := by
    have h : |C.σ_side| ^ 2 = 1 := by rw [sq_abs, C.hσ]
    nlinarith [abs_nonneg C.σ_side, h]
  have hmain_abs : |-C.σ_side * C.Ω_rot * emt| = |C.Ω_rot| * emt := by
    rw [abs_mul, abs_mul, abs_neg, hσ_abs, one_mul, abs_of_pos hemt_pos]
  have hmain_abs2 : |C.σ_side * C.Ω_rot * emt| = |C.Ω_rot| * emt := by
    rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hemt_pos]
  have hK0_nn : 0 ≤ C.K₀ := by linarith
  have hKv_nn : 0 ≤ C.K_var := by linarith
  have hβ_abs : |β| ≤ 2 * |C.Ω_rot| * emt := by
    dsimp [β, varAxialDrift]
    have h1 := abs_sub (-C.σ_side * C.Ω_rot * emt) (C.k_var t y)
    rw [hmain_abs] at h1
    linarith [hk_abs, hK0Kv_emt, hKv_nn]
  have hβt_abs : |βt| ≤ 2 * |C.Ω_rot| * emt := by
    dsimp [βt, varAxialDriftDt]
    have h1 := abs_sub (C.σ_side * C.Ω_rot * emt) (C.k_t t y)
    rw [hmain_abs2] at h1
    linarith [hkt_abs, hK0Kv_emt, hK0_nn]
  have hem2t : emt * emt = Real.exp (-2 * t) := by
    dsimp [emt]; rw [← Real.exp_add]; ring_nf
  have hβ_sq : β ^ 2 ≤ 4 * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by
    have h1 : |β| ^ 2 ≤ (2 * |C.Ω_rot| * emt) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg β) hβ_abs 2
    rw [sq_abs] at h1
    calc β ^ 2 ≤ 4 * |C.Ω_rot| ^ 2 * (emt * emt) := by linarith
      _ = 4 * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by rw [sq_abs, hem2t]
  have hβt_sq : βt ^ 2 ≤ 4 * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by
    have h1 : |βt| ^ 2 ≤ (2 * |C.Ω_rot| * emt) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg βt) hβt_abs 2
    rw [sq_abs] at h1
    calc βt ^ 2 ≤ 4 * |C.Ω_rot| ^ 2 * (emt * emt) := by linarith
      _ = 4 * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by rw [sq_abs, hem2t]
  have hβ_prod : (3 / 4 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) ≤ -β * βt := by
    have hexp_id : -β * βt =
        C.σ_side ^ 2 * C.Ω_rot ^ 2 * (emt * emt) +
        C.σ_side * C.Ω_rot * emt * (C.k_var t y - C.k_t t y) -
        C.k_var t y * C.k_t t y := by
      dsimp [β, βt, varAxialDrift, varAxialDriftDt]; ring
    rw [hexp_id, C.hσ, one_mul, hem2t]
    have hmid : |C.σ_side * C.Ω_rot * emt * (C.k_var t y - C.k_t t y)| ≤
        (1 / 8 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by
      rw [abs_mul, hmain_abs2]
      have hdiff_le : |C.k_var t y - C.k_t t y| ≤ C.K₀ + C.K_var :=
        le_trans (abs_sub _ _) (add_le_add hk_abs hkt_abs)
      have hm := mul_le_mul_of_nonneg_left (le_trans hdiff_le hK0Kv_emt)
        (by positivity : 0 ≤ |C.Ω_rot| * emt)
      calc |C.Ω_rot| * emt * |C.k_var t y - C.k_t t y|
          ≤ |C.Ω_rot| * emt * ((1 / 1024 : ℝ) * (|C.Ω_rot| * emt)) := hm
        _ = (1 / 1024 : ℝ) * |C.Ω_rot| ^ 2 * (emt * emt) := by ring
        _ = (1 / 1024 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by rw [sq_abs, hem2t]
        _ ≤ (1 / 8 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by
            have : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) := by positivity
            linarith
    have htail : |C.k_var t y * C.k_t t y| ≤ (1 / 8 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by
      rw [abs_mul]
      have hp1 : |C.k_var t y| ≤ (1 / 1024 : ℝ) * (|C.Ω_rot| * emt) := by
        linarith [hk_abs, hK0Kv_emt, hKv_nn]
      have hp2 : |C.k_t t y| ≤ (1 / 1024 : ℝ) * (|C.Ω_rot| * emt) := by
        linarith [hkt_abs, hK0Kv_emt, hK0_nn]
      have hm := mul_le_mul hp1 hp2 (abs_nonneg _) (by positivity)
      calc |C.k_var t y| * |C.k_t t y|
          ≤ ((1 / 1024 : ℝ) * (|C.Ω_rot| * emt)) * ((1 / 1024 : ℝ) * (|C.Ω_rot| * emt)) := hm
        _ = (1 / 1048576 : ℝ) * |C.Ω_rot| ^ 2 * (emt * emt) := by ring
        _ = (1 / 1048576 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by rw [sq_abs, hem2t]
        _ ≤ (1 / 8 : ℝ) * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by
            have : 0 ≤ C.Ω_rot ^ 2 * Real.exp (-2 * t) := by positivity
            linarith
    have hm1 := neg_le_of_abs_le hmid
    have hm2 := le_of_abs_le htail
    linarith
  exact ⟨heb2_small, hKv1_eb2, hKv2_eb2, hKv3_eb2, hKv1_et, hKv2_et, hKv3_et,
    hKv_om_t4, hβ_abs, hβt_abs, hβ_sq, hβt_sq, hβ_prod⟩


def varWaveEpt4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_pert τ t y φ ψ : ℝ) : ℝ :=
  let C_ang := 64 * (C_pert + 1)
  ((1 / 16 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
    ((2 * C_ang + 16 * C_pert + 4) * τ ^ 2 + (C_ang ^ 2 + 16 * C_pert + 16))) *
      (S.v t y φ ψ) ^ 2 +
  (1 / 2 : ℝ) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
  ((τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
   (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
   (C_pert + 1) * (S.vy_norm t y φ ψ) ^ 2 +
   (C_pert + 1) * (S.vp_norm t y φ ψ) ^ 2)

private lemma neg_abs_mul_le {M X Y : ℝ} (_hM : 0 ≤ M) {c : ℝ} (hc : |c| ≤ M) :
    -(M * (|X| * |Y|)) ≤ c * (X * Y) := by
  have h1 : |c * (X * Y)| ≤ M * (|X| * |Y|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg (abs_nonneg X) (abs_nonneg Y))
  exact neg_le_of_abs_le h1

private lemma abs_prod_weighted_sq {A B : ℝ} :
    2 * (|A| * |B|) ≤ A ^ 2 + B ^ 2 := by
  have h : 0 ≤ (|A| - |B|) ^ 2 := sq_nonneg _
  nlinarith [sq_abs A, sq_abs B, h]

private lemma varcoeff_sa_and_diag123_pure_4d
    (C_pert τ y s eb2 et em2t Ω_rot K_var q qp qppp β βt ayyt ayp aypt aypy wpt cty ctyt ctyy : ℝ)
    (hCp : 0 ≤ C_pert)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hy_abs : |y| ≤ 1)
    (hs2_le1 : s ^ 2 ≤ 1)
    (hq_half : (1 / 2 : ℝ) ≤ q)
    (hq_one : q ≤ 1)
    (hqp_def : qp = -(1 / 4 : ℝ) * eb2)
    (hqppp_def : qppp = -(1 / 16 : ℝ) * eb2)
    (heb2_pos : 0 < eb2)
    (_het_pos : 0 < et)
    (_hem2t_pos : 0 < em2t)
    (heb2_small : eb2 ≤ 1 / 1024)
    (hKv1_et : K_var * et ≤ (1 / 1024 : ℝ) * eb2)
    (hβ_sq : β ^ 2 ≤ 4 * Ω_rot ^ 2 * em2t)
    (hβt_sq : βt ^ 2 ≤ 4 * Ω_rot ^ 2 * em2t)
    (hβ_prod : (3 / 4 : ℝ) * Ω_rot ^ 2 * em2t ≤ -β * βt)
    (hayyt_abs : |ayyt| ≤ K_var * et)
    (hwpt_abs : |wpt| ≤ K_var * et)
    (hayp_abs : |ayp| ≤ K_var * et)
    (haypt_abs : |aypt| ≤ K_var * et)
    (haypy_abs : |aypy| ≤ K_var * et)
    (hcty_abs : |cty| ≤ K_var * et)
    (hctyt_abs : |ctyt| ≤ K_var * et)
    (hctyy_abs : |ctyy| ≤ K_var * et)
    {L_val R1_val v Dt vs vyn vpn S_val A_val P_val : ℝ}
    (hop_eq : S_val + A_val = P_val + βt * vs + τ * qp * v)
    (hA_eq : A_val = 2 * τ * q * Dt + 2 * τ * qp * v)
    (h_op_pt : |P_val| ≤ |L_val| + |R1_val|)
    (h_R1_pt : R1_val ^ 2 ≤ C_pert *
      ((Dt + τ * q * v) ^ 2 + Ω_rot ^ 2 * em2t * vs ^ 2 + vyn ^ 2 + vpn ^ 2 + v ^ 2)) :
    let C_ang := 64 * (C_pert + 1)
    let VS2 := Ω_rot ^ 2 * em2t * vs ^ 2
    ((S_val + A_val) ^ 2 ≤
      4 * L_val ^ 2 + 8 * C_pert * Dt ^ 2 + (8 * C_pert + 1 / 4) * τ ^ 2 * v ^ 2 +
      4 * C_pert * v ^ 2 + (4 * C_pert + 16) * VS2 + 4 * C_pert * vyn ^ 2 + 4 * C_pert * vpn ^ 2) ∧
    ((1 / 2 : ℝ) * τ ^ 2 * Dt ^ 2 - (1 / 4 : ℝ) * τ ^ 2 * v ^ 2 ≤ A_val ^ 2) ∧
    (((7 / 64 : ℝ) * eb2 * τ ^ 3 - (C_ang + 1) * τ ^ 2) * v ^ 2 +
     (C_ang - (1 / 8 : ℝ) * τ) * Dt ^ 2 +
     ((11 / 8 : ℝ) * τ - 4 * C_ang) * VS2 ≤
      (-C_ang * q ^ 2 * τ ^ 2 + 4 * cty * q ^ 3 * τ ^ 3 * y -
        2 * ctyy * q ^ 3 * s ^ 2 * τ ^ 3 - 2 * q ^ 2 * qp * τ ^ 3 + 2 * qppp * τ) * v ^ 2 +
      (C_ang + 4 * cty * q * τ * y - 2 * ctyy * q * s ^ 2 * τ - 6 * qp * τ) * Dt ^ 2 +
      (-C_ang * β ^ 2 + 4 * β ^ 2 * cty * q * τ * y -
        2 * β ^ 2 * ctyy * q * s ^ 2 * τ + 2 * β ^ 2 * qp * τ - 4 * β * βt * q * τ) * vs ^ 2)  := by
  dsimp only
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hCang_pos : 64 ≤ C_ang := by dsimp [C_ang]; linarith only [hCp]
  have hτ_ge : 256 ≤ τ := by dsimp [C_ang] at hCang_pos; linarith only [hCang_pos, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge]
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hq_nn : 0 ≤ q := by linarith only [hq_half]
  set VS2 : ℝ := Ω_rot ^ 2 * em2t * vs ^ 2
  have hwpt_eb2 : |wpt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hwpt_abs hKv1_et
  have hayyt_eb2 : |ayyt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hayyt_abs hKv1_et
  have haypy_eb2 : |aypy| ≤ (1 / 1024 : ℝ) * eb2 := le_trans haypy_abs hKv1_et
  have haypt_eb2 : |aypt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans haypt_abs hKv1_et
  have hayp_eb2 : |ayp| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hayp_abs hKv1_et
  have hctyy_eb2 : |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyy_abs hKv1_et
  have hctyt_eb2 : |ctyt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyt_abs hKv1_et
  have hcty_eb2 : |cty| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hcty_abs hKv1_et
  have hctyy_num : |ctyy| ≤ 1 / 1024 := le_trans hctyy_eb2 (by linarith [heb2_small])
  have hcty_num : |cty| ≤ 1 / 1024 := le_trans hcty_eb2 (by linarith [heb2_small])
  have h4cty_2ctyy : |4 * cty * y - 2 * ctyy * s ^ 2| ≤ (6 / 1024 : ℝ) * eb2 := by
    have h1 := abs_sub (4 * cty * y) (2 * ctyy * s ^ 2)
    have h2 : |4 * cty * y| ≤ 4 * ((1 / 1024 : ℝ) * eb2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hm := mul_le_mul hcty_eb2 hy_abs (abs_nonneg y) (by positivity)
      linarith
    have h3 : |2 * ctyy * s ^ 2| ≤ 2 * ((1 / 1024 : ℝ) * eb2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs2_nn]
      have hm := mul_le_mul hctyy_eb2 hs2_le1 hs2_nn (by positivity)
      linarith
    linarith
  have hSA_ub :
      (S_val + A_val) ^ 2 ≤
        4 * (L_val) ^ 2 +
        8 * C_pert * Dt ^ 2 +
        (8 * C_pert + 1 / 4) * τ ^ 2 * v ^ 2 +
        4 * C_pert * v ^ 2 +
        (4 * C_pert + 16) * VS2 +
        4 * C_pert * vyn ^ 2 +
        4 * C_pert * vpn ^ 2 := by
    have habs : |S_val + A_val| ≤
        |L_val| + |R1_val| +
        |βt * vs| + |τ * qp * v| := by
      rw [hop_eq]
      have h1 := abs_add_le
        (P_val + βt * vs)
        (τ * qp * v)
      have h2 := abs_add_le
        (P_val) (βt * vs)
      linarith only [h_op_pt, h1, h2]
    have h4sq : ∀ x₁ x₂ x₃ x₄ : ℝ,
        (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * x₁ ^ 2 + 4 * x₂ ^ 2 + 4 * x₃ ^ 2 + 4 * x₄ ^ 2 := by
      intro x₁ x₂ x₃ x₄
      have hp : 0 ≤ (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 +
          (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₃ - x₄) ^ 2 := by positivity
      linarith only [hp]
    have hsq1 : (S_val + A_val) ^ 2 ≤
        (|L_val| + |R1_val| +
         |βt * vs| + |τ * qp * v|) ^ 2 := by
      rw [← sq_abs (S_val + A_val)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq2 := h4sq |L_val| |R1_val|
      |βt * vs| |τ * qp * v|
    rw [sq_abs, sq_abs, sq_abs, sq_abs] at hsq2
    have hDtq : (Dt + τ * q * v) ^ 2 ≤ 2 * Dt ^ 2 + 2 * τ ^ 2 * v ^ 2 := by
      have hp1 : 0 ≤ (Dt - τ * q * v) ^ 2 := sq_nonneg _
      have hq2_le : (q) ^ 2 ≤ 1 := by (have _nl0 := hq_half; have _nl1 := hq_one; have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
      have hm := mul_le_mul_of_nonneg_right hq2_le (by positivity : 0 ≤ 2 * τ ^ 2 * v ^ 2)
      (have _nl0 := hp1; have _nl1 := hm; have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
    have hR1_4 : 4 * (R1_val) ^ 2 ≤
        8 * C_pert * Dt ^ 2 + 8 * C_pert * τ ^ 2 * v ^ 2 +
        4 * C_pert * VS2 + 4 * C_pert * vyn ^ 2 + 4 * C_pert * vpn ^ 2 + 4 * C_pert * v ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h_R1_pt (by norm_num : (0 : ℝ) ≤ 4)
      have hm2 := mul_le_mul_of_nonneg_left hDtq (by positivity : 0 ≤ 4 * C_pert)
      dsimp [VS2]; linarith only [hm, hm2]
    have hβt_4 : 4 * (βt * vs) ^ 2 ≤ 16 * VS2 := by
      have hm := mul_le_mul_of_nonneg_right hβt_sq (by positivity : 0 ≤ 4 * vs ^ 2)
      dsimp [VS2]; (have _nl0 := hm; have _nl1 := hCp; have _nl2 := hq_nn; clear * - _nl0 _nl1 _nl2; nlinarith)
    have hqp_4 : 4 * (τ * qp * v) ^ 2 ≤ (1 / 4 : ℝ) * τ ^ 2 * v ^ 2 := by
      rw [hqp_def]
      have heb2_sq : eb2 ^ 2 ≤ 1 := by (have _nl0 := heb2_small; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
      have hm := mul_le_mul_of_nonneg_left heb2_sq (by positivity : 0 ≤ (1 / 4 : ℝ) * τ ^ 2 * v ^ 2)
      (have _nl0 := hm; have _nl1 := hCp; have _nl2 := hq_nn; clear * - _nl0 _nl1 _nl2; nlinarith)
    linarith only [hsq1, hsq2, hR1_4, hβt_4, hqp_4]
  -- 2. Lower bound on A^2: (1/2) τ^2 Dt^2 - (1/4) τ^2 v^2 ≤ A^2
  have hA_lb : (1 / 2 : ℝ) * τ ^ 2 * Dt ^ 2 - (1 / 4 : ℝ) * τ ^ 2 * v ^ 2 ≤ A_val ^ 2 := by
    rw [hA_eq]
    have hp : 0 ≤ (1 / 2 : ℝ) * (2 * τ * q * Dt +
        4 * τ * qp * v) ^ 2 := by positivity
    have hq2_ge : (1 / 4 : ℝ) ≤ (q) ^ 2 := by (have _nl0 := hq_half; have _nl1 := hCp; have _nl2 := hq_nn; clear * - _nl0 _nl1 _nl2; nlinarith)
    have hm1 := mul_le_mul_of_nonneg_right hq2_ge (by positivity : 0 ≤ 2 * τ ^ 2 * Dt ^ 2)
    have hqp2_le : qp ^ 2 ≤ 1 / 16 := by
      rw [hqp_def]; (have _nl0 := heb2_small; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
    have hm2 := mul_le_mul_of_nonneg_right hqp2_le (by positivity : 0 ≤ 4 * τ ^ 2 * v ^ 2)
    (have _nl0 := hp; have _nl1 := hm1; have _nl2 := hm2; have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
  -- 4. Five diagonal bounds
  have hq3_abs : |q ^ 3| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hq_nn 3)]
    calc q ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hq_nn hq_one 3
      _ = 1 := one_pow 3
  have hD1_vv :
      ((7 / 64 : ℝ) * eb2 * τ ^ 3 - (C_ang + 1) * τ ^ 2) * v ^ 2 ≤
        (-C_ang * q ^ 2 * τ ^ 2 + 4 * cty * q ^ 3 * τ ^ 3 * y -
          2 * ctyy * q ^ 3 * s ^ 2 * τ ^ 3 - 2 * q ^ 2 * qp * τ ^ 3 + 2 * qppp * τ) * v ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
    have hmain : (1 / 8 : ℝ) * eb2 * τ ^ 3 ≤ -2 * q ^ 2 * qp * τ ^ 3 := by
      have hq2 : (1 / 4 : ℝ) ≤ q ^ 2 := by (clear * - hq_half; nlinarith)
      rw [hqp_def]
      have hm := mul_le_mul_of_nonneg_right hq2 (by positivity : 0 ≤ (1 / 2 : ℝ) * eb2 * τ ^ 3)
      linarith
    have hpert : -(1 / 64 : ℝ) * eb2 * τ ^ 3 ≤
        (4 * cty * y - 2 * ctyy * s ^ 2) * q ^ 3 * τ ^ 3 := by
      have hab : |(4 * cty * y - 2 * ctyy * s ^ 2) * q ^ 3| ≤ (1 / 64 : ℝ) * eb2 := by
        rw [abs_mul]; (have _nl0 := h4cty_2ctyy; have _nl1 := hq3_abs; have _nl2 := abs_nonneg (4 * cty * y - 2 * ctyy * s ^ 2); have _nl3 := heb2_pos; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have hm := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hab) (by positivity : 0 ≤ τ ^ 3)
      linarith
    have hq2_1 : -C_ang * τ ^ 2 ≤ -C_ang * q ^ 2 * τ ^ 2 := by
      have hq2 : q ^ 2 ≤ 1 := by (have _nl0 := hq_one; have _nl1 := hq_nn; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
      (have _nl0 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ C_ang * τ ^ 2); have _nl1 := hCp; have _nl2 := hq_nn; clear * - _nl0 _nl1 _nl2; nlinarith)
    have hq3p : -τ ^ 2 ≤ 2 * qppp * τ := by
      rw [hqppp_def]; (have _nl0 := heb2_small; have _nl1 := hτ_ge; have _nl2 := heb2_pos; have _nl3 := hCp; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
    linarith
  have hD2_DD :
      (C_ang - (1 / 8 : ℝ) * τ) * Dt ^ 2 ≤
        (C_ang + 4 * cty * q * τ * y - 2 * ctyy * q * s ^ 2 * τ - 6 * qp * τ) * Dt ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg Dt)
    have hqp_nn : 0 ≤ -6 * qp * τ := by
      rw [hqp_def]; (have _nl0 := heb2_pos; have _nl1 := hτ_pos; clear * - _nl0 _nl1; nlinarith)
    have hab : |(4 * cty * y - 2 * ctyy * s ^ 2) * q| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_nonneg hq_nn]
      have h1 : |4 * cty * y - 2 * ctyy * s ^ 2| ≤ 6 / 1024 := le_trans h4cty_2ctyy (by linarith [heb2_small])
      have hm := mul_le_mul h1 hq_one hq_nn (by norm_num)
      linarith
    have hm := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hab) hτ_pos.le
    linarith
  have hD3_ss :
      ((11 / 8 : ℝ) * τ - 4 * C_ang) * VS2 ≤
        (-C_ang * β ^ 2 + 4 * β ^ 2 * cty * q * τ * y -
          2 * β ^ 2 * ctyy * q * s ^ 2 * τ + 2 * β ^ 2 * qp * τ - 4 * β * βt * q * τ) * vs ^ 2 := by
    have hmain : (3 / 2 : ℝ) * τ * VS2 ≤ -4 * β * βt * q * τ * vs ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left hβ_prod (by positivity : 0 ≤ 4 * q * τ * vs ^ 2)
      have hm2 := mul_le_mul_of_nonneg_right hq_half
        (by positivity : 0 ≤ 3 * τ * (Ω_rot ^ 2 * em2t * vs ^ 2))
      dsimp [VS2] at hm2 ⊢; linarith
    have hc1 : -4 * C_ang * VS2 ≤ -C_ang * β ^ 2 * vs ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hβ_sq (by positivity : 0 ≤ C_ang)
      have hm2 := mul_le_mul_of_nonneg_right hm (sq_nonneg vs)
      dsimp [VS2]; linarith
    have hc2 : -(1 / 16 : ℝ) * τ * VS2 ≤
        (4 * cty * y - 2 * ctyy * s ^ 2) * q * τ * β ^ 2 * vs ^ 2 := by
      have hab : |(4 * cty * y - 2 * ctyy * s ^ 2) * q| ≤ 1 / 64 := by
        rw [abs_mul, abs_of_nonneg hq_nn]
        have h1 : |4 * cty * y - 2 * ctyy * s ^ 2| ≤ 6 / 1024 := le_trans h4cty_2ctyy (by linarith [heb2_small])
        have hm := mul_le_mul h1 hq_one hq_nn (by norm_num)
        linarith
      have hm1 := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hab)
        (by positivity : 0 ≤ τ * β ^ 2 * vs ^ 2)
      have hm2 := mul_le_mul_of_nonneg_left hβ_sq (by positivity : 0 ≤ (1 / 64 : ℝ) * τ)
      have hm3 := mul_le_mul_of_nonneg_right hm2 (sq_nonneg vs)
      dsimp [VS2]; linarith
    have hc3 : -(1 / 16 : ℝ) * τ * VS2 ≤ 2 * β ^ 2 * qp * τ * vs ^ 2 := by
      have hqp_eq : 2 * qp = -(1 / 2 : ℝ) * eb2 := by rw [hqp_def]; ring
      have h1 : 2 * β ^ 2 * qp * τ * vs ^ 2 = -(1 / 2 : ℝ) * eb2 * τ * (β ^ 2 * vs ^ 2) := by
        linear_combination (β ^ 2 * τ * vs ^ 2) * hqp_eq
      rw [h1]
      have hm23 : (1 / 2 : ℝ) * eb2 * τ * (β ^ 2 * vs ^ 2) ≤ (1 / 512 : ℝ) * τ * VS2 := by
        calc (1 / 2 : ℝ) * eb2 * τ * (β ^ 2 * vs ^ 2)
            = ((1 / 2 : ℝ) * eb2 * τ) * β ^ 2 * vs ^ 2 := by ring
          _ ≤ ((1 / 2 : ℝ) * eb2 * τ) * (4 * Ω_rot ^ 2 * em2t) * vs ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hβ_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * eb2 * τ))
                (sq_nonneg vs)
          _ = eb2 * (2 * τ * VS2) := by dsimp [VS2]; ring
          _ ≤ (1 / 1024 : ℝ) * (2 * τ * VS2) :=
              mul_le_mul_of_nonneg_right heb2_small (by positivity : 0 ≤ 2 * τ * VS2)
          _ = (1 / 512 : ℝ) * τ * VS2 := by ring
      have hτVS : 0 ≤ τ * VS2 := by positivity
      linarith
    linarith
  refine ⟨hSA_ub, hA_lb, ?_⟩
  dsimp only [C_ang, VS2] at hD1_vv hD2_DD hD3_ss ⊢
  linarith only [hD1_vv, hD2_DD, hD3_ss]


private lemma varcoeff_diag45_pure_4d
    (C_pert τ y s eb2 et K_var q qp ayy ayyt ayyy wp wpt wpy cty ctyt ctyy : ℝ)
    (hCp : 0 ≤ C_pert)
    (hKv : 1 ≤ K_var)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hy_abs : |y| ≤ 1)
    (hs_nn : 0 ≤ s)
    (hs2_le1 : s ^ 2 ≤ 1)
    (hs4_le1 : s ^ 4 ≤ 1)
    (hq_half : (1 / 2 : ℝ) ≤ q)
    (hq_one : q ≤ 1)
    (hqp_def : qp = -(1 / 4 : ℝ) * eb2)
    (heb2_pos : 0 < eb2)
    (_het_pos : 0 < et)
    (heb2_small : eb2 ≤ 1 / 1024)
    (hKv1_et : K_var * et ≤ (1 / 1024 : ℝ) * eb2)
    (hKv2_et : K_var ^ 2 * et ≤ (1 / 1024 : ℝ) * eb2)
    (hayy_lb : 1 / 2 ≤ ayy)
    (hayy_ub : ayy ≤ 2)
    (hayyt_abs : |ayyt| ≤ K_var * et)
    (hayyy_abs : |ayyy| ≤ K_var)
    (hwp_lb : 1 / 8 ≤ wp)
    (hwp_ub : wp ≤ 2)
    (hwpt_abs : |wpt| ≤ K_var * et)
    (hwpy_abs : |wpy| ≤ K_var)
    (hcty_abs : |cty| ≤ K_var * et)
    (hctyt_abs : |ctyt| ≤ K_var * et)
    (hctyy_abs : |ctyy| ≤ K_var * et)
    (vyn vpn : ℝ) :
    let C_ang := 64 * (C_pert + 1)
    ((3 / 8 : ℝ) * C_ang + (3 / 16 : ℝ) * eb2 * τ) * vyn ^ 2 +
    ((1 / 8 : ℝ) * C_ang + (3 / 64 : ℝ) * eb2 * τ) * vpn ^ 2 ≤
      (C_ang * ayy - C_ang * cty ^ 2 * s ^ 2 -
        2 * ayy * ctyy * q * s ^ 2 * τ - 2 * ayy * qp * τ +
        2 * ayyt * q * τ + 2 * ayyy * cty * q * s ^ 2 * τ +
        4 * cty ^ 3 * q * s ^ 2 * τ * y - 2 * cty ^ 2 * ctyy * q * s ^ 4 * τ +
        2 * cty ^ 2 * qp * s ^ 2 * τ - 4 * cty * ctyt * q * s ^ 2 * τ) * vyn ^ 2 +
      (C_ang * wp + 2 * cty * q * s ^ 2 * τ * wpy +
        2 * ctyy * q * s ^ 2 * τ * wp + 2 * q * τ * wpt -
        2 * qp * τ * wp) * vpn ^ 2  := by
  dsimp only
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hCang_pos : 64 ≤ C_ang := by dsimp [C_ang]; linarith only [hCp]
  have hτ_ge : 256 ≤ τ := by dsimp [C_ang] at hCang_pos; linarith only [hCang_pos, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge]
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hq_nn : 0 ≤ q := by linarith only [hq_half]
  have hwpt_eb2 : |wpt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hwpt_abs hKv1_et
  have hayyt_eb2 : |ayyt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hayyt_abs hKv1_et
  have hctyy_eb2 : |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyy_abs hKv1_et
  have hctyt_eb2 : |ctyt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyt_abs hKv1_et
  have hcty_eb2 : |cty| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hcty_abs hKv1_et
  have hctyy_num : |ctyy| ≤ 1 / 1024 := le_trans hctyy_eb2 (by linarith [heb2_small])
  have hcty_num : |cty| ≤ 1 / 1024 := le_trans hcty_eb2 (by linarith [heb2_small])
  have hD4_yy :
      ((3 / 8 : ℝ) * C_ang + (3 / 16 : ℝ) * eb2 * τ) * vyn ^ 2 ≤
        (C_ang * ayy - C_ang * (cty) ^ 2 * s ^ 2 -
          2 * ayy * ctyy * q * s ^ 2 * τ - 2 * ayy * qp * τ +
          2 * ayyt * q * τ + 2 * ayyy * cty * q * s ^ 2 * τ +
          4 * (cty) ^ 3 * q * s ^ 2 * τ * y - 2 * (cty) ^ 2 * ctyy * q * s ^ 4 * τ +
          2 * (cty) ^ 2 * qp * s ^ 2 * τ - 4 * cty * ctyt * q * s ^ 2 * τ) * vyn ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg vyn)
    have hmain1 : (1 / 2 : ℝ) * C_ang ≤ C_ang * ayy :=
      by (have _nl0 := hayy_lb; have _nl1 := hCang_pos; have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
    have hmain2 : -(1 / 8 : ℝ) * C_ang ≤ -C_ang * (cty) ^ 2 * s ^ 2 := by
      have hsq : (cty) ^ 2 ≤ 1 / 8 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hcty_num 2
        rw [sq_abs] at h1; linarith
      have hcs : cty ^ 2 * s ^ 2 ≤ 1 / 8 := by
        have hm := mul_le_mul hsq hs2_le1 hs2_nn (by norm_num)
        linarith
      have hm2 := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ C_ang)
      linarith
    have hmain3 : (1 / 4 : ℝ) * eb2 * τ ≤ -2 * ayy * qp * τ := by
      rw [hqp_def]
      have hm := mul_le_mul_of_nonneg_right hayy_lb (by positivity : 0 ≤ (1 / 2 : ℝ) * eb2 * τ)
      linarith
    have hpert : |(-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
        2 * ayyy * cty * q * s ^ 2 + 4 * (cty) ^ 3 * q * s ^ 2 * y -
        2 * (cty) ^ 2 * ctyy * q * s ^ 4 + 2 * (cty) ^ 2 * qp * s ^ 2 -
        4 * cty * ctyt * q * s ^ 2)| ≤ (1 / 16 : ℝ) * eb2 := by
      have hayy_abs : |ayy| ≤ 2 := abs_le.mpr ⟨by linarith, hayy_ub⟩
      have hqp_abs : |qp| ≤ 1 := by
        rw [hqp_def, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos heb2_pos]
        linarith [heb2_small]
      have p1 : |-2 * ayy * ctyy * q * s ^ 2| ≤ (4 / 1024 : ℝ) * eb2 := by
        rw [show -2 * ayy * ctyy * q * s ^ 2 = -(2 * ayy * ctyy * q * s ^ 2) by ring,
            abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg hq_nn, abs_of_nonneg hs2_nn]
        have hm1 : |ayy| * |ctyy| ≤ 2 * ((1 / 1024 : ℝ) * eb2) :=
          mul_le_mul hayy_abs hctyy_eb2 (abs_nonneg _) (by norm_num)
        have hm2 : q * s ^ 2 ≤ 1 := by simpa using mul_le_mul hq_one hs2_le1 hs2_nn (by norm_num)
        have hm3 := mul_le_mul hm1 hm2 (mul_nonneg hq_nn hs2_nn) (by positivity)
        linarith
      have p2 : |2 * ayyt * q| ≤ (2 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hq_nn]
        (have _nl0 := hayyt_eb2; have _nl1 := hq_one; have _nl2 := abs_nonneg (ayyt); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have p3 : |2 * ayyy * cty * q * s ^ 2| ≤ (2 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg hq_nn, abs_of_nonneg hs2_nn]
        have hm1 : |ayyy| * |cty| ≤ K_var ^ 2 * et := by
          have hm := mul_le_mul hayyy_abs hcty_abs (abs_nonneg _) (by linarith [hKv])
          (have _nl0 := hm; have _nl1 := hCp; have _nl2 := hq_nn; clear * - _nl0 _nl1 _nl2; nlinarith)
        have hm2 : q * s ^ 2 ≤ 1 := by simpa using mul_le_mul hq_one hs2_le1 hs2_nn (by norm_num)
        have hm3 := mul_le_mul (le_trans hm1 hKv2_et) hm2 (mul_nonneg hq_nn hs2_nn) (by positivity)
        linarith
      have hcty2_eb2 : |cty| ^ 2 ≤ (1 / 1024 : ℝ) * eb2 := by
        have hm := mul_le_mul hcty_num hcty_eb2 (abs_nonneg _) (by norm_num)
        (have _nl0 := hm; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
      have p4 : |4 * (cty) ^ 3 * q * s ^ 2 * y| ≤ (4 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_pow, abs_of_nonneg hq_nn, abs_of_nonneg hs2_nn]
        have h3 : |cty| ^ 3 ≤ (1 / 1024 : ℝ) * eb2 := by
          calc |cty| ^ 3 = |cty| * |cty| ^ 2 := by ring
            _ ≤ 1 * ((1 / 1024 : ℝ) * eb2) := mul_le_mul (by linarith [hcty_num]) hcty2_eb2 (sq_nonneg _) zero_le_one
            _ = (1 / 1024 : ℝ) * eb2 := one_mul _
        have hm2 : q * s ^ 2 * |y| ≤ 1 := by
          have hqs2 : q * s ^ 2 ≤ 1 := by simpa using mul_le_mul hq_one hs2_le1 hs2_nn (by norm_num)
          simpa using mul_le_mul hqs2 hy_abs (abs_nonneg y) (by norm_num)
        have hm3 := mul_le_mul h3 hm2 (mul_nonneg (mul_nonneg hq_nn hs2_nn) (abs_nonneg y)) (by positivity)
        linarith
      have p5 : |2 * (cty) ^ 2 * ctyy * q * s ^ 4| ≤ (2 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_pow, abs_of_nonneg hq_nn, abs_of_nonneg (pow_nonneg hs_nn 4)]
        have hm1 : |cty| ^ 2 * |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := by
          calc |cty| ^ 2 * |ctyy| ≤ ((1 / 1024 : ℝ) * eb2) * 1 :=
                mul_le_mul hcty2_eb2 (by linarith [hctyy_num]) (abs_nonneg _) (by positivity)
            _ = (1 / 1024 : ℝ) * eb2 := mul_one _
        have hm2 : q * s ^ 4 ≤ 1 := by simpa using mul_le_mul hq_one hs4_le1 (pow_nonneg hs_nn 4) (by norm_num)
        have hm3 := mul_le_mul hm1 hm2 (mul_nonneg hq_nn (pow_nonneg hs_nn 4)) (by positivity)
        have hrw : 2 * |cty| ^ 2 * |ctyy| * q * s ^ 4 = 2 * ((|cty| ^ 2 * |ctyy|) * (q * s ^ 4)) := by ring
        rw [hrw]; linarith
      have p6 : |2 * (cty) ^ 2 * qp * s ^ 2| ≤ (2 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_pow, abs_of_nonneg hs2_nn]
        have hm2 : |qp| * s ^ 2 ≤ 1 := by (have _nl0 := hqp_abs; have _nl1 := hs2_le1; have _nl2 := abs_nonneg qp; have _nl3 := hs2_nn; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        (have _nl0 := hcty2_eb2; have _nl1 := hm2; have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
      have p7 : |4 * cty * ctyt * q * s ^ 2| ≤ (4 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg hq_nn, abs_of_nonneg hs2_nn]
        have hm1 : |cty| * |ctyt| ≤ (1 / 1024 : ℝ) * eb2 := by
          calc |cty| * |ctyt| ≤ 1 * ((1 / 1024 : ℝ) * eb2) :=
                mul_le_mul (by linarith [hcty_num]) hctyt_eb2 (abs_nonneg _) zero_le_one
            _ = (1 / 1024 : ℝ) * eb2 := one_mul _
        have hm2 : q * s ^ 2 ≤ 1 := by simpa using mul_le_mul hq_one hs2_le1 hs2_nn (by norm_num)
        have hm3 := mul_le_mul hm1 hm2 (mul_nonneg hq_nn hs2_nn) (by positivity)
        have hrw : 4 * |cty| * |ctyt| * q * s ^ 2 = 4 * ((|cty| * |ctyt|) * (q * s ^ 2)) := by ring
        rw [hrw]; linarith
      have htri : |(-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
          2 * ayyy * cty * q * s ^ 2 + 4 * (cty) ^ 3 * q * s ^ 2 * y -
          2 * (cty) ^ 2 * ctyy * q * s ^ 4 + 2 * (cty) ^ 2 * qp * s ^ 2 -
          4 * cty * ctyt * q * s ^ 2)| ≤
          |-2 * ayy * ctyy * q * s ^ 2| + |2 * ayyt * q| +
          |2 * ayyy * cty * q * s ^ 2| + |4 * (cty) ^ 3 * q * s ^ 2 * y| +
          |2 * (cty) ^ 2 * ctyy * q * s ^ 4| + |2 * (cty) ^ 2 * qp * s ^ 2| +
          |4 * cty * ctyt * q * s ^ 2| := by
        calc _ ≤ |-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
              2 * ayyy * cty * q * s ^ 2 + 4 * (cty) ^ 3 * q * s ^ 2 * y -
              2 * (cty) ^ 2 * ctyy * q * s ^ 4 + 2 * (cty) ^ 2 * qp * s ^ 2| +
              |4 * cty * ctyt * q * s ^ 2| := abs_sub _ _
          _ ≤ |-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
              2 * ayyy * cty * q * s ^ 2 + 4 * (cty) ^ 3 * q * s ^ 2 * y -
              2 * (cty) ^ 2 * ctyy * q * s ^ 4| +
              |2 * (cty) ^ 2 * qp * s ^ 2| +
              |4 * cty * ctyt * q * s ^ 2| := by
              have ha0 := abs_add_le
                (-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
                 2 * ayyy * cty * q * s ^ 2 + 4 * (cty) ^ 3 * q * s ^ 2 * y -
                 2 * (cty) ^ 2 * ctyy * q * s ^ 4)
                (2 * (cty) ^ 2 * qp * s ^ 2)
              linarith
          _ ≤ |-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
              2 * ayyy * cty * q * s ^ 2 + 4 * (cty) ^ 3 * q * s ^ 2 * y| +
              |2 * (cty) ^ 2 * ctyy * q * s ^ 4| +
              |2 * (cty) ^ 2 * qp * s ^ 2| +
              |4 * cty * ctyt * q * s ^ 2| := by
              have ha0 := abs_sub
                (-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
                 2 * ayyy * cty * q * s ^ 2 + 4 * (cty) ^ 3 * q * s ^ 2 * y)
                (2 * (cty) ^ 2 * ctyy * q * s ^ 4)
              linarith
          _ ≤ _ := by
              have a1 := abs_add_le (-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q +
                2 * ayyy * cty * q * s ^ 2) (4 * (cty) ^ 3 * q * s ^ 2 * y)
              have a2 := abs_add_le (-2 * ayy * ctyy * q * s ^ 2 + 2 * ayyt * q)
                (2 * ayyy * cty * q * s ^ 2)
              have a3 := abs_add_le (-2 * ayy * ctyy * q * s ^ 2) (2 * ayyt * q)
              linarith
      linarith [heb2_pos]
    have hm := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hpert) hτ_pos.le
    linarith
  have hD5_pp :
      ((1 / 8 : ℝ) * C_ang + (3 / 64 : ℝ) * eb2 * τ) * vpn ^ 2 ≤
        (C_ang * wp + 2 * cty * q * s ^ 2 * τ * wpy +
          2 * ctyy * q * s ^ 2 * τ * wp + 2 * q * τ * wpt -
          2 * qp * τ * wp) * vpn ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg vpn)
    have hmain1 : (1 / 8 : ℝ) * C_ang ≤ C_ang * wp := by (have _nl0 := hwp_lb; have _nl1 := hCang_pos; have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
    have hmain2 : (1 / 16 : ℝ) * eb2 * τ ≤ -2 * qp * τ * wp := by
      rw [hqp_def]
      have hm := mul_le_mul_of_nonneg_left hwp_lb (by positivity : 0 ≤ (1 / 2 : ℝ) * eb2 * τ)
      linarith
    have hwp_abs : |wp| ≤ 2 := abs_le.mpr ⟨by linarith, hwp_ub⟩
    have hpert : |2 * cty * q * s ^ 2 * wpy +
        2 * ctyy * q * s ^ 2 * wp + 2 * q * wpt| ≤ (1 / 64 : ℝ) * eb2 := by
      have q1 : |2 * cty * q * s ^ 2 * wpy| ≤ (2 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg hq_nn, abs_of_nonneg hs2_nn]
        have hm1 : |cty| * |wpy| ≤ K_var ^ 2 * et := by
          have hm := mul_le_mul hcty_abs hwpy_abs (abs_nonneg _) (by positivity)
          (have _nl0 := hm; have _nl1 := hCp; have _nl2 := hq_nn; clear * - _nl0 _nl1 _nl2; nlinarith)
        have hm2 : q * s ^ 2 ≤ 1 := by simpa using mul_le_mul hq_one hs2_le1 hs2_nn (by norm_num)
        have hm3 := mul_le_mul (le_trans hm1 hKv2_et) hm2 (mul_nonneg hq_nn hs2_nn) (by positivity)
        have hrw_q1 : 2 * |cty| * q * s ^ 2 * |wpy| = 2 * ((|cty| * |wpy|) * (q * s ^ 2)) := by ring
        rw [hrw_q1]; linarith
      have q2 : |2 * ctyy * q * s ^ 2 * wp| ≤ (4 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg hq_nn, abs_of_nonneg hs2_nn]
        have hm1 : |ctyy| * |wp| ≤ ((1 / 1024 : ℝ) * eb2) * 2 :=
          mul_le_mul hctyy_eb2 hwp_abs (abs_nonneg _) (by positivity)
        have hm2 : q * s ^ 2 ≤ 1 := by simpa using mul_le_mul hq_one hs2_le1 hs2_nn (by norm_num)
        have hm3 := mul_le_mul hm1 hm2 (mul_nonneg hq_nn hs2_nn) (by positivity)
        have hrw_q2 : 2 * |ctyy| * q * s ^ 2 * |wp| = 2 * ((|ctyy| * |wp|) * (q * s ^ 2)) := by ring
        rw [hrw_q2]; linarith
      have q3 : |2 * q * wpt| ≤ (2 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hq_nn]
        (have _nl0 := hwpt_eb2; have _nl1 := hq_one; have _nl2 := abs_nonneg (wpt); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have a1 := abs_add_le (2 * cty * q * s ^ 2 * wpy +
        2 * ctyy * q * s ^ 2 * wp) (2 * q * wpt)
      have a2 := abs_add_le (2 * cty * q * s ^ 2 * wpy)
        (2 * ctyy * q * s ^ 2 * wp)
      linarith [heb2_pos]
    have hm := mul_le_mul_of_nonneg_right (neg_le_of_abs_le hpert) hτ_pos.le
    linarith
  dsimp only [C_ang] at hD4_yy hD5_pp ⊢
  linarith only [hD4_yy, hD5_pp]


private lemma varcoeff_offdiag_1_2_pure_4d
    (C_pert τ y s eb2 et emt em2t Ω_rot K_var q qp qpp β βt cty ctyy : ℝ)
    (hCp : 0 ≤ C_pert)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hy_abs : |y| ≤ 1)
    (hs2_le1 : s ^ 2 ≤ 1)
    (hq_half : (1 / 2 : ℝ) ≤ q)
    (hqp_def : qp = -(1 / 4 : ℝ) * eb2)
    (hqpp_def : qpp = -(1 / 8 : ℝ) * eb2)
    (heb2_pos : 0 < eb2)
    (_het_pos : 0 < et)
    (_hemt_pos : 0 < emt)
    (_hem2t_pos : 0 < em2t)
    (hem2 : emt * emt = em2t)
    (heb2_small : eb2 ≤ 1 / 1024)
    (hKv1_et : K_var * et ≤ (1 / 1024 : ℝ) * eb2)
    (hβ_abs : |β| ≤ 2 * |Ω_rot| * emt)
    (hβt_abs : |βt| ≤ 2 * |Ω_rot| * emt)
    (hcty_abs : |cty| ≤ K_var * et)
    (hctyy_abs : |ctyy| ≤ K_var * et)
    (v Dt vs : ℝ) :
    let C_ang := 64 * (C_pert + 1)
    let VS2 := Ω_rot ^ 2 * em2t * vs ^ 2
    (-(1 / 16 : ℝ) * C_ang * (v ^ 2 + Dt ^ 2)) +
    (-(1 / 16 : ℝ) * C_ang * (v ^ 2 + VS2) - (1 / 64 : ℝ) * eb2 * τ ^ 3 * v ^ 2 -
      (1 / 32 : ℝ) * τ * VS2) ≤
      (-2 * C_ang * cty * y + C_ang * ctyy * s ^ 2) * (v * Dt) +
      (2 * C_ang * β * cty * y - C_ang * β * ctyy * s ^ 2 -
        8 * β * qpp * τ - 4 * βt * qp * τ) * (v * vs)  := by
  dsimp only
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hCang_pos : 64 ≤ C_ang := by dsimp [C_ang]; linarith only [hCp]
  have hτ_ge : 256 ≤ τ := by dsimp [C_ang] at hCang_pos; linarith only [hCang_pos, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge]
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hq_nn : 0 ≤ q := by linarith only [hq_half]
  set VS2 : ℝ := Ω_rot ^ 2 * em2t * vs ^ 2
  set W_s : ℝ := |Ω_rot| * emt * |vs|
  have hWs_nn : 0 ≤ W_s := by dsimp [W_s]; positivity
  have hWs_sq : W_s ^ 2 = VS2 := by
    dsimp [W_s, VS2]
    calc (|Ω_rot| * emt * |vs|) ^ 2 = |Ω_rot| ^ 2 * (emt * emt) * |vs| ^ 2 := by ring
      _ = Ω_rot ^ 2 * em2t * vs ^ 2 := by rw [sq_abs, sq_abs, hem2]
  have hβvs_le : |β| * |vs| ≤ 2 * W_s := by
    dsimp [W_s]; linarith [mul_le_mul_of_nonneg_right hβ_abs (abs_nonneg vs)]
  have hβtvs_le : |βt| * |vs| ≤ 2 * W_s := by
    dsimp [W_s]; linarith [mul_le_mul_of_nonneg_right hβt_abs (abs_nonneg vs)]
  have hctyy_eb2 : |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyy_abs hKv1_et
  have hcty_eb2 : |cty| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hcty_abs hKv1_et
  have hctyy_num : |ctyy| ≤ 1 / 1024 := le_trans hctyy_eb2 (by linarith [heb2_small])
  have hcty_num : |cty| ≤ 1 / 1024 := le_trans hcty_eb2 (by linarith [heb2_small])
  -- 5. Eight off-diagonal cross-term lower bounds
  have hO1_vD :
      -(1 / 16 : ℝ) * C_ang * (v ^ 2 + Dt ^ 2) ≤
        (-2 * C_ang * cty * y + C_ang * ctyy * s ^ 2) * (v * Dt) := by
    have hc : |-2 * C_ang * cty * y + C_ang * ctyy * s ^ 2| ≤ (1 / 8 : ℝ) * C_ang := by
      have a1 := abs_add_le (-2 * C_ang * cty * y) (C_ang * ctyy * s ^ 2)
      have p1 : |-2 * C_ang * cty * y| ≤ (2 / 1024 : ℝ) * C_ang := by
        have hCa : |C_ang| = C_ang := abs_of_pos (by linarith : 0 < C_ang)
        rw [show -2 * C_ang * cty * y = -(2 * C_ang * cty * y) by ring,
            abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hCa]
        have h1 : |cty| * |y| ≤ 1 / 1024 := by
          simpa using mul_le_mul hcty_num hy_abs (abs_nonneg y) (by norm_num)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_ang)
        linarith
      have p2 : |C_ang * ctyy * s ^ 2| ≤ (1 / 1024 : ℝ) * C_ang := by
        have hCa : |C_ang| = C_ang := abs_of_pos (by linarith : 0 < C_ang)
        rw [abs_mul, abs_mul, hCa, abs_of_nonneg hs2_nn]
        have h1 : |ctyy| * s ^ 2 ≤ 1 / 1024 := by
          simpa using mul_le_mul hctyy_num hs2_le1 hs2_nn (by norm_num)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C_ang)
        linarith
      linarith
    have h1 := neg_abs_mul_le (by positivity : 0 ≤ (1 / 8 : ℝ) * C_ang) hc (X := v) (Y := Dt)
    have h2 := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := v) (B := Dt))
      (by positivity : 0 ≤ (1 / 16 : ℝ) * C_ang)
    linarith

  have hO2_vs :
      -(1 / 16 : ℝ) * C_ang * (v ^ 2 + VS2) - (1 / 64 : ℝ) * eb2 * τ ^ 3 * v ^ 2 -
        (1 / 32 : ℝ) * τ * VS2 ≤
        (2 * C_ang * β * cty * y - C_ang * β * ctyy * s ^ 2 -
          8 * β * qpp * τ - 4 * βt * qp * τ) * (v * vs) := by
    have hsplit : (2 * C_ang * β * cty * y - C_ang * β * ctyy * s ^ 2 -
        8 * β * qpp * τ - 4 * βt * qp * τ) * (v * vs) =
        C_ang * (2 * cty * y - ctyy * s ^ 2) * (β * vs) * v +
        (-8 * qpp * (β * vs) - 4 * qp * (βt * vs)) * τ * v := by ring
    rw [hsplit]
    have hp1 : -(1 / 16 : ℝ) * C_ang * (v ^ 2 + VS2) ≤
        C_ang * (2 * cty * y - ctyy * s ^ 2) * (β * vs) * v := by
      have hc : |2 * cty * y - ctyy * s ^ 2| ≤ 3 / 1024 := by
        have a1 := abs_sub (2 * cty * y) (ctyy * s ^ 2)
        have q1 : |2 * cty * y| ≤ 2 / 1024 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          (have _nl0 := hcty_num; have _nl1 := hy_abs; have _nl2 := abs_nonneg (cty); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have q2 : |ctyy * s ^ 2| ≤ 1 / 1024 := by
          rw [abs_mul, abs_of_nonneg hs2_nn]
          (have _nl0 := hctyy_num; have _nl1 := hs2_le1; have _nl2 := abs_nonneg (ctyy); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        linarith
      have hab : |C_ang * (2 * cty * y - ctyy * s ^ 2) * (β * vs) * v| ≤
          (1 / 16 : ℝ) * C_ang * (2 * (|v| * W_s)) := by
        have hCa : |C_ang| = C_ang := abs_of_pos (by linarith : 0 < C_ang)
        rw [abs_mul, abs_mul, abs_mul, hCa, abs_mul β vs]
        have hm := mul_le_mul hc hβvs_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        have hm2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (abs_nonneg v))
          (by positivity : 0 ≤ C_ang)
        have hm3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWs_nn (abs_nonneg v))
          (by positivity : 0 ≤ C_ang)
        linarith
      have hsq := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := v) (B := W_s))
        (by positivity : 0 ≤ (1 / 16 : ℝ) * C_ang)
      rw [hWs_sq, abs_of_nonneg hWs_nn] at hsq
      linarith [neg_le_of_abs_le hab, hsq]
    have hp2 : -(1 / 64 : ℝ) * eb2 * τ ^ 3 * v ^ 2 - (1 / 32 : ℝ) * τ * VS2 ≤
        (-8 * qpp * (β * vs) - 4 * qp * (βt * vs)) * τ * v := by
      have hqpp_eq : |8 * qpp| = eb2 := by
        rw [hqpp_def, show (8 : ℝ) * (-(1 / 8 : ℝ) * eb2) = -eb2 by ring,
            abs_neg, abs_of_pos heb2_pos]
      have hqp_eq : |4 * qp| = eb2 := by
        rw [hqp_def, show (4 : ℝ) * (-(1 / 4 : ℝ) * eb2) = -eb2 by ring,
            abs_neg, abs_of_pos heb2_pos]
      have hab : |(-8 * qpp * (β * vs) - 4 * qp * (βt * vs)) * τ * v| ≤
          4 * τ * eb2 * (|v| * W_s) := by
        rw [abs_mul, abs_mul, abs_of_pos hτ_pos]
        have a1 : |-8 * qpp * (β * vs) - 4 * qp * (βt * vs)| ≤
            |8 * qpp| * (|β| * |vs|) + |4 * qp| * (|βt| * |vs|) := by
          calc |-8 * qpp * (β * vs) - 4 * qp * (βt * vs)|
              ≤ |-8 * qpp * (β * vs)| + |4 * qp * (βt * vs)| := abs_sub _ _
            _ = |8 * qpp| * (|β| * |vs|) + |4 * qp| * (|βt| * |vs|) := by
                rw [show -8 * qpp * (β * vs) = -((8 * qpp) * (β * vs)) by ring, abs_neg,
                    abs_mul (8 * qpp) (β * vs), abs_mul β vs,
                    abs_mul (4 * qp) (βt * vs), abs_mul βt vs]
        rw [hqpp_eq, hqp_eq] at a1
        have a2 : |-8 * qpp * (β * vs) - 4 * qp * (βt * vs)| ≤ 4 * eb2 * W_s := by
          (have _nl0 := a1; have _nl1 := hβvs_le; have _nl2 := hβtvs_le; have _nl3 := heb2_pos; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have hm := mul_le_mul_of_nonneg_right a2 (mul_nonneg hτ_pos.le (abs_nonneg v))
        linarith
      have hsq : 4 * τ * eb2 * (|v| * W_s) ≤
          (1 / 32 : ℝ) * τ * W_s ^ 2 + 128 * τ * eb2 ^ 2 * v ^ 2 := by
        have hp0 : 4 * eb2 * (|v| * W_s) ≤ (1 / 32 : ℝ) * W_s ^ 2 + 128 * eb2 ^ 2 * v ^ 2 := by
          have h0 : 0 ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * W_s - 16 * eb2 * |v|) ^ 2 := by positivity
          have hexp : (1 / 2 : ℝ) * ((1 / 4 : ℝ) * W_s - 16 * eb2 * |v|) ^ 2 =
              (1 / 32 : ℝ) * W_s ^ 2 - 4 * eb2 * (|v| * W_s) + 128 * eb2 ^ 2 * |v| ^ 2 := by ring
          rw [sq_abs] at hexp
          linarith
        have hm := mul_le_mul_of_nonneg_left hp0 hτ_pos.le
        linarith
      rw [hWs_sq] at hsq
      have heb2_tau3 : 128 * τ * eb2 ^ 2 * v ^ 2 ≤ (1 / 64 : ℝ) * eb2 * τ ^ 3 * v ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
        have h1 : 128 * eb2 ≤ 1 := by linarith [heb2_small]
        have h2 : τ ≤ (1 / 64 : ℝ) * τ ^ 3 := by
          have hτ2 : 64 ≤ τ ^ 2 := by (have _nl0 := hτ_ge; clear * - _nl0; nlinarith)
          have hm := mul_le_mul_of_nonneg_left hτ2 hτ_pos.le
          linarith
        have hm := mul_le_mul h1 h2 hτ_pos.le (by norm_num)
        have hm' := mul_le_mul_of_nonneg_left hm heb2_pos.le
        linarith
      linarith [neg_le_of_abs_le hab, hsq, heb2_tau3]
    linarith
  dsimp only [C_ang, VS2] at hO1_vD hO2_vs ⊢
  linarith only [hO1_vD, hO2_vs]


private lemma varcoeff_offdiag_3_5_pure_4d
    (C_pert τ y s eb2 et emt em2t Ω_rot K_var q qp qpp β cty ctyt ctyy : ℝ)
    (hCp : 0 ≤ C_pert)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hy_abs : |y| ≤ 1)
    (hs_nn : 0 ≤ s)
    (hs_le1 : s ≤ 1)
    (hs2_le1 : s ^ 2 ≤ 1)
    (hs3_abs : |s ^ 3| ≤ 1)
    (hq_half : (1 / 2 : ℝ) ≤ q)
    (hq_one : q ≤ 1)
    (hqp_def : qp = -(1 / 4 : ℝ) * eb2)
    (hqpp_def : qpp = -(1 / 8 : ℝ) * eb2)
    (heb2_pos : 0 < eb2)
    (_het_pos : 0 < et)
    (_hemt_pos : 0 < emt)
    (_hem2t_pos : 0 < em2t)
    (hem2 : emt * emt = em2t)
    (heb2_small : eb2 ≤ 1 / 1024)
    (hKv1_et : K_var * et ≤ (1 / 1024 : ℝ) * eb2)
    (hβ_abs : |β| ≤ 2 * |Ω_rot| * emt)
    (hcty_abs : |cty| ≤ K_var * et)
    (hctyt_abs : |ctyt| ≤ K_var * et)
    (hctyy_abs : |ctyy| ≤ K_var * et)
    (v Dt vs vyn : ℝ) :
    let C_ang := 64 * (C_pert + 1)
    let VS2 := Ω_rot ^ 2 * em2t * vs ^ 2
    (-(1 / 16 : ℝ) * C_ang * (v ^ 2 + vyn ^ 2) -
      (1 / 128 : ℝ) * eb2 * τ ^ 3 * v ^ 2 - (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2) +
    (-(1 / 32 : ℝ) * τ * (Dt ^ 2 + VS2)) +
    (-(1 / 128 : ℝ) * eb2 * τ * (Dt ^ 2 + vyn ^ 2)) ≤
      (2 * C_ang * cty ^ 2 * s * y - C_ang * cty * ctyy * s ^ 3 +
        C_ang * ctyt * s - 8 * cty * qpp * s * τ -
        8 * ctyt * qp * s * τ) * (v * vyn) +
      (-8 * β * cty * q * τ * y + 4 * β * ctyy * q * s ^ 2 * τ) * (Dt * vs) +
      (-8 * cty ^ 2 * q * s * τ * y + 4 * cty * ctyy * q * s ^ 3 * τ -
        4 * ctyt * q * s * τ) * (Dt * vyn)  := by
  dsimp only
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hCang_pos : 64 ≤ C_ang := by dsimp [C_ang]; linarith only [hCp]
  have hτ_ge : 256 ≤ τ := by dsimp [C_ang] at hCang_pos; linarith only [hCang_pos, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge]
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hq_nn : 0 ≤ q := by linarith only [hq_half]
  set VS2 : ℝ := Ω_rot ^ 2 * em2t * vs ^ 2
  set W_s : ℝ := |Ω_rot| * emt * |vs|
  have hWs_nn : 0 ≤ W_s := by dsimp [W_s]; positivity
  have hWs_sq : W_s ^ 2 = VS2 := by
    dsimp [W_s, VS2]
    calc (|Ω_rot| * emt * |vs|) ^ 2 = |Ω_rot| ^ 2 * (emt * emt) * |vs| ^ 2 := by ring
      _ = Ω_rot ^ 2 * em2t * vs ^ 2 := by rw [sq_abs, sq_abs, hem2]
  have hβvs_le : |β| * |vs| ≤ 2 * W_s := by
    dsimp [W_s]; linarith [mul_le_mul_of_nonneg_right hβ_abs (abs_nonneg vs)]
  have hctyy_eb2 : |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyy_abs hKv1_et
  have hctyt_eb2 : |ctyt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyt_abs hKv1_et
  have hcty_eb2 : |cty| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hcty_abs hKv1_et
  have hctyy_num : |ctyy| ≤ 1 / 1024 := le_trans hctyy_eb2 (by linarith [heb2_small])
  have hcty_num : |cty| ≤ 1 / 1024 := le_trans hcty_eb2 (by linarith [heb2_small])
  have h4cty_2ctyy : |4 * cty * y - 2 * ctyy * s ^ 2| ≤ (6 / 1024 : ℝ) * eb2 := by
    have h1 := abs_sub (4 * cty * y) (2 * ctyy * s ^ 2)
    have h2 : |4 * cty * y| ≤ 4 * ((1 / 1024 : ℝ) * eb2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hm := mul_le_mul hcty_eb2 hy_abs (abs_nonneg y) (by positivity)
      linarith
    have h3 : |2 * ctyy * s ^ 2| ≤ 2 * ((1 / 1024 : ℝ) * eb2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hs2_nn]
      have hm := mul_le_mul hctyy_eb2 hs2_le1 hs2_nn (by positivity)
      linarith
    linarith
  have hO3_vy :
      -(1 / 16 : ℝ) * C_ang * (v ^ 2 + vyn ^ 2) -
        (1 / 128 : ℝ) * eb2 * τ ^ 3 * v ^ 2 - (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2 ≤
        (2 * C_ang * (cty) ^ 2 * s * y - C_ang * cty * ctyy * s ^ 3 +
          C_ang * ctyt * s - 8 * cty * qpp * s * τ -
          8 * ctyt * qp * s * τ) * (v * vyn) := by
    have hsp : (2 * C_ang * (cty) ^ 2 * s * y - C_ang * cty * ctyy * s ^ 3 +
        C_ang * ctyt * s - 8 * cty * qpp * s * τ -
        8 * ctyt * qp * s * τ) * (v * vyn) =
        C_ang * (2 * (cty) ^ 2 * s * y - cty * ctyy * s ^ 3 + ctyt * s) *
          (v * vyn) +
        (-8 * cty * qpp * s - 8 * ctyt * qp * s) * τ * (v * vyn) := by ring
    rw [hsp]
    have hp1 : -(1 / 16 : ℝ) * C_ang * (v ^ 2 + vyn ^ 2) ≤
        C_ang * (2 * (cty) ^ 2 * s * y - cty * ctyy * s ^ 3 + ctyt * s) *
          (v * vyn) := by
      have hc : |2 * (cty) ^ 2 * s * y - cty * ctyy * s ^ 3 + ctyt * s| ≤
          1 / 8 := by
        have hctyt_num : |ctyt| ≤ 1 / 1024 := by (have _nl0 := hctyt_eb2; have _nl1 := heb2_small; have _nl2 := heb2_pos; have _nl3 := hCp; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
        have q1 : |2 * (cty) ^ 2 * s * y| ≤ 2 / 1024 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_pow, abs_of_nonneg hs_nn]
          have h2 : |cty| ^ 2 ≤ 1 / 1024 := by (have _nl0 := hcty_num; have _nl1 := abs_nonneg (cty); have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
          have hm : s * |y| ≤ 1 := by (have _nl0 := hs_le1; have _nl1 := hy_abs; have _nl2 := hs_nn; have _nl3 := abs_nonneg y; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
          (have _nl0 := h2; have _nl1 := hm; have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
        have q2 : |cty * ctyy * s ^ 3| ≤ 1 / 1024 := by
          rw [abs_mul, abs_mul]
          have hm1 : |cty| * |ctyy| ≤ 1 / 1024 := by
            (have _nl0 := hcty_num; have _nl1 := hctyy_num; have _nl2 := abs_nonneg (cty); have _nl3 := abs_nonneg (ctyy); have _nl4 := hCp; have _nl5 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4 _nl5; nlinarith)
          (have _nl0 := hm1; have _nl1 := hs3_abs; have _nl2 := abs_nonneg (s ^ 3); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have q3 : |ctyt * s| ≤ 1 / 1024 := by
          rw [abs_mul, abs_of_nonneg hs_nn]; (have _nl0 := hctyt_num; have _nl1 := hs_le1; have _nl2 := abs_nonneg (ctyt); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have a1 := abs_add_le (2 * (cty) ^ 2 * s * y - cty * ctyy * s ^ 3)
          (ctyt * s)
        have a2 := abs_sub (2 * (cty) ^ 2 * s * y) (cty * ctyy * s ^ 3)
        linarith
      have hab : |C_ang * (2 * (cty) ^ 2 * s * y - cty * ctyy * s ^ 3 +
          ctyt * s)| ≤ (1 / 8 : ℝ) * C_ang := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < C_ang)]; (have _nl0 := hc; have _nl1 := hCang_pos; have _nl2 := hCp; have _nl3 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
      have h1 := neg_abs_mul_le (by positivity : 0 ≤ (1 / 8 : ℝ) * C_ang) hab (X := v) (Y := vyn)
      have h2 := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := v) (B := vyn))
        (by positivity : 0 ≤ (1 / 16 : ℝ) * C_ang)
      linarith
    have hp2 : -(1 / 128 : ℝ) * eb2 * τ ^ 3 * v ^ 2 - (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2 ≤
        (-8 * cty * qpp * s - 8 * ctyt * qp * s) * τ * (v * vyn) := by
      have hc : |(-8 * cty * qpp * s - 8 * ctyt * qp * s) * τ| ≤
          (1 / 64 : ℝ) * eb2 * τ := by
        rw [abs_mul, abs_of_pos hτ_pos]
        have hqpp_le : |qpp| ≤ 1 := by
          rw [hqpp_def, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
            abs_of_pos heb2_pos]; linarith [heb2_small]
        have hqp_le : |qp| ≤ 1 := by
          rw [hqp_def]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos heb2_pos]; linarith [heb2_small]
        have q1 : |-8 * cty * qpp * s| ≤ (8 / 1024 : ℝ) * eb2 := by
          rw [show -8 * cty * qpp * s = -(8 * cty * qpp * s) by ring, abs_neg,
              abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hs_nn]
          have hm : |qpp| * s ≤ 1 := by (have _nl0 := hqpp_le; have _nl1 := hs_le1; have _nl2 := abs_nonneg qpp; have _nl3 := hs_nn; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
          (have _nl0 := hcty_eb2; have _nl1 := hm; have _nl2 := abs_nonneg (cty); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have q2 : |8 * ctyt * qp * s| ≤ (8 / 1024 : ℝ) * eb2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg hs_nn]
          have hm : |qp| * s ≤ 1 := by (have _nl0 := hqp_le; have _nl1 := hs_le1; have _nl2 := abs_nonneg qp; have _nl3 := hs_nn; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
          (have _nl0 := hctyt_eb2; have _nl1 := hm; have _nl2 := abs_nonneg (ctyt); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have a1 := abs_sub (-8 * cty * qpp * s) (8 * ctyt * qp * s)
        (have _nl0 := a1; have _nl1 := q1; have _nl2 := q2; have _nl3 := hτ_pos; have _nl4 := heb2_pos; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have h1 := neg_abs_mul_le (by positivity : 0 ≤ (1 / 64 : ℝ) * eb2 * τ) hc (X := v) (Y := vyn)
      have h2 := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := v) (B := vyn))
        (by positivity : 0 ≤ (1 / 128 : ℝ) * eb2 * τ)
      have h3 : (1 / 128 : ℝ) * eb2 * τ * v ^ 2 ≤ (1 / 128 : ℝ) * eb2 * τ ^ 3 * v ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
        have hτ2 : 1 ≤ τ ^ 2 := by (clear * - hτ_ge; nlinarith)
        have hτ3 : τ ≤ τ ^ 3 := by
          calc τ = τ * 1 := (mul_one τ).symm
            _ ≤ τ * τ ^ 2 := mul_le_mul_of_nonneg_left hτ2 hτ_pos.le
            _ = τ ^ 3 := by ring
        have hm := mul_le_mul_of_nonneg_left hτ3 (by positivity : 0 ≤ (1 / 128 : ℝ) * eb2)
        linarith
      linarith
    linarith
  have hO4_Ds :
      -(1 / 32 : ℝ) * τ * (Dt ^ 2 + VS2) ≤
        (-8 * β * cty * q * τ * y + 4 * β * ctyy * q * s ^ 2 * τ) * (Dt * vs) := by
    have hrw : (-8 * β * cty * q * τ * y + 4 * β * ctyy * q * s ^ 2 * τ) * (Dt * vs) =
        (-2 * (4 * cty * y - 2 * ctyy * s ^ 2) * q * τ) * (Dt * (β * vs)) := by ring
    rw [hrw]
    have hab : |(-2 * (4 * cty * y - 2 * ctyy * s ^ 2) * q * τ) * (Dt * (β * vs))| ≤
        (1 / 32 : ℝ) * τ * (2 * (|Dt| * W_s)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul β vs, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hq_nn, abs_of_pos hτ_pos]
      have h1 : |4 * cty * y - 2 * ctyy * s ^ 2| * q ≤ 6 / 1024 := by
        have h0 : |4 * cty * y - 2 * ctyy * s ^ 2| ≤ 6 / 1024 := le_trans h4cty_2ctyy (by linarith [heb2_small])
        simpa using mul_le_mul h0 hq_one hq_nn (by norm_num)
      have hm := mul_le_mul h1 hβvs_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_right hm (mul_nonneg hτ_pos.le (abs_nonneg Dt))
      have hm3 : 0 ≤ τ * (|Dt| * W_s) := by positivity
      linarith
    have hsq := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := Dt) (B := W_s))
      (by positivity : 0 ≤ (1 / 32 : ℝ) * τ)
    rw [hWs_sq, abs_of_nonneg hWs_nn] at hsq
    linarith [neg_le_of_abs_le hab, hsq]
  have hO5_Dy :
      -(1 / 128 : ℝ) * eb2 * τ * (Dt ^ 2 + vyn ^ 2) ≤
        (-8 * (cty) ^ 2 * q * s * τ * y + 4 * cty * ctyy * q * s ^ 3 * τ -
          4 * ctyt * q * s * τ) * (Dt * vyn) := by
    have hc : |-8 * (cty) ^ 2 * q * s * τ * y + 4 * cty * ctyy * q * s ^ 3 * τ -
        4 * ctyt * q * s * τ| ≤ (1 / 64 : ℝ) * eb2 * τ := by
      have hrw : -8 * (cty) ^ 2 * q * s * τ * y + 4 * cty * ctyy * q * s ^ 3 * τ -
          4 * ctyt * q * s * τ =
          (-8 * (cty) ^ 2 * y + 4 * cty * ctyy * s ^ 2 - 4 * ctyt) *
            (q * s * τ) := by ring
      rw [hrw, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg hs_nn, abs_of_pos hτ_pos]
      have hqs : q * s ≤ 1 := by (have _nl0 := hq_one; have _nl1 := hs_le1; have _nl2 := hq_nn; have _nl3 := hs_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
      have q1 : |-8 * (cty) ^ 2 * y| ≤ (8 / 1024 : ℝ) * eb2 := by
        rw [show -8 * (cty) ^ 2 * y = -(8 * (cty) ^ 2 * y) by ring, abs_neg,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_pow]
        have h2 : |cty| ^ 2 ≤ (1 / 1024 : ℝ) * eb2 := by
          have hm := mul_le_mul hcty_num hcty_eb2 (abs_nonneg _) (by norm_num)
          (have _nl0 := hm; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
        (have _nl0 := h2; have _nl1 := hy_abs; have _nl2 := sq_nonneg |cty|; have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have q2 : |4 * cty * ctyy * s ^ 2| ≤ (4 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hs2_nn]
        have hm : |cty| * |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := by
          have hm' := mul_le_mul hcty_num hctyy_eb2 (abs_nonneg _) (by norm_num)
          (have _nl0 := hm'; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
        have hm2 := mul_le_mul hm hs2_le1 hs2_nn (by positivity)
        have hrw2 : 4 * |cty| * |ctyy| * s ^ 2 = 4 * ((|cty| * |ctyy|) * s ^ 2) := by ring
        rw [hrw2]; linarith
      have q3 : |4 * ctyt| ≤ (4 / 1024 : ℝ) * eb2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hctyt_eb2]
      have a1 := abs_sub (-8 * (cty) ^ 2 * y + 4 * cty * ctyy * s ^ 2)
        (4 * ctyt)
      have a2 := abs_add_le (-8 * (cty) ^ 2 * y) (4 * cty * ctyy * s ^ 2)
      have hsum : |-8 * (cty) ^ 2 * y + 4 * cty * ctyy * s ^ 2 - 4 * ctyt| ≤
          (1 / 64 : ℝ) * eb2 := by linarith
      have hm := mul_le_mul hsum hqs (mul_nonneg hq_nn hs_nn) (by positivity)
      (have _nl0 := hm; have _nl1 := hτ_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
    have h1 := neg_abs_mul_le (by positivity : 0 ≤ (1 / 64 : ℝ) * eb2 * τ) hc (X := Dt) (Y := vyn)
    have h2 := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := Dt) (B := vyn))
      (by positivity : 0 ≤ (1 / 128 : ℝ) * eb2 * τ)
    linarith

  dsimp only [C_ang, VS2] at hO3_vy hO4_Ds hO5_Dy ⊢
  linarith only [hO3_vy, hO4_Ds, hO5_Dy]


private lemma varcoeff_offdiag_6_pure_4d
    (C_pert τ y s eb2 et emt em2t et4 Ω_rot K_var q qp β βt βy ayy cty ctyt ctyy : ℝ)
    (hCp : 0 ≤ C_pert)
    (hKv : 1 ≤ K_var)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hy_abs : |y| ≤ 1)
    (hs_nn : 0 ≤ s)
    (hs_le1 : s ≤ 1)
    (hs3_abs : |s ^ 3| ≤ 1)
    (hq_half : (1 / 2 : ℝ) ≤ q)
    (hq_one : q ≤ 1)
    (hqp_def : qp = -(1 / 4 : ℝ) * eb2)
    (heb2_pos : 0 < eb2)
    (_het_pos : 0 < et)
    (_hemt_pos : 0 < emt)
    (_hem2t_pos : 0 < em2t)
    (hem2 : emt * emt = em2t)
    (het4_pos : 0 < et4)
    (het4_sq : et4 ^ 2 = eb2)
    (heb2_le_et4 : eb2 ≤ et4)
    (heb2_small : eb2 ≤ 1 / 1024)
    (hKv1_et : K_var * et ≤ (1 / 1024 : ℝ) * eb2)
    (hKv_om_t4 : K_var ≤ (1 / 1024 : ℝ) * (|Ω_rot| * emt) * et4)
    (hβ_abs : |β| ≤ 2 * |Ω_rot| * emt)
    (hβt_abs : |βt| ≤ 2 * |Ω_rot| * emt)
    (hβy_abs : |βy| ≤ K_var)
    (hayy_lb : 1 / 2 ≤ ayy)
    (hayy_ub : ayy ≤ 2)
    (hcty_abs : |cty| ≤ K_var * et)
    (hctyt_abs : |ctyt| ≤ K_var * et)
    (hctyy_abs : |ctyy| ≤ K_var * et)
    (vs vyn : ℝ) :
    let C_ang := 64 * (C_pert + 1)
    let VS2 := Ω_rot ^ 2 * em2t * vs ^ 2
    (-(1 / 64 : ℝ) * C_ang * (VS2 + vyn ^ 2) -
      (1 / 32 : ℝ) * τ * VS2 - (1 / 32 : ℝ) * eb2 * τ * vyn ^ 2) ≤
      (-2 * C_ang * β * cty * s - 4 * ayy * βy * q * s * τ +
        8 * β * cty ^ 2 * q * s * τ * y - 4 * β * cty * ctyy * q * s ^ 3 * τ +
        4 * β * cty * qp * s * τ - 4 * β * ctyt * q * s * τ -
        4 * βt * cty * q * s * τ) * (vs * vyn)  := by
  dsimp only
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hCang_pos : 64 ≤ C_ang := by dsimp [C_ang]; linarith only [hCp]
  have hτ_ge : 256 ≤ τ := by dsimp [C_ang] at hCang_pos; linarith only [hCang_pos, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge]
  have hq_nn : 0 ≤ q := by linarith only [hq_half]
  set VS2 : ℝ := Ω_rot ^ 2 * em2t * vs ^ 2
  set W_s : ℝ := |Ω_rot| * emt * |vs|
  have hWs_nn : 0 ≤ W_s := by dsimp [W_s]; positivity
  have hWs_sq : W_s ^ 2 = VS2 := by
    dsimp [W_s, VS2]
    calc (|Ω_rot| * emt * |vs|) ^ 2 = |Ω_rot| ^ 2 * (emt * emt) * |vs| ^ 2 := by ring
      _ = Ω_rot ^ 2 * em2t * vs ^ 2 := by rw [sq_abs, sq_abs, hem2]
  have hβvs_le : |β| * |vs| ≤ 2 * W_s := by
    dsimp [W_s]; linarith [mul_le_mul_of_nonneg_right hβ_abs (abs_nonneg vs)]
  have hβtvs_le : |βt| * |vs| ≤ 2 * W_s := by
    dsimp [W_s]; linarith [mul_le_mul_of_nonneg_right hβt_abs (abs_nonneg vs)]
  have hctyy_eb2 : |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyy_abs hKv1_et
  have hctyt_eb2 : |ctyt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hctyt_abs hKv1_et
  have hcty_eb2 : |cty| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hcty_abs hKv1_et
  have hcty_num : |cty| ≤ 1 / 1024 := le_trans hcty_eb2 (by linarith [heb2_small])
  have hO6_sy :
      -(1 / 64 : ℝ) * C_ang * (VS2 + vyn ^ 2) -
        (1 / 32 : ℝ) * τ * VS2 - (1 / 32 : ℝ) * eb2 * τ * vyn ^ 2 ≤
        (-2 * C_ang * β * cty * s - 4 * ayy * βy * q * s * τ +
          8 * β * (cty) ^ 2 * q * s * τ * y - 4 * β * cty * ctyy * q * s ^ 3 * τ +
          4 * β * cty * qp * s * τ - 4 * β * ctyt * q * s * τ -
          4 * βt * cty * q * s * τ) * (vs * vyn) := by
    have hsp : (-2 * C_ang * β * cty * s - 4 * ayy * βy * q * s * τ +
        8 * β * (cty) ^ 2 * q * s * τ * y - 4 * β * cty * ctyy * q * s ^ 3 * τ +
        4 * β * cty * qp * s * τ - 4 * β * ctyt * q * s * τ -
        4 * βt * cty * q * s * τ) * (vs * vyn) =
        (-2 * C_ang * cty * s) * ((β * vs) * vyn) +
        ((-4 * ayy * βy * q * s) * vs +
         (8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
          4 * cty * qp * s - 4 * ctyt * q * s) * (β * vs) -
         (4 * cty * q * s) * (βt * vs)) * (τ * vyn) := by ring
    rw [hsp]
    have hp1 : -(1 / 64 : ℝ) * C_ang * (VS2 + vyn ^ 2) ≤
        (-2 * C_ang * cty * s) * ((β * vs) * vyn) := by
      have hab : |(-2 * C_ang * cty * s) * ((β * vs) * vyn)| ≤
          (1 / 64 : ℝ) * C_ang * (2 * (W_s * |vyn|)) := by
        have hCa : |C_ang| = C_ang := abs_of_pos (by linarith : 0 < C_ang)
        rw [show (-2 * C_ang * cty * s) * ((β * vs) * vyn) =
              -(2 * C_ang * cty * s * (β * vs) * vyn) by ring,
            abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), hCa, abs_of_nonneg hs_nn, abs_mul β vs]
        have hm1 : |cty| * s ≤ 1 / 1024 := by
          (have _nl0 := hcty_num; have _nl1 := hs_le1; have _nl2 := abs_nonneg (cty); have _nl3 := hs_nn; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have hm2 := mul_le_mul hm1 hβvs_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
        have hm3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 (abs_nonneg vyn))
          (by positivity : 0 ≤ 2 * C_ang)
        have hm4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWs_nn (abs_nonneg vyn))
          (by positivity : 0 ≤ C_ang)
        linarith
      have hsq := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := W_s) (B := vyn))
        (by positivity : 0 ≤ (1 / 64 : ℝ) * C_ang)
      rw [hWs_sq, abs_of_nonneg hWs_nn] at hsq
      linarith [neg_le_of_abs_le hab, hsq]
    have hp2 : -(1 / 32 : ℝ) * τ * VS2 - (1 / 32 : ℝ) * eb2 * τ * vyn ^ 2 ≤
        ((-4 * ayy * βy * q * s) * vs +
         (8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
          4 * cty * qp * s - 4 * ctyt * q * s) * (β * vs) -
         (4 * cty * q * s) * (βt * vs)) * (τ * vyn) := by
      have b1 : |(-4 * ayy * βy * q * s) * vs| ≤ (8 / 1024 : ℝ) * W_s * et4 := by
        rw [show (-4 * ayy * βy * q * s) * vs = -(4 * ayy * βy * q * s * vs) by ring,
            abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg hq_nn, abs_of_nonneg hs_nn]
        have hayy_abs : |ayy| ≤ 2 := abs_le.mpr ⟨by linarith, hayy_ub⟩
        have hqs : q * s ≤ 1 := by (have _nl0 := hq_one; have _nl1 := hs_le1; have _nl2 := hq_nn; have _nl3 := hs_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
        have hm1 : 4 * |ayy| * |βy| * q * s ≤ 8 * K_var := by
          have hm := mul_le_mul hayy_abs hβy_abs (abs_nonneg _) (by norm_num)
          have hm' := mul_le_mul hm hqs (mul_nonneg hq_nn hs_nn) (by linarith [hKv])
          linarith
        have hKv_ws : 8 * K_var * |vs| ≤ (8 / 1024 : ℝ) * W_s * et4 := by
          dsimp [W_s]
          calc 8 * K_var * |vs|
              ≤ 8 * ((1 / 1024 : ℝ) * (|Ω_rot| * emt) * et4) * |vs| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hKv_om_t4 (by norm_num : (0 : ℝ) ≤ 8))
                  (abs_nonneg vs)
            _ = (8 / 1024 : ℝ) * (|Ω_rot| * emt * |vs|) * et4 := by ring
        exact le_trans (mul_le_mul_of_nonneg_right hm1 (abs_nonneg vs)) hKv_ws
      have b2 : |(8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
          4 * cty * qp * s - 4 * ctyt * q * s) * (β * vs)| ≤
          (40 / 1024 : ℝ) * W_s * et4 := by
        rw [abs_mul, abs_mul]
        have hqp_le : |qp| ≤ 1 := by
          rw [hqp_def]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos heb2_pos]; linarith [heb2_small]
        have c_ub : |8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
            4 * cty * qp * s - 4 * ctyt * q * s| ≤ (20 / 1024 : ℝ) * eb2 := by
          have r1 : |8 * (cty) ^ 2 * q * s * y| ≤ (8 / 1024 : ℝ) * eb2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
                abs_pow, abs_of_nonneg hq_nn, abs_of_nonneg hs_nn]
            have h2 : |cty| ^ 2 ≤ (1 / 1024 : ℝ) * eb2 := by
              have hm := mul_le_mul hcty_num hcty_eb2 (abs_nonneg _) (by norm_num)
              (have _nl0 := hm; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
            have hqsy : q * s * |y| ≤ 1 := by
              have hqs : q * s ≤ 1 := by simpa using mul_le_mul hq_one hs_le1 hs_nn (by norm_num)
              simpa using mul_le_mul hqs hy_abs (abs_nonneg y) (by norm_num)
            have hm := mul_le_mul h2 hqsy (mul_nonneg (mul_nonneg hq_nn hs_nn) (abs_nonneg y)) (by positivity)
            linarith
          have r2 : |4 * cty * ctyy * q * s ^ 3| ≤ (4 / 1024 : ℝ) * eb2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_nonneg hq_nn]
            have hm1 : |cty| * |ctyy| ≤ (1 / 1024 : ℝ) * eb2 := by
              have hm := mul_le_mul hcty_num hctyy_eb2 (abs_nonneg _) (by norm_num)
              (have _nl0 := hm; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
            have hm2 : q * |s ^ 3| ≤ 1 := by
              simpa using mul_le_mul hq_one hs3_abs (abs_nonneg _) (by norm_num)
            have hm := mul_le_mul hm1 hm2 (mul_nonneg hq_nn (abs_nonneg _)) (by positivity)
            linarith
          have r3 : |4 * cty * qp * s| ≤ (4 / 1024 : ℝ) * eb2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hs_nn]
            have hm : |qp| * s ≤ 1 := by (have _nl0 := hqp_le; have _nl1 := hs_le1; have _nl2 := abs_nonneg qp; have _nl3 := hs_nn; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
            (have _nl0 := hcty_eb2; have _nl1 := hm; have _nl2 := abs_nonneg (cty); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
          have r4 : |4 * ctyt * q * s| ≤ (4 / 1024 : ℝ) * eb2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_nonneg hq_nn, abs_of_nonneg hs_nn]
            have hm : q * s ≤ 1 := by (have _nl0 := hq_one; have _nl1 := hs_le1; have _nl2 := hq_nn; have _nl3 := hs_nn; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
            (have _nl0 := hctyt_eb2; have _nl1 := hm; have _nl2 := abs_nonneg (ctyt); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
          have a1 := abs_sub (8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
            4 * cty * qp * s) (4 * ctyt * q * s)
          have a2 := abs_add_le (8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3)
            (4 * cty * qp * s)
          have a3 := abs_sub (8 * (cty) ^ 2 * q * s * y) (4 * cty * ctyy * q * s ^ 3)
          linarith
        have hm := mul_le_mul (le_trans c_ub (mul_le_mul_of_nonneg_left heb2_le_et4 (by norm_num)))
          hβvs_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        linarith
      have b3 : |(4 * cty * q * s) * (βt * vs)| ≤ (8 / 1024 : ℝ) * W_s * et4 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg hq_nn, abs_of_nonneg hs_nn, abs_mul βt vs]
        have hm1 : 4 * |cty| * q * s ≤ (4 / 1024 : ℝ) * et4 := by
          have hqs : q * s ≤ 1 := by simpa using mul_le_mul hq_one hs_le1 hs_nn (by norm_num)
          have hct4 : |cty| ≤ (1 / 1024 : ℝ) * et4 := le_trans hcty_eb2
            (mul_le_mul_of_nonneg_left heb2_le_et4 (by norm_num))
          have hm := mul_le_mul hct4 hqs (mul_nonneg hq_nn hs_nn) (by positivity)
          linarith
        have hm2 := mul_le_mul hm1 hβtvs_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        linarith
      have htot : |((-4 * ayy * βy * q * s) * vs +
          (8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
           4 * cty * qp * s - 4 * ctyt * q * s) * (β * vs) -
          (4 * cty * q * s) * (βt * vs)) * (τ * vyn)| ≤
          (1 / 32 : ℝ) * τ * (2 * (W_s * (et4 * |vyn|))) := by
        rw [abs_mul, abs_mul, abs_of_pos hτ_pos]
        have a1 := abs_sub ((-4 * ayy * βy * q * s) * vs +
          (8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
           4 * cty * qp * s - 4 * ctyt * q * s) * (β * vs))
          ((4 * cty * q * s) * (βt * vs))
        have a2 := abs_add_le ((-4 * ayy * βy * q * s) * vs)
          ((8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
            4 * cty * qp * s - 4 * ctyt * q * s) * (β * vs))
        have h56 : |(-4 * ayy * βy * q * s) * vs +
            (8 * (cty) ^ 2 * q * s * y - 4 * cty * ctyy * q * s ^ 3 +
             4 * cty * qp * s - 4 * ctyt * q * s) * (β * vs) -
            (4 * cty * q * s) * (βt * vs)| ≤ (1 / 16 : ℝ) * W_s * et4 := by
          (have _nl0 := a1; have _nl1 := a2; have _nl2 := b1; have _nl3 := b2; have _nl4 := b3; have _nl5 := het4_pos; have _nl6 := hWs_nn; have _nl7 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4 _nl5 _nl6 _nl7; nlinarith)
        have hm := mul_le_mul_of_nonneg_right h56 (mul_nonneg hτ_pos.le (abs_nonneg vyn))
        linarith
      have hsq := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := W_s) (B := et4 * vyn))
        (by positivity : 0 ≤ (1 / 32 : ℝ) * τ)
      have hsq' : (1 / 32 : ℝ) * τ * (2 * (W_s * (et4 * |vyn|))) ≤
          (1 / 32 : ℝ) * τ * VS2 + (1 / 32 : ℝ) * eb2 * τ * vyn ^ 2 := by
        have hrw2 : (et4 * vyn) ^ 2 = eb2 * vyn ^ 2 := by rw [mul_pow, het4_sq]
        rw [abs_of_nonneg hWs_nn, abs_mul et4 vyn, abs_of_pos het4_pos, hWs_sq, hrw2] at hsq
        linarith
      linarith [neg_le_of_abs_le htot, hsq']
    linarith
  dsimp only [C_ang, VS2] at hO6_sy ⊢
  exact hO6_sy


private lemma varcoeff_offdiag_7_8_pure_4d
    (C_pert τ y s eb2 et emt em2t et4 Ω_rot K_var q qp βy ayp aypt aypy cty : ℝ)
    (hCp : 0 ≤ C_pert)
    (hKv : 1 ≤ K_var)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hy_abs : |y| ≤ 1)
    (hs2_le1 : s ^ 2 ≤ 1)
    (hs3_abs : |s ^ 3| ≤ 1)
    (hq_half : (1 / 2 : ℝ) ≤ q)
    (hq_one : q ≤ 1)
    (hqp_def : qp = -(1 / 4 : ℝ) * eb2)
    (heb2_pos : 0 < eb2)
    (_het_pos : 0 < et)
    (_hemt_pos : 0 < emt)
    (_hem2t_pos : 0 < em2t)
    (hem2 : emt * emt = em2t)
    (het4_pos : 0 < et4)
    (het4_sq : et4 ^ 2 = eb2)
    (heb2_small : eb2 ≤ 1 / 1024)
    (hKv1_et : K_var * et ≤ (1 / 1024 : ℝ) * eb2)
    (hKv2_et : K_var ^ 2 * et ≤ (1 / 1024 : ℝ) * eb2)
    (hKv_om_t4 : K_var ≤ (1 / 1024 : ℝ) * (|Ω_rot| * emt) * et4)
    (hβy_abs : |βy| ≤ K_var)
    (hayp_abs : |ayp| ≤ K_var * et)
    (haypt_abs : |aypt| ≤ K_var * et)
    (haypy_abs : |aypy| ≤ K_var * et)
    (hcty_abs : |cty| ≤ K_var * et)
    (vs vyn vpn : ℝ) :
    let C_ang := 64 * (C_pert + 1)
    let VS2 := Ω_rot ^ 2 * em2t * vs ^ 2
    (-(1 / 128 : ℝ) * τ * VS2 - (1 / 128 : ℝ) * eb2 * τ * vpn ^ 2) +
    (-(1 / 64 : ℝ) * C_ang * (vyn ^ 2 + vpn ^ 2) -
      (1 / 64 : ℝ) * eb2 * τ * (vyn ^ 2 + vpn ^ 2)) ≤
      (-4 * ayp * βy * q * s ^ 3 * τ) * (vs * vpn) +
      (2 * C_ang * ayp * s ^ 2 - 8 * ayp * cty * q * s ^ 2 * τ * y -
        4 * ayp * qp * s ^ 2 * τ + 4 * aypt * q * s ^ 2 * τ +
        4 * aypy * cty * q * s ^ 4 * τ) * (vyn * vpn)  := by
  dsimp only
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hCang_pos : 64 ≤ C_ang := by dsimp [C_ang]; linarith only [hCp]
  have hτ_ge : 256 ≤ τ := by dsimp [C_ang] at hCang_pos; linarith only [hCang_pos, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge]
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hq_nn : 0 ≤ q := by linarith only [hq_half]
  set VS2 : ℝ := Ω_rot ^ 2 * em2t * vs ^ 2
  set W_s : ℝ := |Ω_rot| * emt * |vs|
  have hWs_nn : 0 ≤ W_s := by dsimp [W_s]; positivity
  have hWs_sq : W_s ^ 2 = VS2 := by
    dsimp [W_s, VS2]
    calc (|Ω_rot| * emt * |vs|) ^ 2 = |Ω_rot| ^ 2 * (emt * emt) * |vs| ^ 2 := by ring
      _ = Ω_rot ^ 2 * em2t * vs ^ 2 := by rw [sq_abs, sq_abs, hem2]
  have haypy_eb2 : |aypy| ≤ (1 / 1024 : ℝ) * eb2 := le_trans haypy_abs hKv1_et
  have haypt_eb2 : |aypt| ≤ (1 / 1024 : ℝ) * eb2 := le_trans haypt_abs hKv1_et
  have hayp_eb2 : |ayp| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hayp_abs hKv1_et
  have hcty_eb2 : |cty| ≤ (1 / 1024 : ℝ) * eb2 := le_trans hcty_abs hKv1_et
  have hcty_num : |cty| ≤ 1 / 1024 := le_trans hcty_eb2 (by linarith [heb2_small])
  have hO7_sp :
      -(1 / 128 : ℝ) * τ * VS2 - (1 / 128 : ℝ) * eb2 * τ * vpn ^ 2 ≤
        (-4 * ayp * βy * q * s ^ 3 * τ) * (vs * vpn) := by
    have hab : |(-4 * ayp * βy * q * s ^ 3 * τ) * (vs * vpn)| ≤
        (1 / 128 : ℝ) * τ * (2 * (W_s * (et4 * |vpn|))) := by
      rw [show (-4 * ayp * βy * q * s ^ 3 * τ) * (vs * vpn) =
            -(4 * ayp * βy * q * s ^ 3 * τ * vs * vpn) by ring,
          abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hq_nn, abs_of_pos hτ_pos]
      have hm1 : |ayp| * |βy| ≤ K_var ^ 2 * et := by
        have hm := mul_le_mul hayp_abs hβy_abs (abs_nonneg _) (by positivity)
        (have _nl0 := hm; have _nl1 := hCp; have _nl2 := hq_nn; clear * - _nl0 _nl1 _nl2; nlinarith)
      have hm2 : K_var ^ 2 * et ≤ K_var := by
        (have _nl0 := hKv2_et; have _nl1 := heb2_small; have _nl2 := hKv; have _nl3 := heb2_pos; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have hqs3 : q * |s ^ 3| ≤ 1 := by (have _nl0 := hq_one; have _nl1 := hs3_abs; have _nl2 := abs_nonneg (s ^ 3); have _nl3 := hq_nn; have _nl4 := hCp; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have hm3 : 4 * |ayp| * |βy| * q * |s ^ 3| ≤ 4 * K_var := by
        have h' := mul_le_mul_of_nonneg_left hqs3 (by positivity : 0 ≤ 4 * (|ayp| * |βy|))
        (have _nl0 := hm1; have _nl1 := hm2; have _nl2 := h'; have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
      have hKv_ws : 4 * K_var * |vs| ≤ (4 / 1024 : ℝ) * W_s * et4 := by
        dsimp [W_s]
        calc 4 * K_var * |vs|
            ≤ 4 * ((1 / 1024 : ℝ) * (|Ω_rot| * emt) * et4) * |vs| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hKv_om_t4 (by norm_num : (0 : ℝ) ≤ 4))
                (abs_nonneg vs)
          _ = (4 / 1024 : ℝ) * (|Ω_rot| * emt * |vs|) * et4 := by ring
      have hm3' := le_trans (mul_le_mul_of_nonneg_right hm3 (abs_nonneg vs)) hKv_ws
      have hm4 := mul_le_mul_of_nonneg_right hm3' (mul_nonneg hτ_pos.le (abs_nonneg vpn))
      have hpos_rhs : 0 ≤ τ * (W_s * (et4 * |vpn|)) := by positivity
      linarith
    have hsq := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := W_s) (B := et4 * vpn))
      (by positivity : 0 ≤ (1 / 128 : ℝ) * τ)
    rw [abs_of_nonneg hWs_nn, abs_mul et4 vpn, abs_of_pos het4_pos, hWs_sq, mul_pow, het4_sq] at hsq
    linarith [neg_le_of_abs_le hab, hsq]
  have hO8_yp :
      -(1 / 64 : ℝ) * C_ang * (vyn ^ 2 + vpn ^ 2) -
        (1 / 64 : ℝ) * eb2 * τ * (vyn ^ 2 + vpn ^ 2) ≤
        (2 * C_ang * ayp * s ^ 2 - 8 * ayp * cty * q * s ^ 2 * τ * y -
          4 * ayp * qp * s ^ 2 * τ + 4 * aypt * q * s ^ 2 * τ +
          4 * aypy * cty * q * s ^ 4 * τ) * (vyn * vpn) := by
    have hsp : (2 * C_ang * ayp * s ^ 2 - 8 * ayp * cty * q * s ^ 2 * τ * y -
        4 * ayp * qp * s ^ 2 * τ + 4 * aypt * q * s ^ 2 * τ +
        4 * aypy * cty * q * s ^ 4 * τ) * (vyn * vpn) =
        (2 * C_ang * ayp * s ^ 2) * (vyn * vpn) +
        (-8 * ayp * cty * q * y - 4 * ayp * qp +
         4 * aypt * q + 4 * aypy * cty * q * s ^ 2) * (s ^ 2 * τ) *
          (vyn * vpn) := by ring
    rw [hsp]
    have hp1 : -(1 / 64 : ℝ) * C_ang * (vyn ^ 2 + vpn ^ 2) ≤
        (2 * C_ang * ayp * s ^ 2) * (vyn * vpn) := by
      have hc : |2 * C_ang * ayp * s ^ 2| ≤ (1 / 32 : ℝ) * C_ang := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by linarith : 0 < C_ang), abs_of_nonneg hs2_nn]
        have hayp_num : |ayp| ≤ 1 / 1024 := by (have _nl0 := hayp_eb2; have _nl1 := heb2_small; have _nl2 := heb2_pos; have _nl3 := hCp; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
        have h1 : |ayp| * s ^ 2 ≤ 1 / 1024 := by
          simpa using mul_le_mul hayp_num hs2_le1 hs2_nn (by norm_num)
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C_ang)
        linarith
      have h1 := neg_abs_mul_le (by positivity : 0 ≤ (1 / 32 : ℝ) * C_ang) hc (X := vyn) (Y := vpn)
      have h2 := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := vyn) (B := vpn))
        (by positivity : 0 ≤ (1 / 64 : ℝ) * C_ang)
      linarith
    have hp2 : -(1 / 64 : ℝ) * eb2 * τ * (vyn ^ 2 + vpn ^ 2) ≤
        (-8 * ayp * cty * q * y - 4 * ayp * qp +
         4 * aypt * q + 4 * aypy * cty * q * s ^ 2) * (s ^ 2 * τ) *
          (vyn * vpn) := by
      have hc : |(-8 * ayp * cty * q * y - 4 * ayp * qp +
          4 * aypt * q + 4 * aypy * cty * q * s ^ 2) * (s ^ 2 * τ)| ≤
          (1 / 32 : ℝ) * eb2 * τ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs2_nn, abs_of_pos hτ_pos]
        have hayp_num : |ayp| ≤ 1 / 1024 := by (have _nl0 := hayp_eb2; have _nl1 := heb2_small; have _nl2 := heb2_pos; have _nl3 := hCp; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
        have hqp_le : |qp| ≤ 1 := by
          rw [hqp_def]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
            abs_of_pos heb2_pos]; linarith [heb2_small]
        have r1 : |-8 * ayp * cty * q * y| ≤ (8 / 1024 : ℝ) * eb2 := by
          rw [show -8 * ayp * cty * q * y = -(8 * ayp * cty * q * y) by ring,
              abs_neg, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
              abs_of_nonneg hq_nn]
          have hm1 : |ayp| * |cty| ≤ (1 / 1024 : ℝ) * eb2 := by
            have hm := mul_le_mul hayp_num hcty_eb2 (abs_nonneg _) (by norm_num)
            (have _nl0 := hm; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
          have hm2 : q * |y| ≤ 1 := by simpa using mul_le_mul hq_one hy_abs (abs_nonneg y) (by norm_num)
          have hm3 := mul_le_mul hm1 hm2 (mul_nonneg hq_nn (abs_nonneg y)) (by positivity)
          linarith
        have r2 : |4 * ayp * qp| ≤ (4 / 1024 : ℝ) * eb2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          (have _nl0 := hayp_eb2; have _nl1 := hqp_le; have _nl2 := abs_nonneg (ayp); have _nl3 := abs_nonneg qp; have _nl4 := hCp; have _nl5 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4 _nl5; nlinarith)
        have r3 : |4 * aypt * q| ≤ (4 / 1024 : ℝ) * eb2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hq_nn]
          (have _nl0 := haypt_eb2; have _nl1 := hq_one; have _nl2 := abs_nonneg (aypt); have _nl3 := hCp; have _nl4 := hq_nn; clear * - _nl0 _nl1 _nl2 _nl3 _nl4; nlinarith)
        have r4 : |4 * aypy * cty * q * s ^ 2| ≤ (4 / 1024 : ℝ) * eb2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_nonneg hq_nn, abs_of_nonneg hs2_nn]
          have hm1 : |aypy| * |cty| ≤ (1 / 1024 : ℝ) * eb2 := by
            have hm := mul_le_mul haypy_eb2 hcty_num (abs_nonneg _) (by positivity)
            (have _nl0 := hm; have _nl1 := heb2_pos; have _nl2 := hCp; clear * - _nl0 _nl1 _nl2; nlinarith)
          have hm2 : q * s ^ 2 ≤ 1 := by simpa using mul_le_mul hq_one hs2_le1 hs2_nn (by norm_num)
          have hm3 := mul_le_mul hm1 hm2 (mul_nonneg hq_nn hs2_nn) (by positivity)
          linarith
        have a1 := abs_add_le (-8 * ayp * cty * q * y - 4 * ayp * qp +
          4 * aypt * q) (4 * aypy * cty * q * s ^ 2)
        have a2 := abs_add_le (-8 * ayp * cty * q * y - 4 * ayp * qp)
          (4 * aypt * q)
        have a3 := abs_sub (-8 * ayp * cty * q * y) (4 * ayp * qp)
        have hsum : |-8 * ayp * cty * q * y - 4 * ayp * qp +
            4 * aypt * q + 4 * aypy * cty * q * s ^ 2| ≤ (20 / 1024 : ℝ) * eb2 := by
          linarith
        have hm := mul_le_mul hsum hs2_le1 hs2_nn (by positivity)
        (have _nl0 := hm; have _nl1 := hτ_pos; have _nl2 := heb2_pos; clear * - _nl0 _nl1 _nl2; nlinarith)
      have h1 := neg_abs_mul_le (by positivity : 0 ≤ (1 / 32 : ℝ) * eb2 * τ) hc (X := vyn) (Y := vpn)
      have h2 := mul_le_mul_of_nonneg_left (abs_prod_weighted_sq (A := vyn) (B := vpn))
        (by positivity : 0 ≤ (1 / 64 : ℝ) * eb2 * τ)
      linarith
    linarith
  dsimp only [C_ang, VS2] at hO7_sp hO8_yp ⊢
  linarith only [hO7_sp, hO8_yp]


private lemma varcoeff_pointwise_algebra_combine_4d
    {C_pert τ eb2 Ω_rot em2t L_val v Dt vs vyn vpn S_val A_val Div_val D_rhs O15_rhs O68_rhs : ℝ}
    (hCp : 0 ≤ C_pert)
    (heb2_pos : 0 < eb2) (heb2_small : eb2 ≤ 1 / 1024)
    (hΩ2_nn : 0 ≤ Ω_rot ^ 2 * em2t)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (halg : (S_val + A_val) ^ 2 - Div_val =
      (1 / 2 : ℝ) * S_val ^ 2 +
      (1 / 2 : ℝ) * (S_val + (64 * (C_pert + 1)) * v) ^ 2 +
      A_val ^ 2 - ((64 * (C_pert + 1)) ^ 2 / 2) * v ^ 2 +
      D_rhs + O15_rhs + O68_rhs)
    (hSA_ub : (S_val + A_val) ^ 2 ≤
      4 * L_val ^ 2 + 8 * C_pert * Dt ^ 2 + (8 * C_pert + 1 / 4) * τ ^ 2 * v ^ 2 +
      4 * C_pert * v ^ 2 + (4 * C_pert + 16) * (Ω_rot ^ 2 * em2t * vs ^ 2) +
      4 * C_pert * vyn ^ 2 + 4 * C_pert * vpn ^ 2)
    (hA_lb : (1 / 2 : ℝ) * τ ^ 2 * Dt ^ 2 - (1 / 4 : ℝ) * τ ^ 2 * v ^ 2 ≤ A_val ^ 2)
    (hDiag :
      ((7 / 64 : ℝ) * eb2 * τ ^ 3 - ((64 * (C_pert + 1)) + 1) * τ ^ 2) * v ^ 2 +
      ((64 * (C_pert + 1)) - (1 / 8 : ℝ) * τ) * Dt ^ 2 +
      ((11 / 8 : ℝ) * τ - 4 * (64 * (C_pert + 1))) * (Ω_rot ^ 2 * em2t * vs ^ 2) +
      ((3 / 8 : ℝ) * (64 * (C_pert + 1)) + (3 / 16 : ℝ) * eb2 * τ) * vyn ^ 2 +
      ((1 / 8 : ℝ) * (64 * (C_pert + 1)) + (3 / 64 : ℝ) * eb2 * τ) * vpn ^ 2 ≤ D_rhs)
    (hOff15 :
      (-(1 / 16 : ℝ) * (64 * (C_pert + 1)) * (v ^ 2 + Dt ^ 2)) +
      (-(1 / 16 : ℝ) * (64 * (C_pert + 1)) * (v ^ 2 + (Ω_rot ^ 2 * em2t * vs ^ 2)) -
        (1 / 64 : ℝ) * eb2 * τ ^ 3 * v ^ 2 -
        (1 / 32 : ℝ) * τ * (Ω_rot ^ 2 * em2t * vs ^ 2)) +
      (-(1 / 16 : ℝ) * (64 * (C_pert + 1)) * (v ^ 2 + vyn ^ 2) -
        (1 / 128 : ℝ) * eb2 * τ ^ 3 * v ^ 2 - (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2) +
      (-(1 / 32 : ℝ) * τ * (Dt ^ 2 + (Ω_rot ^ 2 * em2t * vs ^ 2))) +
      (-(1 / 128 : ℝ) * eb2 * τ * (Dt ^ 2 + vyn ^ 2)) ≤ O15_rhs)
    (hOff68 :
      (-(1 / 64 : ℝ) * (64 * (C_pert + 1)) * ((Ω_rot ^ 2 * em2t * vs ^ 2) + vyn ^ 2) -
        (1 / 32 : ℝ) * τ * (Ω_rot ^ 2 * em2t * vs ^ 2) - (1 / 32 : ℝ) * eb2 * τ * vyn ^ 2) +
      (-(1 / 128 : ℝ) * τ * (Ω_rot ^ 2 * em2t * vs ^ 2) - (1 / 128 : ℝ) * eb2 * τ * vpn ^ 2) +
      (-(1 / 64 : ℝ) * (64 * (C_pert + 1)) * (vyn ^ 2 + vpn ^ 2) -
        (1 / 64 : ℝ) * eb2 * τ * (vyn ^ 2 + vpn ^ 2)) ≤ O68_rhs) :
    ((1 / 16 : ℝ) * τ ^ 3 * eb2 -
      ((2 * (64 * (C_pert + 1)) + 16 * C_pert + 4) * τ ^ 2 +
       ((64 * (C_pert + 1)) ^ 2 + 16 * C_pert + 16))) * v ^ 2 +
    (1 / 2 : ℝ) * τ * Ω_rot ^ 2 * em2t * vs ^ 2 +
    ((τ ^ 2 / 4) * Dt ^ 2 +
     (τ / 4) * Ω_rot ^ 2 * em2t * vs ^ 2 +
     (C_pert + 1) * vyn ^ 2 + (C_pert + 1) * vpn ^ 2) ≤ 4 * L_val ^ 2 - Div_val := by
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hτ_ge : 256 ≤ τ := by linarith only [hCp, hτ_lin]
  have hτ_pos : 0 < τ := by linarith only [hτ_ge]
  set VS2 : ℝ := Ω_rot ^ 2 * em2t * vs ^ 2
  have hVS2_nn : 0 ≤ VS2 := mul_nonneg hΩ2_nn (sq_nonneg vs)
  have hS1_nn : 0 ≤ (1 / 2 : ℝ) * S_val ^ 2 := by positivity
  have hS2_nn : 0 ≤ (1 / 2 : ℝ) * (S_val + C_ang * v) ^ 2 := by positivity
  have h_budget_v :
      ((1 / 16 : ℝ) * τ ^ 3 * eb2 -
        ((2 * C_ang + 16 * C_pert + 4) * τ ^ 2 + (C_ang ^ 2 + 16 * C_pert + 16))) * v ^ 2 ≤
      -(1 / 4 : ℝ) * τ ^ 2 * v ^ 2 - (C_ang ^ 2 / 2) * v ^ 2 +
      ((7 / 64 : ℝ) * eb2 * τ ^ 3 - (C_ang + 1) * τ ^ 2) * v ^ 2 -
      (1 / 16 : ℝ) * C_ang * v ^ 2 - (1 / 16 : ℝ) * C_ang * v ^ 2 -
      (1 / 64 : ℝ) * eb2 * τ ^ 3 * v ^ 2 - (1 / 16 : ℝ) * C_ang * v ^ 2 -
      (1 / 128 : ℝ) * eb2 * τ ^ 3 * v ^ 2 -
      (8 * C_pert + 1 / 4) * τ ^ 2 * v ^ 2 - 4 * C_pert * v ^ 2 := by
    have hrw :
        -(1 / 4 : ℝ) * τ ^ 2 * v ^ 2 - (C_ang ^ 2 / 2) * v ^ 2 +
        ((7 / 64 : ℝ) * eb2 * τ ^ 3 - (C_ang + 1) * τ ^ 2) * v ^ 2 -
        (1 / 16 : ℝ) * C_ang * v ^ 2 - (1 / 16 : ℝ) * C_ang * v ^ 2 -
        (1 / 64 : ℝ) * eb2 * τ ^ 3 * v ^ 2 - (1 / 16 : ℝ) * C_ang * v ^ 2 -
        (1 / 128 : ℝ) * eb2 * τ ^ 3 * v ^ 2 -
        (8 * C_pert + 1 / 4) * τ ^ 2 * v ^ 2 - 4 * C_pert * v ^ 2 =
        ((11 / 128 : ℝ) * τ ^ 3 * eb2 -
          ((C_ang + 8 * C_pert + 3 / 2) * τ ^ 2 +
           (C_ang ^ 2 / 2 + (3 / 16 : ℝ) * C_ang + 4 * C_pert))) * v ^ 2 := by ring
    rw [hrw]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
    have h1 : (1 / 16 : ℝ) * τ ^ 3 * eb2 ≤ (11 / 128 : ℝ) * τ ^ 3 * eb2 := by
      have : 0 ≤ τ ^ 3 * eb2 := by positivity
      linarith
    have h2 : (C_ang + 8 * C_pert + 3 / 2) * τ ^ 2 +
        (C_ang ^ 2 / 2 + (3 / 16 : ℝ) * C_ang + 4 * C_pert) ≤
        (2 * C_ang + 16 * C_pert + 4) * τ ^ 2 + (C_ang ^ 2 + 16 * C_pert + 16) := by
      dsimp [C_ang]; (have _nl0 := sq_nonneg τ; have _nl1 := hCp; clear * - _nl0 _nl1; nlinarith)
    linarith
  have h_budget_Dt :
      (τ ^ 2 / 4) * Dt ^ 2 ≤
        (1 / 2 : ℝ) * τ ^ 2 * Dt ^ 2 + (C_ang - (1 / 8 : ℝ) * τ) * Dt ^ 2 -
        (1 / 16 : ℝ) * C_ang * Dt ^ 2 - (1 / 32 : ℝ) * τ * Dt ^ 2 -
        (1 / 128 : ℝ) * eb2 * τ * Dt ^ 2 - 8 * C_pert * Dt ^ 2 := by
    have hrw :
        (1 / 2 : ℝ) * τ ^ 2 * Dt ^ 2 + (C_ang - (1 / 8 : ℝ) * τ) * Dt ^ 2 -
        (1 / 16 : ℝ) * C_ang * Dt ^ 2 - (1 / 32 : ℝ) * τ * Dt ^ 2 -
        (1 / 128 : ℝ) * eb2 * τ * Dt ^ 2 - 8 * C_pert * Dt ^ 2 =
        ((1 / 2 : ℝ) * τ ^ 2 + (15 / 16 : ℝ) * C_ang - (5 / 32 : ℝ) * τ -
          (1 / 128 : ℝ) * eb2 * τ - 8 * C_pert) * Dt ^ 2 := by ring
    rw [hrw]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg Dt)
    dsimp [C_ang]
    (have _nl0 := hτ_ge; have _nl1 := heb2_small; have _nl2 := hCp; have _nl3 := heb2_pos; clear * - _nl0 _nl1 _nl2 _nl3; nlinarith)
  have h_budget_vs :
      ((1 / 2 : ℝ) * τ + (τ / 4)) * VS2 ≤
        ((11 / 8 : ℝ) * τ - 4 * C_ang) * VS2 -
        (1 / 16 : ℝ) * C_ang * VS2 - (1 / 32 : ℝ) * τ * VS2 -
        (1 / 32 : ℝ) * τ * VS2 - (1 / 64 : ℝ) * C_ang * VS2 -
        (1 / 32 : ℝ) * τ * VS2 - (1 / 128 : ℝ) * τ * VS2 -
        (4 * C_pert + 16) * VS2 := by
    have hrw :
        ((11 / 8 : ℝ) * τ - 4 * C_ang) * VS2 -
        (1 / 16 : ℝ) * C_ang * VS2 - (1 / 32 : ℝ) * τ * VS2 -
        (1 / 32 : ℝ) * τ * VS2 - (1 / 64 : ℝ) * C_ang * VS2 -
        (1 / 32 : ℝ) * τ * VS2 - (1 / 128 : ℝ) * τ * VS2 -
        (4 * C_pert + 16) * VS2 =
        ((163 / 128 : ℝ) * τ - (261 / 64 : ℝ) * C_ang - 4 * C_pert - 16) * VS2 := by ring
    rw [hrw]
    apply mul_le_mul_of_nonneg_right _ hVS2_nn
    dsimp [C_ang] at hτ_lin ⊢
    linarith only [hCp, hτ_lin]
  have h_budget_vy :
      (C_pert + 1) * vyn ^ 2 ≤
        ((3 / 8 : ℝ) * C_ang + (3 / 16 : ℝ) * eb2 * τ) * vyn ^ 2 -
        (1 / 16 : ℝ) * C_ang * vyn ^ 2 - (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2 -
        (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2 - (1 / 64 : ℝ) * C_ang * vyn ^ 2 -
        (1 / 32 : ℝ) * eb2 * τ * vyn ^ 2 - (1 / 64 : ℝ) * C_ang * vyn ^ 2 -
        (1 / 64 : ℝ) * eb2 * τ * vyn ^ 2 - 4 * C_pert * vyn ^ 2 := by
    have hrw :
        ((3 / 8 : ℝ) * C_ang + (3 / 16 : ℝ) * eb2 * τ) * vyn ^ 2 -
        (1 / 16 : ℝ) * C_ang * vyn ^ 2 - (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2 -
        (1 / 128 : ℝ) * eb2 * τ * vyn ^ 2 - (1 / 64 : ℝ) * C_ang * vyn ^ 2 -
        (1 / 32 : ℝ) * eb2 * τ * vyn ^ 2 - (1 / 64 : ℝ) * C_ang * vyn ^ 2 -
        (1 / 64 : ℝ) * eb2 * τ * vyn ^ 2 - 4 * C_pert * vyn ^ 2 =
        ((9 / 32 : ℝ) * C_ang + (1 / 8 : ℝ) * eb2 * τ - 4 * C_pert) * vyn ^ 2 := by ring
    rw [hrw]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg vyn)
    dsimp [C_ang]
    have : 0 ≤ eb2 * τ := by positivity
    linarith only [hCp, this]
  have h_budget_vp :
      (C_pert + 1) * vpn ^ 2 ≤
        ((1 / 8 : ℝ) * C_ang + (3 / 64 : ℝ) * eb2 * τ) * vpn ^ 2 -
        (1 / 128 : ℝ) * eb2 * τ * vpn ^ 2 - (1 / 64 : ℝ) * C_ang * vpn ^ 2 -
        (1 / 64 : ℝ) * eb2 * τ * vpn ^ 2 - 4 * C_pert * vpn ^ 2 := by
    have hrw :
        ((1 / 8 : ℝ) * C_ang + (3 / 64 : ℝ) * eb2 * τ) * vpn ^ 2 -
        (1 / 128 : ℝ) * eb2 * τ * vpn ^ 2 - (1 / 64 : ℝ) * C_ang * vpn ^ 2 -
        (1 / 64 : ℝ) * eb2 * τ * vpn ^ 2 - 4 * C_pert * vpn ^ 2 =
        ((7 / 64 : ℝ) * C_ang + (3 / 128 : ℝ) * eb2 * τ - 4 * C_pert) * vpn ^ 2 := by ring
    rw [hrw]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg vpn)
    dsimp [C_ang]
    have : 0 ≤ eb2 * τ := by positivity
    linarith only [hCp, this]
  have hVS2_split : ((1 / 2 : ℝ) * τ + (τ / 4)) * VS2 =
      (1 / 2 : ℝ) * τ * Ω_rot ^ 2 * em2t * vs ^ 2 +
      (τ / 4) * Ω_rot ^ 2 * em2t * vs ^ 2 := by dsimp [VS2]; ring
  dsimp only [C_ang, VS2] at *
  linarith only [hSA_ub, halg, hS1_nn, hS2_nn, hA_lb, hDiag, hOff15, hOff68,
    h_budget_v, h_budget_Dt, h_budget_vs, h_budget_vy, h_budget_vp, hVS2_split]


/-- **Pointwise 4D Variable-Coefficient (`(t, y, φ, ψ)`) Singular Wave Carleman Lower Bound (`0 sorry`)**:
Establishes the exact 4-variable divergence Carleman inequality off the poles (`y ∈ (-1, 1)`) for
`S¹`-averaged axisymmetric boosted Gaussian null metrics `ḡ = Π_Z g` with `O(e^t)` variable
coefficients `(ayy, ayp, wp, cty)` and co-rotating Killing-generator phase `ψ = -Ω_rot v`,
retaining uniform `(C_pert + 1)` spherical-gradient coercivity as `t → -∞`. -/
theorem varcoeff_wave_pointwise_carleman_lower_bound_4d {a b : ℝ}
    {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C)
    {L_op R_1 : ℝ → ℝ → ℝ → ℝ → ℝ}
    {C_pert τ t y φ ψ : ℝ}
    (hb0 : b ≤ 0) (hCp : 0 ≤ C_pert)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (ht : t ∈ Icc a b) (hy : y ∈ Ioo (-1 : ℝ) 1)
    (h_op_pt : |conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ| ≤
      |L_op t y φ ψ| + |R_1 t y φ ψ|)
    (h_R1_pt : (R_1 t y φ ψ) ^ 2 ≤ C_pert *
      ((collarVarWaveDt4D S t y φ ψ + τ * carlemanWeightQ t * S.v t y φ ψ) ^ 2 +
       C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
       (S.vy_norm t y φ ψ) ^ 2 +
       (S.vp_norm t y φ ψ) ^ 2 +
       (S.v t y φ ψ) ^ 2)) :
    varWaveEpt4D S C_pert τ t y φ ψ ≤
      4 * (L_op t y φ ψ) ^ 2 -
        varWaveDiv4D S (64 * (C_pert + 1)) τ t y φ ψ := by
  have htb : t ≤ b := ht.2
  have ht0 : t ≤ 0 := le_trans htb hb0
  have hy_cc : y ∈ Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy_cc
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hy2_le1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have hs_nn : 0 ≤ Real.sqrt (1 - y ^ 2) := Real.sqrt_nonneg _
  have hs_le1 : Real.sqrt (1 - y ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - y ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hy2_le1
      _ = 1 := Real.sqrt_one
  have hs2_le1 : (Real.sqrt (1 - y ^ 2)) ^ 2 ≤ 1 := by
    rw [Real.sq_sqrt hy2_pos.le]; exact hy2_le1
  have hs3_abs : |(Real.sqrt (1 - y ^ 2)) ^ 3| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg hs_nn 3)]
    calc (Real.sqrt (1 - y ^ 2)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hs_nn hs_le1 3
      _ = 1 := one_pow 3
  have hs4_le1 : (Real.sqrt (1 - y ^ 2)) ^ 4 ≤ 1 := by
    calc (Real.sqrt (1 - y ^ 2)) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hs_nn hs_le1 4
      _ = 1 := one_pow 4
  have hem2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; ring_nf
  have het4_sq : (Real.exp (t / 4)) ^ 2 = Real.exp (t / 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have heb2_le_et4 : Real.exp (t / 2) ≤ Real.exp (t / 4) :=
    Real.exp_le_exp.mpr (by linarith)
  rcases varcoeff_drift_and_scale_bounds C hb0 hb_kv hb_om htb hy_cc with
    ⟨heb2_small, _, _, _, hKv1_et, hKv2_et, _,
     hKv_om_t4, hβ_abs, hβt_abs, hβ_sq, hβt_sq, hβ_prod⟩
  rcases C.bds_k t htb y hy_cc with ⟨_, _, hky_abs⟩
  rcases C.bds_ayy t htb y hy_cc with ⟨hayy_lb, hayy_ub, hayyt_abs, hayyy_abs⟩
  rcases C.bds_wp t htb y hy_cc with ⟨hwp_lb, hwp_ub, hwpt_abs, hwpy_abs⟩
  rcases C.bds_ayp t htb y hy_cc with ⟨hayp_abs, haypt_abs, haypy_abs⟩
  rcases C.bds_cty t htb y hy_cc with ⟨hcty_abs, hctyt_abs, hctyy_abs⟩
  have hβy_abs : |varAxialDriftDy C t y| ≤ C.K_var := by
    unfold varAxialDriftDy; rwa [abs_neg]
  have hop_eq :
      varWaveS4D S τ t y φ ψ + varWaveA4D S τ t y φ ψ =
        conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ +
        varAxialDriftDt C t y * S.vs t y φ ψ +
        τ * carlemanWeightQp t * S.v t y φ ψ := by
    unfold varWaveS4D varWaveA4D varWaveDtInt conjugatedVarSpherePhaseWaveOp4D
    dsimp only
    rw [S.vy_norm_eq t y hy φ ψ, S.vty_norm_eq t y hy φ ψ]
    have hmul : ∀ X : ℝ,
        Real.sqrt (1 - y ^ 2) * C.cty t y * (Real.sqrt (1 - y ^ 2) * X) =
          (1 - y ^ 2) * C.cty t y * X := fun X => by
      calc Real.sqrt (1 - y ^ 2) * C.cty t y * (Real.sqrt (1 - y ^ 2) * X)
          = (Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2)) * C.cty t y * X := by ring
        _ = (1 - y ^ 2) * C.cty t y * X := by rw [Real.mul_self_sqrt hy2_pos.le]
    rw [show 2 * Real.sqrt (1 - y ^ 2) * C.cty t y *
        (Real.sqrt (1 - y ^ 2) * S.vty t y φ ψ + τ * carlemanWeightQ t * (Real.sqrt (1 - y ^ 2) * S.vy t y φ ψ)) =
        2 * (Real.sqrt (1 - y ^ 2) * C.cty t y * (Real.sqrt (1 - y ^ 2) * S.vty t y φ ψ)) +
        2 * τ * carlemanWeightQ t * (Real.sqrt (1 - y ^ 2) * C.cty t y * (Real.sqrt (1 - y ^ 2) * S.vy t y φ ψ)) by ring,
      hmul, hmul]
    ring
  have hA_eq : varWaveA4D S τ t y φ ψ =
      2 * τ * carlemanWeightQ t * collarVarWaveDt4D S t y φ ψ +
      2 * τ * carlemanWeightQp t * S.v t y φ ψ := by
    unfold varWaveA4D; rw [varWaveDtInt_eq S t hy φ ψ]
  rcases varcoeff_sa_and_diag123_pure_4d C_pert τ y (Real.sqrt (1 - y ^ 2)) (Real.exp (t / 2)) (Real.exp t) (Real.exp (-2 * t)) C.Ω_rot C.K_var (carlemanWeightQ t) (carlemanWeightQp t) (carlemanWeightQppp t) (varAxialDrift C t y) (varAxialDriftDt C t y) (C.ayy_t t y) (C.ayp t y) (C.ayp_t t y) (C.ayp_y t y) (C.wp_t t y) (C.cty t y) (C.cty_t t y) (C.cty_y t y) hCp hτ_lin hy_abs hs2_le1 (carlemanWeightQ_ge_half ht0) (carlemanWeightQ_le_one t) rfl rfl (Real.exp_pos (t / 2)) (Real.exp_pos t) (Real.exp_pos (-2 * t)) heb2_small hKv1_et hβ_sq hβt_sq hβ_prod hayyt_abs hwpt_abs hayp_abs haypt_abs haypy_abs hcty_abs hctyt_abs hctyy_abs
    hop_eq hA_eq h_op_pt h_R1_pt with ⟨hSA_ub, hA_lb, hDiag123⟩
  have hDiag45 := varcoeff_diag45_pure_4d C_pert τ y (Real.sqrt (1 - y ^ 2)) (Real.exp (t / 2)) (Real.exp t) C.K_var (carlemanWeightQ t) (carlemanWeightQp t) (C.ayy t y) (C.ayy_t t y) (C.ayy_y t y) (C.wp t y) (C.wp_t t y) (C.wp_y t y) (C.cty t y) (C.cty_t t y) (C.cty_y t y) hCp C.hKv hτ_lin hy_abs hs_nn hs2_le1 hs4_le1 (carlemanWeightQ_ge_half ht0) (carlemanWeightQ_le_one t) rfl (Real.exp_pos (t / 2)) (Real.exp_pos t) heb2_small hKv1_et hKv2_et hayy_lb hayy_ub hayyt_abs hayyy_abs hwp_lb hwp_ub hwpt_abs hwpy_abs hcty_abs hctyt_abs hctyy_abs
    (S.vy_norm t y φ ψ) (S.vp_norm t y φ ψ)
  have hOff12 := varcoeff_offdiag_1_2_pure_4d C_pert τ y (Real.sqrt (1 - y ^ 2)) (Real.exp (t / 2)) (Real.exp t) (Real.exp (-t)) (Real.exp (-2 * t)) C.Ω_rot C.K_var (carlemanWeightQ t) (carlemanWeightQp t) (carlemanWeightQpp t) (varAxialDrift C t y) (varAxialDriftDt C t y) (C.cty t y) (C.cty_y t y) hCp hτ_lin hy_abs hs2_le1 (carlemanWeightQ_ge_half ht0) rfl rfl (Real.exp_pos (t / 2)) (Real.exp_pos t) (Real.exp_pos (-t)) (Real.exp_pos (-2 * t)) hem2 heb2_small hKv1_et hβ_abs hβt_abs hcty_abs hctyy_abs
    (S.v t y φ ψ) (collarVarWaveDt4D S t y φ ψ) (S.vs t y φ ψ)
  have hOff35 := varcoeff_offdiag_3_5_pure_4d C_pert τ y (Real.sqrt (1 - y ^ 2)) (Real.exp (t / 2)) (Real.exp t) (Real.exp (-t)) (Real.exp (-2 * t)) C.Ω_rot C.K_var (carlemanWeightQ t) (carlemanWeightQp t) (carlemanWeightQpp t) (varAxialDrift C t y) (C.cty t y) (C.cty_t t y) (C.cty_y t y) hCp hτ_lin hy_abs hs_nn hs_le1 hs2_le1 hs3_abs (carlemanWeightQ_ge_half ht0) (carlemanWeightQ_le_one t) rfl rfl (Real.exp_pos (t / 2)) (Real.exp_pos t) (Real.exp_pos (-t)) (Real.exp_pos (-2 * t)) hem2 heb2_small hKv1_et hβ_abs hcty_abs hctyt_abs hctyy_abs
    (S.v t y φ ψ) (collarVarWaveDt4D S t y φ ψ) (S.vs t y φ ψ) (S.vy_norm t y φ ψ)
  have hOff6 := varcoeff_offdiag_6_pure_4d C_pert τ y (Real.sqrt (1 - y ^ 2)) (Real.exp (t / 2)) (Real.exp t) (Real.exp (-t)) (Real.exp (-2 * t)) (Real.exp (t / 4)) C.Ω_rot C.K_var (carlemanWeightQ t) (carlemanWeightQp t) (varAxialDrift C t y) (varAxialDriftDt C t y) (varAxialDriftDy C t y) (C.ayy t y) (C.cty t y) (C.cty_t t y) (C.cty_y t y) hCp C.hKv hτ_lin hy_abs hs_nn hs_le1 hs3_abs (carlemanWeightQ_ge_half ht0) (carlemanWeightQ_le_one t) rfl (Real.exp_pos (t / 2)) (Real.exp_pos t) (Real.exp_pos (-t)) (Real.exp_pos (-2 * t)) hem2 (Real.exp_pos (t / 4)) het4_sq heb2_le_et4 heb2_small hKv1_et hKv_om_t4 hβ_abs hβt_abs hβy_abs hayy_lb hayy_ub hcty_abs hctyt_abs hctyy_abs
    (S.vs t y φ ψ) (S.vy_norm t y φ ψ)
  have hOff78 := varcoeff_offdiag_7_8_pure_4d C_pert τ y (Real.sqrt (1 - y ^ 2)) (Real.exp (t / 2)) (Real.exp t) (Real.exp (-t)) (Real.exp (-2 * t)) (Real.exp (t / 4)) C.Ω_rot C.K_var (carlemanWeightQ t) (carlemanWeightQp t) (varAxialDriftDy C t y) (C.ayp t y) (C.ayp_t t y) (C.ayp_y t y) (C.cty t y) hCp C.hKv hτ_lin hy_abs hs2_le1 hs3_abs (carlemanWeightQ_ge_half ht0) (carlemanWeightQ_le_one t) rfl (Real.exp_pos (t / 2)) (Real.exp_pos t) (Real.exp_pos (-t)) (Real.exp_pos (-2 * t)) hem2 (Real.exp_pos (t / 4)) het4_sq heb2_small hKv1_et hKv2_et hKv_om_t4 hβy_abs hayp_abs haypt_abs haypy_abs hcty_abs
    (S.vs t y φ ψ) (S.vy_norm t y φ ψ) (S.vp_norm t y φ ψ)
  dsimp only at hDiag123 hDiag45 hOff12 hOff35 hOff6 hOff78
  have hDiag := add_le_add hDiag123 hDiag45
  have hOff15 := add_le_add hOff12 hOff35
  have hOff68 := add_le_add hOff6 hOff78
  rw [← add_assoc] at hDiag
  rw [← add_assoc, ← add_assoc] at hOff15
  rw [← add_assoc] at hOff68
  have halg := varcoeff_wave_alg_div_identity_4d S (64 * (C_pert + 1)) τ t hy φ ψ
  dsimp only at halg hSA_ub hA_lb hDiag hOff15 hOff68
  unfold varWaveEpt4D
  dsimp only
  refine varcoeff_pointwise_algebra_combine_4d hCp (Real.exp_pos _) heb2_small
    (by positivity) hτ_lin ?_ hSA_ub hA_lb hDiag hOff15 hOff68
  rw [halg]; ring


private lemma c4_add {f g : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p + g p) := hf.add hg

private lemma c4_sub {f g : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p - g p) := hf.sub hg

private lemma c4_mul {f g : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p => f p * g p) := hf.mul hg

private lemma c4_cmul (k : ℝ) {f : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun p => k * f p) := continuous_const.mul hf

private lemma c4_pow {f : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (fun p => (f p) ^ n) := hf.pow n

private lemma c4_div {f g : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hne : ∀ p, g p ≠ 0) :
    Continuous (fun p => f p / g p) := hf.div hg hne

private def intPsi4D (H : ℝ → ℝ → ℝ → ℝ → ℝ) (t y φ : ℝ) : ℝ :=
  ∫ ψ in (0 : ℝ)..(2 * Real.pi), H t y φ ψ

private lemma continuous_intPsi4D {H : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Continuous fun p : ℝ × ℝ × ℝ => intPsi4D H p.1 p.2.1 p.2.2 := by
  have hp : Continuous (Function.uncurry fun q : ℝ × ℝ × ℝ => fun ψ => H q.1 q.2.1 q.2.2 ψ) :=
    hH.comp (continuous_fst.fst.prodMk
      ((continuous_fst.snd.fst).prodMk ((continuous_fst.snd.snd).prodMk continuous_snd)))
  exact continuous_parametric_intervalIntegral_of_continuous' hp 0 (2 * Real.pi)

private lemma hasDerivAt_intPsi4D_t {H H' : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hH' : Continuous fun p : ℝ × ℝ × ℝ × ℝ => H' p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hd : ∀ t y φ ψ : ℝ, HasDerivAt (fun z => H z y φ ψ) (H' t y φ ψ) t)
    (t y φ : ℝ) :
    HasDerivAt (fun z => intPsi4D H z y φ) (intPsi4D H' t y φ) t := by
  have hc1 : Continuous (Function.uncurry fun z ψ => H z y φ ψ) :=
    hH.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
  have hc2 : Continuous (Function.uncurry fun z ψ => H' z y φ ψ) :=
    hH'.comp (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
  exact hasDerivAt_parametric_int_of_continuous hc1 hc2 (fun z ψ => hd z y φ ψ) 0 (2 * Real.pi) t

private lemma hasDerivAt_intPsi4D_y {H H' : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hH' : Continuous fun p : ℝ × ℝ × ℝ × ℝ => H' p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hd : ∀ t y φ ψ : ℝ, HasDerivAt (fun z => H t z φ ψ) (H' t y φ ψ) y)
    (t y φ : ℝ) :
    HasDerivAt (fun z => intPsi4D H t z φ) (intPsi4D H' t y φ) y := by
  have hc1 : Continuous (Function.uncurry fun z ψ => H t z φ ψ) :=
    hH.comp (continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  have hc2 : Continuous (Function.uncurry fun z ψ => H' t z φ ψ) :=
    hH'.comp (continuous_const.prodMk (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  exact hasDerivAt_parametric_int_of_continuous hc1 hc2 (fun z ψ => hd t z φ ψ) 0 (2 * Real.pi) y

private lemma hasDerivAt_intPsi4D_p {H H' : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous fun p : ℝ × ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hH' : Continuous fun p : ℝ × ℝ × ℝ × ℝ => H' p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hd : ∀ t y φ ψ : ℝ, HasDerivAt (fun z => H t y z ψ) (H' t y φ ψ) φ)
    (t y φ : ℝ) :
    HasDerivAt (fun z => intPsi4D H t y z) (intPsi4D H' t y φ) φ := by
  have hc1 : Continuous (Function.uncurry fun z ψ => H t y z ψ) :=
    hH.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  have hc2 : Continuous (Function.uncurry fun z ψ => H' t y z ψ) :=
    hH'.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  exact hasDerivAt_parametric_int_of_continuous hc1 hc2 (fun z ψ => hd t y z ψ) 0 (2 * Real.pi) φ

private def varWaveBfy4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t y φ ψ : ℝ) : ℝ :=
  let s := Real.sqrt (1 - y ^ 2)
  let q := carlemanWeightQ t
  let qp := carlemanWeightQp t
  let A_n := 2 * τ * q * collarVarWaveDt4D S t y φ ψ + 2 * τ * qp * S.v t y φ ψ
  let F1_n := C.ayy t y * S.vy_norm t y φ ψ + (1 - y ^ 2) * C.ayp t y * S.vp_norm t y φ ψ
  let Q_n := C.ayy t y * (S.vy_norm t y φ ψ) ^ 2 +
    2 * (1 - y ^ 2) * C.ayp t y * S.vy_norm t y φ ψ * S.vp_norm t y φ ψ +
    C.wp t y * (S.vp_norm t y φ ψ) ^ 2
  2 * F1_n * A_n +
  2 * τ * q * (s * C.cty t y) * ((S.vt t y φ ψ) ^ 2 + τ ^ 2 * q ^ 2 * (S.v t y φ ψ) ^ 2) -
  2 * τ * q * (s * C.cty t y) * Q_n -
  C_ang * (S.v t y φ ψ * F1_n + (s * C.cty t y) * S.v t y φ ψ * S.vt t y φ ψ)

private lemma varWaveFy4D_eq_sqrt_mul_Bfy4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ t : ℝ)
    {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (φ ψ : ℝ) :
    varWaveFy4D S C_ang τ t y φ ψ =
      Real.sqrt (1 - y ^ 2) * varWaveBfy4D S C_ang τ t y φ ψ := by
  have hy2_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hs_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy2_pos
  have hs_sq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy2_pos.le
  have hvy_eq : S.vy t y φ ψ = S.vy_norm t y φ ψ / Real.sqrt (1 - y ^ 2) := by
    rw [S.vy_norm_eq t y hy φ ψ, mul_div_cancel_left₀ _ hs_pos.ne']
  have hvp_eq := S.vp_norm_eq t y hy φ ψ
  unfold varWaveFy4D varWaveA4D varWaveQang4D varWaveBfy4D
  rw [varWaveDtInt_eq S t hy φ ψ, hvy_eq, hvp_eq]
  dsimp only
  generalize Real.sqrt (1 - y ^ 2) = s at hs_pos hs_sq ⊢
  have hwy_eq : 1 - y ^ 2 = s ^ 2 := hs_sq.symm
  simp_rw [hwy_eq]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
  field_simp [hs_ne, hs2_ne]

private lemma continuous_collarVarWaveDt4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => collarVarWaveDt4D S p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold collarVarWaveDt4D
  have hty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hβ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => varAxialDrift C p.1 p.2.1 :=
    (continuous_varAxialDrift C).comp hty
  have hcty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.cty p.1 p.2.1 := C.cont_cty.comp hty
  have hs : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.fst.pow 2))
  exact c4_add (c4_add S.cont_vt (c4_mul hβ S.cont_vs)) (c4_mul (c4_mul hs hcty) S.cont_vy_norm)

private lemma continuous_varWaveBfy4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_ang τ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => varWaveBfy4D S C_ang τ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold varWaveBfy4D
  dsimp only
  have hty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hq : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQ p.1 :=
    (by unfold carlemanWeightQ; fun_prop : Continuous carlemanWeightQ).comp continuous_fst
  have hqp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQp p.1 :=
    (by unfold carlemanWeightQp; fun_prop : Continuous carlemanWeightQp).comp continuous_fst
  have hs : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.sqrt (1 - p.2.1 ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.fst.pow 2))
  have hwy : Continuous fun p : ℝ × ℝ × ℝ × ℝ => 1 - p.2.1 ^ 2 :=
    continuous_const.sub (continuous_snd.fst.pow 2)
  have hayy : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayy p.1 p.2.1 := C.cont_ayy.comp hty
  have hayp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayp p.1 p.2.1 := C.cont_ayp.comp hty
  have hwp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.wp p.1 p.2.1 := C.cont_wp.comp hty
  have hcty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.cty p.1 p.2.1 := C.cont_cty.comp hty
  have hDt := continuous_collarVarWaveDt4D S
  have hAn := c4_add (c4_mul (c4_cmul (2 * τ) hq) hDt) (c4_mul (c4_cmul (2 * τ) hqp) S.cont_v)
  have hF1n := c4_add (c4_mul hayy S.cont_vy_norm) (c4_mul (c4_mul hwy hayp) S.cont_vp_norm)
  have hQn := c4_add (c4_add (c4_mul hayy (c4_pow S.cont_vy_norm 2))
    (c4_mul (c4_mul (c4_mul (c4_cmul 2 hwy) hayp) S.cont_vy_norm) S.cont_vp_norm))
    (c4_mul hwp (c4_pow S.cont_vp_norm 2))
  have hscty := c4_mul hs hcty
  have hG := c4_add (c4_pow S.cont_vt 2) (c4_mul (c4_cmul (τ ^ 2) (c4_pow hq 2)) (c4_pow S.cont_v 2))
  exact c4_sub (c4_sub (c4_add
    (c4_mul (c4_cmul 2 hF1n) hAn)
    (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hscty) hG))
    (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hscty) hQn))
    (c4_cmul C_ang (c4_add (c4_mul S.cont_v hF1n) (c4_mul (c4_mul hscty S.cont_v) S.cont_vt)))

private lemma continuous_varWaveEpt4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_pert τ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => varWaveEpt4D S C_pert τ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold varWaveEpt4D
  dsimp only
  have heb2 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (p.1 / 2) :=
    Real.continuous_exp.comp (continuous_fst.div_const 2)
  have hem2t : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hDt := continuous_collarVarWaveDt4D S
  let c0 : ℝ := (2 * (64 * (C_pert + 1)) + 16 * C_pert + 4) * τ ^ 2 +
    ((64 * (C_pert + 1)) ^ 2 + 16 * C_pert + 16)
  exact c4_add (c4_add
    (c4_mul (c4_sub (c4_cmul ((1 / 16 : ℝ) * τ ^ 3) heb2)
      (continuous_const : Continuous fun _ : ℝ × ℝ × ℝ × ℝ => c0)) (c4_pow S.cont_v 2))
    (c4_mul (c4_cmul ((1 / 2 : ℝ) * τ * C.Ω_rot ^ 2) hem2t) (c4_pow S.cont_vs 2)))
    (c4_add (c4_add (c4_add
      (c4_cmul (τ ^ 2 / 4) (c4_pow hDt 2))
      (c4_mul (c4_cmul ((τ / 4) * C.Ω_rot ^ 2) hem2t) (c4_pow S.cont_vs 2)))
      (c4_cmul (C_pert + 1) (c4_pow S.cont_vy_norm 2)))
      (c4_cmul (C_pert + 1) (c4_pow S.cont_vp_norm 2)))

private lemma varWave_clamped_flux_on_belt {a b ε : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C)
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2) (C_ang τ : ℝ) :
    (Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      varWaveDiv4D S C_ang τ p.1 (clampBeltC2 ε p.2.1) p.2.2.1 p.2.2.2) ∧
    (Continuous fun p : ℝ × ℝ × ℝ =>
      intPsi4D (fun t y φ ψ => varWaveFy4D S C_ang τ t (clampBeltC2 ε y) φ ψ) p.1 p.2.1 p.2.2) ∧
    (∫ t in a..b, ∫ y in (-(1 - ε))..(1 - ε), ∫ φ in (0 : ℝ)..(2 * Real.pi),
      intPsi4D (varWaveDiv4D S C_ang τ) t y φ) =
    ∫ t in a..b,
      ((∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t (1 - ε) φ) -
       (∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t (-(1 - ε)) φ)) := by
  let c : ℝ → ℝ := clampBeltC2 ε
  let c' : ℝ → ℝ := clampBeltC2Deriv ε
  have hc_prop := clampBeltC2_properties hε0 hε_half
  have hc_in : ∀ y : ℝ, c y ∈ Ioo (-1 : ℝ) 1 := hc_prop.2.1
  have hc_d : ∀ y : ℝ, HasDerivAt c (c' y) y := fun y => (hasDerivAt_clampBeltC2 hε0 y).1
  let map4 : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun p => (p.1, c p.2.1, p.2.2.1, p.2.2.2)
  have hmap4_c : Continuous map4 :=
    continuous_fst.prodMk
      (((continuous_clampBeltC2 ε).comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hty_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => (p.1, c p.2.1) :=
    continuous_fst.prodMk ((continuous_clampBeltC2 ε).comp continuous_snd.fst)
  have cy_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => c p.2.1 :=
    (continuous_clampBeltC2 ε).comp continuous_snd.fst
  have c'_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => c' p.2.1 :=
    (continuous_clampBeltC2Deriv ε).comp continuous_snd.fst
  have hwy_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => 1 - (c p.2.1) ^ 2 :=
    c4_sub continuous_const (c4_pow cy_c 2)
  have hwyp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => -2 * c p.2.1 := c4_cmul (-2) cy_c
  have hwy_ne : ∀ p : ℝ × ℝ × ℝ × ℝ, 1 - (c p.2.1) ^ 2 ≠ 0 := fun p => by
    have hb := hc_in p.2.1; nlinarith [hb.1, hb.2]
  have hwy2_ne : ∀ p : ℝ × ℝ × ℝ × ℝ, (1 - (c p.2.1) ^ 2) ^ 2 ≠ 0 :=
    fun p => pow_ne_zero 2 (hwy_ne p)
  have hq : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQ p.1 :=
    (by unfold carlemanWeightQ; fun_prop : Continuous carlemanWeightQ).comp continuous_fst
  have hqp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQp p.1 :=
    (by unfold carlemanWeightQp; fun_prop : Continuous carlemanWeightQp).comp continuous_fst
  have hqpp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQpp p.1 :=
    (by unfold carlemanWeightQpp; fun_prop : Continuous carlemanWeightQpp).comp continuous_fst
  have hqppp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => carlemanWeightQppp p.1 :=
    (by unfold carlemanWeightQppp; fun_prop : Continuous carlemanWeightQppp).comp continuous_fst
  have hβ : Continuous fun p : ℝ × ℝ × ℝ × ℝ => varAxialDrift C p.1 (c p.2.1) :=
    (continuous_varAxialDrift C).comp hty_c
  have hβt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => varAxialDriftDt C p.1 (c p.2.1) :=
    (continuous_varAxialDriftDt C).comp hty_c
  have hβy : Continuous fun p : ℝ × ℝ × ℝ × ℝ => varAxialDriftDy C p.1 (c p.2.1) :=
    (continuous_varAxialDriftDy C).comp hty_c
  have hayy0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayy p.1 (c p.2.1) := C.cont_ayy.comp hty_c
  have hayyt0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayy_t p.1 (c p.2.1) := C.cont_ayyt.comp hty_c
  have hayyy0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayy_y p.1 (c p.2.1) := C.cont_ayyy.comp hty_c
  have hayp0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayp p.1 (c p.2.1) := C.cont_ayp.comp hty_c
  have haypt0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayp_t p.1 (c p.2.1) := C.cont_aypt.comp hty_c
  have haypy0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.ayp_y p.1 (c p.2.1) := C.cont_aypy.comp hty_c
  have hwp0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.wp p.1 (c p.2.1) := C.cont_wp.comp hty_c
  have hwpt0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.wp_t p.1 (c p.2.1) := C.cont_wpt.comp hty_c
  have hwpy0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.wp_y p.1 (c p.2.1) := C.cont_wpy.comp hty_c
  have hcty0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.cty p.1 (c p.2.1) := C.cont_cty.comp hty_c
  have hctyt0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.cty_t p.1 (c p.2.1) := C.cont_ctyt.comp hty_c
  have hctyy0 : Continuous fun p : ℝ × ℝ × ℝ × ℝ => C.cty_y p.1 (c p.2.1) := C.cont_ctyy.comp hty_c
  have hayye := c4_mul hwy_c hayy0
  have hayyet := c4_mul hwy_c hayyt0
  have hayyey := c4_add (c4_mul hwyp_c hayy0) (c4_mul hwy_c hayyy0)
  have haype := c4_mul hwy_c hayp0
  have haypet := c4_mul hwy_c haypt0
  have haypey := c4_add (c4_mul hwyp_c hayp0) (c4_mul hwy_c haypy0)
  have hctye := c4_mul hwy_c hcty0
  have hctyet := c4_mul hwy_c hctyt0
  have hctyey := c4_add (c4_mul hwyp_c hcty0) (c4_mul hwy_c hctyy0)
  have hwpe := c4_div hwp0 hwy_c hwy_ne
  have hwpet := c4_div hwpt0 hwy_c hwy_ne
  have hwpey := c4_add (c4_div hwpy0 hwy_c hwy_ne)
    (c4_div (c4_mul (c4_cmul 2 cy_c) hwp0) (c4_pow hwy_c 2) hwy2_ne)
  have hv : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.v p.1 (c p.2.1) p.2.2.1 p.2.2.2 := S.cont_v.comp hmap4_c
  have hvt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vt p.1 (c p.2.1) p.2.2.1 p.2.2.2 := S.cont_vt.comp hmap4_c
  have hvtt : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vtt p.1 (c p.2.1) p.2.2.1 p.2.2.2 := S.cont_vtt.comp hmap4_c
  have hvs : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vs p.1 (c p.2.1) p.2.2.1 p.2.2.2 := S.cont_vs.comp hmap4_c
  have hvts : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vts p.1 (c p.2.1) p.2.2.1 p.2.2.2 := S.cont_vts.comp hmap4_c
  have hvy : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vy p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vy.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvty : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vty p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vty.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvyy : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vyy p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vyy.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvyp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vyp p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vyp.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvys : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vys p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vys.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vp p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vp.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvtp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vtp p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vtp.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvpp : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vpp p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vpp.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hvps : Continuous fun p : ℝ × ℝ × ℝ × ℝ => S.vps p.1 (c p.2.1) p.2.2.1 p.2.2.2 :=
    S.contOn_vps.comp_continuous hmap4_c (fun p => hc_in p.2.1)
  have hDt := c4_add (c4_add hvt (c4_mul hβ hvs)) (c4_mul hctye hvy)
  have hA := c4_add (c4_mul (c4_cmul (2 * τ) hq) hDt) (c4_mul (c4_cmul (2 * τ) hqp) hv)
  have hQ := c4_add (c4_add (c4_mul hayye (c4_pow hvy 2))
    (c4_mul (c4_mul (c4_cmul 2 haype) hvy) hvp)) (c4_mul hwpe (c4_pow hvp 2))
  have hQ_ang := c4_add (c4_add (c4_mul hayye (c4_pow hvy 2))
    (c4_mul (c4_mul (c4_mul (c4_cmul 2 hwy_c) hayp0) hvy) hvp)) (c4_mul hwpe (c4_pow hvp 2))
  let Ft_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveFt4D S C_ang τ t (c y) φ ψ
  let Fy_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveFy4D S C_ang τ t (c y) φ ψ
  let Fp_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveFp4D S C_ang τ t (c y) φ ψ
  let Fs_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveFs4D S C_ang τ t (c y) φ ψ
  let DFt_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveDFt4D S C_ang τ t (c y) φ ψ
  let DFy_raw : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveDFy4D S C_ang τ t (c y) φ ψ
  let DFy_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => c' y * varWaveDFy4D S C_ang τ t (c y) φ ψ
  let DFp_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveDFp4D S C_ang τ t (c y) φ ψ
  let DFs_c : ℝ → ℝ → ℝ → ℝ → ℝ := fun t y φ ψ => varWaveDFs4D S C_ang τ t (c y) φ ψ
  have hFt_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Ft_c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    dsimp only [Ft_c, varWaveFt4D, varWaveDtInt, varWaveQang4D]
    have hBs := c4_add (c4_add hDt (c4_mul hβ hvs)) (c4_mul hctye hvy)
    exact c4_sub (c4_sub (c4_add (c4_add (c4_add (c4_add (c4_sub (c4_add
      (c4_mul (c4_cmul (2 * τ) hq) (c4_pow hDt 2))
      (c4_mul (c4_mul (c4_cmul (4 * τ) hqp) hv) hBs))
      (c4_mul (c4_cmul (2 * τ) hqpp) (c4_pow hv 2)))
      (c4_mul (c4_cmul (2 * τ ^ 3) (c4_pow hq 3)) (c4_pow hv 2)))
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) (c4_pow hβ 2)) (c4_pow hvs 2)))
      (c4_mul (c4_mul (c4_mul (c4_mul (c4_cmul (4 * τ) hq) hβ) hctye) hvy) hvs))
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) (c4_pow hctye 2)) (c4_pow hvy 2)))
      (c4_mul (c4_cmul (2 * τ) hq) hQ_ang))
      (c4_mul (c4_cmul C_ang hv) hDt)
  have hFy_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Fy_c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    dsimp only [Fy_c, varWaveFy4D, varWaveA4D, varWaveDtInt, varWaveQang4D]
    have hF1 := c4_add (c4_mul hayye hvy) (c4_mul haype hvp)
    have hG := c4_add (c4_pow hvt 2) (c4_mul (c4_cmul (τ ^ 2) (c4_pow hq 2)) (c4_pow hv 2))
    exact c4_sub (c4_sub (c4_add
      (c4_mul (c4_cmul 2 hF1) hA)
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hctye) hG))
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hctye) hQ_ang))
      (c4_cmul C_ang (c4_add (c4_mul hv hF1) (c4_mul (c4_mul hctye hv) hvt)))
  have hFp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Fp_c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    dsimp only [Fp_c, varWaveFp4D, varWaveA4D, varWaveDtInt]
    have hF2 := c4_add (c4_mul haype hvy) (c4_mul hwpe hvp)
    exact c4_sub (c4_mul (c4_cmul 2 hF2) hA) (c4_mul (c4_cmul C_ang hv) hF2)
  have hDFt_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => DFt_c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    dsimp only [DFt_c, varWaveDFt4D]
    have hDtt := c4_add (c4_add (c4_add (c4_add hvtt (c4_mul hβt hvs)) (c4_mul hβ hvts))
      (c4_mul hctyet hvy)) (c4_mul hctye hvty)
    have hQt := c4_add (c4_add (c4_add (c4_add (c4_add
      (c4_mul hayyet (c4_pow hvy 2))
      (c4_mul hayye (c4_mul (c4_cmul 2 hvy) hvty)))
      (c4_mul (c4_mul (c4_cmul 2 haypet) hvy) hvp))
      (c4_mul (c4_cmul 2 haype) (c4_add (c4_mul hvty hvp) (c4_mul hvy hvtp))))
      (c4_mul hwpet (c4_pow hvp 2)))
      (c4_mul hwpe (c4_mul (c4_cmul 2 hvp) hvtp))
    have hBs := c4_add (c4_add hDt (c4_mul hβ hvs)) (c4_mul hctye hvy)
    have hBst := c4_add (c4_add (c4_add (c4_add hDtt (c4_mul hβt hvs)) (c4_mul hβ hvts))
      (c4_mul hctyet hvy)) (c4_mul hctye hvty)
    have p1 := c4_add (c4_mul (c4_cmul (2 * τ) hqp) (c4_pow hDt 2))
      (c4_mul (c4_cmul (2 * τ) hq) (c4_mul (c4_cmul 2 hDt) hDtt))
    have p2 := c4_add (c4_mul (c4_add (c4_mul (c4_cmul (4 * τ) hqpp) hv)
      (c4_mul (c4_cmul (4 * τ) hqp) hvt)) hBs)
      (c4_mul (c4_mul (c4_cmul (4 * τ) hqp) hv) hBst)
    have p3 := c4_add (c4_mul (c4_cmul (2 * τ) hqppp) (c4_pow hv 2))
      (c4_mul (c4_cmul (2 * τ) hqpp) (c4_mul (c4_cmul 2 hv) hvt))
    have p4 := c4_add (c4_mul (c4_cmul (2 * τ ^ 3) (c4_mul (c4_cmul 3 (c4_pow hq 2)) hqp)) (c4_pow hv 2))
      (c4_mul (c4_cmul (2 * τ ^ 3) (c4_pow hq 3)) (c4_mul (c4_cmul 2 hv) hvt))
    have p5 := c4_add (c4_mul (c4_add (c4_mul (c4_cmul (2 * τ) hqp) (c4_pow hβ 2))
      (c4_mul (c4_cmul (2 * τ) hq) (c4_mul (c4_cmul 2 hβ) hβt))) (c4_pow hvs 2))
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) (c4_pow hβ 2)) (c4_mul (c4_cmul 2 hvs) hvts))
    have p6 := c4_add (c4_mul (c4_add (c4_mul (c4_add (c4_mul (c4_cmul (4 * τ) hqp) hβ)
      (c4_mul (c4_cmul (4 * τ) hq) hβt)) hctye)
      (c4_mul (c4_mul (c4_cmul (4 * τ) hq) hβ) hctyet)) (c4_mul hvy hvs))
      (c4_mul (c4_mul (c4_mul (c4_cmul (4 * τ) hq) hβ) hctye) (c4_add (c4_mul hvty hvs) (c4_mul hvy hvts)))
    have p7 := c4_add (c4_mul (c4_add (c4_mul (c4_cmul (2 * τ) hqp) (c4_pow hctye 2))
      (c4_mul (c4_cmul (2 * τ) hq) (c4_mul (c4_cmul 2 hctye) hctyet))) (c4_pow hvy 2))
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) (c4_pow hctye 2)) (c4_mul (c4_cmul 2 hvy) hvty))
    have p8 := c4_add (c4_mul (c4_cmul (2 * τ) hqp) hQ) (c4_mul (c4_cmul (2 * τ) hq) hQt)
    have p9 := c4_add (c4_mul (c4_cmul C_ang hvt) hDt) (c4_mul (c4_cmul C_ang hv) hDtt)
    exact c4_sub (c4_sub (c4_add (c4_add (c4_add (c4_add (c4_sub (c4_add p1 p2) p3) p4) p5) p6) p7) p8) p9
  have hDFy_raw : Continuous fun p : ℝ × ℝ × ℝ × ℝ => DFy_raw p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    dsimp only [DFy_raw, varWaveDFy4D]
    have hDty := c4_add (c4_add (c4_add (c4_add hvty (c4_mul hβy hvs)) (c4_mul hβ hvys))
      (c4_mul hctyey hvy)) (c4_mul hctye hvyy)
    have hAy := c4_add (c4_mul (c4_cmul (2 * τ) hq) hDty) (c4_mul (c4_cmul (2 * τ) hqp) hvy)
    have hF1 := c4_add (c4_mul hayye hvy) (c4_mul haype hvp)
    have hF1y := c4_add (c4_add (c4_add (c4_mul hayyey hvy) (c4_mul hayye hvyy))
      (c4_mul haypey hvp)) (c4_mul haype hvyp)
    have hQy := c4_add (c4_add (c4_add (c4_add (c4_add
      (c4_mul hayyey (c4_pow hvy 2))
      (c4_mul hayye (c4_mul (c4_cmul 2 hvy) hvyy)))
      (c4_mul (c4_mul (c4_cmul 2 haypey) hvy) hvp))
      (c4_mul (c4_cmul 2 haype) (c4_add (c4_mul hvyy hvp) (c4_mul hvy hvyp))))
      (c4_mul hwpey (c4_pow hvp 2)))
      (c4_mul hwpe (c4_mul (c4_cmul 2 hvp) hvyp))
    have hG := c4_add (c4_pow hvt 2) (c4_mul (c4_cmul (τ ^ 2) (c4_pow hq 2)) (c4_pow hv 2))
    have hGy := c4_add (c4_mul (c4_cmul 2 hvt) hvty)
      (c4_mul (c4_cmul (τ ^ 2) (c4_pow hq 2)) (c4_mul (c4_cmul 2 hv) hvy))
    exact c4_sub (c4_sub (c4_add
      (c4_add (c4_mul (c4_cmul 2 hF1y) hA) (c4_mul (c4_cmul 2 hF1) hAy))
      (c4_add (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hctyey) hG)
              (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hctye) hGy)))
      (c4_add (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hctyey) hQ)
              (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hctye) hQy)))
      (c4_cmul C_ang (c4_add (c4_add (c4_mul hvy hF1) (c4_mul hv hF1y))
        (c4_add (c4_mul (c4_add (c4_mul hctyey hv) (c4_mul hctye hvy)) hvt)
                (c4_mul (c4_mul hctye hv) hvty))))
  have hDFy_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => DFy_c p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    c4_mul c'_c hDFy_raw
  have hDFp_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => DFp_c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    dsimp only [DFp_c, varWaveDFp4D]
    have hDtp := c4_add (c4_add hvtp (c4_mul hβ hvps)) (c4_mul hctye hvyp)
    have hAp := c4_add (c4_mul (c4_cmul (2 * τ) hq) hDtp) (c4_mul (c4_cmul (2 * τ) hqp) hvp)
    have hF2 := c4_add (c4_mul haype hvy) (c4_mul hwpe hvp)
    have hF2p := c4_add (c4_mul haype hvyp) (c4_mul hwpe hvpp)
    exact c4_sub
      (c4_add (c4_mul (c4_cmul 2 hF2p) hA) (c4_mul (c4_cmul 2 hF2) hAp))
      (c4_add (c4_mul (c4_cmul C_ang hvp) hF2) (c4_mul (c4_cmul C_ang hv) hF2p))
  have hDFs_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => DFs_c p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    dsimp only [DFs_c, varWaveDFs4D]
    have hQs := c4_add (c4_add
      (c4_mul hayye (c4_mul (c4_cmul 2 hvy) hvys))
      (c4_mul (c4_cmul 2 haype) (c4_add (c4_mul hvys hvp) (c4_mul hvy hvps))))
      (c4_mul hwpe (c4_mul (c4_cmul 2 hvp) hvps))
    exact c4_sub (c4_sub
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hβ)
        (c4_add (c4_mul (c4_cmul 2 hvt) hvts)
          (c4_mul (c4_cmul (τ ^ 2) (c4_pow hq 2)) (c4_mul (c4_cmul 2 hv) hvs))))
      (c4_mul (c4_mul (c4_cmul (2 * τ) hq) hβ) hQs))
      (c4_add (c4_mul (c4_mul (c4_cmul C_ang hβ) hvs) hvt)
              (c4_mul (c4_mul (c4_cmul C_ang hβ) hv) hvts))
  have hDiv_raw : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      varWaveDiv4D S C_ang τ p.1 (clampBeltC2 ε p.2.1) p.2.2.1 p.2.2.2 :=
    c4_add (c4_add (c4_add hDFt_c hDFy_raw) hDFp_c) hDFs_c
  -- Vanishing of ψ-integral of DFs_c
  have hDFs_int_zero : ∀ t y φ : ℝ, intPsi4D DFs_c t y φ = 0 := by
    intro t y φ
    unfold intPsi4D
    have hc_s : Continuous (fun ψ => DFs_c t y φ ψ) :=
      hDFs_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    rw [integral_eq_sub_of_hasDerivAt
      (fun ψ _ => varWaveFs4D_hasDerivAt S C_ang τ t (hc_in y) φ ψ)
      (hc_s.intervalIntegrable _ _)]
    rcases S.per_s t (c y) (hc_in y) φ with ⟨pv, pvt, pvy, pvp, _⟩
    dsimp only [Fs_c, varWaveFs4D, varWaveQang4D]
    rw [pv, pvt, pvy, pvp, sub_self]
  -- Boundary vanishing of Ft_c at t = a and t = b
  have hFt_bdry : ∀ y φ : ℝ, intPsi4D Ft_c a y φ = 0 ∧ intPsi4D Ft_c b y φ = 0 := by
    intro y φ
    have hy_in := hc_in y
    have hs_pos : 0 < Real.sqrt (1 - (c y) ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hy_in.1, hy_in.2])
    have hpt_a : ∀ ψ : ℝ, Ft_c a y φ ψ = 0 := fun ψ => by
      rcases S.bdry_a (c y) φ ψ with ⟨va, vta, vyna, vpna, vsa⟩
      have vya : S.vy a (c y) φ ψ = 0 := by
        have h := S.vy_norm_eq a (c y) hy_in φ ψ
        rw [vyna] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hs_pos.ne'
      have vpa : S.vp a (c y) φ ψ = 0 := by
        rw [S.vp_norm_eq a (c y) hy_in φ ψ, vpna, mul_zero]
      dsimp only [Ft_c, varWaveFt4D, varWaveDtInt, varWaveQang4D]
      rw [va, vta, vya, vpa, vsa]; ring
    have hpt_b : ∀ ψ : ℝ, Ft_c b y φ ψ = 0 := fun ψ => by
      rcases S.bdry_b (c y) φ ψ with ⟨vb, vtb, vynb, vpnb, vsb⟩
      have vyb : S.vy b (c y) φ ψ = 0 := by
        have h := S.vy_norm_eq b (c y) hy_in φ ψ
        rw [vynb] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hs_pos.ne'
      have vpb : S.vp b (c y) φ ψ = 0 := by
        rw [S.vp_norm_eq b (c y) hy_in φ ψ, vpnb, mul_zero]
      dsimp only [Ft_c, varWaveFt4D, varWaveDtInt, varWaveQang4D]
      rw [vb, vtb, vyb, vpb, vsb]; ring
    exact ⟨by unfold intPsi4D; simp [hpt_a], by unfold intPsi4D; simp [hpt_b]⟩
  -- Periodicity of Fp_c in φ
  have hFp_per : ∀ t y : ℝ, intPsi4D Fp_c t y (2 * Real.pi) = intPsi4D Fp_c t y 0 := by
    intro t y
    unfold intPsi4D
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    rcases S.per_p t (c y) (hc_in y) ψ with ⟨pv, pvt, pvy, pvp, pvs⟩
    dsimp only [Fp_c, varWaveFp4D, varWaveA4D, varWaveDtInt]
    rw [pv, pvt, pvy, pvp, pvs]
  let y₁ : ℝ := -(1 - ε)
  let y₂ : ℝ := 1 - ε
  have hy12 : y₁ ≤ y₂ := by dsimp [y₁, y₂]; linarith
  have h3d := triple_integral_divergence_on_belt (a := a) (b := b) (y₁ := y₁) (y₂ := y₂)
    (continuous_intPsi4D hFt_c)
    (continuous_intPsi4D hFy_c)
    (continuous_intPsi4D hDFt_c)
    (continuous_intPsi4D hDFy_c)
    (continuous_intPsi4D hDFp_c)
    (hasDerivAt_intPsi4D_t hFt_c hDFt_c fun t y φ ψ =>
      varWaveFt4D_hasDerivAt S C_ang τ t (hc_in y) φ ψ)
    (hasDerivAt_intPsi4D_y hFy_c hDFy_c fun t y φ ψ => by
      have hd := (varWaveFy4D_hasDerivAt S C_ang τ t (hc_in y) φ ψ).comp y (hc_d y)
      simpa only [Function.comp_def, mul_comm] using hd)
    (hasDerivAt_intPsi4D_p hFp_c hDFp_c fun t y φ ψ =>
      varWaveFp4D_hasDerivAt S C_ang τ t (hc_in y) φ ψ)
    hFt_bdry hFp_per
  refine ⟨hDiv_raw, continuous_intPsi4D hFy_c, ?_⟩
  have hlhs_eq :
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        intPsi4D (varWaveDiv4D S C_ang τ) t y φ) =
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (intPsi4D DFt_c t y φ + intPsi4D DFy_c t y φ + intPsi4D DFp_c t y φ)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hy12] at hy
    have hcy := (hc_prop.2.2 y hy).1
    have hcdy := (hc_prop.2.2 y hy).2.1
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have i1 : IntervalIntegrable (fun ψ => DFt_c t y φ ψ) volume 0 (2 * Real.pi) :=
      (hDFt_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun ψ => DFy_c t y φ ψ) volume 0 (2 * Real.pi) :=
      (hDFy_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun ψ => DFp_c t y φ ψ) volume 0 (2 * Real.pi) :=
      (hDFp_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
    have i4 : IntervalIntegrable (fun ψ => DFs_c t y φ ψ) volume 0 (2 * Real.pi) :=
      (hDFs_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
    have hcongr : intPsi4D (varWaveDiv4D S C_ang τ) t y φ =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((DFt_c t y φ ψ + DFy_c t y φ ψ + DFp_c t y φ ψ) + DFs_c t y φ ψ) := by
      unfold intPsi4D
      refine intervalIntegral.integral_congr fun ψ _ => ?_
      dsimp only [varWaveDiv4D, DFt_c, DFy_c, DFp_c, DFs_c, c, c']
      rw [hcy, hcdy, one_mul]
    rw [hcongr, intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    have hz : (∫ ψ in (0 : ℝ)..(2 * Real.pi), DFs_c t y φ ψ) = 0 := hDFs_int_zero t y φ
    unfold intPsi4D; rw [hz, add_zero]
  have hy1_eq : clampBeltC2 ε y₁ = y₁ := (hc_prop.2.2 y₁ ⟨le_rfl, hy12⟩).1
  have hy2_eq : clampBeltC2 ε y₂ = y₂ := (hc_prop.2.2 y₂ ⟨hy12, le_rfl⟩).1
  have hrhs_eq :
      (∫ t in a..b,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D Fy_c t y₂ φ) -
         (∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D Fy_c t y₁ φ))) =
      (∫ t in a..b,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t y₂ φ) -
         (∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t y₁ φ))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h2 : intPsi4D Fy_c t y₂ = intPsi4D (varWaveFy4D S C_ang τ) t y₂ := by
      ext φ; unfold intPsi4D; dsimp only [Fy_c, c]; rw [hy2_eq]
    have h1 : intPsi4D Fy_c t y₁ = intPsi4D (varWaveFy4D S C_ang τ) t y₁ := by
      ext φ; unfold intPsi4D; dsimp only [Fy_c, c]; rw [hy1_eq]
    rw [h2, h1]
  rw [hlhs_eq, h3d, hrhs_eq]

private def varWaveGoal4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_pert τ t y φ ψ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) *
    (S.v t y φ ψ) ^ 2 +
  (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
  (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
  (C_pert + 1) * (S.vy_norm t y φ ψ) ^ 2 +
  (C_pert + 1) * (S.vp_norm t y φ ψ) ^ 2

private lemma continuous_varWaveGoal4D {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) (C_pert τ : ℝ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ => varWaveGoal4D S C_pert τ p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold varWaveGoal4D
  have hDt_c := continuous_collarVarWaveDt4D S
  have hem2t_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ => Real.exp (-2 * p.1) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  exact c4_add (c4_add (c4_add (c4_add
    (c4_cmul ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ))
      (c4_pow S.cont_v 2))
    (c4_cmul (τ ^ 2 / 4) (c4_pow hDt_c 2)))
    (c4_mul (c4_cmul ((τ / 4) * C.Ω_rot ^ 2) hem2t_c) (c4_pow S.cont_vs 2)))
    (c4_cmul (C_pert + 1) (c4_pow S.cont_vy_norm 2)))
    (c4_cmul (C_pert + 1) (c4_pow S.cont_vp_norm 2))

private lemma varWave_psi_wirtinger_amgm_4d {a b : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C) {C_pert τ : ℝ}
    (hCp : 0 ≤ C_pert)
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hτ_rot :
      ((2 * (64 * (C_pert + 1)) + 16 * C_pert + 4) +
       ((64 * (C_pert + 1)) ^ 2 + 16 * C_pert + 16)) * τ ^ 2 ≤
      (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ))
    {t y φ : ℝ} (ht : t ∈ Icc a b) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hφ : φ ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    intPsi4D (varWaveGoal4D S C_pert τ) t y φ ≤
      intPsi4D (varWaveEpt4D S C_pert τ) t y φ := by
  have hτ_pos : 0 < τ := by linarith only [hCp, hτ_lin]
  have hτ_ge1 : 1 ≤ τ := by linarith only [hCp, hτ_lin]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hDt_c := continuous_collarVarWaveDt4D S
  have hv_s : Continuous (fun ψ => S.v t y φ ψ) :=
    S.cont_v.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hvs_s : Continuous (fun ψ => S.vs t y φ ψ) :=
    S.cont_vs.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hwirt := wirtinger_poincare_zero_mean_two_pi hv_s hvs_s
    (fun ψ _ => S.deriv_v_s t y φ ψ) (S.zero_mean_s t ht y hy φ hφ)
  have hΩ_eff_ne : |C.Ω_rot| / (Real.sqrt 2 * Real.pi) ≠ 0 :=
    div_ne_zero (abs_pos.mpr C.hΩ).ne' (by positivity)
  have hamgm := singular_radial_am_gm_gain hτ_pos hΩ_eff_ne (Real.exp_pos t)
  have hΩ_eff_abs : |(|C.Ω_rot| / (Real.sqrt 2 * Real.pi))| = |C.Ω_rot| / (Real.sqrt 2 * Real.pi) :=
    abs_of_pos (div_pos (abs_pos.mpr C.hΩ) (by positivity))
  have hΩ_eff_sq : (|C.Ω_rot| / (Real.sqrt 2 * Real.pi)) ^ 2 = C.Ω_rot ^ 2 / (2 * Real.pi ^ 2) := by
    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs_m2 : (Real.exp t) ^ (-2 : ℝ) = Real.exp (-2 * t) := by
    rw [← Real.exp_mul]; ring_nf
  have hs_half : (Real.exp t) ^ (1 / 2 : ℝ) = Real.exp (t / 2) := by
    rw [← Real.exp_mul]; ring_nf
  rw [hΩ_eff_abs, hΩ_eff_sq, hs_m2, hs_half] at hamgm
  have hamgm_16 :
      (1 / 2 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) ≤
        (1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t) +
          (1 / 16 : ℝ) * τ ^ 3 * Real.exp (t / 2) := by
    unfold singularWaveCarlemanRotConst
    have hrew1 :
        (1 / 2 : ℝ) * ((5 / 8 : ℝ) * (4 : ℝ) ^ (-(4 / 5 : ℝ)) *
          (|C.Ω_rot| / (Real.sqrt 2 * Real.pi)) ^ (2 / 5 : ℝ)) * τ ^ (13 / 5 : ℝ) =
        (1 / 16 : ℝ) * ((5 * (4 : ℝ) ^ (-(4 / 5 : ℝ)) *
          (|C.Ω_rot| / (Real.sqrt 2 * Real.pi)) ^ (2 / 5 : ℝ)) * τ ^ (13 / 5 : ℝ)) := by ring
    have hrew2 :
        (1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t) +
          (1 / 16 : ℝ) * τ ^ 3 * Real.exp (t / 2) =
        (1 / 16 : ℝ) * ((C.Ω_rot ^ 2 / (2 * Real.pi ^ 2)) * τ * Real.exp (-2 * t) +
          τ ^ 3 * Real.exp (t / 2)) := by ring
    linarith only [hamgm, hrew1, hrew2]
  have hneg_v_le :
      (2 * C_ang + 16 * C_pert + 4) * τ ^ 2 + (C_ang ^ 2 + 16 * C_pert + 16) ≤
        (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) := by
    have h1 : (2 * C_ang + 16 * C_pert + 4) * τ ^ 2 + (C_ang ^ 2 + 16 * C_pert + 16) ≤
        ((2 * C_ang + 16 * C_pert + 4) + (C_ang ^ 2 + 16 * C_pert + 16)) * τ ^ 2 := by
      have hpos : 0 ≤ C_ang ^ 2 + 16 * C_pert + 16 := by positivity
      have hτ2 : 1 ≤ τ ^ 2 := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ τ * τ := mul_le_mul hτ_ge1 hτ_ge1 zero_le_one hτ_pos.le
          _ = τ ^ 2 := by ring
      have hm := mul_le_mul_of_nonneg_left hτ2 hpos
      linarith only [hm]
    dsimp [C_ang] at h1
    linarith only [h1, hτ_rot]
  let cv_E : ℝ := (1 / 16 : ℝ) * τ ^ 3 * Real.exp (t / 2) -
    ((2 * C_ang + 16 * C_pert + 4) * τ ^ 2 + (C_ang ^ 2 + 16 * C_pert + 16))
  have hv_coeff_le :
      (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) ≤
        (1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t) + cv_E := by
    dsimp [cv_E]; linarith only [hamgm_16, hneg_v_le]
  let tail : ℝ → ℝ := fun ψ =>
    (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
    (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
    (C_pert + 1) * (S.vy_norm t y φ ψ) ^ 2 +
    (C_pert + 1) * (S.vp_norm t y φ ψ) ^ 2
  have hDt_s : Continuous (fun ψ => collarVarWaveDt4D S t y φ ψ) :=
    hDt_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hvyn_s : Continuous (fun ψ => S.vy_norm t y φ ψ) :=
    S.cont_vy_norm.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hvpn_s : Continuous (fun ψ => S.vp_norm t y φ ψ) :=
    S.cont_vp_norm.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have htail_c : Continuous tail := by
    dsimp only [tail]
    exact ((((hDt_s.pow 2).const_mul _).add
      ((hvs_s.pow 2).const_mul _)).add
      ((hvyn_s.pow 2).const_mul _)).add
      ((hvpn_s.pow 2).const_mul _)
  have htail_int : IntervalIntegrable tail volume 0 (2 * Real.pi) := htail_c.intervalIntegrable _ _
  have hv2_int : IntervalIntegrable (fun ψ => (S.v t y φ ψ) ^ 2) volume 0 (2 * Real.pi) :=
    (hv_s.pow 2).intervalIntegrable _ _
  have hvs2_int : IntervalIntegrable (fun ψ => (S.vs t y φ ψ) ^ 2) volume 0 (2 * Real.pi) :=
    (hvs_s.pow 2).intervalIntegrable _ _
  have hG_sp : intPsi4D (varWaveGoal4D S C_pert τ) t y φ =
      ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.v t y φ ψ) ^ 2) +
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), tail ψ) := by
    unfold intPsi4D
    have hfn : (fun ψ => varWaveGoal4D S C_pert τ t y φ ψ) =
        fun ψ => ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ)) *
          (S.v t y φ ψ) ^ 2 + tail ψ := by ext ψ; dsimp [varWaveGoal4D, tail]; ring
    rw [hfn, intervalIntegral.integral_add (hv2_int.const_mul _) htail_int,
        intervalIntegral.integral_const_mul]
  let cvs_E : ℝ := (1 / 2 : ℝ) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t)
  have hE_sp : intPsi4D (varWaveEpt4D S C_pert τ) t y φ =
      cv_E * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.v t y φ ψ) ^ 2) +
      cvs_E * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.vs t y φ ψ) ^ 2) +
      (∫ ψ in (0 : ℝ)..(2 * Real.pi), tail ψ) := by
    unfold intPsi4D
    have hfn : (fun ψ => varWaveEpt4D S C_pert τ t y φ ψ) =
        fun ψ => (cv_E * (S.v t y φ ψ) ^ 2 + cvs_E * (S.vs t y φ ψ) ^ 2) + tail ψ := by
      ext ψ; dsimp [varWaveEpt4D, C_ang, cv_E, cvs_E, tail]
    rw [hfn, intervalIntegral.integral_add
          ((hv2_int.const_mul _).add (hvs2_int.const_mul _)) htail_int,
        intervalIntegral.integral_add (hv2_int.const_mul _) (hvs2_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hG_sp, hE_sp]
  have hv2_nn : 0 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.v t y φ ψ) ^ 2 :=
    intervalIntegral.integral_nonneg hpi_pos.le (fun _ _ => sq_nonneg _)
  have hvs2_nn : 0 ≤ ∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.vs t y φ ψ) ^ 2 :=
    intervalIntegral.integral_nonneg hpi_pos.le (fun _ _ => sq_nonneg _)
  have hwirt_scaled :
      ((1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t)) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.v t y φ ψ) ^ 2) ≤
      cvs_E * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.vs t y φ ψ) ^ 2) := by
    have hc_nn : 0 ≤ (1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t) := by positivity
    have hm := mul_le_mul_of_nonneg_left hwirt hc_nn
    have hident : ((1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t)) *
        (4 * Real.pi ^ 2 * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (S.vs t y φ ξ) ^ 2) =
        (1 / 4 : ℝ) * (cvs_E * ∫ ξ in (0 : ℝ)..(2 * Real.pi), (S.vs t y φ ξ) ^ 2) := by
      dsimp [cvs_E]; field_simp [Real.pi_ne_zero]; ring
    have hcvs_nn : 0 ≤ cvs_E := by dsimp [cvs_E]; positivity
    have h14 := mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 1) (mul_nonneg hcvs_nn hvs2_nn)
    rw [one_mul] at h14
    linarith only [hm, hident, h14]
  have hcomb := mul_le_mul_of_nonneg_right hv_coeff_le hv2_nn
  have hcomb_exp :
      ((1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t) + cv_E) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.v t y φ ψ) ^ 2) =
      ((1 / (32 * Real.pi ^ 2)) * τ * C.Ω_rot ^ 2 * Real.exp (-2 * t)) *
        (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.v t y φ ψ) ^ 2) +
      cv_E * (∫ ψ in (0 : ℝ)..(2 * Real.pi), (S.v t y φ ψ) ^ 2) := by ring
  linarith only [hwirt_scaled, hcomb, hcomb_exp]

private lemma varWave_meridian_flux_lb_4d {a b ε M_B : ℝ} {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C)
    (hab : a ≤ b) (hε0 : 0 < ε) (hε_half : ε < 1 / 2) {C_ang τ : ℝ}
    (hFy_c_int : Continuous fun p : ℝ × ℝ × ℝ =>
      intPsi4D (fun t y φ ψ => varWaveFy4D S C_ang τ t (clampBeltC2 ε y) φ ψ) p.1 p.2.1 p.2.2)
    (hBfy_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |varWaveBfy4D S C_ang τ t y φ ψ| ≤ M_B) :
    -(8 * Real.pi ^ 2 * (b - a) * M_B * Real.sqrt (2 * ε)) ≤
      ∫ t in a..b,
        ((∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t (1 - ε) φ) -
         (∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t (-(1 - ε)) φ)) := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let y₁ : ℝ := -(1 - ε)
  let y₂ : ℝ := 1 - ε
  have hy12 : y₁ ≤ y₂ := by dsimp [y₁, y₂]; linarith only [hε_half]
  have hbelt_Ioo : ∀ y ∈ Icc y₁ y₂, y ∈ Ioo (-1 : ℝ) 1 :=
    fun y hy => ⟨by dsimp [y₁] at hy; linarith only [hε0, hy.1],
                 by dsimp [y₂] at hy; linarith only [hε0, hy.2]⟩
  have hc_prop := clampBeltC2_properties hε0 hε_half
  have hFy3_ub : ∀ t ∈ Icc a b, ∀ y ∈ ({y₁, y₂} : Set ℝ), ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |intPsi4D (varWaveFy4D S C_ang τ) t y φ| ≤ 2 * Real.pi * M_B * Real.sqrt (2 * ε) := by
    intro t ht y hy_end φ hφ
    have hy_belt : y ∈ Icc y₁ y₂ := by
      rcases hy_end with rfl | rfl
      · exact ⟨le_rfl, hy12⟩
      · exact ⟨hy12, le_rfl⟩
    have hy_o := hbelt_Ioo y hy_belt
    have h1my2_le : 1 - y ^ 2 ≤ 2 * ε := by
      rcases hy_end with rfl | rfl <;> (dsimp [y₁, y₂]; nlinarith only [sq_nonneg ε])
    have h1my2_pos : 0 < 1 - y ^ 2 := by nlinarith only [hy_o.1, hy_o.2]
    have hpt_fy : ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |varWaveFy4D S C_ang τ t y φ ψ| ≤ M_B * Real.sqrt (2 * ε) := fun ψ hψ => by
      rw [varWaveFy4D_eq_sqrt_mul_Bfy4D S C_ang τ t hy_o φ ψ, abs_mul,
          abs_of_pos (Real.sqrt_pos.mpr h1my2_pos)]
      calc Real.sqrt (1 - y ^ 2) * |varWaveBfy4D S C_ang τ t y φ ψ|
          ≤ Real.sqrt (2 * ε) * M_B :=
            mul_le_mul (Real.sqrt_le_sqrt h1my2_le)
              (hBfy_ub t ht y ⟨hy_o.1.le, hy_o.2.le⟩ φ hφ ψ hψ) (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = M_B * Real.sqrt (2 * ε) := mul_comm _ _
    unfold intPsi4D
    have hi_fy : IntervalIntegrable (fun ψ => varWaveFy4D S C_ang τ t y φ ψ) volume 0 (2 * Real.pi) := by
      have hb : (fun ψ => varWaveFy4D S C_ang τ t y φ ψ) =
          fun ψ => Real.sqrt (1 - y ^ 2) * varWaveBfy4D S C_ang τ t y φ ψ := by
        ext ψ; exact varWaveFy4D_eq_sqrt_mul_Bfy4D S C_ang τ t hy_o φ ψ
      rw [hb]
      exact (continuous_const.mul ((continuous_varWaveBfy4D S C_ang τ).comp
        (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id))))).intervalIntegrable _ _
    have habs_int :
        |∫ ψ in (0 : ℝ)..(2 * Real.pi), varWaveFy4D S C_ang τ t y φ ψ| ≤
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), |varWaveFy4D S C_ang τ t y φ ψ| :=
      intervalIntegral.abs_integral_le_integral_abs hpi_pos.le
    have hconst : 2 * Real.pi * M_B * Real.sqrt (2 * ε) =
        ∫ _ψ in (0 : ℝ)..(2 * Real.pi), (M_B * Real.sqrt (2 * ε)) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    refine le_trans habs_int ?_
    rw [hconst]
    exact integral_mono_on hpi_pos.le hi_fy.abs intervalIntegrable_const fun ψ hψ => hpt_fy ψ hψ
  have hy1_eq : clampBeltC2 ε y₁ = y₁ := (hc_prop.2.2 y₁ ⟨le_rfl, hy12⟩).1
  have hy2_eq : clampBeltC2 ε y₂ = y₂ := (hc_prop.2.2 y₂ ⟨hy12, le_rfl⟩).1
  have hc_fy2 : Continuous (fun t => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      intPsi4D (varWaveFy4D S C_ang τ) t y₂ φ) := by
    have hc := continuous_parametric_slice_y hFy_c_int y₂
    simpa only [intPsi4D, hy2_eq] using hc
  have hc_fy1 : Continuous (fun t => ∫ φ in (0 : ℝ)..(2 * Real.pi),
      intPsi4D (varWaveFy4D S C_ang τ) t y₁ φ) := by
    have hc := continuous_parametric_slice_y hFy_c_int y₁
    simpa only [intPsi4D, hy1_eq] using hc
  have hconst :
      -(8 * Real.pi ^ 2 * (b - a) * M_B * Real.sqrt (2 * ε)) =
        ∫ _t in a..b, (-(8 * Real.pi ^ 2 * M_B * Real.sqrt (2 * ε))) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst]
  apply integral_mono_on hab intervalIntegrable_const
    ((hc_fy2.intervalIntegrable a b).sub (hc_fy1.intervalIntegrable a b))
  intro t ht
  have hc_p2 : Continuous (fun φ => intPsi4D (varWaveFy4D S C_ang τ) t y₂ φ) := by
    have hc := continuous_slice_ty hFy_c_int t y₂
    simpa only [intPsi4D, hy2_eq] using hc
  have hc_p1 : Continuous (fun φ => intPsi4D (varWaveFy4D S C_ang τ) t y₁ φ) := by
    have hc := continuous_slice_ty hFy_c_int t y₁
    simpa only [intPsi4D, hy1_eq] using hc
  have hφ2 :
      -(4 * Real.pi ^ 2 * M_B * Real.sqrt (2 * ε)) ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t y₂ φ := by
    have hc : -(4 * Real.pi ^ 2 * M_B * Real.sqrt (2 * ε)) =
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), (-(2 * Real.pi * M_B * Real.sqrt (2 * ε))) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [hc]
    exact integral_mono_on hpi_pos.le intervalIntegrable_const (hc_p2.intervalIntegrable _ _)
      fun φ hφ => neg_le_of_abs_le (hFy3_ub t ht y₂ (Or.inr rfl) φ hφ)
  have hφ1 :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), intPsi4D (varWaveFy4D S C_ang τ) t y₁ φ) ≤
        4 * Real.pi ^ 2 * M_B * Real.sqrt (2 * ε) := by
    have hc : 4 * Real.pi ^ 2 * M_B * Real.sqrt (2 * ε) =
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi * M_B * Real.sqrt (2 * ε)) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    rw [hc]
    exact integral_mono_on hpi_pos.le (hc_p1.intervalIntegrable _ _) intervalIntegrable_const
      fun φ hφ => le_of_abs_le (hFy3_ub t ht y₁ (Or.inl rfl) φ hφ)
  linarith only [hφ1, hφ2]

private lemma belt3_mono_sub_4d {a b y₁ y₂ : ℝ}
    (hab : a ≤ b) (hy12 : y₁ ≤ y₂)
    {G L2 D D0 : ℝ → ℝ → ℝ → ℝ}
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2)
    (hL2 : Continuous fun p : ℝ × ℝ × ℝ => L2 p.1 p.2.1 p.2.2)
    (hD : Continuous fun p : ℝ × ℝ × ℝ => D p.1 p.2.1 p.2.2)
    (hpt : ∀ t ∈ Icc a b, ∀ y ∈ Icc y₁ y₂, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      G t y φ ≤ 4 * L2 t y φ - D t y φ)
    (hD_eq : ∀ t, ∀ y ∈ Icc y₁ y₂, ∀ φ, D t y φ = D0 t y φ) :
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) ≤
    4 * (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) -
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D0 t y φ) := by
  have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let R : ℝ → ℝ → ℝ → ℝ := fun t y φ => 4 * L2 t y φ - D t y φ
  have hR : Continuous fun p : ℝ × ℝ × ℝ => R p.1 p.2.1 p.2.2 :=
    ((continuous_const : Continuous fun _ : ℝ × ℝ × ℝ => (4 : ℝ)).mul hL2).sub hD
  have hG_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => G p.1 p.2) :=
    hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hR_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => R p.1 p.2) :=
    hR.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hL2_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => L2 p.1 p.2) :=
    hL2.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hD_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => D p.1 p.2) :=
    hD.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hG_p : Continuous (Function.uncurry fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hG_pair 0 (2 * Real.pi)
  have hR_p : Continuous (Function.uncurry fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hR_pair 0 (2 * Real.pi)
  have hL2_p : Continuous (Function.uncurry fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hL2_pair 0 (2 * Real.pi)
  have hD_p : Continuous (Function.uncurry fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hD_pair 0 (2 * Real.pi)
  have hG_t : Continuous (fun t => ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hG_p y₁ y₂
  have hR_t : Continuous (fun t => ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hR_p y₁ y₂
  have hL2_t : Continuous (fun t => ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hL2_p y₁ y₂
  have hD_t : Continuous (fun t => ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) :=
    continuous_parametric_intervalIntegral_of_continuous' hD_p y₁ y₂
  have hmono :
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) ≤
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) := by
    apply integral_mono_on hab (hG_t.intervalIntegrable _ _) (hR_t.intervalIntegrable _ _)
    intro t ht
    have c1 : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), G t y φ) :=
      hG_p.comp (continuous_const.prodMk continuous_id)
    have c2 : Continuous (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) :=
      hR_p.comp (continuous_const.prodMk continuous_id)
    apply integral_mono_on hy12 (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)
    intro y hy
    apply integral_mono_on hpi_le
      ((continuous_slice_ty hG t y).intervalIntegrable _ _)
      ((continuous_slice_ty hR t y).intervalIntegrable _ _)
    intro φ hφ
    exact hpt t ht y hy φ hφ
  have hsp :
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) =
      4 * (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) -
      (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D0 t y φ) := by
    have hs1 : ∀ t y : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) =
        4 * (∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) -
        (∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) := fun t y => by
      have iL : IntervalIntegrable (fun φ => L2 t y φ) volume 0 (2 * Real.pi) :=
        (continuous_slice_ty hL2 t y).intervalIntegrable 0 (2 * Real.pi)
      have iD : IntervalIntegrable (fun φ => D t y φ) volume 0 (2 * Real.pi) :=
        (continuous_slice_ty hD t y).intervalIntegrable 0 (2 * Real.pi)
      dsimp only [R]
      rw [intervalIntegral.integral_sub (iL.const_mul 4) iD, intervalIntegral.integral_const_mul]
    have hs2 : ∀ t : ℝ,
        (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) =
        4 * (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) -
        (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) := fun t => by
      have hcongr : (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) =
          ∫ y in y₁..y₂, (4 * (∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) -
            (∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ)) :=
        intervalIntegral.integral_congr fun y _ => hs1 t y
      rw [hcongr]
      have iL : IntervalIntegrable (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) volume y₁ y₂ :=
        (hL2_p.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have iD : IntervalIntegrable (fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) volume y₁ y₂ :=
        (hD_p.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (iL.const_mul 4) iD, intervalIntegral.integral_const_mul]
    have hcongr_t :
        (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), R t y φ) =
        ∫ t in a..b, (4 * (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) -
          (∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ)) :=
      intervalIntegral.integral_congr fun t _ => hs2 t
    rw [hcongr_t,
        intervalIntegral.integral_sub ((hL2_t.intervalIntegrable a b).const_mul 4) (hD_t.intervalIntegrable a b),
        intervalIntegral.integral_const_mul]
    have hD_congr :
        (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D t y φ) =
        (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), D0 t y φ) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hy12] at hy
      exact intervalIntegral.integral_congr fun φ _ => hD_eq t y hy φ
    rw [hD_congr]
  rw [← hsp]
  exact hmono

private lemma belt3_nonneg_le_full_4d {a b y₁ y₂ : ℝ}
    (hab : a ≤ b) (hm1_y1 : -1 ≤ y₁) (hy2_1 : y₂ ≤ 1)
    {L2 : ℝ → ℝ → ℝ → ℝ}
    (hL2 : Continuous fun p : ℝ × ℝ × ℝ => L2 p.1 p.2.1 p.2.2)
    (hnn : ∀ t y φ, 0 ≤ L2 t y φ) :
    (∫ t in a..b, ∫ y in y₁..y₂, ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ) ≤
      ∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ := by
  have hpi_le : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hL2_pair : Continuous (Function.uncurry fun p : ℝ × ℝ => L2 p.1 p.2) :=
    hL2.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  let FL : ℝ → ℝ → ℝ := fun t y => ∫ φ in (0 : ℝ)..(2 * Real.pi), L2 t y φ
  have hFL_c : Continuous (Function.uncurry FL) :=
    continuous_parametric_intervalIntegral_of_continuous' hL2_pair 0 (2 * Real.pi)
  have hFL_nn : ∀ t y : ℝ, 0 ≤ FL t y := fun t y =>
    intervalIntegral.integral_nonneg hpi_le fun φ _ => hnn t y φ
  have hL2_t_belt : Continuous (fun t => ∫ y in y₁..y₂, FL t y) :=
    continuous_parametric_intervalIntegral_of_continuous' hFL_c y₁ y₂
  have hL2_t_full : Continuous (fun t => ∫ y in (-1 : ℝ)..1, FL t y) :=
    continuous_parametric_intervalIntegral_of_continuous' hFL_c (-1) 1
  apply integral_mono_on hab (hL2_t_belt.intervalIntegrable _ _) (hL2_t_full.intervalIntegrable _ _)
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

private lemma carleman_belt_combine_pure
    {I_full_G I_belt_G I_belt_L I_full_L I_flux c_G0 c_G c_B M_tot s : ℝ}
    (h_full_G : I_full_G ≤ I_belt_G + c_G0)
    (hcG : c_G0 ≤ c_G)
    (h_belt : I_belt_G ≤ 4 * I_belt_L - I_flux)
    (h_flux : -c_B ≤ I_flux)
    (h_L : I_belt_L ≤ I_full_L)
    (h_tot : M_tot * s = c_G + c_B) :
    I_full_G ≤ 4 * I_full_L + M_tot * s := by
  linarith only [h_full_G, hcG, h_belt, h_flux, h_L, h_tot]

/-- **Pole-Free 4D Variable-Coefficient (`(t, y, φ, ψ)`) Singular Wave Carleman Theorem (`0 sorry`)**:
Proves the global `[a, b] × [-1, 1] × [0, 2π] × [0, 2π]` singular radial Carleman inequality for
any pole-free co-rotating sphere-phase profile `S : C2VarCoeffSpherePhaseWaveProfile4D a b C`
associated to an `S¹`-averaged axisymmetric boosted Gaussian null metric `ḡ = Π_Z g` with `O(e^t)`
variable second-order coefficients and co-rotating phase `ψ = -Ω_rot v` (zero-mean and `2π`-periodic
in `ψ` at every point of `S²`, including both poles `y = ±1`), with uniform `(C_pert + 1)`
spherical-gradient coercivity as `t → -∞`. -/
theorem weighted_two_sided_varcoeff_sphere_phase_carleman_4d {a b : ℝ}
    {C : VarCoeffSphereWaveCoeffs b}
    (S : C2VarCoeffSpherePhaseWaveProfile4D a b C)
    {L_op R_1 : ℝ → ℝ → ℝ → ℝ → ℝ}
    {C_pert τ : ℝ}
    (hab : a ≤ b) (hb0 : b ≤ 0) (hCp : 0 ≤ C_pert)
    (hLop_cont : Continuous fun p : ℝ × ℝ × ℝ × ℝ => L_op p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hb_kv : Real.exp (b / 2) ≤ 1 / (1024 * C.K_var ^ 3))
    (hb_om : Real.exp (b / 2) ≤ |C.Ω_rot| / (1024 * (1 + |C.Ω_rot|) * (C.K₀ + C.K_var ^ 2)))
    (hτ_lin : 64 * (64 * (C_pert + 1)) + 256 ≤ τ)
    (hτ_rot :
      ((2 * (64 * (C_pert + 1)) + 16 * C_pert + 4) +
       ((64 * (C_pert + 1)) ^ 2 + 16 * C_pert + 16)) * τ ^ 2 ≤
      (1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ))
    (h_op_le : ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |conjugatedVarSpherePhaseWaveOp4D S τ t y φ ψ| ≤
          |L_op t y φ ψ| + |R_1 t y φ ψ|)
    (h_R1_le : ∀ t ∈ Icc a b, ∀ y ∈ Ioo (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        (R_1 t y φ ψ) ^ 2 ≤ C_pert *
          ((collarVarWaveDt4D S t y φ ψ + τ * carlemanWeightQ t * S.v t y φ ψ) ^ 2 +
           C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
           (S.vy_norm t y φ ψ) ^ 2 +
           (S.vp_norm t y φ ψ) ^ 2 +
           (S.v t y φ ψ) ^ 2)) :
    (∫ t in a..b, ∫ y in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) *
          (S.v t y φ ψ) ^ 2 +
         (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
         (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
         (C_pert + 1) * (S.vy_norm t y φ ψ) ^ 2 +
         (C_pert + 1) * (S.vp_norm t y φ ψ) ^ 2)) ≤
    4 * ∫ t in a..b, ∫ y in (-1 : ℝ)..1,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (L_op t y φ ψ) ^ 2 := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let C_ang : ℝ := 64 * (C_pert + 1)
  have hG4_c := continuous_varWaveGoal4D S C_pert τ
  have hE4_c := continuous_varWaveEpt4D S C_pert τ
  have hBfy_abs_c : Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      |varWaveBfy4D S C_ang τ p.1 p.2.1 p.2.2.1 p.2.2.2| :=
    (continuous_varWaveBfy4D S C_ang τ).abs
  let K4 : Set (ℝ × ℝ × ℝ × ℝ) :=
    Icc a b ×ˢ (Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))
  have hK4_comp : IsCompact K4 :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hK4_ne : K4.Nonempty :=
    ⟨(a, (-1, (0, 0))), ⟨le_rfl, hab⟩, ⟨le_rfl, by norm_num⟩,
     ⟨le_rfl, hpi_pos.le⟩, ⟨le_rfl, hpi_pos.le⟩⟩
  obtain ⟨p_G, _, hMG_max⟩ := hK4_comp.exists_isMaxOn hK4_ne hG4_c.continuousOn
  obtain ⟨p_B, _, hMB_max⟩ := hK4_comp.exists_isMaxOn hK4_ne hBfy_abs_c.continuousOn
  let M_G : ℝ := max 0 (varWaveGoal4D S C_pert τ p_G.1 p_G.2.1 p_G.2.2.1 p_G.2.2.2)
  let M_B : ℝ := max 0 |varWaveBfy4D S C_ang τ p_B.1 p_B.2.1 p_B.2.2.1 p_B.2.2.2|
  have hMG_nn : 0 ≤ M_G := le_max_left _ _
  have hMB_nn : 0 ≤ M_B := le_max_left _ _
  have hG4_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        varWaveGoal4D S C_pert τ t y φ ψ ≤ M_G := fun t ht y hy φ hφ ψ hψ =>
    le_trans (@hMG_max (t, y, φ, ψ) ⟨ht, hy, hφ, hψ⟩) (le_max_right _ _)
  have hBfy_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1,
      ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ ψ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |varWaveBfy4D S C_ang τ t y φ ψ| ≤ M_B := fun t ht y hy φ hφ ψ hψ =>
    le_trans (@hMB_max (t, y, φ, ψ) ⟨ht, hy, hφ, hψ⟩) (le_max_right _ _)
  let M_tot : ℝ := 8 * Real.pi ^ 2 * (b - a) * (M_G + M_B)
  have hMtot_nn : 0 ≤ M_tot :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) (add_nonneg hMG_nn hMB_nn)
  have hlhs_fold :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          ((1 / 4 : ℝ) * singularWaveCarlemanRotConst C.Ω_rot * τ ^ (13 / 5 : ℝ) *
            (S.v t y φ ψ) ^ 2 +
           (τ ^ 2 / 4) * (collarVarWaveDt4D S t y φ ψ) ^ 2 +
           (τ / 4) * C.Ω_rot ^ 2 * Real.exp (-2 * t) * (S.vs t y φ ψ) ^ 2 +
           (C_pert + 1) * (S.vy_norm t y φ ψ) ^ 2 +
           (C_pert + 1) * (S.vp_norm t y φ ψ) ^ 2)) =
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        intPsi4D (varWaveGoal4D S C_pert τ) t y φ) :=
    intervalIntegral.integral_congr fun _ _ =>
      intervalIntegral.integral_congr fun _ _ =>
        intervalIntegral.integral_congr fun _ _ => rfl
  have hrhs_fold :
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ ψ in (0 : ℝ)..(2 * Real.pi), (L_op t y φ ψ) ^ 2) =
      (∫ t in a..b, ∫ y in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        intPsi4D (fun t y φ ψ => (L_op t y φ ψ) ^ 2) t y φ) :=
    intervalIntegral.integral_congr fun _ _ =>
      intervalIntegral.integral_congr fun _ _ =>
        intervalIntegral.integral_congr fun _ _ => rfl
  rw [hlhs_fold, hrhs_fold]
  apply le_of_le_add_mul_sqrt_two_eps hMtot_nn
  intro ε hε
  rcases hε with ⟨hε0, hε_half⟩
  have hy12 : -(1 - ε) ≤ 1 - ε := by linarith only [hε_half]
  have hm1_y1 : -1 ≤ -(1 - ε) := by linarith only [hε0]
  have hy2_1 : 1 - ε ≤ 1 := by linarith only [hε0]
  have hbelt_Ioo : ∀ y ∈ Icc (-(1 - ε)) (1 - ε), y ∈ Ioo (-1 : ℝ) 1 :=
    fun y hy => ⟨by linarith only [hε0, hy.1], by linarith only [hε0, hy.2]⟩
  rcases varWave_clamped_flux_on_belt S hε0 hε_half C_ang τ with ⟨hDiv_raw4_c, hFy_c_int, hFlux_eq⟩
  have hDiv_c_int : Continuous fun p : ℝ × ℝ × ℝ =>
      intPsi4D (fun t y φ ψ => varWaveDiv4D S C_ang τ t (clampBeltC2 ε y) φ ψ) p.1 p.2.1 p.2.2 :=
    continuous_intPsi4D hDiv_raw4_c
  have hc_prop := clampBeltC2_properties hε0 hε_half
  have hL2_3_c : Continuous fun p : ℝ × ℝ × ℝ =>
      intPsi4D (fun t y φ ψ => (L_op t y φ ψ) ^ 2) p.1 p.2.1 p.2.2 :=
    continuous_intPsi4D (hLop_cont.pow 2)
  have hG3_c : Continuous fun p : ℝ × ℝ × ℝ =>
      intPsi4D (varWaveGoal4D S C_pert τ) p.1 p.2.1 p.2.2 :=
    continuous_intPsi4D hG4_c
  have h_pt3_belt : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-(1 - ε)) (1 - ε), ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      intPsi4D (varWaveGoal4D S C_pert τ) t y φ ≤
        4 * intPsi4D (fun t y φ ψ => (L_op t y φ ψ) ^ 2) t y φ -
          intPsi4D (fun t y φ ψ => varWaveDiv4D S C_ang τ t (clampBeltC2 ε y) φ ψ) t y φ := by
    intro t ht y hy φ hφ
    have hy_o := hbelt_Ioo y hy
    have hcy := (hc_prop.2.2 y hy).1
    refine le_trans (varWave_psi_wirtinger_amgm_4d S hCp hτ_lin hτ_rot ht ⟨hy_o.1.le, hy_o.2.le⟩ hφ) ?_
    have hDiv_eq :
        intPsi4D (fun t y φ ψ => varWaveDiv4D S C_ang τ t (clampBeltC2 ε y) φ ψ) t y φ =
          intPsi4D (varWaveDiv4D S C_ang τ) t y φ := by
      dsimp only [intPsi4D]; rw [hcy]
    rw [hDiv_eq]
    have iE : IntervalIntegrable (fun ψ => varWaveEpt4D S C_pert τ t y φ ψ) volume 0 (2 * Real.pi) :=
      (hE4_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
    have iL : IntervalIntegrable (fun ψ => (L_op t y φ ψ) ^ 2) volume 0 (2 * Real.pi) :=
      ((hLop_cont.pow 2).comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
    have iD : IntervalIntegrable (fun ψ => varWaveDiv4D S C_ang τ t y φ ψ) volume 0 (2 * Real.pi) := by
      have hi : IntervalIntegrable
          (fun ψ => varWaveDiv4D S C_ang τ t (clampBeltC2 ε y) φ ψ) volume 0 (2 * Real.pi) :=
        (hDiv_raw4_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      rwa [hcy] at hi
    rw [show 4 * intPsi4D (fun t y φ ψ => (L_op t y φ ψ) ^ 2) t y φ -
            intPsi4D (varWaveDiv4D S C_ang τ) t y φ =
          ∫ ψ in (0 : ℝ)..(2 * Real.pi), (4 * (L_op t y φ ψ) ^ 2 - varWaveDiv4D S C_ang τ t y φ ψ) by
        unfold intPsi4D
        rw [intervalIntegral.integral_sub (iL.const_mul 4) iD, intervalIntegral.integral_const_mul]]
    exact integral_mono_on hpi_pos.le iE ((iL.const_mul 4).sub iD) fun ψ hψ =>
      varcoeff_wave_pointwise_carleman_lower_bound_4d S hb0 hCp hb_kv hb_om hτ_lin ht hy_o
        (h_op_le t ht y hy_o φ hφ ψ hψ) (h_R1_le t ht y hy_o φ hφ ψ hψ)
  have h_belt_mono := belt3_mono_sub_4d (D0 := intPsi4D (varWaveDiv4D S C_ang τ))
    hab hy12 hG3_c hL2_3_c hDiv_c_int h_pt3_belt
    (fun t y hy φ => by dsimp only [intPsi4D]; rw [(hc_prop.2.2 y hy).1])
  rw [hFlux_eq] at h_belt_mono
  have hFy_int_lb := varWave_meridian_flux_lb_4d S hab hε0 hε_half hFy_c_int hBfy_ub
  have hLop_belt_le := belt3_nonneg_le_full_4d hab hm1_y1 hy2_1 hL2_3_c
    (fun t y φ => intervalIntegral.integral_nonneg hpi_pos.le fun ψ _ => sq_nonneg _)
  have hG3_ub : ∀ t ∈ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ Icc (0 : ℝ) (2 * Real.pi),
      intPsi4D (varWaveGoal4D S C_pert τ) t y φ ≤ 2 * Real.pi * M_G := by
    intro t ht y hy φ hφ
    unfold intPsi4D
    have hc : 2 * Real.pi * M_G = ∫ _ψ in (0 : ℝ)..(2 * Real.pi), M_G := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hc]
    have hi : IntervalIntegrable (fun ψ => varWaveGoal4D S C_pert τ t y φ ψ) volume 0 (2 * Real.pi) :=
      (hG4_c.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
    exact integral_mono_on hpi_pos.le hi intervalIntegrable_const fun ψ hψ =>
      hG4_ub t ht y hy φ hφ ψ hψ
  have hG3_full_le := full_triple_integral_le_belt_add_caps hab hε0 hε_half hG3_c hG3_ub
  have hε_le_sqrt : ε ≤ Real.sqrt (2 * ε) := by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε0.le).symm
      _ ≤ Real.sqrt (2 * ε) := Real.sqrt_le_sqrt (by
        have h1 : ε * ε ≤ 2 * ε := mul_le_mul_of_nonneg_right (by linarith only [hε_half]) hε0.le
        have h2 : ε ^ 2 = ε * ε := sq ε
        linarith only [h1, h2])
  have hMG_eps :
      4 * Real.pi * (b - a) * (2 * Real.pi * M_G) * ε ≤
        8 * Real.pi ^ 2 * (b - a) * M_G * Real.sqrt (2 * ε) := by
    have hrw : 4 * Real.pi * (b - a) * (2 * Real.pi * M_G) = 8 * Real.pi ^ 2 * (b - a) * M_G := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_left hε_le_sqrt
      (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) hMG_nn)
  have hMtot_expand :
      M_tot * Real.sqrt (2 * ε) =
        8 * Real.pi ^ 2 * (b - a) * M_G * Real.sqrt (2 * ε) +
        8 * Real.pi ^ 2 * (b - a) * M_B * Real.sqrt (2 * ε) := by
    dsimp [M_tot]; ring
  exact carleman_belt_combine_pure hG3_full_le hMG_eps h_belt_mono hFy_int_lb hLop_belt_le hMtot_expand

end TruthMines.RotatingDegenerateHawkingRigidity
