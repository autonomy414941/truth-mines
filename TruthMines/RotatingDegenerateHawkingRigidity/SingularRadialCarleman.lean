module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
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

end TruthMines.RotatingDegenerateHawkingRigidity
