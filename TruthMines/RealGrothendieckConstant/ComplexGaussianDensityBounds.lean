import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TruthMines.RealGrothendieckConstant.CircleParsevalAndChainRule

/-!
# Complex Gaussian Pair-Density Analytic Continuation and Outer-Arc Partial Derivative Bounds

This module proves the outer-arc complex Gaussian pair-density representation and `L¹` derivative
majorants for `complexMehlerPartial Φ p s a b` on the open unit bidisk
`Metric.ball (0 : ℂ) 1 × Metric.ball (0 : ℂ) 1`, together with multi-panel first-quadrant `L²`
integration and near-boundary radial-limit odd-tail transfer:

1. **Multi-Panel First-Quadrant `L²` Integration and Near-Unit Radial Tail Bound**
   (`integral_Icc_norm_sq_le_panels`, `odd_tail_le_of_near_one_radial_fourth_deriv_bound`):
   Splits `∫ θ in [0, π / 2], ‖F θ‖^2` across `K` adjacent panels `[θ_i, θ_{i+1}]` and upgrades
   the radial limit `r → 1⁻` so uniform bounds need only hold for `r ∈ (r₀, 1)` near `1`.

2. **1D Complex Gaussian Density on the Right Half-Plane**
   (`complexGaussian1D`, `complexGaussian1DDeriv`, `hasDerivAt_complexGaussian1DDeriv`,
   `integral_norm_complexGaussian1DDeriv_le`):
   Defines `g(ζ, u) = (√(2π))⁻¹ exp(-(1/2) log ζ - u² / (2ζ))` for `0 < ζ.re`, proves its exact
   `k`-th complex derivative recurrence, and establishes the closed-form `L¹(ℝ)` bound
   `∫ u, ‖∂_ζ^k g(ζ, u)‖ du ≤ ((2k - 1)!! / 2^k) * √(‖ζ‖ / ζ.re) * (‖ζ‖⁻¹ + (ζ.re)⁻¹)^k`.

3. **Rotated 2D Complex Pair Density and Analytic Continuation of `complexMehlerPartial`**
   (`complexPairDensityDeriv`, `pairDensityMajorant`, `auxDensityMajorant`,
   `complexMehlerPartial_eq_complexDensityIntegral`,
   `norm_complexMehlerPartial_le_densityMajorant`):
   Factors `bivarStdGaussian r` (`|r| < 1`) into independent rotated Gaussians of variances
   `1 + r` and `1 - r`, analytically continues `complexMehlerPartial Φ 0 0 a b` across
   `Metric.ball 0 1 × Metric.ball 0 1`, differentiates `p` times in `a` and `s` times in `b`,
   and proves `‖complexMehlerPartial Φ p s a b‖ ≤ (π / 2) * D_p(a) * D_s^{[mAux]}(b)`
   independently of `Φ`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Polynomial Filter Topology
open scoped ENNReal NNReal Real

noncomputable section

/-! ## Multi-Panel First-Quadrant `L²` Integration and Near-Boundary Radial Tail Bound -/

private lemma intervalIntegral_norm_sq_le_panels_aux {F : ℝ → ℂ} (hcont : Continuous F) :
    ∀ (K : ℕ) (θ : Fin (K + 1) → ℝ) (B : Fin K → ℝ),
      (∀ i : Fin K, θ i.castSucc ≤ θ i.succ) →
      (∀ i : Fin K, ∀ t ∈ Set.Icc (θ i.castSucc) (θ i.succ), ‖F t‖ ≤ B i) →
      (∫ t in (θ 0)..(θ (Fin.last K)), ‖F t‖ ^ 2) ≤
        ∑ i : Fin K, (θ i.succ - θ i.castSucc) * (B i) ^ 2
  | 0, θ, _, _, _ => by
      have h0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [h0, intervalIntegral.integral_same]
      simp
  | K + 1, θ, B, hmono, hB => by
      let g : ℝ → ℝ := fun t => ‖F t‖ ^ 2
      have hg : Continuous g := by dsimp [g]; fun_prop
      let θ' : Fin (K + 1) → ℝ := fun i => θ i.castSucc
      let B' : Fin K → ℝ := fun i => B i.castSucc
      have h0_eq : θ' 0 = θ 0 := rfl
      have hlast_eq : θ' (Fin.last K) = θ (Fin.last K).castSucc := rfl
      have ih := intervalIntegral_norm_sq_le_panels_aux hcont K θ' B'
        (fun i => hmono i.castSucc)
        (fun i t ht => hB i.castSucc t ht)
      rw [h0_eq, hlast_eq] at ih
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable (θ 0) (θ (Fin.last K).castSucc))
        (hg.intervalIntegrable (θ (Fin.last K).castSucc) (θ (Fin.last (K + 1))))]
      have hsucc_last : (Fin.last K).succ = Fin.last (K + 1) := rfl
      have hstep :
          (∫ t in (θ (Fin.last K).castSucc)..(θ (Fin.last (K + 1))), g t) ≤
            (θ (Fin.last K).succ - θ (Fin.last K).castSucc) * (B (Fin.last K)) ^ 2 := by
        rw [← hsucc_last]
        calc
          (∫ t in (θ (Fin.last K).castSucc)..(θ (Fin.last K).succ), g t)
              ≤ ∫ _ in (θ (Fin.last K).castSucc)..(θ (Fin.last K).succ), (B (Fin.last K)) ^ 2 :=
                intervalIntegral.integral_mono_on (hmono (Fin.last K))
                  (hg.intervalIntegrable _ _) intervalIntegrable_const
                  (fun t ht => pow_le_pow_left₀ (norm_nonneg (F t)) (hB (Fin.last K) t ht) 2)
          _ = (θ (Fin.last K).succ - θ (Fin.last K).castSucc) * (B (Fin.last K)) ^ 2 := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [Fin.sum_univ_castSucc]
      exact add_le_add ih hstep

/-- Multi-panel `L²` upper bound on `[0, π / 2]`: partitioning `[0, π / 2]` into `K` panels
`[θ_i, θ_{i+1}]` with `‖F t‖ ≤ B_i` on each panel bounds
`∫ t in Set.Icc 0 (π / 2), ‖F t‖^2 ≤ ∑ i : Fin K, (θ_{i+1} - θ_i) * B_i^2`. -/
theorem integral_Icc_norm_sq_le_panels {F : ℝ → ℂ} (hcont : Continuous F)
    {K : ℕ} (θ : Fin (K + 1) → ℝ) (B : Fin K → ℝ)
    (h0 : θ 0 = 0) (hlast : θ (Fin.last K) = π / 2)
    (hmono : ∀ i : Fin K, θ i.castSucc ≤ θ i.succ)
    (hB : ∀ i : Fin K, ∀ t ∈ Set.Icc (θ i.castSucc) (θ i.succ), ‖F t‖ ≤ B i) :
    (∫ t in Set.Icc (0 : ℝ) (π / 2), ‖F t‖ ^ 2) ≤
      ∑ i : Fin K, (θ i.succ - θ i.castSucc) * (B i) ^ 2 := by
  have hpi2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi2,
    ← h0, ← hlast]
  exact intervalIntegral_norm_sq_le_panels_aux hcont K θ B hmono hB

/-- Near-boundary radial-limit `r → 1⁻` transfer requiring the fourth-derivative `L²` bound only on
an interval `(r₀, 1)` (`r₀ < 1`). -/
theorem sum_pow_eight_sq_le_of_near_one_radial_fourthDeriv_bound {c : ℕ → ℝ}
    (heven : ∀ m, Even m → c m = 0)
    (hsum : Summable (fun m : ℕ => |c m|))
    {r₀ C : ℝ} (hr₀ : r₀ < 1)
    (hC : ∀ r : ℝ, max 0 r₀ < r → r < 1 →
      (2 / π) * (∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2) ≤ C ^ 2)
    (K : ℕ) :
    (∑ k ∈ Finset.range K, ((k : ℝ) ^ 8) * (c k) ^ 2) ≤ C ^ 2 := by
  let δ : ℝ := 1 - max 0 r₀
  have hδ : 0 < δ := by
    dsimp [δ]
    have : max (0 : ℝ) r₀ < 1 := max_lt zero_lt_one hr₀
    linarith
  rcases exists_nat_gt (1 / δ) with ⟨N₀, hN₀⟩
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + (N₀ : ℝ) + 2)
  have hrn_gt : ∀ n : ℕ, max 0 r₀ < rn n := by
    intro n
    dsimp [rn]
    have hden_pos : (0 : ℝ) < (n : ℝ) + (N₀ : ℝ) + 2 := by positivity
    have hgt : 1 / δ < (n : ℝ) + (N₀ : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hinv : 1 / ((n : ℝ) + (N₀ : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ hden_pos]
      have h1 : 1 < ((n : ℝ) + (N₀ : ℝ) + 2) * δ := (div_lt_iff₀ hδ).mp hgt
      linarith
    dsimp [δ] at hinv
    linarith
  have hrn_pos : ∀ n : ℕ, 0 < rn n :=
    fun n => lt_of_le_of_lt (le_max_left 0 r₀) (hrn_gt n)
  have hrn_lt : ∀ n : ℕ, rn n < 1 := by
    intro n
    dsimp [rn]
    have : (0 : ℝ) < 1 / ((n : ℝ) + (N₀ : ℝ) + 2) := by positivity
    linarith
  have hrn_tend : Tendsto rn atTop (nhds 1) := by
    have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + (N₀ : ℝ) + 2)) atTop (nhds 0) := by
      refine (hbase.comp (tendsto_add_atTop_nat (N₀ + 1))).congr fun n => ?_
      dsimp
      push_cast
      ring
    simpa [rn] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv0
  let S : ℝ → ℝ := fun r => ∑ k ∈ Finset.range K, ((k : ℝ) ^ 8) * (c k) ^ 2 * r ^ (2 * k)
  have hS_cont : Continuous S := by dsimp [S]; fun_prop
  have hS_tend : Tendsto (fun n : ℕ => S (rn n)) atTop (nhds (S 1)) :=
    (hS_cont.tendsto 1).comp hrn_tend
  have hS_le : ∀ n : ℕ, S (rn n) ≤ C ^ 2 := fun n =>
    (sum_pow_eight_sq_radial_le_integral_fourthDeriv heven hsum
      (le_of_lt (hrn_pos n)) (hrn_lt n) K).trans (hC (rn n) (hrn_gt n) (hrn_lt n))
  have hS1 : S 1 ≤ C ^ 2 := le_of_tendsto_of_tendsto' hS_tend tendsto_const_nhds hS_le
  simpa [S] using hS1

/-- **Near-Boundary Radial-Limit Fourth-Order Odd-Tail Theorem**:
If `c` vanishes on even indices, `∑ |c_m| < ∞`, and for some `r₀ < 1` every `r ∈ (max 0 r₀, 1)`
satisfies `(2 / π) * ∫_{[0, π/2]} ‖radialCircleDeriv c 4 r θ‖^2 ≤ C^2`, then for any odd `N`
and `T ≥ 0` with `C^2 ≤ 14 * N^7 * T^2`, `∑' k, |c (k + N + 2)| ≤ T`. -/
theorem odd_tail_le_of_near_one_radial_fourth_deriv_bound {c : ℕ → ℝ}
    (heven : ∀ m, Even m → c m = 0)
    (hsum : Summable (fun m : ℕ => |c m|))
    {r₀ C : ℝ} (hr₀ : r₀ < 1)
    (hC : ∀ r : ℝ, max 0 r₀ < r → r < 1 →
      (2 / π) * (∫ θ in Set.Icc (0 : ℝ) (π / 2), ‖radialCircleDeriv c 4 r θ‖ ^ 2) ≤ C ^ 2)
    {N : ℕ} (hoddN : Odd N) {T : ℝ} (hT : 0 ≤ T)
    (hcmp : C ^ 2 ≤ 14 * (N : ℝ) ^ 7 * T ^ 2) :
    (∑' k : ℕ, |c (k + N + 2)|) ≤ T := by
  refine odd_tail_le_of_weighted_sq_le (C := C) heven hsum 3 ?_ hoddN hT ?_
  · intro K
    simpa using sum_pow_eight_sq_le_of_near_one_radial_fourthDeriv_bound heven hsum hr₀ hC K
  · convert hcmp using 1
    norm_num

/-! ## 1D Complex Gaussian Density on `{ζ : ℂ | 0 < ζ.re}`, Derivatives, and `L¹` Bounds -/

/-- Odd double factorial `(2m - 1)!! = 1 · 3 · 5 · ... · (2m - 1)`, the `2m`-th standard Gaussian
moment `∫ x, x^(2m) dγ(x)`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFact m

lemma oddDoubleFact_succ (m : ℕ) :
    oddDoubleFact (m + 1) = (2 * m + 1) * oddDoubleFact m := rfl

lemma oddDoubleFact_pos (m : ℕ) : 0 < oddDoubleFact m := by
  induction m with
  | zero => decide
  | succ k ih =>
      rw [oddDoubleFact_succ]
      exact Nat.mul_pos (by omega) ih

lemma integral_pow_two_mul_gaussianReal :
    ∀ m : ℕ, (∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1)) = (oddDoubleFact m : ℝ)
  | 0 => by simp [oddDoubleFact]
  | m + 1 => by
      let R : Polynomial ℝ := Polynomial.X ^ (2 * m + 1)
      have hrew : (fun x : ℝ => x ^ (2 * (m + 1))) =
          fun x : ℝ => x * R.eval x := by
        ext x
        dsimp [R]
        simp [Polynomial.eval_pow, Polynomial.eval_X]
        have he : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [he, pow_succ]
        ring
      have hstein : (∫ x : ℝ, x * R.eval x ∂(gaussianReal 0 1)) =
          ∫ x : ℝ, R.derivative.eval x ∂(gaussianReal 0 1) := by
        have h0 := integral_mul_id_eval_gaussianReal R
        have hi1 : Integrable (fun x : ℝ => R.derivative.eval x) (gaussianReal 0 1) :=
          integrable_eval_gaussianReal R.derivative
        have hi2 : Integrable (fun x : ℝ => x * R.eval x) (gaussianReal 0 1) := by
          have hxr : (fun x : ℝ => x * R.eval x) = fun x : ℝ => (Polynomial.X * R).eval x := by
            ext x; simp [Polynomial.eval_mul, Polynomial.eval_X]
          rw [hxr]
          exact integrable_eval_gaussianReal (Polynomial.X * R)
        rw [integral_sub hi1 hi2] at h0
        linarith
      rw [hrew, hstein]
      have hder : R.derivative =
          Polynomial.C ((2 * m + 1 : ℕ) : ℝ) * Polynomial.X ^ (2 * m) := by
        dsimp [R]
        simp
      have hev : (fun x : ℝ => R.derivative.eval x) =
          fun x : ℝ => ((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m) := by
        ext x
        rw [hder]
        simp
      rw [hev, integral_const_mul, integral_pow_two_mul_gaussianReal m, oddDoubleFact_succ]
      push_cast
      ring

lemma integral_pow_two_mul_gaussianPDFReal (m : ℕ) :
    (∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ (2 * m)) = (oddDoubleFact m : ℝ) := by
  have h := integral_pow_two_mul_gaussianReal m
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at h
  simpa [smul_eq_mul] using h

private lemma integral_pow_two_mul_scaled_gaussian (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ u : ℝ, u ^ (2 * m) *
      ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) =
      (oddDoubleFact m : ℝ) * σ ^ m := by
  let s : ℝ := √σ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hσ
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hs_sq : s ^ 2 = σ := Real.sq_sqrt (le_of_lt hσ)
  let f : ℝ → ℝ := fun u =>
    u ^ (2 * m) * ((√(2 * π))⁻¹ * s⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))
  have hcomp := Measure.integral_comp_mul_left f s
  rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul] at hcomp
  have hlhs : (∫ x : ℝ, f (s * x)) =
      s⁻¹ * σ ^ m * ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ (2 * m) := by
    have hpt : (fun x : ℝ => f (s * x)) =
        fun x : ℝ => (s⁻¹ * σ ^ m) * (gaussianPDFReal 0 1 x * x ^ (2 * m)) := by
      ext x
      dsimp [f, gaussianPDFReal]
      simp only [mul_one, sub_zero]
      have hpow : (s * x) ^ (2 * m) = σ ^ m * x ^ (2 * m) := by
        rw [mul_pow, pow_mul, hs_sq]
      have hexp : -(s * x) ^ 2 / (2 * σ) = -x ^ 2 / 2 := by
        rw [mul_pow, hs_sq]
        field_simp [ne_of_gt hσ]
      rw [hpow, hexp]
      ring
    rw [hpt, integral_const_mul]
  rw [hlhs, integral_pow_two_mul_gaussianPDFReal m] at hcomp
  have hcancel : ∫ u : ℝ, f u = (oddDoubleFact m : ℝ) * σ ^ m := by
    have hmul := congrArg (fun t : ℝ => s * t) hcomp
    have hr : s * (s⁻¹ * ∫ y : ℝ, f y) = ∫ y : ℝ, f y := by
      rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
    have hl : s * (s⁻¹ * σ ^ m * (oddDoubleFact m : ℝ)) = (oddDoubleFact m : ℝ) * σ ^ m := by
      calc
        s * (s⁻¹ * σ ^ m * (oddDoubleFact m : ℝ))
            = (s * s⁻¹) * ((oddDoubleFact m : ℝ) * σ ^ m) := by ring
        _ = (oddDoubleFact m : ℝ) * σ ^ m := by rw [mul_inv_cancel₀ hs_ne, one_mul]
    change s * (s⁻¹ * σ ^ m * (oddDoubleFact m : ℝ)) = s * (s⁻¹ * ∫ y : ℝ, f y) at hmul
    linarith
  exact hcancel

/-- Exact polynomial coefficients in `∂_ζ^k g(ζ, u) = g(ζ, u) * ∑_{m ≤ k} c_{k,m} u^{2m} ζ^{-(k+m)}`. -/
def gaussian1DCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => -(1 / 2 + (k : ℝ)) * gaussian1DCoeff k 0
  | k + 1, m + 1 =>
      -(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) * gaussian1DCoeff k (m + 1) +
        (1 / 2 : ℝ) * gaussian1DCoeff k m

lemma gaussian1DCoeff_eq_zero_of_lt :
    ∀ {k m : ℕ}, k < m → gaussian1DCoeff k m = 0
  | 0, _ + 1, _ => rfl
  | k + 1, m + 1, hlt => by
      unfold gaussian1DCoeff
      have h1 : gaussian1DCoeff k (m + 1) = 0 := gaussian1DCoeff_eq_zero_of_lt (by omega)
      have h2 : gaussian1DCoeff k m = 0 := gaussian1DCoeff_eq_zero_of_lt (by omega)
      rw [h1, h2]
      ring

lemma gaussian1DCoeff_mul_oddDoubleFact :
    ∀ k m : ℕ,
      gaussian1DCoeff k m * (oddDoubleFact m : ℝ) =
        (-1 : ℝ) ^ (k - m) * ((oddDoubleFact k : ℝ) / (2 : ℝ) ^ k) * (k.choose m : ℝ)
  | 0, 0 => by simp [gaussian1DCoeff, oddDoubleFact]
  | 0, m + 1 => by simp [gaussian1DCoeff]
  | k + 1, 0 => by
      rw [gaussian1DCoeff, oddDoubleFact, Nat.cast_one, mul_one]
      have ih := gaussian1DCoeff_mul_oddDoubleFact k 0
      rw [oddDoubleFact, Nat.cast_one, mul_one, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_zero] at ih
      rw [ih, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, oddDoubleFact_succ,
        pow_succ, pow_succ]
      push_cast
      ring
  | k + 1, m + 1 => by
      by_cases hlt : k < m
      · have h1 : k + 1 < m + 1 := by omega
        rw [gaussian1DCoeff_eq_zero_of_lt h1, zero_mul, Nat.choose_eq_zero_of_lt h1,
          Nat.cast_zero, mul_zero]
      · have hmk : m ≤ k := Nat.not_lt.mp hlt
        unfold gaussian1DCoeff
        have hstep_df : (oddDoubleFact (m + 1) : ℝ) =
            ((2 * m + 1 : ℕ) : ℝ) * (oddDoubleFact m : ℝ) := by
          rw [oddDoubleFact_succ]; push_cast; ring
        have hdist :
            (-(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) * gaussian1DCoeff k (m + 1) +
              (1 / 2 : ℝ) * gaussian1DCoeff k m) * (oddDoubleFact (m + 1) : ℝ) =
            -(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) *
                (gaussian1DCoeff k (m + 1) * (oddDoubleFact (m + 1) : ℝ)) +
              ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) *
                (gaussian1DCoeff k m * (oddDoubleFact m : ℝ)) := by
          calc
            (-(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) * gaussian1DCoeff k (m + 1) +
                (1 / 2 : ℝ) * gaussian1DCoeff k m) * (oddDoubleFact (m + 1) : ℝ)
                = -(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) *
                    (gaussian1DCoeff k (m + 1) * (oddDoubleFact (m + 1) : ℝ)) +
                  (1 / 2 : ℝ) * gaussian1DCoeff k m * (oddDoubleFact (m + 1) : ℝ) := by ring
            _ = -(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) *
                    (gaussian1DCoeff k (m + 1) * (oddDoubleFact (m + 1) : ℝ)) +
                  ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) *
                    (gaussian1DCoeff k m * (oddDoubleFact m : ℝ)) := by
                  rw [hstep_df]; ring
        rw [hdist, gaussian1DCoeff_mul_oddDoubleFact k (m + 1),
          gaussian1DCoeff_mul_oddDoubleFact k m]
        have hchoose_id :
            ((k.choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) =
              ((k - m : ℕ) : ℝ) * ((k.choose m : ℕ) : ℝ) := by
          have hnat : k.choose (m + 1) * (m + 1) = (k - m) * k.choose m := by
            simpa [mul_comm] using Nat.choose_succ_right_eq k m
          exact_mod_cast hnat
        rcases eq_or_lt_of_le hmk with rfl | _hlt_mk
        · -- Case `m = k`
          have h0 : m.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [h0, Nat.cast_zero, mul_zero, mul_zero, zero_add, Nat.sub_self, Nat.sub_self,
            pow_zero, one_mul, Nat.choose_self, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
            oddDoubleFact_succ, pow_succ]
          push_cast
          ring
        · -- Case `m < k`, so `m + 1 ≤ k`
          have hsub1 : k - m = (k - (m + 1)) + 1 := by omega
          have hsub2 : (k + 1) - (m + 1) = k - m := by omega
          have hpas : ((k + 1).choose (m + 1) : ℝ) =
              (k.choose (m + 1) : ℝ) + (k.choose m : ℝ) := by
            rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
          have hk_sub : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
          rw [hsub2, hpas, oddDoubleFact_succ, pow_succ]
          rw [hsub1, pow_succ (-1 : ℝ)]
          have hchoose_real :
              (k.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = ((k : ℝ) - (m : ℝ)) * (k.choose m : ℝ) := by
            simpa [hk_sub] using hchoose_id
          push_cast
          linear_combination
            -((-1 : ℝ) ^ (k - (m + 1)) * ((oddDoubleFact k : ℝ) / (2 : ℝ) ^ k)) * hchoose_real

lemma abs_gaussian1DCoeff_mul_oddDoubleFact {k m : ℕ} :
    |gaussian1DCoeff k m| * (oddDoubleFact m : ℝ) =
      ((oddDoubleFact k : ℝ) / (2 : ℝ) ^ k) * (k.choose m : ℝ) := by
  have hdf_pos : (0 : ℝ) < (oddDoubleFact m : ℝ) := Nat.cast_pos.mpr (oddDoubleFact_pos m)
  have h := congrArg abs (gaussian1DCoeff_mul_oddDoubleFact k m)
  rw [abs_mul, abs_of_pos hdf_pos] at h
  rw [h, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]

/-- 1D analytically continued Gaussian density
`g(ζ, u) = (√(2π))⁻¹ exp(-(1/2) log ζ - u² / (2ζ))` for `0 < ζ.re`. -/
def complexGaussian1D (ζ : ℂ) (u : ℝ) : ℂ :=
  (((√(2 * π))⁻¹ : ℝ) : ℂ) *
    Complex.exp (-(1 / 2 : ℂ) * Complex.log ζ - ((u ^ 2 : ℝ) : ℂ) / (2 * ζ))

/-- Explicit `k`-th `ζ`-derivative of `complexGaussian1D ζ u`. -/
def complexGaussian1DDeriv (k : ℕ) (ζ : ℂ) (u : ℝ) : ℂ :=
  complexGaussian1D ζ u *
    ∑ m ∈ Finset.range (k + 1),
      ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + m)

lemma complexGaussian1DDeriv_zero (ζ : ℂ) (u : ℝ) :
    complexGaussian1DDeriv 0 ζ u = complexGaussian1D ζ u := by
  simp [complexGaussian1DDeriv, gaussian1DCoeff]

private lemma hasDerivAt_inv_pow {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∀ n : ℕ, HasDerivAt (fun w : ℂ => (w⁻¹) ^ n) (-(n : ℂ) * (ζ⁻¹) ^ (n + 1)) ζ
  | 0 => by simpa using hasDerivAt_const ζ (1 : ℂ)
  | n + 1 => by
      have ih := hasDerivAt_inv_pow hζ n
      have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ
      have hprod := ih.mul hinv
      have hfn : ((fun w : ℂ => (w⁻¹) ^ n) * fun w : ℂ => w⁻¹) =
          fun w : ℂ => (w⁻¹) ^ (n + 1) := by
        ext w; simp [pow_succ]
      rw [hfn] at hprod
      convert hprod using 1
      have hsq : (ζ ^ 2)⁻¹ = (ζ⁻¹) ^ 2 := (inv_pow ζ 2).symm
      rw [hsq]
      push_cast
      simp only [pow_succ, pow_zero, one_mul]
      ring

lemma hasDerivAt_complexGaussian1D {ζ : ℂ} (hre : 0 < ζ.re) (u : ℝ) :
    HasDerivAt (fun w : ℂ => complexGaussian1D w u)
      (complexGaussian1DDeriv 1 ζ u) ζ := by
  have hζ_slit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hlog : HasDerivAt (fun w : ℂ => -(1 / 2 : ℂ) * Complex.log w)
      (-(1 / 2 : ℂ) * ζ⁻¹) ζ :=
    (Complex.hasDerivAt_log hζ_slit).const_mul (-(1 / 2 : ℂ))
  have hrat : HasDerivAt (fun w : ℂ => (((u ^ 2 : ℝ) : ℂ) / 2) * w⁻¹)
      ((((u ^ 2 : ℝ) : ℂ) / 2) * (-(ζ ^ 2)⁻¹)) ζ :=
    (hasDerivAt_inv hζ_ne).const_mul (((u ^ 2 : ℝ) : ℂ) / 2)
  have hsub := hlog.sub hrat
  have hrew_arg :
      ((fun w : ℂ => -(1 / 2 : ℂ) * Complex.log w) -
        fun w : ℂ => (((u ^ 2 : ℝ) : ℂ) / 2) * w⁻¹) =
      fun w : ℂ => -(1 / 2 : ℂ) * Complex.log w - ((u ^ 2 : ℝ) : ℂ) / (2 * w) := by
    ext w; dsimp; ring
  rw [hrew_arg] at hsub
  have hexp := (hsub.cexp).const_mul (((√(2 * π))⁻¹ : ℝ) : ℂ)
  have hrew_fn :
      (fun y : ℂ => (((√(2 * π))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * Complex.log y - ((u ^ 2 : ℝ) : ℂ) / (2 * y))) =
      fun w : ℂ => complexGaussian1D w u := rfl
  rw [hrew_fn] at hexp
  convert hexp using 1
  unfold complexGaussian1DDeriv complexGaussian1D
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hc10 : gaussian1DCoeff 1 0 = -(1 / 2 : ℝ) := by simp [gaussian1DCoeff]
  have hc11 : gaussian1DCoeff 1 1 = (1 / 2 : ℝ) := by simp [gaussian1DCoeff]
  have hsq : (ζ ^ 2)⁻¹ = (ζ⁻¹) ^ 2 := (inv_pow ζ 2).symm
  rw [hc10, hc11, hsq]
  push_cast
  simp only [pow_zero, pow_succ]
  ring

theorem hasDerivAt_complexGaussian1DDeriv (k : ℕ) {ζ : ℂ} (hre : 0 < ζ.re) (u : ℝ) :
    HasDerivAt (fun w : ℂ => complexGaussian1DDeriv k w u)
      (complexGaussian1DDeriv (k + 1) ζ u) ζ := by
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hg := hasDerivAt_complexGaussian1D hre u
  have hpoly :
      HasDerivAt
        (fun w : ℂ => ∑ m ∈ Finset.range (k + 1),
          ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (w⁻¹) ^ (k + m))
        (∑ m ∈ Finset.range (k + 1),
          ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) *
            (-(((k + m : ℕ) : ℂ)) * (ζ⁻¹) ^ (k + m + 1))) ζ :=
    HasDerivAt.fun_sum fun m _ =>
      (hasDerivAt_inv_pow hζ_ne (k + m)).const_mul _
  have hprod := hg.mul hpoly
  have hfn :
      ((fun w : ℂ => complexGaussian1D w u) *
        fun w : ℂ => ∑ m ∈ Finset.range (k + 1),
          ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (w⁻¹) ^ (k + m)) =
      fun w : ℂ => complexGaussian1DDeriv k w u := rfl
  rw [hfn] at hprod
  convert hprod using 1
  unfold complexGaussian1DDeriv
  have hc10 : gaussian1DCoeff 1 0 = -(1 / 2 : ℝ) := by simp [gaussian1DCoeff]
  have hc11 : gaussian1DCoeff 1 1 = (1 / 2 : ℝ) := by simp [gaussian1DCoeff]
  have hsum1 :
      (∑ m ∈ Finset.range (1 + 1),
        ((gaussian1DCoeff 1 m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (1 + m)) =
      (-(1 / 2 : ℂ)) * ζ⁻¹ + ((1 / 2 : ℂ) * ((u ^ 2 : ℝ) : ℂ)) * (ζ⁻¹) ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hc10, hc11]
    push_cast
    simp only [pow_zero, pow_succ]
    ring
  rw [hsum1]
  suffices hsum_eq :
      (∑ m ∈ Finset.range (k + 1 + 1),
        ((gaussian1DCoeff (k + 1) m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + 1 + m)) =
      ((-(1 / 2 : ℂ)) * ζ⁻¹ + ((1 / 2 : ℂ) * ((u ^ 2 : ℝ) : ℂ)) * (ζ⁻¹) ^ 2) *
        (∑ m ∈ Finset.range (k + 1),
          ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + m)) +
      ∑ m ∈ Finset.range (k + 1),
        ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) *
          (-(((k + m : ℕ) : ℂ)) * (ζ⁻¹) ^ (k + m + 1)) by
    rw [hsum_eq]
    ring
  -- Split LHS into `m = 0` and `m + 1` (`m ∈ range (k + 1)`)
  rw [Finset.sum_range_succ']
  have hsplit_rhs :
      ((-(1 / 2 : ℂ)) * ζ⁻¹ + ((1 / 2 : ℂ) * ((u ^ 2 : ℝ) : ℂ)) * (ζ⁻¹) ^ 2) *
        (∑ m ∈ Finset.range (k + 1),
          ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + m)) +
      (∑ m ∈ Finset.range (k + 1),
        ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) *
          (-(((k + m : ℕ) : ℂ)) * (ζ⁻¹) ^ (k + m + 1))) =
      (∑ m ∈ Finset.range (k + 1),
        ((-(1 / 2 + ((k + m : ℕ) : ℝ)) * gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) *
          (ζ⁻¹) ^ (k + 1 + m)) +
      ∑ m ∈ Finset.range (k + 1),
        (((1 / 2 : ℝ) * gaussian1DCoeff k m * u ^ (2 * (m + 1)) : ℝ) : ℂ) *
          (ζ⁻¹) ^ (k + 1 + (m + 1)) := by
    rw [add_mul, Finset.mul_sum, Finset.mul_sum, add_comm, ← add_assoc,
      add_comm (∑ m ∈ Finset.range (k + 1),
        ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) *
          (-(((k + m : ℕ) : ℂ)) * (ζ⁻¹) ^ (k + m + 1))),
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      have he1 : k + 1 + m = (k + m) + 1 := by omega
      rw [he1, pow_succ (ζ⁻¹) (k + m)]
      push_cast
      ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      have he2 : k + 1 + (m + 1) = (k + m) + 2 := by omega
      have hu2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [he2, hu2, pow_add (ζ⁻¹) (k + m) 2, pow_add u (2 * m) 2]
      push_cast
      ring
  rw [hsplit_rhs]
  rw [Finset.sum_range_succ'
    (fun m => ((-(1 / 2 + ((k + m : ℕ) : ℝ)) * gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) *
      (ζ⁻¹) ^ (k + 1 + m))]
  have hext :
      (∑ m ∈ Finset.range k,
        ((-(1 / 2 + ((k + (m + 1) : ℕ) : ℝ)) * gaussian1DCoeff k (m + 1) *
          u ^ (2 * (m + 1)) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + 1 + (m + 1))) =
      ∑ m ∈ Finset.range (k + 1),
        ((-(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) * gaussian1DCoeff k (m + 1) *
          u ^ (2 * (m + 1)) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + 1 + (m + 1)) := by
    rw [Finset.sum_range_succ, gaussian1DCoeff_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp only [Nat.add_assoc, zero_mul, mul_zero, Complex.ofReal_zero, add_zero]
  rw [hext]
  have hcomb :
      (∑ m ∈ Finset.range (k + 1),
        ((-(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) * gaussian1DCoeff k (m + 1) *
          u ^ (2 * (m + 1)) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + 1 + (m + 1)) +
        ((-(1 / 2 + ((k + 0 : ℕ) : ℝ)) * gaussian1DCoeff k 0 * u ^ (2 * 0) : ℝ) : ℂ) *
          (ζ⁻¹) ^ (k + 1 + 0)) +
      (∑ m ∈ Finset.range (k + 1),
        (((1 / 2 : ℝ) * gaussian1DCoeff k m * u ^ (2 * (m + 1)) : ℝ) : ℂ) *
          (ζ⁻¹) ^ (k + 1 + (m + 1))) =
      (∑ m ∈ Finset.range (k + 1),
        (((-(1 / 2 + ((k + m + 1 : ℕ) : ℝ)) * gaussian1DCoeff k (m + 1) +
          (1 / 2 : ℝ) * gaussian1DCoeff k m) * u ^ (2 * (m + 1)) : ℝ) : ℂ) *
          (ζ⁻¹) ^ (k + 1 + (m + 1))) +
        ((-(1 / 2 + ((k + 0 : ℕ) : ℝ)) * gaussian1DCoeff k 0 * u ^ (2 * 0) : ℝ) : ℂ) *
          (ζ⁻¹) ^ (k + 1 + 0) := by
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast
    ring
  rw [hcomb]
  congr 1

lemma complexGaussian1D_ofReal {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    complexGaussian1D (σ : ℂ) u =
      ((((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ))) : ℝ) : ℂ) := by
  unfold complexGaussian1D
  rw [← Complex.ofReal_log (le_of_lt hσ)]
  have hexp_arg :
      -(1 / 2 : ℂ) * ((Real.log σ : ℝ) : ℂ) - ((u ^ 2 : ℝ) : ℂ) / (2 * (σ : ℂ)) =
        ((-(1 / 2 : ℝ) * Real.log σ - u ^ 2 / (2 * σ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp_arg, ← Complex.ofReal_exp]
  have hlog_exp : Real.exp (-(1 / 2 : ℝ) * Real.log σ) = (√σ)⁻¹ := by
    have h1 : -(1 / 2 : ℝ) * Real.log σ = -Real.log (√σ) := by
      rw [Real.log_sqrt (le_of_lt hσ)]
      ring
    rw [h1, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hσ)]
  have hsplit :
      Real.exp (-(1 / 2 : ℝ) * Real.log σ - u ^ 2 / (2 * σ)) =
        (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)) := by
    have hsub : -(1 / 2 : ℝ) * Real.log σ - u ^ 2 / (2 * σ) =
        (-(1 / 2 : ℝ) * Real.log σ) + (-u ^ 2 / (2 * σ)) := by ring
    rw [hsub, Real.exp_add, hlog_exp]
  rw [hsplit]
  push_cast
  ring

lemma norm_complexGaussian1D {ζ : ℂ} (hre : 0 < ζ.re) (u : ℝ) :
    ‖complexGaussian1D ζ u‖ =
      √(‖ζ‖ / ζ.re) *
        ((√(2 * π))⁻¹ * (√(‖ζ‖ ^ 2 / ζ.re))⁻¹ *
          Real.exp (-u ^ 2 / (2 * (‖ζ‖ ^ 2 / ζ.re)))) := by
  have hζ_norm_pos : 0 < ‖ζ‖ := lt_of_lt_of_le hre (Complex.re_le_norm ζ)
  unfold complexGaussian1D
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Complex.norm_exp]
  have hre_div : (((u ^ 2 : ℝ) : ℂ) / (2 * ζ)).re =
      u ^ 2 / (2 * (‖ζ‖ ^ 2 / ζ.re)) := by
    have h1 : ((u ^ 2 : ℝ) : ℂ) / (2 * ζ) = (((u ^ 2 / 2 : ℝ) : ℂ)) * ζ⁻¹ := by
      push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.inv_re, Complex.normSq_eq_norm_sq]
    field_simp [ne_of_gt hre, ne_of_gt hζ_norm_pos]
  have hre_arg :
      (-(1 / 2 : ℂ) * Complex.log ζ - ((u ^ 2 : ℝ) : ℂ) / (2 * ζ)).re =
        -(1 / 2 : ℝ) * Real.log ‖ζ‖ + (-u ^ 2 / (2 * (‖ζ‖ ^ 2 / ζ.re))) := by
    rw [Complex.sub_re, hre_div]
    have hlog_re : (-(1 / 2 : ℂ) * Complex.log ζ).re = -(1 / 2 : ℝ) * Real.log ‖ζ‖ := by
      have h2 : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by norm_num
      rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.log_re]
    rw [hlog_re]
    ring
  rw [hre_arg, Real.exp_add]
  have hexp_log : Real.exp (-(1 / 2 : ℝ) * Real.log ‖ζ‖) = (√‖ζ‖)⁻¹ := by
    have h1 : -(1 / 2 : ℝ) * Real.log ‖ζ‖ = -Real.log (√‖ζ‖) := by
      rw [Real.log_sqrt (le_of_lt hζ_norm_pos)]
      ring
    rw [h1, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hζ_norm_pos)]
  rw [hexp_log]
  have hsqrt_id : √(‖ζ‖ / ζ.re) * (√(‖ζ‖ ^ 2 / ζ.re))⁻¹ = (√‖ζ‖)⁻¹ := by
    have hsq : ‖ζ‖ ^ 2 / ζ.re = ‖ζ‖ * (‖ζ‖ / ζ.re) := by ring
    rw [hsq, Real.sqrt_mul (le_of_lt hζ_norm_pos), mul_inv]
    have hpos_q : 0 < √(‖ζ‖ / ζ.re) := Real.sqrt_pos.mpr (div_pos hζ_norm_pos hre)
    field_simp [ne_of_gt hpos_q, ne_of_gt (Real.sqrt_pos.mpr hζ_norm_pos)]
  calc
    (√(2 * π))⁻¹ * ((√‖ζ‖)⁻¹ * Real.exp (-u ^ 2 / (2 * (‖ζ‖ ^ 2 / ζ.re))))
        = (√(2 * π))⁻¹ * ((√(‖ζ‖ / ζ.re) * (√(‖ζ‖ ^ 2 / ζ.re))⁻¹) *
            Real.exp (-u ^ 2 / (2 * (‖ζ‖ ^ 2 / ζ.re)))) := by rw [hsqrt_id]
    _ = √(‖ζ‖ / ζ.re) *
          ((√(2 * π))⁻¹ * (√(‖ζ‖ ^ 2 / ζ.re))⁻¹ *
            Real.exp (-u ^ 2 / (2 * (‖ζ‖ ^ 2 / ζ.re)))) := by ring

/-- Closed-form `L¹(ℝ)` majorant on `∂_ζ^k complexGaussian1D ζ`:
`((2k - 1)!! / 2^k) * √(‖ζ‖ / ζ.re) * (‖ζ‖⁻¹ + (ζ.re)⁻¹)^k`. -/
def gaussian1DMajorant (k : ℕ) (ζ : ℂ) : ℝ :=
  ((oddDoubleFact k : ℝ) / (2 : ℝ) ^ k) *
    √(‖ζ‖ / ζ.re) * (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ k

lemma gaussian1DMajorant_nonneg (k : ℕ) {ζ : ℂ} (hre : 0 < ζ.re) :
    0 ≤ gaussian1DMajorant k ζ := by
  unfold gaussian1DMajorant
  have hζ : 0 < ‖ζ‖ := lt_of_lt_of_le hre (Complex.re_le_norm ζ)
  positivity

private lemma abs_pow_mul_exp_neg_mul_sq_le (n : ℕ) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    |u| ^ n * Real.exp (-c * u ^ 2) ≤
      ((n.factorial : ℝ) * Real.exp 1 / (√(2 * c)) ^ n) *
        Real.exp (-(c / 2) * u ^ 2) := by
  let y : ℝ := √(2 * c) * |u|
  have hs_pos : 0 < √(2 * c) := Real.sqrt_pos.mpr (by positivity)
  have hy_nn : 0 ≤ y := by dsimp [y]; positivity
  have hsum := Real.sum_le_exp_of_nonneg hy_nn (n + 1)
  have hterm : y ^ n / (n.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (n + 1), y ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (fun j _ => div_nonneg (pow_nonneg hy_nn j) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hy_pow : y ^ n ≤ (n.factorial : ℝ) * Real.exp y :=
    ((div_le_iff₀ hfac).mp (hterm.trans hsum)).trans_eq (mul_comm _ _)
  have hu_pow : |u| ^ n ≤ ((n.factorial : ℝ) / (√(2 * c)) ^ n) * Real.exp y := by
    have heq : y ^ n = (√(2 * c)) ^ n * |u| ^ n := by dsimp [y]; rw [mul_pow]
    rw [heq] at hy_pow
    have hdiv := (le_div_iff₀' (pow_pos hs_pos n)).mpr hy_pow
    convert hdiv using 1
    ring
  have hquad : y - c * u ^ 2 ≤ 1 - (c / 2) * u ^ 2 := by
    have hsq : 0 ≤ (y / 2 - 1) ^ 2 := sq_nonneg (y / 2 - 1)
    have hy2 : y ^ 2 = 2 * c * u ^ 2 := by
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    linarith
  calc
    |u| ^ n * Real.exp (-c * u ^ 2)
        ≤ (((n.factorial : ℝ) / (√(2 * c)) ^ n) * Real.exp y) * Real.exp (-c * u ^ 2) :=
          mul_le_mul_of_nonneg_right hu_pow (le_of_lt (Real.exp_pos _))
    _ = ((n.factorial : ℝ) / (√(2 * c)) ^ n) * Real.exp (y - c * u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ ((n.factorial : ℝ) / (√(2 * c)) ^ n) * Real.exp (1 - (c / 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hquad) (by positivity)
    _ = ((n.factorial : ℝ) * Real.exp 1 / (√(2 * c)) ^ n) * Real.exp (-(c / 2) * u ^ 2) := by
          have h1 : 1 - (c / 2) * u ^ 2 = 1 + (-(c / 2) * u ^ 2) := by ring
          rw [h1, Real.exp_add]; ring

private lemma integrable_abs_pow_mul_exp_neg_mul_sq (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => |u| ^ n * Real.exp (-c * u ^ 2)) := by
  have hdom : Integrable (fun u : ℝ =>
      ((n.factorial : ℝ) * Real.exp 1 / (√(2 * c)) ^ n) * Real.exp (-(c / 2) * u ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hc)).const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact abs_pow_mul_exp_neg_mul_sq_le n hc u

private lemma integrable_pow_two_mul_scaled_gaussian (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ =>
      u ^ (2 * m) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) := by
  have hc : 0 < (2 * σ)⁻¹ := by positivity
  have hrew : (fun u : ℝ =>
      u ^ (2 * m) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) =
      fun u : ℝ => ((√(2 * π))⁻¹ * (√σ)⁻¹) * (|u| ^ (2 * m) * Real.exp (-(2 * σ)⁻¹ * u ^ 2)) := by
    ext u
    have habs : |u| ^ (2 * m) = u ^ (2 * m) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [habs]
    ring_nf
  rw [hrew]
  exact (integrable_abs_pow_mul_exp_neg_mul_sq (2 * m) hc).const_mul _

theorem integrable_complexGaussian1DDeriv (k : ℕ) {ζ : ℂ} (hre : 0 < ζ.re) :
    Integrable (fun u : ℝ => complexGaussian1DDeriv k ζ u) := by
  have hζ : 0 < ‖ζ‖ := lt_of_lt_of_le hre (Complex.re_le_norm ζ)
  let σ : ℝ := ‖ζ‖ ^ 2 / ζ.re
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hdom : Integrable (fun u : ℝ =>
      ∑ m ∈ Finset.range (k + 1),
        (|gaussian1DCoeff k m| * (‖ζ‖⁻¹) ^ (k + m) * √(‖ζ‖ / ζ.re)) *
          (u ^ (2 * m) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ))))) :=
    integrable_finsetSum _ fun m _ =>
      (integrable_pow_two_mul_scaled_gaussian m hσ).const_mul _
  refine hdom.mono' (by unfold complexGaussian1DDeriv complexGaussian1D; fun_prop)
    (Filter.Eventually.of_forall fun u => ?_)
  unfold complexGaussian1DDeriv
  rw [norm_mul, norm_complexGaussian1D hre u]
  calc
    (√(‖ζ‖ / ζ.re) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) *
        ‖∑ m ∈ Finset.range (k + 1),
          ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + m)‖
        ≤ (√(‖ζ‖ / ζ.re) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) *
            ∑ m ∈ Finset.range (k + 1),
              |gaussian1DCoeff k m| * u ^ (2 * m) * (‖ζ‖⁻¹) ^ (k + m) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_))
            (by positivity)
          have hu_nn : 0 ≤ u ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) m
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn,
            norm_pow, norm_inv]
    _ = ∑ m ∈ Finset.range (k + 1),
          (|gaussian1DCoeff k m| * (‖ζ‖⁻¹) ^ (k + m) * √(‖ζ‖ / ζ.re)) *
            (u ^ (2 * m) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring

/-- **Closed-Form 1D Complex Gaussian Derivative `L¹(ℝ)` Majorant**:
For every `k : ℕ` and `ζ : ℂ` with `0 < ζ.re`,
`∫ u : ℝ, ‖complexGaussian1DDeriv k ζ u‖ ≤ gaussian1DMajorant k ζ`. -/
theorem integral_norm_complexGaussian1DDeriv_le (k : ℕ) {ζ : ℂ} (hre : 0 < ζ.re) :
    (∫ u : ℝ, ‖complexGaussian1DDeriv k ζ u‖) ≤ gaussian1DMajorant k ζ := by
  have hζ : 0 < ‖ζ‖ := lt_of_lt_of_le hre (Complex.re_le_norm ζ)
  let σ : ℝ := ‖ζ‖ ^ 2 / ζ.re
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let dom : ℕ → ℝ → ℝ := fun m u =>
    (|gaussian1DCoeff k m| * (‖ζ‖⁻¹) ^ (k + m) * √(‖ζ‖ / ζ.re)) *
      (u ^ (2 * m) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ))))
  have hdom_int : ∀ m ∈ Finset.range (k + 1), Integrable (dom m) := fun m _ =>
    (integrable_pow_two_mul_scaled_gaussian m hσ).const_mul _
  have hpt : ∀ u : ℝ, ‖complexGaussian1DDeriv k ζ u‖ ≤
      ∑ m ∈ Finset.range (k + 1), dom m u := by
    intro u
    unfold complexGaussian1DDeriv
    rw [norm_mul, norm_complexGaussian1D hre u]
    calc
      (√(‖ζ‖ / ζ.re) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) *
          ‖∑ m ∈ Finset.range (k + 1),
            ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + m)‖
          ≤ (√(‖ζ‖ / ζ.re) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) *
              ∑ m ∈ Finset.range (k + 1),
                |gaussian1DCoeff k m| * u ^ (2 * m) * (‖ζ‖⁻¹) ^ (k + m) := by
            refine mul_le_mul_of_nonneg_left
              ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)) (by positivity)
            have hu_nn : 0 ≤ u ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg u) m
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn,
              norm_pow, norm_inv]
      _ = ∑ m ∈ Finset.range (k + 1), dom m u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by dsimp [dom]; ring
  calc
    (∫ u : ℝ, ‖complexGaussian1DDeriv k ζ u‖)
        ≤ ∫ u : ℝ, ∑ m ∈ Finset.range (k + 1), dom m u :=
          integral_mono (integrable_complexGaussian1DDeriv k hre).norm
            (integrable_finsetSum _ hdom_int) hpt
    _ = ∑ m ∈ Finset.range (k + 1), ∫ u : ℝ, dom m u :=
          integral_finsetSum (Finset.range (k + 1)) hdom_int
    _ = gaussian1DMajorant k ζ := by
          unfold gaussian1DMajorant
          have hbinom :
              (‖ζ‖⁻¹ + (ζ.re)⁻¹) ^ k =
                ∑ m ∈ Finset.range (k + 1),
                  (k.choose m : ℝ) * ((ζ.re)⁻¹) ^ m * (‖ζ‖⁻¹) ^ (k - m) := by
            rw [add_comm (‖ζ‖⁻¹) ((ζ.re)⁻¹), add_pow]
            refine Finset.sum_congr rfl fun m _ => by ring
          rw [hbinom, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          dsimp [dom]
          rw [integral_const_mul, integral_pow_two_mul_scaled_gaussian m hσ]
          have hcoeff := abs_gaussian1DCoeff_mul_oddDoubleFact (k := k) (m := m)
          have hpow_σ : (‖ζ‖⁻¹) ^ (k + m) * σ ^ m = ((ζ.re)⁻¹) ^ m * (‖ζ‖⁻¹) ^ (k - m) := by
            dsimp [σ]
            have h1 : k = (k - m) + m := (Nat.sub_add_cancel hmk).symm
            conv_lhs => rw [h1, Nat.add_assoc, pow_add (‖ζ‖⁻¹) (k - m) (m + m),
              ← two_mul m, pow_mul (‖ζ‖⁻¹) 2 m]
            have hcancel_m : ((‖ζ‖⁻¹) ^ 2) ^ m * (‖ζ‖ ^ 2 / ζ.re) ^ m = ((ζ.re)⁻¹) ^ m := by
              rw [← mul_pow]
              congr 1
              field_simp [ne_of_gt hζ, ne_of_gt hre]
            rw [mul_assoc, hcancel_m, mul_comm]
          calc
            |gaussian1DCoeff k m| * (‖ζ‖⁻¹) ^ (k + m) * √(‖ζ‖ / ζ.re) *
                ((oddDoubleFact m : ℝ) * σ ^ m)
                = (|gaussian1DCoeff k m| * (oddDoubleFact m : ℝ)) * √(‖ζ‖ / ζ.re) *
                    ((‖ζ‖⁻¹) ^ (k + m) * σ ^ m) := by ring
            _ = (((oddDoubleFact k : ℝ) / (2 : ℝ) ^ k) * (k.choose m : ℝ)) *
                  √(‖ζ‖ / ζ.re) * (((ζ.re)⁻¹) ^ m * (‖ζ‖⁻¹) ^ (k - m)) := by
                  rw [hcoeff, hpow_σ]
            _ = ((oddDoubleFact k : ℝ) / (2 : ℝ) ^ k) * √(‖ζ‖ / ζ.re) *
                  ((k.choose m : ℝ) * ((ζ.re)⁻¹) ^ m * (‖ζ‖⁻¹) ^ (k - m)) := by ring

/-- Pure-Gaussian envelope constant bounding `‖complexGaussian1DDeriv k ζ u‖` uniformly over
`0 < δ ≤ ζ.re` and `‖ζ‖ ≤ R`:
`‖complexGaussian1DDeriv k ζ u‖ ≤ gaussian1DEnvelopeConst k δ R * exp (-(δ / (4 * R^2)) * u^2)`. -/
def gaussian1DEnvelopeConst (k : ℕ) (δ R : ℝ) : ℝ :=
  √(R / δ) * (√(2 * π))⁻¹ * (√δ)⁻¹ *
    ∑ m ∈ Finset.range (k + 1),
      |gaussian1DCoeff k m| * (δ⁻¹) ^ (k + m) *
        (((2 * m).factorial : ℝ) * Real.exp 1 / (√(2 * (δ / (2 * R ^ 2)))) ^ (2 * m))

lemma gaussian1DEnvelopeConst_nonneg (k : ℕ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    0 ≤ gaussian1DEnvelopeConst k δ R := by
  unfold gaussian1DEnvelopeConst
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
  positivity

lemma norm_complexGaussian1DDeriv_le_envelope (k : ℕ) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) {ζ : ℂ} (hre : δ ≤ ζ.re) (hnorm : ‖ζ‖ ≤ R) (u : ℝ) :
    ‖complexGaussian1DDeriv k ζ u‖ ≤
      gaussian1DEnvelopeConst k δ R * Real.exp (-(δ / (4 * R ^ 2)) * u ^ 2) := by
  have hζ_re_pos : 0 < ζ.re := lt_of_lt_of_le hδ hre
  have hζ_ge : δ ≤ ‖ζ‖ := hre.trans (Complex.re_le_norm ζ)
  have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le hδ hζ_ge
  let σ : ℝ := ‖ζ‖ ^ 2 / ζ.re
  have hσ_ge : δ ≤ σ := by
    dsimp [σ]
    rw [le_div_iff₀ hζ_re_pos]
    calc
      δ * ζ.re ≤ ‖ζ‖ * ‖ζ‖ :=
        mul_le_mul hζ_ge (Complex.re_le_norm ζ) (le_of_lt hζ_re_pos) (le_of_lt hζ_pos)
      _ = ‖ζ‖ ^ 2 := (sq ‖ζ‖).symm
  have hσ_le : σ ≤ R ^ 2 / δ := by
    dsimp [σ]
    exact div_le_div₀ (sq_nonneg R) (pow_le_pow_left₀ (le_of_lt hζ_pos) hnorm 2) hδ hre
  have hq_le : √(‖ζ‖ / ζ.re) ≤ √(R / δ) :=
    Real.sqrt_le_sqrt (div_le_div₀ (le_of_lt hR) hnorm hδ hre)
  have hinv_σ : (√σ)⁻¹ ≤ (√δ)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hσ_ge)
  have hinv_ζ : ‖ζ‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hζ_ge
  let c : ℝ := δ / (2 * R ^ 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hexp_le : Real.exp (-u ^ 2 / (2 * σ)) ≤ Real.exp (-c * u ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hσ_pos : 0 < σ := lt_of_lt_of_le hδ hσ_ge
    have h1 : c ≤ (2 * σ)⁻¹ := by
      dsimp [c]
      have h2σ : 2 * σ ≤ 2 * (R ^ 2 / δ) := by linarith
      have hpos2 : 0 < 2 * σ := by positivity
      calc
        δ / (2 * R ^ 2) = (2 * (R ^ 2 / δ))⁻¹ := by field_simp [ne_of_gt hδ, ne_of_gt hR]
        _ ≤ (2 * σ)⁻¹ := inv_anti₀ hpos2 h2σ
    have hmul : c * u ^ 2 ≤ (2 * σ)⁻¹ * u ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
    have hrew : -u ^ 2 / (2 * σ) = -((2 * σ)⁻¹ * u ^ 2) := by ring
    rw [hrew]
    linarith
  unfold complexGaussian1DDeriv
  rw [norm_mul, norm_complexGaussian1D hζ_re_pos u]
  have hpref :
      √(‖ζ‖ / ζ.re) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ))) ≤
        (√(R / δ) * (√(2 * π))⁻¹ * (√δ)⁻¹) * Real.exp (-c * u ^ 2) := by
    have hp1 : √(‖ζ‖ / ζ.re) * (√(2 * π))⁻¹ ≤ √(R / δ) * (√(2 * π))⁻¹ :=
      mul_le_mul_of_nonneg_right hq_le (by positivity)
    have hp2 : (√(‖ζ‖ / ζ.re) * (√(2 * π))⁻¹) * (√σ)⁻¹ ≤
        (√(R / δ) * (√(2 * π))⁻¹) * (√δ)⁻¹ :=
      mul_le_mul hp1 hinv_σ (by positivity) (by positivity)
    calc
      √(‖ζ‖ / ζ.re) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))
          = ((√(‖ζ‖ / ζ.re) * (√(2 * π))⁻¹) * (√σ)⁻¹) * Real.exp (-u ^ 2 / (2 * σ)) := by ring
      _ ≤ ((√(R / δ) * (√(2 * π))⁻¹) * (√δ)⁻¹) * Real.exp (-c * u ^ 2) :=
            mul_le_mul hp2 hexp_le (by positivity) (by positivity)
      _ = (√(R / δ) * (√(2 * π))⁻¹ * (√δ)⁻¹) * Real.exp (-c * u ^ 2) := by ring
  have hpoly :
      ‖∑ m ∈ Finset.range (k + 1),
        ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + m)‖ ≤
      ∑ m ∈ Finset.range (k + 1),
        |gaussian1DCoeff k m| * (δ⁻¹) ^ (k + m) * |u| ^ (2 * m) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hu_abs : |u ^ (2 * m)| = |u| ^ (2 * m) := abs_pow u (2 * m)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hu_abs, norm_pow, norm_inv]
    calc
      |gaussian1DCoeff k m| * |u| ^ (2 * m) * (‖ζ‖⁻¹) ^ (k + m)
          ≤ |gaussian1DCoeff k m| * |u| ^ (2 * m) * (δ⁻¹) ^ (k + m) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hinv_ζ (k + m)) (by positivity)
      _ = |gaussian1DCoeff k m| * (δ⁻¹) ^ (k + m) * |u| ^ (2 * m) := by ring
  calc
    (√(‖ζ‖ / ζ.re) * ((√(2 * π))⁻¹ * (√σ)⁻¹ * Real.exp (-u ^ 2 / (2 * σ)))) *
        ‖∑ m ∈ Finset.range (k + 1),
          ((gaussian1DCoeff k m * u ^ (2 * m) : ℝ) : ℂ) * (ζ⁻¹) ^ (k + m)‖
        ≤ ((√(R / δ) * (√(2 * π))⁻¹ * (√δ)⁻¹) * Real.exp (-c * u ^ 2)) *
            ∑ m ∈ Finset.range (k + 1),
              |gaussian1DCoeff k m| * (δ⁻¹) ^ (k + m) * |u| ^ (2 * m) :=
          mul_le_mul hpref hpoly (norm_nonneg _) (by positivity)
    _ = (√(R / δ) * (√(2 * π))⁻¹ * (√δ)⁻¹) *
          ∑ m ∈ Finset.range (k + 1),
            (|gaussian1DCoeff k m| * (δ⁻¹) ^ (k + m)) *
              (|u| ^ (2 * m) * Real.exp (-c * u ^ 2)) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (√(R / δ) * (√(2 * π))⁻¹ * (√δ)⁻¹) *
          ∑ m ∈ Finset.range (k + 1),
            (|gaussian1DCoeff k m| * (δ⁻¹) ^ (k + m)) *
              ((((2 * m).factorial : ℝ) * Real.exp 1 / (√(2 * c)) ^ (2 * m)) *
                Real.exp (-(c / 2) * u ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (abs_pow_mul_exp_neg_mul_sq_le (2 * m) hc_pos u) (by positivity)
    _ = gaussian1DEnvelopeConst k δ R * Real.exp (-(δ / (4 * R ^ 2)) * u ^ 2) := by
          unfold gaussian1DEnvelopeConst
          have hc2 : -(c / 2) * u ^ 2 = -(δ / (4 * R ^ 2)) * u ^ 2 := by
            dsimp [c]; ring
          rw [mul_assoc (√(R / δ) * (√(2 * π))⁻¹ * (√δ)⁻¹), Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hc2]
          dsimp [c]
          ring

/-! ## Rotated 2D Complex Pair Density, `L¹(ℝ²)` Majorant, and Real-Axis `bivarStdGaussian` Match -/

private lemma integrable_prod_mul_real {f g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  refine integrable_prod_iff
    ((hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)) |>.mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x => hg.const_mul (f x)
  · change Integrable (fun x : ℝ => ∫ y : ℝ, ‖f x * g y‖) volume
    have hfn : (fun x : ℝ => ∫ y : ℝ, ‖f x * g y‖) =
        fun x : ℝ => ‖f x‖ * ∫ y : ℝ, ‖g y‖ := by
      ext x
      simp_rw [norm_mul]
      exact integral_const_mul (‖f x‖) (fun y => ‖g y‖)
    rw [hfn]
    exact hf.norm.mul_const (∫ y : ℝ, ‖g y‖)

/-- `p`-th `z`-derivative of the rotated 2D complex Gaussian pair density
`ρ_z(q) = g(1 + z, (q.1 + q.2)/√2) * g(1 - z, (q.1 - q.2)/√2)` for `|z.re| < 1`. -/
def complexPairDensityDeriv (p : ℕ) (z : ℂ) (q : ℝ × ℝ) : ℂ :=
  ∑ k ∈ Finset.range (p + 1),
    ((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k) *
      complexGaussian1DDeriv k (1 + z) ((q.1 + q.2) / √2) *
      complexGaussian1DDeriv (p - k) (1 - z) ((q.1 - q.2) / √2)

/-- Closed-form `L¹(ℝ²)` majorant `D_p(z)` on `∂_z^p ρ_z` for `|z.re| < 1`. -/
def pairDensityMajorant (p : ℕ) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (p.choose k : ℝ) *
      gaussian1DMajorant k (1 + z) *
      gaussian1DMajorant (p - k) (1 - z)

lemma pairDensityMajorant_nonneg (p : ℕ) {z : ℂ} (hz : |z.re| < 1) :
    0 ≤ pairDensityMajorant p z := by
  rcases abs_lt.mp hz with ⟨hlo, hhi⟩
  have h1 : 0 < (1 + z).re := by simp; linarith
  have h2 : 0 < (1 - z).re := by simp; linarith
  unfold pairDensityMajorant
  refine Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (gaussian1DMajorant_nonneg k h1))
    (gaussian1DMajorant_nonneg (p - k) h2)

theorem hasDerivAt_complexPairDensityDeriv (p : ℕ) {z : ℂ} (hz : |z.re| < 1) (q : ℝ × ℝ) :
    HasDerivAt (fun w : ℂ => complexPairDensityDeriv p w q)
      (complexPairDensityDeriv (p + 1) z q) z := by
  rcases abs_lt.mp hz with ⟨hlo, hhi⟩
  have hre_pos : 0 < (1 + z).re := by simp; linarith
  have hre_neg : 0 < (1 - z).re := by simp; linarith
  let u : ℝ := (q.1 + q.2) / √2
  let v : ℝ := (q.1 - q.2) / √2
  have hd_pos : ∀ k : ℕ,
      HasDerivAt (fun w : ℂ => complexGaussian1DDeriv k (1 + w) u)
        (complexGaussian1DDeriv (k + 1) (1 + z) u) z := by
    intro k
    have hin : HasDerivAt (fun w : ℂ => 1 + w) (1 : ℂ) z := by
      simpa using (hasDerivAt_id z).const_add (1 : ℂ)
    convert (hasDerivAt_complexGaussian1DDeriv k hre_pos u).comp z hin using 1
    · rfl
    · ring
  have hd_neg : ∀ k : ℕ,
      HasDerivAt (fun w : ℂ => complexGaussian1DDeriv k (1 - w) v)
        (-complexGaussian1DDeriv (k + 1) (1 - z) v) z := by
    intro k
    have hin : HasDerivAt (fun w : ℂ => 1 - w) (-1 : ℂ) z := by
      have hn : HasDerivAt (fun w : ℂ => 1 + -w) (-1 : ℂ) z := by
        simpa using ((hasDerivAt_id z).neg).const_add (1 : ℂ)
      have hrew : (fun w : ℂ => 1 + -w) = fun w : ℂ => 1 - w := by ext w; ring
      rwa [hrew] at hn
    convert (hasDerivAt_complexGaussian1DDeriv k hre_neg v).comp z hin using 1
    · rfl
    · ring
  unfold complexPairDensityDeriv
  have hterm : ∀ k ∈ Finset.range (p + 1),
      HasDerivAt
        (fun w : ℂ =>
          ((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k) *
            complexGaussian1DDeriv k (1 + w) u *
            complexGaussian1DDeriv (p - k) (1 - w) v)
        (((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k) *
          (complexGaussian1DDeriv (k + 1) (1 + z) u *
              complexGaussian1DDeriv (p - k) (1 - z) v +
            complexGaussian1DDeriv k (1 + z) u *
              (-complexGaussian1DDeriv (p - k + 1) (1 - z) v))) z := by
    intro k _
    have hprod := ((hd_pos k).mul (hd_neg (p - k))).const_mul
      (((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k))
    have hfn :
        (fun y : ℂ =>
          (((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k)) *
            ((fun w : ℂ => complexGaussian1DDeriv k (1 + w) u) *
              fun w : ℂ => complexGaussian1DDeriv (p - k) (1 - w) v) y) =
        fun w : ℂ =>
          ((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k) *
            complexGaussian1DDeriv k (1 + w) u *
            complexGaussian1DDeriv (p - k) (1 - w) v := by
      ext w; dsimp; ring
    rw [hfn] at hprod
    exact hprod
  convert HasDerivAt.fun_sum hterm using 1
  -- Match `∑ k ∈ range (p + 2)` with Pascal sum of the two `range (p + 1)` sums!
  let F : ℕ → ℂ := fun k =>
    (-1 : ℂ) ^ (p + 1 - k) *
      complexGaussian1DDeriv k (1 + z) u *
      complexGaussian1DDeriv (p + 1 - k) (1 - z) v
  have hrhs :
      (∑ k ∈ Finset.range (p + 1),
        ((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k) *
          (complexGaussian1DDeriv (k + 1) (1 + z) u *
              complexGaussian1DDeriv (p - k) (1 - z) v +
            complexGaussian1DDeriv k (1 + z) u *
              (-complexGaussian1DDeriv (p - k + 1) (1 - z) v))) =
      (∑ k ∈ Finset.range (p + 1), ((p.choose k : ℕ) : ℂ) * F (k + 1)) +
        ∑ k ∈ Finset.range (p + 1), ((p.choose k : ℕ) : ℂ) * F k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub1 : p + 1 - (k + 1) = p - k := by omega
    have hsub2 : p + 1 - k = (p - k) + 1 := by omega
    dsimp [F]
    rw [hsub1, hsub2, pow_succ (-1 : ℂ) (p - k)]
    ring
  rw [hrhs]
  have hlhs :
      (∑ k ∈ Finset.range (p + 1 + 1),
        (((p + 1).choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p + 1 - k) *
          complexGaussian1DDeriv k (1 + z) u *
          complexGaussian1DDeriv (p + 1 - k) (1 - z) v) =
      ∑ k ∈ Finset.range (p + 1 + 1), (((p + 1).choose k : ℕ) : ℂ) * F k := by
    refine Finset.sum_congr rfl fun k _ => by dsimp [F]; ring
  rw [hlhs, Finset.sum_range_succ' (fun k => (((p + 1).choose k : ℕ) : ℂ) * F k),
    Finset.sum_range_succ' (fun k => ((p.choose k : ℕ) : ℂ) * F k)]
  have hext :
      (∑ k ∈ Finset.range p, ((p.choose (k + 1) : ℕ) : ℂ) * F (k + 1)) =
        ∑ k ∈ Finset.range (p + 1), ((p.choose (k + 1) : ℕ) : ℂ) * F (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p)]
    simp
  rw [hext]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hrearr :
      (∑ k ∈ Finset.range (p + 1), ((p.choose k : ℕ) : ℂ) * F (k + 1)) +
        (∑ k ∈ Finset.range (p + 1), ((p.choose (k + 1) : ℕ) : ℂ) * F (k + 1) + F 0) =
      (∑ k ∈ Finset.range (p + 1),
        (((p.choose k : ℕ) : ℂ) + ((p.choose (k + 1) : ℕ) : ℂ)) * F (k + 1)) + F 0 := by
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrearr]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.choose_succ_succ]
  push_cast
  ring

/-- Uniform pure-Gaussian envelope constant for `complexPairDensityDeriv p z q` over the closed
disk `‖z‖ ≤ r₀` (`0 ≤ r₀ < 1`). -/
def pairEnvelopeConst (p : ℕ) (r₀ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p + 1),
    (p.choose k : ℝ) *
      gaussian1DEnvelopeConst k (1 - r₀) 2 *
      gaussian1DEnvelopeConst (p - k) (1 - r₀) 2

lemma norm_complexPairDensityDeriv_le_envelope (p : ℕ) {r₀ : ℝ}
    (_hr₀_nn : 0 ≤ r₀) (hr₀_lt : r₀ < 1) {z : ℂ} (hz : ‖z‖ ≤ r₀) (q : ℝ × ℝ) :
    ‖complexPairDensityDeriv p z q‖ ≤
      pairEnvelopeConst p r₀ *
        (Real.exp (-((1 - r₀) / 16) * q.1 ^ 2) *
          Real.exp (-((1 - r₀) / 16) * q.2 ^ 2)) := by
  let δ : ℝ := 1 - r₀
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hR : (0 : ℝ) < 2 := by norm_num
  have habs_re : |z.re| ≤ r₀ := (Complex.abs_re_le_norm z).trans hz
  rcases abs_le.mp habs_re with ⟨hre_lo, hre_hi⟩
  have hre_pos : δ ≤ (1 + z).re := by dsimp [δ]; simp; linarith
  have hre_neg : δ ≤ (1 - z).re := by dsimp [δ]; simp; linarith
  have hnorm_pos : ‖1 + z‖ ≤ 2 := by
    calc
      ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le 1 z
      _ ≤ 1 + r₀ := by simp [hz]
      _ ≤ 2 := by linarith
  have hnorm_neg : ‖1 - z‖ ≤ 2 := by
    calc
      ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ ≤ 1 + r₀ := by simp [hz]
      _ ≤ 2 := by linarith
  let u : ℝ := (q.1 + q.2) / √2
  let v : ℝ := (q.1 - q.2) / √2
  have hpara : u ^ 2 + v ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    dsimp [u, v]
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_pow, div_pow, h2]
    ring
  have hexp_prod :
      Real.exp (-(δ / (4 * 2 ^ 2)) * u ^ 2) * Real.exp (-(δ / (4 * 2 ^ 2)) * v ^ 2) =
        Real.exp (-((1 - r₀) / 16) * q.1 ^ 2) * Real.exp (-((1 - r₀) / 16) * q.2 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [δ]
    calc
      -((1 - r₀) / (4 * 2 ^ 2)) * u ^ 2 + -((1 - r₀) / (4 * 2 ^ 2)) * v ^ 2
          = -((1 - r₀) / 16) * (u ^ 2 + v ^ 2) := by ring
      _ = -((1 - r₀) / 16) * (q.1 ^ 2 + q.2 ^ 2) := by rw [hpara]
      _ = -((1 - r₀) / 16) * q.1 ^ 2 + -((1 - r₀) / 16) * q.2 ^ 2 := by ring
  unfold complexPairDensityDeriv pairEnvelopeConst
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hb1 := norm_complexGaussian1DDeriv_le_envelope k hδ hR hre_pos hnorm_pos u
  have hb2 := norm_complexGaussian1DDeriv_le_envelope (p - k) hδ hR hre_neg hnorm_neg v
  have hc_norm : ‖((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k)‖ = (p.choose k : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  rw [norm_mul, norm_mul, hc_norm]
  calc
    (p.choose k : ℝ) * ‖complexGaussian1DDeriv k (1 + z) u‖ *
        ‖complexGaussian1DDeriv (p - k) (1 - z) v‖
        = (p.choose k : ℝ) *
            (‖complexGaussian1DDeriv k (1 + z) u‖ *
              ‖complexGaussian1DDeriv (p - k) (1 - z) v‖) := by ring
    _ ≤ (p.choose k : ℝ) *
          ((gaussian1DEnvelopeConst k δ 2 * Real.exp (-(δ / (4 * 2 ^ 2)) * u ^ 2)) *
            (gaussian1DEnvelopeConst (p - k) δ 2 * Real.exp (-(δ / (4 * 2 ^ 2)) * v ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hb1 hb2 (norm_nonneg _)
              (mul_nonneg (gaussian1DEnvelopeConst_nonneg k hδ hR) (le_of_lt (Real.exp_pos _))))
            (Nat.cast_nonneg _)
    _ = (p.choose k : ℝ) * gaussian1DEnvelopeConst k δ 2 * gaussian1DEnvelopeConst (p - k) δ 2 *
          (Real.exp (-(δ / (4 * 2 ^ 2)) * u ^ 2) * Real.exp (-(δ / (4 * 2 ^ 2)) * v ^ 2)) := by
          ring
    _ = (p.choose k : ℝ) * gaussian1DEnvelopeConst k (1 - r₀) 2 *
          gaussian1DEnvelopeConst (p - k) (1 - r₀) 2 *
          (Real.exp (-((1 - r₀) / 16) * q.1 ^ 2) * Real.exp (-((1 - r₀) / 16) * q.2 ^ 2)) := by
          rw [hexp_prod]

private lemma integral_rot_prod_mul {f₁ f₂ : ℝ → ℝ}
    (_hf₁_cont : Continuous f₁) (_hf₂_cont : Continuous f₂)
    {C₁ C₂ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hc : 0 < c)
    (hb₁ : ∀ u : ℝ, |f₁ u| ≤ C₁ * Real.exp (-c * u ^ 2))
    (hb₂ : ∀ v : ℝ, |f₂ v| ≤ C₂ * Real.exp (-c * v ^ 2)) :
    (∫ q : ℝ × ℝ, f₁ ((q.1 + q.2) / √2) * f₂ ((q.1 - q.2) / √2)) =
      (∫ u : ℝ, f₁ u) * ∫ v : ℝ, f₂ v := by
  have hs2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : (√2 : ℝ) ≠ 0 := ne_of_gt hs2_pos
  have hs2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let G : ℝ × ℝ → ℝ := fun q => f₁ ((q.1 + q.2) / √2) * f₂ ((q.1 - q.2) / √2)
  have hG_int : Integrable G ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hdom : Integrable
        (fun q : ℝ × ℝ => (C₁ * Real.exp (-c * q.1 ^ 2)) * (C₂ * Real.exp (-c * q.2 ^ 2)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      integrable_prod_mul_real
        ((integrable_exp_neg_mul_sq hc).const_mul C₁)
        ((integrable_exp_neg_mul_sq hc).const_mul C₂)
    refine hdom.mono' (by dsimp [G]; fun_prop) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs]
    dsimp [G]
    rw [abs_mul]
    have hpara : ((q.1 + q.2) / √2) ^ 2 + ((q.1 - q.2) / √2) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
      rw [div_pow, div_pow, hs2_sq]; ring
    calc
      |f₁ ((q.1 + q.2) / √2)| * |f₂ ((q.1 - q.2) / √2)|
          ≤ (C₁ * Real.exp (-c * ((q.1 + q.2) / √2) ^ 2)) *
              (C₂ * Real.exp (-c * ((q.1 - q.2) / √2) ^ 2)) :=
            mul_le_mul (hb₁ _) (hb₂ _) (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * Real.exp (-c * (((q.1 + q.2) / √2) ^ 2 + ((q.1 - q.2) / √2) ^ 2)) := by
            have he := Real.exp_add (-c * ((q.1 + q.2) / √2) ^ 2) (-c * ((q.1 - q.2) / √2) ^ 2)
            have hsum : -c * ((q.1 + q.2) / √2) ^ 2 + -c * ((q.1 - q.2) / √2) ^ 2 =
                -c * (((q.1 + q.2) / √2) ^ 2 + ((q.1 - q.2) / √2) ^ 2) := by ring
            rw [← hsum, he]; ring
      _ = (C₁ * Real.exp (-c * q.1 ^ 2)) * (C₂ * Real.exp (-c * q.2 ^ 2)) := by
            rw [hpara]
            have hsum : -c * (q.1 ^ 2 + q.2 ^ 2) = (-c * q.1 ^ 2) + (-c * q.2 ^ 2) := by ring
            rw [hsum, Real.exp_add]; ring
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod G hG_int]
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ, G (x, y)) = √2 * ∫ v : ℝ, f₁ (√2 * x - v) * f₂ v := by
    intro x
    dsimp [G]
    have h1 : (∫ y : ℝ, f₁ ((x + y) / √2) * f₂ ((x - y) / √2)) =
        ∫ w : ℝ, f₁ ((2 * x + w) / √2) * f₂ (-w / √2) := by
      rw [← integral_add_left_eq_self (fun y : ℝ => f₁ ((x + y) / √2) * f₂ ((x - y) / √2)) x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      have ha : x + (x + w) = 2 * x + w := by ring
      have hb : x - (x + w) = -w := by ring
      rw [ha, hb]
    have h2 : (∫ w : ℝ, f₁ ((2 * x + w) / √2) * f₂ (-w / √2)) =
        ∫ w : ℝ, f₁ ((2 * x - w) / √2) * f₂ (w / √2) := by
      rw [← integral_neg_eq_self (fun w : ℝ => f₁ ((2 * x + w) / √2) * f₂ (-w / √2))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      have ha : 2 * x + -w = 2 * x - w := by ring
      have hb : - -w = w := neg_neg w
      rw [ha, hb]
    have h3 : (∫ w : ℝ, f₁ ((2 * x - w) / √2) * f₂ (w / √2)) =
        √2 * ∫ v : ℝ, f₁ (√2 * x - v) * f₂ v := by
      have hm := Measure.integral_comp_mul_left
        (fun v : ℝ => f₁ (√2 * x - v) * f₂ v) ((√2)⁻¹)
      rw [inv_inv, abs_of_pos hs2_pos, smul_eq_mul] at hm
      rw [← hm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      have ha : (2 * x - w) / √2 = √2 * x - (√2)⁻¹ * w := by
        calc
          (2 * x - w) / √2 = ((√2) ^ 2 * x - w) / √2 := by rw [hs2_sq]
          _ = √2 * x - (√2)⁻¹ * w := by field_simp [hs2_ne]
      have hb : w / √2 = (√2)⁻¹ * w := by ring
      rw [ha, hb]
    rw [h1, h2, h3]
  simp_rw [hinner]
  rw [integral_const_mul]
  let H : ℝ → ℝ → ℝ := fun x v => f₁ (√2 * x - v) * f₂ v
  have hH_int : Integrable (Function.uncurry H) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hc2 : 0 < c / 2 := half_pos hc
    have hdom : Integrable
        (fun p : ℝ × ℝ => (C₁ * Real.exp (-(c / 2) * p.1 ^ 2)) *
          (C₂ * Real.exp (-(c / 2) * p.2 ^ 2)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      integrable_prod_mul_real
        ((integrable_exp_neg_mul_sq hc2).const_mul C₁)
        ((integrable_exp_neg_mul_sq hc2).const_mul C₂)
    refine hdom.mono' (by dsimp [Function.uncurry, H]; fun_prop)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    dsimp [Function.uncurry, H]
    rw [abs_mul]
    have hquad : (1 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2 ≤
        (√2 * p.1 - p.2) ^ 2 + p.2 ^ 2 := by
      have hsq : 0 ≤ (3 * p.1 - 2 * √2 * p.2) ^ 2 := sq_nonneg _
      have hid :
          6 * ((√2 * p.1 - p.2) ^ 2 + p.2 ^ 2) - (3 * p.1 - 2 * √2 * p.2) ^ 2 =
            3 * p.1 ^ 2 + 4 * p.2 ^ 2 := by
        calc
          6 * ((√2 * p.1 - p.2) ^ 2 + p.2 ^ 2) - (3 * p.1 - 2 * √2 * p.2) ^ 2
              = (6 * (√2) ^ 2 - 9) * p.1 ^ 2 + (12 - 4 * (√2) ^ 2) * p.2 ^ 2 := by ring
          _ = 3 * p.1 ^ 2 + 4 * p.2 ^ 2 := by rw [hs2_sq]; ring
      have hp1 : 0 ≤ p.1 ^ 2 := sq_nonneg p.1
      have hp2 : 0 ≤ p.2 ^ 2 := sq_nonneg p.2
      linarith
    have hexp_le :
        Real.exp (-c * (√2 * p.1 - p.2) ^ 2) * Real.exp (-c * p.2 ^ 2) ≤
          Real.exp (-(c / 2) * p.1 ^ 2) * Real.exp (-(c / 2) * p.2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hquad (le_of_lt hc)
      linarith
    calc
      |f₁ (√2 * p.1 - p.2)| * |f₂ p.2|
          ≤ (C₁ * Real.exp (-c * (√2 * p.1 - p.2) ^ 2)) * (C₂ * Real.exp (-c * p.2 ^ 2)) :=
            mul_le_mul (hb₁ _) (hb₂ _) (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * (Real.exp (-c * (√2 * p.1 - p.2) ^ 2) * Real.exp (-c * p.2 ^ 2)) := by ring
      _ ≤ C₁ * C₂ * (Real.exp (-(c / 2) * p.1 ^ 2) * Real.exp (-(c / 2) * p.2 ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC₁ hC₂)
      _ = (C₁ * Real.exp (-(c / 2) * p.1 ^ 2)) * (C₂ * Real.exp (-(c / 2) * p.2 ^ 2)) := by ring
  rw [integral_integral_swap hH_int]
  have houter : ∀ v : ℝ,
      (∫ x : ℝ, H x v) = ((√2)⁻¹ * ∫ u : ℝ, f₁ u) * f₂ v := by
    intro v
    dsimp [H]
    rw [integral_mul_const]
    congr 1
    have hm := Measure.integral_comp_mul_left (fun t : ℝ => f₁ (t - v)) (√2)
    rw [abs_of_pos (inv_pos.mpr hs2_pos), smul_eq_mul, integral_sub_right_eq_self f₁ v] at hm
    exact hm
  simp_rw [houter]
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs2_ne, one_mul]

theorem integrable_complexPairDensityDeriv (p : ℕ) {z : ℂ} (hz : |z.re| < 1) :
    Integrable (fun q : ℝ × ℝ => complexPairDensityDeriv p z q) := by
  rcases abs_lt.mp hz with ⟨hlo, hhi⟩
  let δ : ℝ := min (1 + z.re) (1 - z.re)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let R : ℝ := 1 + ‖z‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hre_pos : δ ≤ (1 + z).re := by dsimp [δ]; simp
  have hre_neg : δ ≤ (1 - z).re := by dsimp [δ]; simp
  have hnorm_pos : ‖1 + z‖ ≤ R := by
    dsimp [R]; exact (norm_add_le 1 z).trans (by simp)
  have hnorm_neg : ‖1 - z‖ ≤ R := by
    dsimp [R]; exact (norm_sub_le 1 z).trans (by simp)
  let c : ℝ := δ / (4 * R ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let Ctot : ℝ :=
    ∑ k ∈ Finset.range (p + 1),
      (p.choose k : ℝ) * gaussian1DEnvelopeConst k δ R * gaussian1DEnvelopeConst (p - k) δ R
  have hdom : Integrable
      (fun q : ℝ × ℝ => (Ctot * Real.exp (-c * q.1 ^ 2)) * Real.exp (-c * q.2 ^ 2)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact integrable_prod_mul_real
      ((integrable_exp_neg_mul_sq hc).const_mul Ctot)
      (integrable_exp_neg_mul_sq hc)
  refine hdom.mono' (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop)
    (Filter.Eventually.of_forall fun q => ?_)
  let u : ℝ := (q.1 + q.2) / √2
  let v : ℝ := (q.1 - q.2) / √2
  have hpara : u ^ 2 + v ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    dsimp [u, v]
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hexp_eq :
      Real.exp (-c * u ^ 2) * Real.exp (-c * v ^ 2) =
        Real.exp (-c * q.1 ^ 2) * Real.exp (-c * q.2 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    calc
      -c * u ^ 2 + -c * v ^ 2 = -c * (u ^ 2 + v ^ 2) := by ring
      _ = -c * (q.1 ^ 2 + q.2 ^ 2) := by rw [hpara]
      _ = -c * q.1 ^ 2 + -c * q.2 ^ 2 := by ring
  unfold complexPairDensityDeriv
  dsimp [Ctot]
  rw [mul_assoc, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hb1 := norm_complexGaussian1DDeriv_le_envelope k hδ hR hre_pos hnorm_pos u
  have hb2 := norm_complexGaussian1DDeriv_le_envelope (p - k) hδ hR hre_neg hnorm_neg v
  have hc_norm : ‖((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k)‖ = (p.choose k : ℝ) := by
    rw [norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  rw [norm_mul, norm_mul, hc_norm]
  calc
    (p.choose k : ℝ) * ‖complexGaussian1DDeriv k (1 + z) u‖ *
        ‖complexGaussian1DDeriv (p - k) (1 - z) v‖
        = (p.choose k : ℝ) *
            (‖complexGaussian1DDeriv k (1 + z) u‖ *
              ‖complexGaussian1DDeriv (p - k) (1 - z) v‖) := by ring
    _ ≤ (p.choose k : ℝ) *
          ((gaussian1DEnvelopeConst k δ R * Real.exp (-c * u ^ 2)) *
            (gaussian1DEnvelopeConst (p - k) δ R * Real.exp (-c * v ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hb1 hb2 (norm_nonneg _)
              (mul_nonneg (gaussian1DEnvelopeConst_nonneg k hδ hR) (le_of_lt (Real.exp_pos _))))
            (Nat.cast_nonneg _)
    _ = (p.choose k : ℝ) * gaussian1DEnvelopeConst k δ R * gaussian1DEnvelopeConst (p - k) δ R *
          (Real.exp (-c * u ^ 2) * Real.exp (-c * v ^ 2)) := by ring
    _ = (p.choose k : ℝ) * gaussian1DEnvelopeConst k δ R * gaussian1DEnvelopeConst (p - k) δ R *
          (Real.exp (-c * q.1 ^ 2) * Real.exp (-c * q.2 ^ 2)) := by rw [hexp_eq]

/-- **2D Complex Gaussian Pair-Density `L¹(ℝ²)` Majorant**:
For every `p : ℕ` and `z : ℂ` with `|z.re| < 1`,
`∫ q : ℝ × ℝ, ‖complexPairDensityDeriv p z q‖ ≤ pairDensityMajorant p z`. -/
theorem integral_norm_complexPairDensityDeriv_le (p : ℕ) {z : ℂ} (hz : |z.re| < 1) :
    (∫ q : ℝ × ℝ, ‖complexPairDensityDeriv p z q‖) ≤ pairDensityMajorant p z := by
  rcases abs_lt.mp hz with ⟨hlo, hhi⟩
  have h1 : 0 < (1 + z).re := by simp; linarith
  have h2 : 0 < (1 - z).re := by simp; linarith
  let δ : ℝ := min (1 + z.re) (1 - z.re)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  let R : ℝ := 1 + ‖z‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hre_pos : δ ≤ (1 + z).re := by dsimp [δ]; simp
  have hre_neg : δ ≤ (1 - z).re := by dsimp [δ]; simp
  have hnorm_pos : ‖1 + z‖ ≤ R := by dsimp [R]; exact (norm_add_le 1 z).trans (by simp)
  have hnorm_neg : ‖1 - z‖ ≤ R := by dsimp [R]; exact (norm_sub_le 1 z).trans (by simp)
  let term : ℕ → ℝ × ℝ → ℝ := fun k q =>
    (p.choose k : ℝ) *
      (‖complexGaussian1DDeriv k (1 + z) ((q.1 + q.2) / √2)‖ *
        ‖complexGaussian1DDeriv (p - k) (1 - z) ((q.1 - q.2) / √2)‖)
  have hterm_int : ∀ k ∈ Finset.range (p + 1), Integrable (term k) := by
    intro k _
    let c : ℝ := δ / (4 * R ^ 2)
    have hc : 0 < c := by dsimp [c]; positivity
    let Ck : ℝ := (p.choose k : ℝ) *
      gaussian1DEnvelopeConst k δ R * gaussian1DEnvelopeConst (p - k) δ R
    have hdom : Integrable
        (fun q : ℝ × ℝ => (Ck * Real.exp (-c * q.1 ^ 2)) * Real.exp (-c * q.2 ^ 2)) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact integrable_prod_mul_real
        ((integrable_exp_neg_mul_sq hc).const_mul Ck)
        (integrable_exp_neg_mul_sq hc)
    refine hdom.mono' (by dsimp [term]; unfold complexGaussian1DDeriv complexGaussian1D; fun_prop)
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [term]; positivity)]
    dsimp [term, Ck]
    have hb1 := norm_complexGaussian1DDeriv_le_envelope k hδ hR hre_pos hnorm_pos
      ((q.1 + q.2) / √2)
    have hb2 := norm_complexGaussian1DDeriv_le_envelope (p - k) hδ hR hre_neg hnorm_neg
      ((q.1 - q.2) / √2)
    have hpara : ((q.1 + q.2) / √2) ^ 2 + ((q.1 - q.2) / √2) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hexp_eq :
        Real.exp (-c * ((q.1 + q.2) / √2) ^ 2) * Real.exp (-c * ((q.1 - q.2) / √2) ^ 2) =
          Real.exp (-c * q.1 ^ 2) * Real.exp (-c * q.2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      calc
        -c * ((q.1 + q.2) / √2) ^ 2 + -c * ((q.1 - q.2) / √2) ^ 2
            = -c * (((q.1 + q.2) / √2) ^ 2 + ((q.1 - q.2) / √2) ^ 2) := by ring
        _ = -c * (q.1 ^ 2 + q.2 ^ 2) := by rw [hpara]
        _ = -c * q.1 ^ 2 + -c * q.2 ^ 2 := by ring
    calc
      (p.choose k : ℝ) *
          (‖complexGaussian1DDeriv k (1 + z) ((q.1 + q.2) / √2)‖ *
            ‖complexGaussian1DDeriv (p - k) (1 - z) ((q.1 - q.2) / √2)‖)
          ≤ (p.choose k : ℝ) *
              ((gaussian1DEnvelopeConst k δ R * Real.exp (-c * ((q.1 + q.2) / √2) ^ 2)) *
                (gaussian1DEnvelopeConst (p - k) δ R *
                  Real.exp (-c * ((q.1 - q.2) / √2) ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hb1 hb2 (norm_nonneg _)
                (mul_nonneg (gaussian1DEnvelopeConst_nonneg k hδ hR) (le_of_lt (Real.exp_pos _))))
              (Nat.cast_nonneg _)
      _ = ((p.choose k : ℝ) * gaussian1DEnvelopeConst k δ R *
            gaussian1DEnvelopeConst (p - k) δ R * Real.exp (-c * q.1 ^ 2)) *
            Real.exp (-c * q.2 ^ 2) := by
            have hmul :
                (p.choose k : ℝ) *
                  ((gaussian1DEnvelopeConst k δ R * Real.exp (-c * ((q.1 + q.2) / √2) ^ 2)) *
                    (gaussian1DEnvelopeConst (p - k) δ R *
                      Real.exp (-c * ((q.1 - q.2) / √2) ^ 2))) =
                (p.choose k : ℝ) * gaussian1DEnvelopeConst k δ R *
                  gaussian1DEnvelopeConst (p - k) δ R *
                  (Real.exp (-c * ((q.1 + q.2) / √2) ^ 2) *
                    Real.exp (-c * ((q.1 - q.2) / √2) ^ 2)) := by ring
            rw [hmul, hexp_eq]
            ring
  have hpt : ∀ q : ℝ × ℝ, ‖complexPairDensityDeriv p z q‖ ≤
      ∑ k ∈ Finset.range (p + 1), term k q := by
    intro q
    unfold complexPairDensityDeriv
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hc_norm : ‖((p.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ (p - k)‖ = (p.choose k : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    dsimp [term]
    rw [norm_mul, norm_mul, hc_norm, mul_assoc]
  calc
    (∫ q : ℝ × ℝ, ‖complexPairDensityDeriv p z q‖)
        ≤ ∫ q : ℝ × ℝ, ∑ k ∈ Finset.range (p + 1), term k q :=
          integral_mono (integrable_complexPairDensityDeriv p hz).norm
            (integrable_finsetSum _ hterm_int) hpt
    _ = ∑ k ∈ Finset.range (p + 1), ∫ q : ℝ × ℝ, term k q :=
          integral_finsetSum (Finset.range (p + 1)) hterm_int
    _ ≤ pairDensityMajorant p z := by
          unfold pairDensityMajorant
          refine Finset.sum_le_sum fun k _ => ?_
          dsimp [term]
          rw [integral_const_mul]
          have hrot := integral_rot_prod_mul
            (f₁ := fun u => ‖complexGaussian1DDeriv k (1 + z) u‖)
            (f₂ := fun v => ‖complexGaussian1DDeriv (p - k) (1 - z) v‖)
            (by unfold complexGaussian1DDeriv complexGaussian1D; fun_prop)
            (by unfold complexGaussian1DDeriv complexGaussian1D; fun_prop)
            (gaussian1DEnvelopeConst_nonneg k hδ hR)
            (gaussian1DEnvelopeConst_nonneg (p - k) hδ hR)
            (by positivity : 0 < δ / (4 * R ^ 2))
            (fun u => by
              rw [abs_of_nonneg (norm_nonneg _)]
              exact norm_complexGaussian1DDeriv_le_envelope k hδ hR hre_pos hnorm_pos u)
            (fun v => by
              rw [abs_of_nonneg (norm_nonneg _)]
              exact norm_complexGaussian1DDeriv_le_envelope (p - k) hδ hR hre_neg hnorm_neg v)
          rw [hrot, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul
              (integral_norm_complexGaussian1DDeriv_le k h1)
              (integral_norm_complexGaussian1DDeriv_le (p - k) h2)
              (integral_nonneg fun _ => norm_nonneg _)
              (gaussian1DMajorant_nonneg k h1))
            (Nat.cast_nonneg _)

lemma complexPairDensityDeriv_zero_ofReal {r : ℝ} (hr : |r| < 1) (q : ℝ × ℝ) :
    complexPairDensityDeriv 0 (r : ℂ) q =
      ((((√(1 - r ^ 2))⁻¹ * gaussianPDFReal 0 1 q.1 *
        gaussianPDFReal 0 1 ((q.2 - r * q.1) / √(1 - r ^ 2))) : ℝ) : ℂ) := by
  rcases abs_lt.mp hr with ⟨hlo, hhi⟩
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 1 - r := by linarith
  have h12 : 0 < 1 - r ^ 2 := by nlinarith
  let s : ℝ := √(1 - r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h12
  have hs_sq : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (le_of_lt h12)
  have hs2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold complexPairDensityDeriv
  rw [Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, Nat.cast_one, one_mul,
    complexGaussian1DDeriv_zero]
  have hc1 : (1 : ℂ) + (r : ℂ) = ((1 + r : ℝ) : ℂ) := by push_cast; ring
  have hc2 : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; ring
  rw [hc1, hc2, complexGaussian1D_ofReal h1, complexGaussian1D_ofReal h2, ← Complex.ofReal_mul]
  congr 1
  dsimp [gaussianPDFReal]
  simp only [mul_one, sub_zero]
  have hsqrt_prod : (√(1 + r))⁻¹ * (√(1 - r))⁻¹ = s⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (le_of_lt h1)]
    dsimp [s]
    congr 2
    ring
  have hexp_eq :
      Real.exp (-((q.1 + q.2) / √2) ^ 2 / (2 * (1 + r))) *
        Real.exp (-((q.1 - q.2) / √2) ^ 2 / (2 * (1 - r))) =
      Real.exp (-q.1 ^ 2 / 2) * Real.exp (-((q.2 - r * q.1) / s) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [div_pow, div_pow, div_pow, hs2_sq, hs_sq]
    field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h12]
    ring
  change (((√(2 * π))⁻¹ * (√(1 + r))⁻¹ * Real.exp (-((q.1 + q.2) / √2) ^ 2 / (2 * (1 + r)))) *
      ((√(2 * π))⁻¹ * (√(1 - r))⁻¹ * Real.exp (-((q.1 - q.2) / √2) ^ 2 / (2 * (1 - r))))) =
    s⁻¹ * ((√(2 * π))⁻¹ * Real.exp (-q.1 ^ 2 / 2)) *
      ((√(2 * π))⁻¹ * Real.exp (-((q.2 - r * q.1) / s) ^ 2 / 2))
  calc
    ((√(2 * π))⁻¹ * (√(1 + r))⁻¹ * Real.exp (-((q.1 + q.2) / √2) ^ 2 / (2 * (1 + r)))) *
        ((√(2 * π))⁻¹ * (√(1 - r))⁻¹ * Real.exp (-((q.1 - q.2) / √2) ^ 2 / (2 * (1 - r))))
        = ((√(1 + r))⁻¹ * (√(1 - r))⁻¹) * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
            (Real.exp (-((q.1 + q.2) / √2) ^ 2 / (2 * (1 + r))) *
              Real.exp (-((q.1 - q.2) / √2) ^ 2 / (2 * (1 - r)))) := by ring
    _ = s⁻¹ * ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
          (Real.exp (-q.1 ^ 2 / 2) * Real.exp (-((q.2 - r * q.1) / s) ^ 2 / 2)) := by
          rw [hsqrt_prod, hexp_eq]
    _ = s⁻¹ * ((√(2 * π))⁻¹ * Real.exp (-q.1 ^ 2 / 2)) *
          ((√(2 * π))⁻¹ * Real.exp (-((q.2 - r * q.1) / s) ^ 2 / 2)) := by ring

lemma integral_bivarStdGaussian_eq_complexPairDensity {H : ℝ × ℝ → ℂ}
    (hH_meas : Measurable H) {M : ℝ} (_hM : 0 ≤ M) (hH_bd : ∀ q, ‖H q‖ ≤ M)
    {r : ℝ} (hr : |r| < 1) :
    (∫ q, H q ∂(bivarStdGaussian r)) =
      ∫ q : ℝ × ℝ, H q * complexPairDensityDeriv 0 (r : ℂ) q := by
  rcases abs_lt.mp hr with ⟨hlo, hhi⟩
  have h12 : 0 < 1 - r ^ 2 := by nlinarith
  let s : ℝ := √(1 - r ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h12
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hr_re : |((r : ℂ).re)| < 1 := by simpa using hr
  let G : ℝ × ℝ → ℂ := fun q => H q * complexPairDensityDeriv 0 (r : ℂ) q
  have hG_int_vol : Integrable G := by
    refine ((integrable_complexPairDensityDeriv 0 hr_re).norm.const_mul M).mono'
      (hH_meas.aestronglyMeasurable.mul
        (integrable_complexPairDensityDeriv 0 hr_re).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun q => ?_)
    dsimp [G]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hH_bd q) (norm_nonneg _)
  have hG_int_prod : Integrable G ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod ℝ ℝ]
  change (∫ q, H q ∂(bivarStdGaussian r)) = ∫ q : ℝ × ℝ, G q
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod G hG_int_prod]
  -- Evaluate LHS via `bivarShear r` on `gaussianReal 0 1 × gaussianReal 0 1`
  unfold bivarStdGaussian
  rw [integral_map (measurable_bivarShear r).aemeasurable hH_meas.aestronglyMeasurable]
  let Hs : ℝ × ℝ → ℂ := fun z => H (bivarShear r z)
  have hHs_int : Integrable Hs ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hH_meas.comp (measurable_bivarShear r)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun z => hH_bd (bivarShear r z))
  change (∫ z : ℝ × ℝ, Hs z ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) = _
  rw [integral_prod Hs hHs_int,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.real_smul,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  -- Match inner integrals in `z₂` and `y = r * x + s * z₂`
  have hpt : ∀ y : ℝ, G (x, y) =
      (((gaussianPDFReal 0 1 x : ℝ) : ℂ)) *
        ((((s⁻¹ * gaussianPDFReal 0 1 ((y - r * x) / s)) : ℝ) : ℂ) * H (x, y)) := by
    intro y
    dsimp [G]
    rw [complexPairDensityDeriv_zero_ofReal hr (x, y)]
    dsimp [s]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  have hshift :
      (∫ y : ℝ, (((s⁻¹ * gaussianPDFReal 0 1 ((y - r * x) / s)) : ℝ) : ℂ) * H (x, y)) =
        ∫ w : ℝ, (((s⁻¹ * gaussianPDFReal 0 1 (w / s)) : ℝ) : ℂ) * H (x, r * x + w) := by
    rw [← integral_add_left_eq_self
      (fun y : ℝ => (((s⁻¹ * gaussianPDFReal 0 1 ((y - r * x) / s)) : ℝ) : ℂ) * H (x, y))
      (r * x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    have hsub : r * x + w - r * x = w := by ring
    rw [hsub]
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left
    (fun w : ℝ => (((s⁻¹ * gaussianPDFReal 0 1 (w / s)) : ℝ) : ℂ) * H (x, r * x + w)) s
  rw [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul] at hscale
  have hcancel :
      (∫ w : ℝ, (((s⁻¹ * gaussianPDFReal 0 1 (w / s)) : ℝ) : ℂ) * H (x, r * x + w)) =
        ((s : ℂ)) *
          ∫ z₂ : ℝ, (((s⁻¹ * gaussianPDFReal 0 1 ((s * z₂) / s)) : ℝ) : ℂ) *
            H (x, r * x + s * z₂) := by
    rw [hscale, ← mul_assoc]
    have hsc : ((s : ℂ) * ((s⁻¹ : ℝ) : ℂ)) = 1 := by
      push_cast; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_ne)
    rw [hsc, one_mul]
  rw [hcancel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₂ => ?_)
  dsimp [Hs, bivarShear, s, Complex.real_smul]
  have hdiv : √(1 - r ^ 2) * z₂ / √(1 - r ^ 2) = z₂ :=
    mul_div_cancel_left₀ z₂ hs_ne
  rw [hdiv]
  push_cast
  have hsc : ((√(1 - r ^ 2) : ℂ) * (√(1 - r ^ 2) : ℂ)⁻¹) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_ne)
  calc
    (gaussianPDFReal 0 1 z₂ : ℂ) * H (x, r * x + √(1 - r ^ 2) * z₂)
        = ((√(1 - r ^ 2) : ℂ) * (√(1 - r ^ 2) : ℂ)⁻¹) *
            ((gaussianPDFReal 0 1 z₂ : ℂ) * H (x, r * x + √(1 - r ^ 2) * z₂)) := by
          rw [hsc, one_mul]
    _ = (√(1 - r ^ 2) : ℂ) *
          (((√(1 - r ^ 2) : ℂ)⁻¹ * (gaussianPDFReal 0 1 z₂ : ℂ)) *
            H (x, r * x + √(1 - r ^ 2) * z₂)) := by ring

/-! ## Multi-Stream Auxiliary Density Products, Analytic Continuation, and Partial Majorants -/

private lemma integrable_prod_mul_general {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ} {g : β → ℝ} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : α × β => f p.1 * g p.2) (μ.prod ν) := by
  refine integrable_prod_iff
    ((hf.aestronglyMeasurable.comp_fst).mul (hg.aestronglyMeasurable.comp_snd)) |>.mpr ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x => hg.const_mul (f x)
  · change Integrable (fun x : α => ∫ y : β, ‖f x * g y‖ ∂ν) μ
    have hfn : (fun x : α => ∫ y : β, ‖f x * g y‖ ∂ν) =
        fun x : α => ‖f x‖ * ∫ y : β, ‖g y‖ ∂ν := by
      ext x
      simp_rw [norm_mul]
      exact integral_const_mul (‖f x‖) (fun y => ‖g y‖)
    rw [hfn]
    exact hf.norm.mul_const (∫ y : β, ‖g y‖ ∂ν)

private lemma integrable_pi_prod_real :
    ∀ (m : ℕ) (g : Fin m → (ℝ × ℝ) → ℝ),
      (∀ i : Fin m, Integrable (g i)) →
      Integrable (fun x : Fin m → ℝ × ℝ => ∏ i : Fin m, g i (x i))
        (Measure.pi fun _ : Fin m => (volume : Measure (ℝ × ℝ)))
  | 0, _, _ => by
      simp
  | m + 1, g, hg => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure (ℝ × ℝ))) 0
      let P : (ℝ × ℝ) × (Fin m → ℝ × ℝ) → ℝ :=
        fun p => g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j)
      have hP_int : Integrable P
          ((volume : Measure (ℝ × ℝ)).prod
            (Measure.pi fun _ : Fin m => (volume : Measure (ℝ × ℝ)))) :=
        integrable_prod_mul_general (hg 0) (integrable_pi_prod_real m (fun j => g j.succ)
          (fun j => hg j.succ))
      have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding (g := P)).mpr hP_int
      refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp [P, e, MeasurableEquiv.piFinSuccAbove]
      rw [Fin.prod_univ_succ]
      rfl

private lemma integral_pi_bivarStdGaussian_eq_complexPairDensity :
    ∀ (m : ℕ) {Ψ : (Fin m → ℝ × ℝ) → ℂ},
      Measurable Ψ →
      ∀ {M : ℝ}, 0 ≤ M → (∀ x, ‖Ψ x‖ ≤ M) →
      ∀ {σ : ℝ}, |σ| < 1 →
      (∫ x, Ψ x ∂(Measure.pi fun _ : Fin m => bivarStdGaussian σ)) =
        ∫ x, Ψ x * (∏ i : Fin m, complexPairDensityDeriv 0 (σ : ℂ) (x i))
          ∂(Measure.pi fun _ : Fin m => (volume : Measure (ℝ × ℝ)))
  | 0, Ψ, _, _, _, _, σ, _ => by
      have hconst : ∀ x : Fin 0 → ℝ × ℝ, Ψ x = Ψ Fin.elim0 := fun x =>
        congrArg Ψ (Subsingleton.elim x Fin.elim0)
      simp_rw [hconst]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      have hpi_univ : (Set.univ : Set (Fin 0 → ℝ × ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
        ext x; simp
      have hu1 : (Measure.pi fun _ : Fin 0 => bivarStdGaussian σ).real Set.univ = 1 := by
        rw [Measure.real, hpi_univ, Measure.pi_pi]
        simp
      have hu2 : (Measure.pi fun _ : Fin 0 => (volume : Measure (ℝ × ℝ))).real Set.univ = 1 := by
        rw [Measure.real, hpi_univ, Measure.pi_pi]
        simp
      rw [integral_const, integral_const, hu1, hu2]
  | m + 1, Ψ, hΨ_meas, M, hM, hΨ_bd, σ, hσ => by
      have hσ_re : |((σ : ℂ).re)| < 1 := by simpa using hσ
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ × ℝ) 0
      have hmpG := measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => bivarStdGaussian σ) 0
      have hmpL := measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure (ℝ × ℝ))) 0
      -- Transform LHS via `e`
      let Ψe : (ℝ × ℝ) × (Fin m → ℝ × ℝ) → ℂ := fun p => Ψ (e.symm p)
      have hΨe_meas : Measurable Ψe := hΨ_meas.comp e.symm.measurable
      have hΨe_bd : ∀ p, ‖Ψe p‖ ≤ M := fun p => hΨ_bd (e.symm p)
      have hlhs_e :
          (∫ x, Ψ x ∂(Measure.pi fun _ : Fin (m + 1) => bivarStdGaussian σ)) =
            ∫ p, Ψe p ∂((bivarStdGaussian σ).prod
              (Measure.pi fun _ : Fin m => bivarStdGaussian σ)) := by
        rw [← hmpG.integral_comp e.measurableEmbedding Ψe]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp [Ψe]; rw [e.symm_apply_apply]
      have hΨe_intG :
          Integrable Ψe ((bivarStdGaussian σ).prod
            (Measure.pi fun _ : Fin m => bivarStdGaussian σ)) :=
        Integrable.of_bound hΨe_meas.aestronglyMeasurable M
          (Filter.Eventually.of_forall hΨe_bd)
      rw [hlhs_e, integral_prod Ψe hΨe_intG]
      -- Transform RHS via `e`
      let Ge : (ℝ × ℝ) × (Fin m → ℝ × ℝ) → ℂ := fun p =>
        Ψe p * (complexPairDensityDeriv 0 (σ : ℂ) p.1 *
          ∏ j : Fin m, complexPairDensityDeriv 0 (σ : ℂ) (p.2 j))
      have hrhs_e :
          (∫ x, Ψ x * (∏ i : Fin (m + 1), complexPairDensityDeriv 0 (σ : ℂ) (x i))
              ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure (ℝ × ℝ)))) =
            ∫ p, Ge p ∂((volume : Measure (ℝ × ℝ)).prod
              (Measure.pi fun _ : Fin m => (volume : Measure (ℝ × ℝ)))) := by
        rw [← hmpL.integral_comp e.measurableEmbedding Ge]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp [Ge, Ψe]
        rw [e.symm_apply_apply, Fin.prod_univ_succ]
        rfl
      have hGe_intL :
          Integrable Ge ((volume : Measure (ℝ × ℝ)).prod
            (Measure.pi fun _ : Fin m => (volume : Measure (ℝ × ℝ)))) := by
        have hdom := integrable_prod_mul_general
          ((integrable_complexPairDensityDeriv 0 hσ_re).norm.const_mul M)
          (integrable_pi_prod_real m
            (fun _ => fun q => ‖complexPairDensityDeriv 0 (σ : ℂ) q‖)
            (fun _ => (integrable_complexPairDensityDeriv 0 hσ_re).norm))
        have hGe_meas : Measurable Ge := by
          refine hΨe_meas.mul (Measurable.mul ?_ ?_)
          · exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
              Continuous (complexPairDensityDeriv 0 (σ : ℂ))).measurable.comp measurable_fst
          · refine Finset.measurable_prod Finset.univ fun j _ => ?_
            exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
              Continuous (complexPairDensityDeriv 0 (σ : ℂ))).measurable.comp
              ((measurable_pi_apply j).comp measurable_snd)
        refine hdom.mono' hGe_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
        dsimp [Ge]
        rw [norm_mul, norm_mul, norm_prod]
        calc
          ‖Ψe p‖ * (‖complexPairDensityDeriv 0 (σ : ℂ) p.1‖ *
              ∏ j : Fin m, ‖complexPairDensityDeriv 0 (σ : ℂ) (p.2 j)‖)
              ≤ M * (‖complexPairDensityDeriv 0 (σ : ℂ) p.1‖ *
                  ∏ j : Fin m, ‖complexPairDensityDeriv 0 (σ : ℂ) (p.2 j)‖) :=
                mul_le_mul_of_nonneg_right (hΨe_bd p) (by positivity)
          _ = (M * ‖complexPairDensityDeriv 0 (σ : ℂ) p.1‖) *
                ∏ j : Fin m, ‖complexPairDensityDeriv 0 (σ : ℂ) (p.2 j)‖ := by ring
      rw [hrhs_e, integral_prod Ge hGe_intL]
      -- Apply induction hypothesis inside for each `q₀ : ℝ × ℝ`, then `integral_bivarStdGaussian_eq_complexPairDensity` outside!
      let innerG : ℝ × ℝ → ℂ := fun q₀ =>
        ∫ tail, Ψe (q₀, tail) ∂(Measure.pi fun _ : Fin m => bivarStdGaussian σ)
      have hinner_eq : ∀ q₀ : ℝ × ℝ,
          innerG q₀ =
            ∫ tail, Ψe (q₀, tail) *
              (∏ j : Fin m, complexPairDensityDeriv 0 (σ : ℂ) (tail j))
              ∂(Measure.pi fun _ : Fin m => (volume : Measure (ℝ × ℝ))) := fun q₀ =>
        integral_pi_bivarStdGaussian_eq_complexPairDensity m
          (hΨe_meas.comp (measurable_const.prodMk measurable_id))
          hM (fun tail => hΨe_bd (q₀, tail)) hσ
      have hinner_meas : Measurable innerG :=
        hΨe_meas.stronglyMeasurable.integral_prod_right'.measurable
      have hinner_bd : ∀ q₀ : ℝ × ℝ, ‖innerG q₀‖ ≤ M := by
        intro q₀
        dsimp [innerG]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc
          (∫ tail, ‖Ψe (q₀, tail)‖ ∂(Measure.pi fun _ : Fin m => bivarStdGaussian σ))
              ≤ ∫ _, M ∂(Measure.pi fun _ : Fin m => bivarStdGaussian σ) :=
                integral_mono
                  (Integrable.of_bound
                    (hΨe_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
                    (Filter.Eventually.of_forall fun tail => hΨe_bd (q₀, tail))).norm
                  (integrable_const M) (fun tail => hΨe_bd (q₀, tail))
          _ = M := by simp
      change (∫ q₀, innerG q₀ ∂(bivarStdGaussian σ)) = _
      rw [integral_bivarStdGaussian_eq_complexPairDensity hinner_meas hM hinner_bd hσ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q₀ => ?_)
      dsimp only
      rw [hinner_eq q₀, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun tail => ?_)
      dsimp [Ge]
      ring

/-- Number of times auxiliary stream `i : Fin mAux` is selected by tuple `ι : Fin s → Fin mAux`. -/
def auxIndexCount {mAux s : ℕ} (ι : Fin s → Fin mAux) (i : Fin mAux) : ℕ :=
  (Finset.univ.filter (fun k : Fin s => ι k = i)).card

/-- Joint `mAux`-stream `s`-th derivative `L¹` majorant
`D_s^{[mAux]}(b) = ∑_{ι : Fin s → Fin mAux} ∏_{i : Fin mAux} D_{#ι⁻¹(i)}(b)`. -/
def auxDensityMajorant (mAux s : ℕ) (D : ℕ → ℝ) : ℝ :=
  ∑ ι : Fin s → Fin mAux, ∏ i : Fin mAux, D (auxIndexCount ι i)

lemma auxDensityMajorant_nonneg (mAux s : ℕ) {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) :
    0 ≤ auxDensityMajorant mAux s D :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hD _

private lemma auxIndexCount_cons {mAux s : ℕ} (i₀ : Fin mAux) (ι : Fin s → Fin mAux)
    (i : Fin mAux) :
    auxIndexCount (Fin.cons i₀ ι) i = auxIndexCount ι i + if i₀ = i then 1 else 0 := by
  unfold auxIndexCount
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases h : i₀ = i <;> simp [h, Nat.add_comm]

/-- Product Lebesgue measure `(volume : Measure (ℝ × ℝ)) × (Measure.pi fun _ => volume)` on
`(1 + mAux)` bivariate streams. -/
private def multiStreamLebesgue (mAux : ℕ) :
    Measure ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) :=
  (volume : Measure (ℝ × ℝ)).prod
    (Measure.pi fun _ : Fin mAux => (volume : Measure (ℝ × ℝ)))

private def signProdComplex {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    (ω : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) : ℂ :=
  (((realSign (ω.1.1 + Φ (fun i => (ω.2 i).1)) *
    realSign (ω.1.2 + Φ (fun i => (ω.2 i).2))) : ℝ) : ℂ)

private lemma measurable_signProdComplex {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) : Measurable (signProdComplex Φ) := by
  unfold signProdComplex
  refine Complex.continuous_ofReal.measurable.comp (Measurable.mul ?_ ?_)
  · refine measurable_realSign.comp (Measurable.add ?_ (hΦ.comp ?_))
    · exact measurable_fst.comp measurable_fst
    · exact Measurable.of_eval fun i =>
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  · refine measurable_realSign.comp (Measurable.add ?_ (hΦ.comp ?_))
    · exact measurable_snd.comp measurable_fst
    · exact Measurable.of_eval fun i =>
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)

private lemma norm_signProdComplex_le_one {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    (ω : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) : ‖signProdComplex Φ ω‖ ≤ 1 := by
  unfold signProdComplex
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_mul_realSign_le_one _ _

/-- Analytically continued `(p, s)`-th partial integral representation of
`complexMehlerPartial Φ p s a b` for `|a.re| < 1` and `|b.re| < 1`. -/
def complexDensityIntegral {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    (p s : ℕ) (a b : ℂ) : ℂ :=
  ((π / 2 : ℝ) : ℂ) * ∑ ι : Fin s → Fin mAux,
    ∫ ω,
      signProdComplex Φ ω *
        complexPairDensityDeriv p a ω.1 *
        (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i))
      ∂(multiStreamLebesgue mAux)

private lemma integrable_multiStream_densityTerm {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (p : ℕ) (ord : Fin mAux → ℕ)
    {a b : ℂ} (ha : |a.re| < 1) (hb : |b.re| < 1) :
    Integrable
      (fun ω : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ) =>
        signProdComplex Φ ω *
          complexPairDensityDeriv p a ω.1 *
          (∏ i : Fin mAux, complexPairDensityDeriv (ord i) b (ω.2 i)))
      (multiStreamLebesgue mAux) := by
  have hdom := integrable_prod_mul_general
    (integrable_complexPairDensityDeriv p ha).norm
    (integrable_pi_prod_real mAux
      (fun i q => ‖complexPairDensityDeriv (ord i) b q‖)
      (fun i => (integrable_complexPairDensityDeriv (ord i) hb).norm))
  have hmeas : Measurable
      (fun ω : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ) =>
        signProdComplex Φ ω *
          complexPairDensityDeriv p a ω.1 *
          (∏ i : Fin mAux, complexPairDensityDeriv (ord i) b (ω.2 i))) := by
    refine ((measurable_signProdComplex hΦ).mul ?_).mul ?_
    · exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
        Continuous (complexPairDensityDeriv p a)).measurable.comp measurable_fst
    · refine Finset.measurable_prod Finset.univ fun i _ => ?_
      exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
        Continuous (complexPairDensityDeriv (ord i) b)).measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul, norm_mul, norm_prod]
  calc
    ‖signProdComplex Φ ω‖ * ‖complexPairDensityDeriv p a ω.1‖ *
        (∏ i : Fin mAux, ‖complexPairDensityDeriv (ord i) b (ω.2 i)‖)
        ≤ 1 * ‖complexPairDensityDeriv p a ω.1‖ *
            (∏ i : Fin mAux, ‖complexPairDensityDeriv (ord i) b (ω.2 i)‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (norm_signProdComplex_le_one Φ ω) (norm_nonneg _))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ‖complexPairDensityDeriv p a ω.1‖ *
          (∏ i : Fin mAux, ‖complexPairDensityDeriv (ord i) b (ω.2 i)‖) := by ring

private lemma complexMehlerPartial_zero_ofReal_eq_complexDensityIntegral
    {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ)
    {τ σ : ℝ} (hτ : |τ| < 1) (hσ : |σ| < 1) :
    complexMehlerPartial Φ 0 0 (τ : ℂ) (σ : ℂ) =
      complexDensityIntegral Φ 0 0 (τ : ℂ) (σ : ℂ) := by
  -- Evaluate LHS as `((π / 2 : ℝ) : ℂ) * ((multiGaussianSignKernel Φ τ σ : ℝ) : ℂ)`
  have hlhs : complexMehlerPartial Φ 0 0 (τ : ℂ) (σ : ℂ) =
      ((π / 2 : ℝ) : ℂ) * ((multiGaussianSignKernel Φ τ σ : ℝ) : ℂ) := by
    unfold complexMehlerPartial
    congr 1
    have hhs := (hasSum_multiGaussianSignKernel hΦ (le_of_lt hτ) (le_of_lt hσ)).tsum_eq
    rw [← hhs]
    have hsum_real : Summable (fun jb : ℕ × (Fin mAux → ℕ) =>
        (hermiteSignCoeff Φ jb) ^ 2 * (τ ^ jb.1 * σ ^ (∑ i : Fin mAux, jb.2 i))) :=
      (hasSum_multiGaussianSignKernel hΦ (le_of_lt hτ) (le_of_lt hσ)).summable
    have hof :
        (((∑' jb : ℕ × (Fin mAux → ℕ),
          (hermiteSignCoeff Φ jb) ^ 2 * (τ ^ jb.1 * σ ^ (∑ i : Fin mAux, jb.2 i)) : ℝ) : ℂ)) =
        ∑' jb : ℕ × (Fin mAux → ℕ),
          (((hermiteSignCoeff Φ jb) ^ 2 * (τ ^ jb.1 * σ ^ (∑ i : Fin mAux, jb.2 i)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.map_tsum hsum_real
    rw [hof]
    refine tsum_congr fun jb => ?_
    simp only [Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_one, one_mul]
    push_cast
    ring
  rw [hlhs]
  unfold complexDensityIntegral
  congr 1
  -- The sum over `ι : Fin 0 → Fin mAux` has a single element `Fin.elim0` with `auxIndexCount = 0`!
  have huniv : (Finset.univ : Finset (Fin 0 → Fin mAux)) = {Fin.elim0} := by
    ext ι
    rw [Finset.mem_singleton]
    exact iff_of_true (Finset.mem_univ ι) (Subsingleton.elim ι Fin.elim0)
  rw [huniv, Finset.sum_singleton]
  have hcnt0 : ∀ i : Fin mAux, auxIndexCount (Fin.elim0 : Fin 0 → Fin mAux) i = 0 := by
    intro i; unfold auxIndexCount; simp
  simp_rw [hcnt0]
  -- Match `multiGaussianSignKernel Φ τ σ` with the complex product Lebesgue integral!
  unfold multiGaussianSignKernel multiStreamBivarGaussian
  have hofReal_int :
      (((∫ q, realSign (q.1.1 + Φ (fun r => (q.2 r).1)) *
          realSign (q.1.2 + Φ (fun r => (q.2 r).2))
          ∂((bivarStdGaussian τ).prod (Measure.pi fun _ : Fin mAux => bivarStdGaussian σ))) : ℝ) : ℂ) =
      ∫ q, signProdComplex Φ q
        ∂((bivarStdGaussian τ).prod (Measure.pi fun _ : Fin mAux => bivarStdGaussian σ)) := by
    symm
    exact integral_ofReal
  rw [hofReal_int]
  have hsign_int :
      Integrable (signProdComplex Φ)
        ((bivarStdGaussian τ).prod (Measure.pi fun _ : Fin mAux => bivarStdGaussian σ)) :=
    Integrable.of_bound (measurable_signProdComplex hΦ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (norm_signProdComplex_le_one Φ))
  rw [integral_prod _ hsign_int]
  let innerG : ℝ × ℝ → ℂ := fun q₀ =>
    ∫ x, signProdComplex Φ (q₀, x) ∂(Measure.pi fun _ : Fin mAux => bivarStdGaussian σ)
  have hinner_eq : ∀ q₀ : ℝ × ℝ,
      innerG q₀ =
        ∫ x, signProdComplex Φ (q₀, x) *
          (∏ i : Fin mAux, complexPairDensityDeriv 0 (σ : ℂ) (x i))
          ∂(Measure.pi fun _ : Fin mAux => (volume : Measure (ℝ × ℝ))) := fun q₀ =>
    integral_pi_bivarStdGaussian_eq_complexPairDensity mAux
      ((measurable_signProdComplex hΦ).comp (measurable_const.prodMk measurable_id))
      zero_le_one (fun x => norm_signProdComplex_le_one Φ (q₀, x)) hσ
  have hinner_meas : Measurable innerG :=
    (measurable_signProdComplex hΦ).stronglyMeasurable.integral_prod_right'.measurable
  have hinner_bd : ∀ q₀ : ℝ × ℝ, ‖innerG q₀‖ ≤ 1 := by
    intro q₀
    dsimp [innerG]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      (∫ x, ‖signProdComplex Φ (q₀, x)‖ ∂(Measure.pi fun _ : Fin mAux => bivarStdGaussian σ))
          ≤ ∫ _, (1 : ℝ) ∂(Measure.pi fun _ : Fin mAux => bivarStdGaussian σ) :=
            integral_mono
              (Integrable.of_bound
                ((measurable_signProdComplex hΦ).comp
                  (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
                (Filter.Eventually.of_forall fun x => norm_signProdComplex_le_one Φ (q₀, x))).norm
              (integrable_const 1) (fun x => norm_signProdComplex_le_one Φ (q₀, x))
      _ = 1 := by simp
  change (∫ q₀, innerG q₀ ∂(bivarStdGaussian τ)) = _
  rw [integral_bivarStdGaussian_eq_complexPairDensity hinner_meas zero_le_one hinner_bd hτ]
  have hrhs_int :
      Integrable
        (fun ω : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ) =>
          signProdComplex Φ ω *
            complexPairDensityDeriv 0 (τ : ℂ) ω.1 *
            (∏ i : Fin mAux, complexPairDensityDeriv 0 (σ : ℂ) (ω.2 i)))
        (multiStreamLebesgue mAux) :=
    integrable_multiStream_densityTerm hΦ 0 (fun _ => 0)
      (by simpa using hτ) (by simpa using hσ)
  unfold multiStreamLebesgue at hrhs_int ⊢
  rw [integral_prod _ hrhs_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q₀ => ?_)
  dsimp only
  rw [hinner_eq q₀, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  ring

private lemma hasDerivAt_pow_complex_sub_one (z : ℂ) :
    ∀ m : ℕ, HasDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * z ^ (m - 1)) z
  | 0 => by simpa using hasDerivAt_const z (1 : ℂ)
  | 1 => by simpa using hasDerivAt_id' z
  | k + 2 => by
      have ih := hasDerivAt_pow_complex_sub_one z (k + 1)
      have hprod := ih.mul (hasDerivAt_id' z)
      have hfn : ((fun w : ℂ => w ^ (k + 1)) * fun w : ℂ => w) = fun w : ℂ => w ^ (k + 2) := by
        ext w; simp [pow_succ]
      rw [hfn] at hprod
      convert hprod using 1
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ]
      ring

private lemma descFactorial_mul_pow_sub_bounded_local (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ((m.descFactorial k : ℕ) : ℝ) * r ^ (m - k) ≤ M := by
  have hgeom : Summable (fun m : ℕ => (m : ℝ) ^ k * r ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one k
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
  refine ⟨r⁻¹ ^ k * ∑' m : ℕ, (m : ℝ) ^ k * r ^ m,
    mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity), fun m => ?_⟩
  by_cases hlt : m < k
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  · have hkm : k ≤ m := Nat.not_lt.mp hlt
    have hpow : r ^ (m - k) = r⁻¹ ^ k * r ^ m := by
      have hsplit : r ^ m = r ^ k * r ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hr0), one_pow, one_mul]
    have hdesc : ((m.descFactorial k : ℕ) : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow m k
    calc
      ((m.descFactorial k : ℕ) : ℝ) * r ^ (m - k)
          ≤ (m : ℝ) ^ k * r ^ (m - k) :=
            mul_le_mul_of_nonneg_right hdesc (pow_nonneg (le_of_lt hr0) _)
      _ = r⁻¹ ^ k * ((m : ℝ) ^ k * r ^ m) := by rw [hpow]; ring
      _ ≤ r⁻¹ ^ k * ∑' n : ℕ, (n : ℝ) ^ k * r ^ n :=
            mul_le_mul_of_nonneg_left
              (hgeom.le_tsum m fun _ _ => by positivity) (by positivity)

theorem hasDerivAt_complexMehlerPartial_fst {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (p s : ℕ) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    HasDerivAt (fun w : ℂ => complexMehlerPartial Φ p s w b)
      (complexMehlerPartial Φ (p + 1) s a b) a := by
  let r₀ : ℝ := (1 + max ‖a‖ ‖b‖) / 2
  have hmax_lt : max ‖a‖ ‖b‖ < 1 := max_lt ha hb
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    have : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
    linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have ha_lt_r₀ : ‖a‖ < r₀ := by
    dsimp [r₀]
    have : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
    linarith
  have hb_le_r₀ : ‖b‖ ≤ r₀ := by
    dsimp [r₀]
    have : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
    linarith
  rcases descFactorial_mul_pow_sub_bounded_local (p + 1) hr₀_pos hr₀_lt with ⟨Mp1, hMp1, hbp1⟩
  rcases descFactorial_mul_pow_sub_bounded_local s hr₀_pos hr₀_lt with ⟨Ms, _hMs, hbs⟩
  let term : ℕ → (ℕ × (Fin mAux → ℕ)) → ℂ → ℂ := fun q jb w =>
    (((jb.1.descFactorial q * (∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℂ) *
      (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
      w ^ (jb.1 - q) * b ^ ((∑ i : Fin mAux, jb.2 i) - s)
  let u : (ℕ × (Fin mAux → ℕ)) → ℝ := fun jb => (Mp1 * Ms) * (hermiteSignCoeff Φ jb) ^ 2
  have hu : Summable u := (summable_hermiteSignCoeff_sq hΦ).mul_left (Mp1 * Ms)
  have hg_deriv : ∀ jb, ∀ w ∈ Metric.ball (0 : ℂ) r₀,
      HasDerivAt (term p jb) (term (p + 1) jb w) w := by
    intro jb w _
    let d : ℕ := ∑ i : Fin mAux, jb.2 i
    have hdw := hasDerivAt_pow_complex_sub_one w (jb.1 - p)
    have hmul := (hdw.const_mul
      (((jb.1.descFactorial p * d.descFactorial s : ℕ) : ℂ) *
        (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ))).mul_const (b ^ (d - s))
    have hfn :
        (fun y : ℂ =>
          ((((jb.1.descFactorial p * d.descFactorial s : ℕ) : ℂ) *
            (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) * y ^ (jb.1 - p)) * b ^ (d - s)) =
        term p jb := rfl
    rw [hfn] at hmul
    convert hmul using 1
    dsimp [term, d]
    rw [Nat.sub_sub jb.1 p 1]
    push_cast
    ring
  have hg'_bd : ∀ jb, ∀ w ∈ Metric.ball (0 : ℂ) r₀, ‖term (p + 1) jb w‖ ≤ u jb := by
    intro jb w hw
    have hw_le : ‖w‖ ≤ r₀ := le_of_lt (by simpa using hw)
    dsimp [term, u]
    have hc : ‖(((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)‖ = (hermiteSignCoeff Φ jb) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc, norm_pow, norm_pow, Nat.cast_mul]
    have h1 : ((jb.1.descFactorial (p + 1) : ℕ) : ℝ) * ‖w‖ ^ (jb.1 - (p + 1)) ≤ Mp1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le _)
        (Nat.cast_nonneg _)).trans (hbp1 jb.1)
    have h2 : (((∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℝ) *
        ‖b‖ ^ ((∑ i : Fin mAux, jb.2 i) - s) ≤ Ms :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg b) hb_le_r₀ _)
        (Nat.cast_nonneg _)).trans (hbs _)
    calc
      ((jb.1.descFactorial (p + 1) : ℕ) : ℝ) *
          (((∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℝ) *
          (hermiteSignCoeff Φ jb) ^ 2 * ‖w‖ ^ (jb.1 - (p + 1)) *
          ‖b‖ ^ ((∑ i : Fin mAux, jb.2 i) - s)
          = ((((jb.1.descFactorial (p + 1) : ℕ) : ℝ) * ‖w‖ ^ (jb.1 - (p + 1))) *
              ((((∑ i : Fin mAux, jb.2 i).descFactorial s : ℕ) : ℝ) *
                ‖b‖ ^ ((∑ i : Fin mAux, jb.2 i) - s))) * (hermiteSignCoeff Φ jb) ^ 2 := by ring
      _ ≤ (Mp1 * Ms) * (hermiteSignCoeff Φ jb) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hMp1) (sq_nonneg _)
  have ha_mem : a ∈ Metric.ball (0 : ℂ) r₀ := by simpa using ha_lt_r₀
  have hsum_a : Summable (fun jb => term p jb a) :=
    summable_complexMehlerPartial_term hΦ p s hr₀_pos hr₀_lt (le_of_lt ha_lt_r₀) hb_le_r₀
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r₀).isPreconnected hg_deriv hg'_bd ha_mem hsum_a ha_mem
  exact htsum.const_mul ((π / 2 : ℝ) : ℂ)

theorem hasDerivAt_complexMehlerPartial_snd {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (p s : ℕ) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    HasDerivAt (fun w : ℂ => complexMehlerPartial Φ p s a w)
      (complexMehlerPartial Φ p (s + 1) a b) b := by
  let r₀ : ℝ := (1 + max ‖a‖ ‖b‖) / 2
  have hmax_lt : max ‖a‖ ‖b‖ < 1 := max_lt ha hb
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    have : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
    linarith
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have ha_le_r₀ : ‖a‖ ≤ r₀ := by
    dsimp [r₀]
    have : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
    linarith
  have hb_lt_r₀ : ‖b‖ < r₀ := by
    dsimp [r₀]
    have : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
    linarith
  rcases descFactorial_mul_pow_sub_bounded_local p hr₀_pos hr₀_lt with ⟨Mp, hMp, hbp⟩
  rcases descFactorial_mul_pow_sub_bounded_local (s + 1) hr₀_pos hr₀_lt with ⟨Ms1, _hMs1, hbs1⟩
  let term : ℕ → (ℕ × (Fin mAux → ℕ)) → ℂ → ℂ := fun q jb w =>
    (((jb.1.descFactorial p * (∑ i : Fin mAux, jb.2 i).descFactorial q : ℕ) : ℂ) *
      (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) *
      a ^ (jb.1 - p) * w ^ ((∑ i : Fin mAux, jb.2 i) - q)
  let u : (ℕ × (Fin mAux → ℕ)) → ℝ := fun jb => (Mp * Ms1) * (hermiteSignCoeff Φ jb) ^ 2
  have hu : Summable u := (summable_hermiteSignCoeff_sq hΦ).mul_left (Mp * Ms1)
  have hg_deriv : ∀ jb, ∀ w ∈ Metric.ball (0 : ℂ) r₀,
      HasDerivAt (term s jb) (term (s + 1) jb w) w := by
    intro jb w _
    let d : ℕ := ∑ i : Fin mAux, jb.2 i
    have hdw := hasDerivAt_pow_complex_sub_one w (d - s)
    have hmul := hdw.const_mul
      ((((jb.1.descFactorial p * d.descFactorial s : ℕ) : ℂ) *
        (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) * a ^ (jb.1 - p))
    have hfn :
        (fun y : ℂ =>
          ((((jb.1.descFactorial p * d.descFactorial s : ℕ) : ℂ) *
            (((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)) * a ^ (jb.1 - p)) * y ^ (d - s)) =
        term s jb := rfl
    rw [hfn] at hmul
    convert hmul using 1
    have hd_eq : (∑ i : Fin mAux, jb.2 i) = d := rfl
    dsimp [term]
    rw [hd_eq, Nat.sub_sub d s 1]
    push_cast
    ring
  have hg'_bd : ∀ jb, ∀ w ∈ Metric.ball (0 : ℂ) r₀, ‖term (s + 1) jb w‖ ≤ u jb := by
    intro jb w hw
    have hw_le : ‖w‖ ≤ r₀ := le_of_lt (by simpa using hw)
    dsimp [term, u]
    have hc : ‖(((hermiteSignCoeff Φ jb) ^ 2 : ℝ) : ℂ)‖ = (hermiteSignCoeff Φ jb) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, hc, norm_pow, norm_pow, Nat.cast_mul]
    have h1 : ((jb.1.descFactorial p : ℕ) : ℝ) * ‖a‖ ^ (jb.1 - p) ≤ Mp :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg a) ha_le_r₀ _)
        (Nat.cast_nonneg _)).trans (hbp jb.1)
    have h2 : (((∑ i : Fin mAux, jb.2 i).descFactorial (s + 1) : ℕ) : ℝ) *
        ‖w‖ ^ ((∑ i : Fin mAux, jb.2 i) - (s + 1)) ≤ Ms1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_le _)
        (Nat.cast_nonneg _)).trans (hbs1 _)
    calc
      ((jb.1.descFactorial p : ℕ) : ℝ) *
          (((∑ i : Fin mAux, jb.2 i).descFactorial (s + 1) : ℕ) : ℝ) *
          (hermiteSignCoeff Φ jb) ^ 2 * ‖a‖ ^ (jb.1 - p) *
          ‖w‖ ^ ((∑ i : Fin mAux, jb.2 i) - (s + 1))
          = ((((jb.1.descFactorial p : ℕ) : ℝ) * ‖a‖ ^ (jb.1 - p)) *
              ((((∑ i : Fin mAux, jb.2 i).descFactorial (s + 1) : ℕ) : ℝ) *
                ‖w‖ ^ ((∑ i : Fin mAux, jb.2 i) - (s + 1)))) * (hermiteSignCoeff Φ jb) ^ 2 := by
            ring
      _ ≤ (Mp * Ms1) * (hermiteSignCoeff Φ jb) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) hMp) (sq_nonneg _)
  have hb_mem : b ∈ Metric.ball (0 : ℂ) r₀ := by simpa using hb_lt_r₀
  have hsum_b : Summable (fun jb => term s jb b) :=
    summable_complexMehlerPartial_term hΦ p s hr₀_pos hr₀_lt ha_le_r₀ (le_of_lt hb_lt_r₀)
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) r₀).isPreconnected hg_deriv hg'_bd hb_mem hsum_b hb_mem
  exact htsum.const_mul ((π / 2 : ℝ) : ℂ)

private lemma hasDerivAt_complexDensityIntegral_fst {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (p s : ℕ) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    HasDerivAt (fun w : ℂ => complexDensityIntegral Φ p s w b)
      (complexDensityIntegral Φ (p + 1) s a b) a := by
  let r₀ : ℝ := (1 + ‖a‖) / 2
  have hr₀_nn : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have ha_mem : a ∈ Metric.ball (0 : ℂ) r₀ := by
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [r₀]; linarith
  have hs_nhds : Metric.ball (0 : ℂ) r₀ ∈ nhds a :=
    Metric.isOpen_ball.mem_nhds ha_mem
  have hb_re : |b.re| < 1 := (Complex.abs_re_le_norm b).trans_lt hb
  have ha_re : |a.re| < 1 := (Complex.abs_re_le_norm a).trans_lt ha
  unfold complexDensityIntegral
  suffices hterm : ∀ ι ∈ (Finset.univ : Finset (Fin s → Fin mAux)),
      HasDerivAt
        (fun w : ℂ =>
          ∫ ω,
            signProdComplex Φ ω *
              complexPairDensityDeriv p w ω.1 *
              (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i))
            ∂(multiStreamLebesgue mAux))
        (∫ ω,
          signProdComplex Φ ω *
            complexPairDensityDeriv (p + 1) a ω.1 *
            (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i))
          ∂(multiStreamLebesgue mAux)) a by
    exact (HasDerivAt.fun_sum hterm).const_mul ((π / 2 : ℝ) : ℂ)
  intro ι _
  let F : ℂ → ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) → ℂ := fun w ω =>
    signProdComplex Φ ω *
      complexPairDensityDeriv p w ω.1 *
      (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i))
  let F' : ℂ → ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) → ℂ := fun w ω =>
    signProdComplex Φ ω *
      complexPairDensityDeriv (p + 1) w ω.1 *
      (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i))
  let c : ℝ := (1 - r₀) / 16
  have hc : 0 < c := by dsimp [c]; linarith
  let bound : ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) → ℝ := fun ω =>
    (pairEnvelopeConst (p + 1) r₀ *
      (Real.exp (-c * ω.1.1 ^ 2) * Real.exp (-c * ω.1.2 ^ 2))) *
      (∏ i : Fin mAux, ‖complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i)‖)
  have hbound_int : Integrable bound (multiStreamLebesgue mAux) := by
    unfold multiStreamLebesgue
    have h1 : Integrable (fun q : ℝ × ℝ =>
        pairEnvelopeConst (p + 1) r₀ * (Real.exp (-c * q.1 ^ 2) * Real.exp (-c * q.2 ^ 2))) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      have hp := integrable_prod_mul_real
        ((integrable_exp_neg_mul_sq hc).const_mul (pairEnvelopeConst (p + 1) r₀))
        (integrable_exp_neg_mul_sq hc)
      exact hp.congr (Filter.Eventually.of_forall fun q => by dsimp; ring)
    exact integrable_prod_mul_general h1
      (integrable_pi_prod_real mAux
        (fun i q => ‖complexPairDensityDeriv (auxIndexCount ι i) b q‖)
        (fun i => (integrable_complexPairDensityDeriv (auxIndexCount ι i) hb_re).norm))
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (multiStreamLebesgue mAux) := by
    intro w
    refine (((measurable_signProdComplex hΦ).mul ?_).mul ?_).aestronglyMeasurable
    · exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
        Continuous (complexPairDensityDeriv p w)).measurable.comp measurable_fst
    · refine Finset.measurable_prod Finset.univ fun i _ => ?_
      exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
        Continuous (complexPairDensityDeriv (auxIndexCount ι i) b)).measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)
  have hF'_meas : AEStronglyMeasurable (F' a) (multiStreamLebesgue mAux) := by
    refine (((measurable_signProdComplex hΦ).mul ?_).mul ?_).aestronglyMeasurable
    · exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
        Continuous (complexPairDensityDeriv (p + 1) a)).measurable.comp measurable_fst
    · refine Finset.measurable_prod Finset.univ fun i _ => ?_
      exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
        Continuous (complexPairDensityDeriv (auxIndexCount ι i) b)).measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (Filter.Eventually.of_forall hF_meas)
    (integrable_multiStream_densityTerm hΦ p (auxIndexCount ι) ha_re hb_re)
    hF'_meas
    (Filter.Eventually.of_forall fun ω w hw => by
      have hw_le : ‖w‖ ≤ r₀ := le_of_lt (by simpa using hw)
      dsimp [F', bound, c]
      rw [norm_mul, norm_mul, norm_prod]
      have hb_env := norm_complexPairDensityDeriv_le_envelope (p + 1) hr₀_nn hr₀_lt hw_le ω.1
      calc
        ‖signProdComplex Φ ω‖ * ‖complexPairDensityDeriv (p + 1) w ω.1‖ *
            (∏ i : Fin mAux, ‖complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i)‖)
            ≤ 1 * (pairEnvelopeConst (p + 1) r₀ *
                (Real.exp (-((1 - r₀) / 16) * ω.1.1 ^ 2) *
                  Real.exp (-((1 - r₀) / 16) * ω.1.2 ^ 2))) *
                (∏ i : Fin mAux, ‖complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i)‖) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (norm_signProdComplex_le_one Φ ω) hb_env (norm_nonneg _) zero_le_one)
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = _ := by ring)
    hbound_int
    (Filter.Eventually.of_forall fun ω w hw => by
      have hw_re : |w.re| < 1 :=
        (Complex.abs_re_le_norm w).trans_lt ((by simpa using hw : ‖w‖ < r₀).trans hr₀_lt)
      dsimp [F, F']
      have hd := ((hasDerivAt_complexPairDensityDeriv p hw_re ω.1).const_mul
        (signProdComplex Φ ω)).mul_const
        (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i))
      exact hd)).2

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
      exact mul_le_mul
        (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        hga

private lemma hasDerivAt_prod_auxDensity {mAux : ℕ} (ord : Fin mAux → ℕ)
    {b : ℂ} (hb_re : |b.re| < 1) (x : Fin mAux → ℝ × ℝ) :
    HasDerivAt
      (fun w : ℂ => ∏ i : Fin mAux, complexPairDensityDeriv (ord i) w (x i))
      (∑ i₀ : Fin mAux,
        ∏ i : Fin mAux,
          complexPairDensityDeriv (ord i + if i₀ = i then 1 else 0) b (x i)) b := by
  have hd := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin mAux)))
    (f := fun i w => complexPairDensityDeriv (ord i) w (x i))
    (f' := fun i => complexPairDensityDeriv (ord i + 1) b (x i))
    (fun i _ => hasDerivAt_complexPairDensityDeriv (ord i) hb_re (x i))
  have hfn :
      (∏ i ∈ (Finset.univ : Finset (Fin mAux)), fun w : ℂ =>
        complexPairDensityDeriv (ord i) w (x i)) =
      fun w : ℂ => ∏ i : Fin mAux, complexPairDensityDeriv (ord i) w (x i) := by
    ext w; simp
  rw [hfn] at hd
  convert hd using 1
  refine Finset.sum_congr rfl fun i₀ _ => ?_
  rw [smul_eq_mul, mul_comm,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin mAux))
      (fun i => complexPairDensityDeriv (ord i + if i₀ = i then 1 else 0) b (x i))
      (Finset.mem_univ i₀)]
  simp only [ ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i₀ ≠ i := fun h => (Finset.mem_erase.mp hi).1 h.symm
  simp [hne]

private lemma hasDerivAt_complexDensityIntegral_snd {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (p s : ℕ) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    HasDerivAt (fun w : ℂ => complexDensityIntegral Φ p s a w)
      (complexDensityIntegral Φ p (s + 1) a b) b := by
  let r₀ : ℝ := (1 + ‖b‖) / 2
  have hr₀_nn : 0 ≤ r₀ := by dsimp [r₀]; positivity
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
  have hb_mem : b ∈ Metric.ball (0 : ℂ) r₀ := by
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [r₀]; linarith
  have hs_nhds : Metric.ball (0 : ℂ) r₀ ∈ nhds b :=
    Metric.isOpen_ball.mem_nhds hb_mem
  have ha_re : |a.re| < 1 := (Complex.abs_re_le_norm a).trans_lt ha
  have hb_re : |b.re| < 1 := (Complex.abs_re_le_norm b).trans_lt hb
  let c : ℝ := (1 - r₀) / 16
  have hc : 0 < c := by dsimp [c]; linarith
  -- Differentiate each `ι : Fin s → Fin mAux` term under the integral sign
  have hterm : ∀ ι : Fin s → Fin mAux,
      HasDerivAt
        (fun w : ℂ =>
          ∫ ω,
            signProdComplex Φ ω *
              complexPairDensityDeriv p a ω.1 *
              (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) w (ω.2 i))
            ∂(multiStreamLebesgue mAux))
        (∑ i₀ : Fin mAux,
          ∫ ω,
            signProdComplex Φ ω *
              complexPairDensityDeriv p a ω.1 *
              (∏ i : Fin mAux,
                complexPairDensityDeriv (auxIndexCount ι i + if i₀ = i then 1 else 0) b (ω.2 i))
            ∂(multiStreamLebesgue mAux)) b := by
    intro ι
    let F : ℂ → ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) → ℂ := fun w ω =>
      signProdComplex Φ ω *
        complexPairDensityDeriv p a ω.1 *
        (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) w (ω.2 i))
    let F' : ℂ → ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) → ℂ := fun w ω =>
      ∑ i₀ : Fin mAux,
        signProdComplex Φ ω *
          complexPairDensityDeriv p a ω.1 *
          (∏ i : Fin mAux,
            complexPairDensityDeriv (auxIndexCount ι i + if i₀ = i then 1 else 0) w (ω.2 i))
    let bound_i : Fin mAux → ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) → ℝ := fun i₀ ω =>
      ‖complexPairDensityDeriv p a ω.1‖ *
        (∏ i : Fin mAux,
          pairEnvelopeConst (auxIndexCount ι i + if i₀ = i then 1 else 0) r₀ *
            (Real.exp (-c * (ω.2 i).1 ^ 2) * Real.exp (-c * (ω.2 i).2 ^ 2)))
    let bound : ((ℝ × ℝ) × (Fin mAux → ℝ × ℝ)) → ℝ := fun ω =>
      ∑ i₀ : Fin mAux, bound_i i₀ ω
    have hbound_int : Integrable bound (multiStreamLebesgue mAux) := by
      refine integrable_finsetSum Finset.univ fun i₀ _ => ?_
      unfold multiStreamLebesgue
      refine integrable_prod_mul_general
        (integrable_complexPairDensityDeriv p ha_re).norm
        (integrable_pi_prod_real mAux
          (fun i q =>
            pairEnvelopeConst (auxIndexCount ι i + if i₀ = i then 1 else 0) r₀ *
              (Real.exp (-c * q.1 ^ 2) * Real.exp (-c * q.2 ^ 2)))
          (fun i => ?_))
      rw [Measure.volume_eq_prod ℝ ℝ]
      have hp := integrable_prod_mul_real
        ((integrable_exp_neg_mul_sq hc).const_mul
          (pairEnvelopeConst (auxIndexCount ι i + if i₀ = i then 1 else 0) r₀))
        (integrable_exp_neg_mul_sq hc)
      exact hp.congr (Filter.Eventually.of_forall fun q => by dsimp; ring)
    have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (multiStreamLebesgue mAux) := by
      intro w
      refine (((measurable_signProdComplex hΦ).mul ?_).mul ?_).aestronglyMeasurable
      · exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
          Continuous (complexPairDensityDeriv p a)).measurable.comp measurable_fst
      · refine Finset.measurable_prod Finset.univ fun i _ => ?_
        exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
          Continuous (complexPairDensityDeriv (auxIndexCount ι i) w)).measurable.comp
          ((measurable_pi_apply i).comp measurable_snd)
    have hF'_meas : AEStronglyMeasurable (F' b) (multiStreamLebesgue mAux) := by
      refine (Finset.measurable_sum Finset.univ fun i₀ _ =>
        ((measurable_signProdComplex hΦ).mul ?_).mul ?_).aestronglyMeasurable
      · exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
          Continuous (complexPairDensityDeriv p a)).measurable.comp measurable_fst
      · refine Finset.measurable_prod Finset.univ fun i _ => ?_
        exact (by unfold complexPairDensityDeriv complexGaussian1DDeriv complexGaussian1D; fun_prop :
          Continuous (complexPairDensityDeriv
            (auxIndexCount ι i + if i₀ = i then 1 else 0) b)).measurable.comp
          ((measurable_pi_apply i).comp measurable_snd)
    have hdom_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
      (Filter.Eventually.of_forall hF_meas)
      (integrable_multiStream_densityTerm hΦ p (auxIndexCount ι) ha_re hb_re)
      hF'_meas
      (Filter.Eventually.of_forall fun ω w hw => by
        have hw_le : ‖w‖ ≤ r₀ := le_of_lt (by simpa using hw)
        dsimp [F', bound, bound_i]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i₀ _ => ?_)
        rw [norm_mul, norm_mul, norm_prod]
        have hprod_le :
            (∏ i : Fin mAux,
              ‖complexPairDensityDeriv
                (auxIndexCount ι i + if i₀ = i then 1 else 0) w (ω.2 i)‖) ≤
            ∏ i : Fin mAux,
              pairEnvelopeConst (auxIndexCount ι i + if i₀ = i then 1 else 0) r₀ *
                (Real.exp (-c * (ω.2 i).1 ^ 2) * Real.exp (-c * (ω.2 i).2 ^ 2)) :=
          finset_prod_le_prod_real Finset.univ (fun _ _ => norm_nonneg _) fun i _ =>
            norm_complexPairDensityDeriv_le_envelope _ hr₀_nn hr₀_lt hw_le (ω.2 i)
        calc
          ‖signProdComplex Φ ω‖ * ‖complexPairDensityDeriv p a ω.1‖ *
              (∏ i : Fin mAux,
                ‖complexPairDensityDeriv
                  (auxIndexCount ι i + if i₀ = i then 1 else 0) w (ω.2 i)‖)
              ≤ 1 * ‖complexPairDensityDeriv p a ω.1‖ *
                  (∏ i : Fin mAux,
                    pairEnvelopeConst (auxIndexCount ι i + if i₀ = i then 1 else 0) r₀ *
                      (Real.exp (-c * (ω.2 i).1 ^ 2) * Real.exp (-c * (ω.2 i).2 ^ 2))) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_right (norm_signProdComplex_le_one Φ ω) (norm_nonneg _))
                  hprod_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = _ := by ring)
      hbound_int
      (Filter.Eventually.of_forall fun ω w hw => by
        have hw_re : |w.re| < 1 :=
          (Complex.abs_re_le_norm w).trans_lt ((by simpa using hw : ‖w‖ < r₀).trans hr₀_lt)
        dsimp [F, F']
        have hd_prod := (hasDerivAt_prod_auxDensity (auxIndexCount ι) hw_re ω.2).const_mul
          (signProdComplex Φ ω * complexPairDensityDeriv p a ω.1)
        convert hd_prod using 1
        rw [Finset.mul_sum])).2
    convert hdom_deriv using 1
    dsimp [F']
    symm
    exact integral_finsetSum Finset.univ fun i₀ _ =>
      integrable_multiStream_densityTerm hΦ p
        (fun i => auxIndexCount ι i + if i₀ = i then 1 else 0) ha_re hb_re
  unfold complexDensityIntegral
  convert (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin s → Fin mAux)))
    (fun ι _ => hterm ι)).const_mul ((π / 2 : ℝ) : ℂ) using 1
  congr 1
  -- Reindex `∑ κ : Fin (s + 1) → Fin mAux` via `Fin.cons` (`Equiv.piFinSuccAbove`)!
  let eqv : (Fin mAux × (Fin s → Fin mAux)) ≃ (Fin (s + 1) → Fin mAux) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun κ => (κ 0, Fin.tail κ)
      left_inv := fun ⟨i₀, ι⟩ => by simp
      right_inv := fun κ => Fin.cons_self_tail κ }
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun i₀ _ => ?_
  dsimp [eqv]
  simp_rw [auxIndexCount_cons]

private lemma frequently_inv_nat_add_two_mem_real_ball :
    ∃ᶠ z : ℂ in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
      ∃ r : ℝ, |r| < 1 ∧ z = (r : ℂ) := by
  let zn : ℕ → ℂ := fun n => ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)
  have hzn_tend_real : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (nhds 0) := by
    have hbase : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine (hbase.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    dsimp; push_cast; ring
  have hzn_tend : Tendsto zn atTop (nhds (0 : ℂ)) := by
    have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
    rw [← h0]
    exact (Complex.continuous_ofReal.tendsto 0).comp hzn_tend_real
  have hzn_ne : ∀ n : ℕ, zn n ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := by
    intro n
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, zn, Complex.ofReal_eq_zero]
    have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact inv_ne_zero (ne_of_gt this)
  have hzn_nhdsW : Tendsto zn atTop (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzn_tend, Filter.Eventually.of_forall hzn_ne⟩
  have hev : ∀ᶠ n : ℕ in atTop, ∃ r : ℝ, |r| < 1 ∧ zn n = (r : ℂ) := by
    refine Filter.Eventually.of_forall fun n => ⟨((n : ℝ) + 2)⁻¹, ?_, rfl⟩
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    rw [abs_of_pos hpos]
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact inv_lt_one_of_one_lt₀ hgt
  exact hzn_nhdsW.frequently hev.frequently

/-- **Bivariate Analytic Continuation Identity for `complexMehlerPartial`**:
For every Borel-measurable `Φ : (Fin mAux → ℝ) → ℝ`, every `(p, s) : ℕ × ℕ`, and every
`(a, b)` in the open unit bidisk (`‖a‖ < 1`, `‖b‖ < 1`),
`complexMehlerPartial Φ p s a b = complexDensityIntegral Φ p s a b`. -/
theorem complexMehlerPartial_eq_complexDensityIntegral {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∀ (p s : ℕ) {a b : ℂ}, ‖a‖ < 1 → ‖b‖ < 1 →
      complexMehlerPartial Φ p s a b = complexDensityIntegral Φ p s a b := by
  -- Step 1: `p = 0, s = 0`, real `τ` (`|τ| < 1`), complex `b` (`‖b‖ < 1`)
  have h00_real_a : ∀ {τ : ℝ}, |τ| < 1 → ∀ {b : ℂ}, ‖b‖ < 1 →
      complexMehlerPartial Φ 0 0 (τ : ℂ) b = complexDensityIntegral Φ 0 0 (τ : ℂ) b := by
    intro τ hτ b hb
    have hτ_norm : ‖(τ : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hτ
    have han_lhs : AnalyticOnNhd ℂ (fun w => complexMehlerPartial Φ 0 0 (τ : ℂ) w)
        (Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) Metric.isOpen_ball
      exact (hasDerivAt_complexMehlerPartial_snd hΦ 0 0 hτ_norm
        (by simpa using hw)).differentiableAt.differentiableWithinAt
    have han_rhs : AnalyticOnNhd ℂ (fun w => complexDensityIntegral Φ 0 0 (τ : ℂ) w)
        (Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) Metric.isOpen_ball
      exact (hasDerivAt_complexDensityIntegral_snd hΦ 0 0 hτ_norm
        (by simpa using hw)).differentiableAt.differentiableWithinAt
    have hfreq : ∃ᶠ w : ℂ in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
        complexMehlerPartial Φ 0 0 (τ : ℂ) w = complexDensityIntegral Φ 0 0 (τ : ℂ) w := by
      refine frequently_inv_nat_add_two_mem_real_ball.mono ?_
      rintro w ⟨σ, hσ, rfl⟩
      exact complexMehlerPartial_zero_ofReal_eq_complexDensityIntegral hΦ hτ hσ
    exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq han_lhs han_rhs
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
      (by simpa using hb)
  -- Step 2: `p = 0, s = 0`, complex `a` (`‖a‖ < 1`), complex `b` (`‖b‖ < 1`)
  have h00 : ∀ {a b : ℂ}, ‖a‖ < 1 → ‖b‖ < 1 →
      complexMehlerPartial Φ 0 0 a b = complexDensityIntegral Φ 0 0 a b := by
    intro a b ha hb
    have han_lhs : AnalyticOnNhd ℂ (fun w => complexMehlerPartial Φ 0 0 w b)
        (Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) Metric.isOpen_ball
      exact (hasDerivAt_complexMehlerPartial_fst hΦ 0 0
        (by simpa using hw) hb).differentiableAt.differentiableWithinAt
    have han_rhs : AnalyticOnNhd ℂ (fun w => complexDensityIntegral Φ 0 0 w b)
        (Metric.ball (0 : ℂ) 1) := by
      refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) Metric.isOpen_ball
      exact (hasDerivAt_complexDensityIntegral_fst hΦ 0 0
        (by simpa using hw) hb).differentiableAt.differentiableWithinAt
    have hfreq : ∃ᶠ w : ℂ in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
        complexMehlerPartial Φ 0 0 w b = complexDensityIntegral Φ 0 0 w b := by
      refine frequently_inv_nat_add_two_mem_real_ball.mono ?_
      rintro w ⟨τ, hτ, rfl⟩
      exact h00_real_a hτ hb
    exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq han_lhs han_rhs
      (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
      (by simpa using ha)
  -- Step 3: Induction on `p` (at `s = 0`)
  have hp0 : ∀ (p : ℕ) {a b : ℂ}, ‖a‖ < 1 → ‖b‖ < 1 →
      complexMehlerPartial Φ p 0 a b = complexDensityIntegral Φ p 0 a b := by
    intro p
    induction p with
    | zero => exact fun ha hb => h00 ha hb
    | succ p ih =>
        intro a b ha hb
        have hd1 := hasDerivAt_complexMehlerPartial_fst hΦ p 0 ha hb
        have hd2 := hasDerivAt_complexDensityIntegral_fst hΦ p 0 ha hb
        have hev : (fun w : ℂ => complexMehlerPartial Φ p 0 w b) =ᶠ[nhds a]
            fun w : ℂ => complexDensityIntegral Φ p 0 w b := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using ha : a ∈ Metric.ball (0 : ℂ) 1)]
            with w hw
          exact ih (by simpa using hw) hb
        exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  -- Step 4: Induction on `s` (for any fixed `p`)
  intro p s
  induction s with
  | zero => exact fun ha hb => hp0 p ha hb
  | succ s ih =>
      intro a b ha hb
      have hd1 := hasDerivAt_complexMehlerPartial_snd hΦ p s ha hb
      have hd2 := hasDerivAt_complexDensityIntegral_snd hΦ p s ha hb
      have hev : (fun w : ℂ => complexMehlerPartial Φ p s a w) =ᶠ[nhds b]
          fun w : ℂ => complexDensityIntegral Φ p s a w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hb : b ∈ Metric.ball (0 : ℂ) 1)]
          with w hw
        exact ih (by simpa using ha) (by simpa using hw)
      exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2

/-- **Universal `Φ`-Independent Complex Gaussian Pair-Density Partial-Derivative Majorant**:
For every Borel-measurable threshold shift `Φ : (Fin mAux → ℝ) → ℝ`, every `(p, s) : ℕ × ℕ`,
and every `(a, b)` in the open unit bidisk (`‖a‖ < 1`, `‖b‖ < 1`),
`‖complexMehlerPartial Φ p s a b‖ ≤ (π / 2) * pairDensityMajorant p a * auxDensityMajorant mAux s (fun k => pairDensityMajorant k b)`. -/
theorem norm_complexMehlerPartial_le_densityMajorant {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ)
    (p s : ℕ) {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖complexMehlerPartial Φ p s a b‖ ≤
      (π / 2) * pairDensityMajorant p a *
        auxDensityMajorant mAux s (fun k => pairDensityMajorant k b) := by
  have ha_re : |a.re| < 1 := (Complex.abs_re_le_norm a).trans_lt ha
  have hb_re : |b.re| < 1 := (Complex.abs_re_le_norm b).trans_lt hb
  rw [complexMehlerPartial_eq_complexDensityIntegral hΦ p s ha hb]
  unfold complexDensityIntegral
  have hpi_norm : ‖((π / 2 : ℝ) : ℂ)‖ = π / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, hpi_norm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold auxDensityMajorant
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hdom_int :
      Integrable
        (fun ω : (ℝ × ℝ) × (Fin mAux → ℝ × ℝ) =>
          ‖complexPairDensityDeriv p a ω.1‖ *
            ∏ i : Fin mAux, ‖complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i)‖)
        (multiStreamLebesgue mAux) :=
    integrable_prod_mul_general
      (integrable_complexPairDensityDeriv p ha_re).norm
      (integrable_pi_prod_real mAux
        (fun i q => ‖complexPairDensityDeriv (auxIndexCount ι i) b q‖)
        (fun i => (integrable_complexPairDensityDeriv (auxIndexCount ι i) hb_re).norm))
  calc
    (∫ ω,
        ‖signProdComplex Φ ω *
          complexPairDensityDeriv p a ω.1 *
          (∏ i : Fin mAux, complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i))‖
        ∂(multiStreamLebesgue mAux))
        ≤ ∫ ω,
            ‖complexPairDensityDeriv p a ω.1‖ *
              (∏ i : Fin mAux, ‖complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i)‖)
            ∂(multiStreamLebesgue mAux) := by
          refine integral_mono
            (integrable_multiStream_densityTerm hΦ p (auxIndexCount ι) ha_re hb_re).norm
            hdom_int fun ω => ?_
          rw [norm_mul, norm_mul, norm_prod]
          calc
            ‖signProdComplex Φ ω‖ * ‖complexPairDensityDeriv p a ω.1‖ *
                (∏ i : Fin mAux, ‖complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i)‖)
                ≤ 1 * ‖complexPairDensityDeriv p a ω.1‖ *
                    (∏ i : Fin mAux, ‖complexPairDensityDeriv (auxIndexCount ι i) b (ω.2 i)‖) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (norm_signProdComplex_le_one Φ ω) (norm_nonneg _))
                    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            _ = _ := by ring
    _ = (∫ q : ℝ × ℝ, ‖complexPairDensityDeriv p a q‖) *
          ∏ i : Fin mAux, ∫ q : ℝ × ℝ, ‖complexPairDensityDeriv (auxIndexCount ι i) b q‖ := by
          unfold multiStreamLebesgue
          rw [integral_prod _ hdom_int]
          simp_rw [integral_const_mul,
            integral_fintype_prod_eq_prod
              (fun i (q : ℝ × ℝ) => ‖complexPairDensityDeriv (auxIndexCount ι i) b q‖)]
          rw [integral_mul_const]
    _ ≤ pairDensityMajorant p a *
          ∏ i : Fin mAux, pairDensityMajorant (auxIndexCount ι i) b := by
          refine mul_le_mul
            (integral_norm_complexPairDensityDeriv_le p ha_re)
            (finset_prod_le_prod_real Finset.univ
              (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
              fun i _ => integral_norm_complexPairDensityDeriv_le (auxIndexCount ι i) hb_re)
            (Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
            (pairDensityMajorant_nonneg p ha_re)

end

end TruthMines.RealGrothendieckConstant

