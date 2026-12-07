import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.QuadraticKreissPowerBounds.Defs

/-!
# Real-Scalar Inequalities for the Sharp Quadratic Kreiss Power Bound

Self-contained real algebraic inequalities underlying the sharp fixed-`K` Euclidean bound
`P_2(2, K) = 2(K + √(K^2 - 1))` and the arbitrary induced-norm bound `C(2) ≤ 128599 / 25920 < 5 < 2e`:
- basic identities and bounds for `sharpKreissBound K` and `ℓ = √(1 - K⁻¹²)`;
- radial resolvent parameter optimizations (Euclidean and Banach);
- divided-difference crossover estimates at `D = 2ρ / k`;
- the binomial lower bound `ρ^k ≤ (1 + u / 2)⁻²` for `k ≥ 2`;
- affine endpoint inequalities for the Euclidean power envelope and the rational upper bound
  `128599 / 25920 < 5 < 2e` for the Banach power envelope;
- the square-zero extremizer slack inequality.
-/

set_option autoImplicit false

namespace TruthMines.QuadraticKreissPowerBounds

section SharpBoundBasics

theorem sharpKreissBound_eq_two_mul_one_add {K : ℝ} (hK : 1 ≤ K) :
    sharpKreissBound K = 2 * K * (1 + Real.sqrt (1 - K⁻¹ ^ 2)) := by
  unfold sharpKreissBound
  have hKpos : 0 < K := by linarith
  have hmul : K * Real.sqrt (1 - K⁻¹ ^ 2) = Real.sqrt (K ^ 2 - 1) := by
    calc K * Real.sqrt (1 - K⁻¹ ^ 2)
        = Real.sqrt (K ^ 2) * Real.sqrt (1 - K⁻¹ ^ 2) := by rw [Real.sqrt_sq hKpos.le]
      _ = Real.sqrt (K ^ 2 * (1 - K⁻¹ ^ 2)) := (Real.sqrt_mul (sq_nonneg K) _).symm
      _ = Real.sqrt (K ^ 2 - 1) := by congr 1; field_simp
  linarith

theorem two_le_sharpKreissBound {K : ℝ} (hK : 1 ≤ K) :
    2 ≤ sharpKreissBound K := by
  unfold sharpKreissBound
  linarith [Real.sqrt_nonneg (K ^ 2 - 1)]

theorem sharpKreissBound_pos {K : ℝ} (hK : 1 ≤ K) :
    0 < sharpKreissBound K := by
  linarith [two_le_sharpKreissBound hK]

theorem sharpKreissBound_div_lt_four {K : ℝ} (hK : 1 ≤ K) :
    sharpKreissBound K / K < 4 := by
  have hKpos : 0 < K := by linarith
  rw [div_lt_iff₀ hKpos]
  unfold sharpKreissBound
  have hsqrt : Real.sqrt (K ^ 2 - 1) < K := by
    rw [Real.sqrt_lt' hKpos]
    linarith
  linarith

theorem inv_sq_div_one_add_ell {K : ℝ} (hK : 1 ≤ K) :
    K⁻¹ ^ 2 / (1 + Real.sqrt (1 - K⁻¹ ^ 2)) = 1 - Real.sqrt (1 - K⁻¹ ^ 2) := by
  have hKpos : 0 < K := by linarith
  have hinv_le : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  have hinv_nn : 0 ≤ K⁻¹ := inv_nonneg.mpr hKpos.le
  have hrad : 0 ≤ 1 - K⁻¹ ^ 2 := by nlinarith
  have hden : 0 < 1 + Real.sqrt (1 - K⁻¹ ^ 2) := by linarith [Real.sqrt_nonneg (1 - K⁻¹ ^ 2)]
  rw [div_eq_iff hden.ne']
  have hsq : Real.sqrt (1 - K⁻¹ ^ 2) ^ 2 = 1 - K⁻¹ ^ 2 := Real.sq_sqrt hrad
  nlinarith

end SharpBoundBasics

section RadialOptimization

theorem radial_factorization_bound {h D ℓ B : ℝ}
    (hh : 0 < h) (hD : 0 ≤ D) (hℓ : 0 ≤ ℓ)
    (hB : ∀ s : ℝ, 0 < s →
      B ≤ Real.sqrt (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
          Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s) :
    B ≤ 2 * Real.sqrt (h * (h + D)) + ℓ * (2 * h + D) := by
  have hhD : 0 < h + D := by linarith
  have hprod_pos : 0 < h * (h + D) := mul_pos hh hhD
  rcases hℓ.eq_or_lt with rfl | hℓpos
  · simp only [zero_mul, add_zero]
    by_contra hlt
    push Not at hlt
    have hRnn : 0 ≤ Real.sqrt (h * (h + D)) := Real.sqrt_nonneg _
    have hBpos : 0 < B := by linarith
    have hsq_lt : 4 * h * (h + D) < B ^ 2 := by
      have hsqR : Real.sqrt (h * (h + D)) ^ 2 = h * (h + D) := Real.sq_sqrt hprod_pos.le
      nlinarith
    set ε : ℝ := B ^ 2 - 4 * h * (h + D)
    have hε : 0 < ε := by linarith
    set C : ℝ := 2 * h * (h + D) * (2 * h + D) + h ^ 2 * (h + D) ^ 2
    have hCnn : 0 ≤ C := by positivity
    set s : ℝ := max 1 (C / ε + 1)
    have hs1 : 1 ≤ s := le_max_left _ _
    have hspos : 0 < s := by linarith
    have hs_gt : C / ε < s := by
      have : C / ε + 1 ≤ s := le_max_right _ _
      linarith
    have hCs : C < s * ε := (div_lt_iff₀ hε).mp hs_gt
    have hBs := hB s hspos
    have hrad1 : 0 ≤ h ^ 2 + 2 * h * s + (0 : ℝ) ^ 2 * s ^ 2 := by positivity
    have hrad2 : 0 ≤ (h + D) ^ 2 + 2 * (h + D) * s + (0 : ℝ) ^ 2 * s ^ 2 := by positivity
    have hBsq : B ^ 2 ≤ (h ^ 2 + 2 * h * s) * ((h + D) ^ 2 + 2 * (h + D) * s) / s ^ 2 := by
      have hmul_sq : B ^ 2 ≤
          (Real.sqrt (h ^ 2 + 2 * h * s + (0 : ℝ) ^ 2 * s ^ 2) *
            Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + (0 : ℝ) ^ 2 * s ^ 2) / s) ^ 2 := by
        nlinarith
      calc B ^ 2
          ≤ (Real.sqrt (h ^ 2 + 2 * h * s + (0 : ℝ) ^ 2 * s ^ 2) *
              Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + (0 : ℝ) ^ 2 * s ^ 2) / s) ^ 2 := hmul_sq
        _ = (Real.sqrt (h ^ 2 + 2 * h * s + (0 : ℝ) ^ 2 * s ^ 2) ^ 2 *
              Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + (0 : ℝ) ^ 2 * s ^ 2) ^ 2) / s ^ 2 := by
            ring
        _ = ((h ^ 2 + 2 * h * s + (0 : ℝ) ^ 2 * s ^ 2) *
              ((h + D) ^ 2 + 2 * (h + D) * s + (0 : ℝ) ^ 2 * s ^ 2)) / s ^ 2 := by
            rw [Real.sq_sqrt hrad1, Real.sq_sqrt hrad2]
        _ = (h ^ 2 + 2 * h * s) * ((h + D) ^ 2 + 2 * (h + D) * s) / s ^ 2 := by ring
    have hBsq_mul : B ^ 2 * s ^ 2 ≤ (h ^ 2 + 2 * h * s) * ((h + D) ^ 2 + 2 * (h + D) * s) :=
      (le_div_iff₀ (sq_pos_of_pos hspos)).mp hBsq
    have hexpand :
        (h ^ 2 + 2 * h * s) * ((h + D) ^ 2 + 2 * (h + D) * s) - 4 * h * (h + D) * s ^ 2
          = 2 * h * (h + D) * (2 * h + D) * s + h ^ 2 * (h + D) ^ 2 := by ring
    have hεs2 : ε * s ^ 2 ≤ 2 * h * (h + D) * (2 * h + D) * s + h ^ 2 * (h + D) ^ 2 := by
      have : ε * s ^ 2 = B ^ 2 * s ^ 2 - 4 * h * (h + D) * s ^ 2 := by
        dsimp [ε]
        ring
      linarith
    have hbound_s : 2 * h * (h + D) * (2 * h + D) * s + h ^ 2 * (h + D) ^ 2 ≤ C * s := by
      have hterm : h ^ 2 * (h + D) ^ 2 ≤ h ^ 2 * (h + D) ^ 2 * s := by
        nlinarith [sq_nonneg (h * (h + D))]
      dsimp [C]
      linarith
    have hCs2 : C * s < ε * s ^ 2 := by nlinarith
    linarith
  · set R : ℝ := Real.sqrt (h * (h + D))
    have hRpos : 0 < R := Real.sqrt_pos.mpr hprod_pos
    have hRsq : R ^ 2 = h * (h + D) := Real.sq_sqrt hprod_pos.le
    set s : ℝ := R / ℓ
    have hspos : 0 < s := div_pos hRpos hℓpos
    have hℓs : ℓ * s = R := mul_div_cancel₀ R hℓpos.ne'
    have hBs := hB s hspos
    have hrad1_nn : 0 ≤ h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2 := by positivity
    have hfac :
        (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
            ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)
          = (s * (2 * R + ℓ * (2 * h + D))) ^ 2 := by
      have hA : ℓ * (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) = h * (2 * R + ℓ * (2 * h + D)) := by
        have h1 : ℓ ^ 2 * s ^ 2 = h * (h + D) := by
          calc ℓ ^ 2 * s ^ 2 = (ℓ * s) ^ 2 := by ring
            _ = R ^ 2 := by rw [hℓs]
            _ = h * (h + D) := hRsq
        calc ℓ * (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2)
            = ℓ * h ^ 2 + 2 * h * (ℓ * s) + ℓ * (ℓ ^ 2 * s ^ 2) := by ring
          _ = ℓ * h ^ 2 + 2 * h * R + ℓ * (h * (h + D)) := by rw [hℓs, h1]
          _ = h * (2 * R + ℓ * (2 * h + D)) := by ring
      have hC : ℓ * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)
          = (h + D) * (2 * R + ℓ * (2 * h + D)) := by
        have h1 : ℓ ^ 2 * s ^ 2 = h * (h + D) := by
          calc ℓ ^ 2 * s ^ 2 = (ℓ * s) ^ 2 := by ring
            _ = R ^ 2 := by rw [hℓs]
            _ = h * (h + D) := hRsq
        calc ℓ * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)
            = ℓ * (h + D) ^ 2 + 2 * (h + D) * (ℓ * s) + ℓ * (ℓ ^ 2 * s ^ 2) := by ring
          _ = ℓ * (h + D) ^ 2 + 2 * (h + D) * R + ℓ * (h * (h + D)) := by rw [hℓs, h1]
          _ = (h + D) * (2 * R + ℓ * (2 * h + D)) := by ring
      have hmul_eq :
          ℓ ^ 2 * ((h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
            ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2))
            = ℓ ^ 2 * (s * (2 * R + ℓ * (2 * h + D))) ^ 2 := by
        calc ℓ ^ 2 * ((h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
                ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2))
            = (ℓ * (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2)) *
                (ℓ * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)) := by ring
          _ = (h * (2 * R + ℓ * (2 * h + D))) * ((h + D) * (2 * R + ℓ * (2 * h + D))) := by
              rw [hA, hC]
          _ = (h * (h + D)) * (2 * R + ℓ * (2 * h + D)) ^ 2 := by ring
          _ = R ^ 2 * (2 * R + ℓ * (2 * h + D)) ^ 2 := by rw [hRsq]
          _ = (ℓ * s) ^ 2 * (2 * R + ℓ * (2 * h + D)) ^ 2 := by rw [hℓs]
          _ = ℓ ^ 2 * (s * (2 * R + ℓ * (2 * h + D))) ^ 2 := by ring
      exact mul_left_cancel₀ (sq_pos_of_pos hℓpos).ne' hmul_eq
    have hrhs_nn : 0 ≤ s * (2 * R + ℓ * (2 * h + D)) := by positivity
    have heq :
        Real.sqrt (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
            Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s
          = 2 * R + ℓ * (2 * h + D) := by
      rw [← Real.sqrt_mul hrad1_nn, hfac, Real.sqrt_sq hrhs_nn, mul_div_cancel_left₀ _ hspos.ne']
    linarith

theorem banach_radial_bound {h D B : ℝ}
    (hh : 0 < h) (hD : 0 ≤ D)
    (hB : ∀ s : ℝ, 0 < s → B ≤ (h + s) * (h + D + s) / s + (h + s)) :
    B ≤ 3 * h + D + 2 * Real.sqrt (2 * h * (h + D)) := by
  have hhD : 0 < h + D := by linarith
  have harg : 0 < h * (h + D) / 2 := by positivity
  set s : ℝ := Real.sqrt (h * (h + D) / 2)
  have hspos : 0 < s := Real.sqrt_pos.mpr harg
  have hssq : s ^ 2 = h * (h + D) / 2 := Real.sq_sqrt harg.le
  have hBs := hB s hspos
  have heq : (h + s) * (h + D + s) / s + (h + s) = 3 * h + D + 4 * s := by
    field_simp [hspos.ne']
    nlinarith [hssq]
  have h4s : 4 * s = 2 * Real.sqrt (2 * h * (h + D)) := by
    have h4eq : 2 * Real.sqrt (h * (h + D) / 2) = Real.sqrt (2 * h * (h + D)) := by
      calc 2 * Real.sqrt (h * (h + D) / 2)
          = Real.sqrt (2 ^ 2) * Real.sqrt (h * (h + D) / 2) := by rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (2 ^ 2 * (h * (h + D) / 2)) := (Real.sqrt_mul (by norm_num) _).symm
        _ = Real.sqrt (2 * h * (h + D)) := by congr 1; ring
    dsimp [s]
    linarith
  linarith

end RadialOptimization

section DividedDiffCrossover

theorem euclidean_divided_diff_crossover {ρ h D ℓ q B : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hh : h = 1 - ρ)
    (hD : 0 ≤ D) (hℓ : 0 ≤ ℓ) (hB0 : 0 ≤ B)
    (hB : B ≤ 2 * Real.sqrt (h * (h + D)) + ℓ * (2 * h + D))
    (hq0 : 0 ≤ q) (hq1 : q ≤ (k : ℝ) * ρ ^ (k - 1)) (hq2 : D ≠ 0 → q ≤ 2 * ρ ^ k / D) :
    B * q ≤ 2 * ρ ^ k *
      (Real.sqrt (((k : ℝ) * h / ρ) * ((k : ℝ) * h / ρ + 2)) + ℓ * (1 + (k : ℝ) * h / ρ)) := by
  have _ := hB0
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhpos : 0 < h := by linarith
  have hpow : ρ ^ k = ρ ^ (k - 1) * ρ := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  set u : ℝ := (k : ℝ) * h / ρ
  set D₀ : ℝ := 2 * ρ / (k : ℝ)
  have hD₀pos : 0 < D₀ := by positivity
  have hG0 :
      (2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) * ((k : ℝ) * ρ ^ (k - 1))
        = 2 * ρ ^ k * (Real.sqrt (u * (u + 2)) + ℓ * (1 + u)) := by
    have hsqrt0 : Real.sqrt (h * (h + D₀)) = (ρ / (k : ℝ)) * Real.sqrt (u * (u + 2)) := by
      have hinner : h * (h + D₀) = (ρ / (k : ℝ)) ^ 2 * (u * (u + 2)) := by
        dsimp [u, D₀]
        field_simp
      rw [hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hlin0 : 2 * h + D₀ = 2 * (ρ / (k : ℝ)) * (1 + u) := by
      dsimp [u, D₀]
      field_simp
      ring
    rw [hsqrt0, hlin0, hpow]
    field_simp
  rcases le_or_gt D D₀ with hle | hgt
  · have hmono :
        2 * Real.sqrt (h * (h + D)) + ℓ * (2 * h + D)
          ≤ 2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀) := by
      have h1 : Real.sqrt (h * (h + D)) ≤ Real.sqrt (h * (h + D₀)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : ℓ * (2 * h + D) ≤ ℓ * (2 * h + D₀) := by nlinarith
      linarith
    calc B * q
        ≤ (2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) * ((k : ℝ) * ρ ^ (k - 1)) :=
          mul_le_mul (hB.trans hmono) hq1 hq0 (by positivity)
      _ = 2 * ρ ^ k * (Real.sqrt (u * (u + 2)) + ℓ * (1 + u)) := hG0
  · have hDpos : 0 < D := hD₀pos.trans hgt
    have hqD : q ≤ 2 * ρ ^ k / D := hq2 hDpos.ne'
    have hG_anti :
        (2 * Real.sqrt (h * (h + D)) + ℓ * (2 * h + D)) / D
          ≤ (2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) / D₀ := by
      have hratio : h / D ≤ h / D₀ :=
        div_le_div_of_nonneg_left hhpos.le hD₀pos hgt.le
      have hsq_div : ∀ x : ℝ, 0 < x → Real.sqrt (h * (h + x)) / x = Real.sqrt ((h / x) ^ 2 + h / x) := by
        intro x hx
        calc Real.sqrt (h * (h + x)) / x
            = Real.sqrt (h * (h + x)) / Real.sqrt (x ^ 2) := by rw [Real.sqrt_sq hx.le]
          _ = Real.sqrt (h * (h + x) / x ^ 2) := (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt ((h / x) ^ 2 + h / x) := by congr 1; field_simp
      have h1 : Real.sqrt (h * (h + D)) / D ≤ Real.sqrt (h * (h + D₀)) / D₀ := by
        rw [hsq_div D hDpos, hsq_div D₀ hD₀pos]
        apply Real.sqrt_le_sqrt
        have hnn : 0 ≤ h / D := by positivity
        nlinarith
      have h2 : (2 * h + D) / D ≤ (2 * h + D₀) / D₀ := by
        have e1 : (2 * h + D) / D = 2 * (h / D) + 1 := by field_simp
        have e2 : (2 * h + D₀) / D₀ = 2 * (h / D₀) + 1 := by field_simp
        linarith
      have eD :
          (2 * Real.sqrt (h * (h + D)) + ℓ * (2 * h + D)) / D
            = 2 * (Real.sqrt (h * (h + D)) / D) + ℓ * ((2 * h + D) / D) := by ring
      have eD₀ :
          (2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) / D₀
            = 2 * (Real.sqrt (h * (h + D₀)) / D₀) + ℓ * ((2 * h + D₀) / D₀) := by ring
      rw [eD, eD₀]
      nlinarith
    have hD₀_conv :
        ((2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) / D₀) * (2 * ρ ^ k)
          = (2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) * ((k : ℝ) * ρ ^ (k - 1)) := by
      rw [hpow]
      dsimp [D₀]
      field_simp
    calc B * q
        ≤ (2 * Real.sqrt (h * (h + D)) + ℓ * (2 * h + D)) * (2 * ρ ^ k / D) :=
          mul_le_mul hB hqD hq0 (by positivity)
      _ = ((2 * Real.sqrt (h * (h + D)) + ℓ * (2 * h + D)) / D) * (2 * ρ ^ k) := by ring
      _ ≤ ((2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) / D₀) * (2 * ρ ^ k) :=
          mul_le_mul_of_nonneg_right hG_anti (by positivity)
      _ = (2 * Real.sqrt (h * (h + D₀)) + ℓ * (2 * h + D₀)) * ((k : ℝ) * ρ ^ (k - 1)) := hD₀_conv
      _ = 2 * ρ ^ k * (Real.sqrt (u * (u + 2)) + ℓ * (1 + u)) := hG0

theorem banach_divided_diff_crossover {ρ h D q B : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hh : h = 1 - ρ)
    (hD : 0 ≤ D) (hB0 : 0 ≤ B)
    (hB : B ≤ 3 * h + D + 2 * Real.sqrt (2 * h * (h + D)))
    (hq0 : 0 ≤ q) (hq1 : q ≤ (k : ℝ) * ρ ^ (k - 1)) (hq2 : D ≠ 0 → q ≤ 2 * ρ ^ k / D) :
    ρ ^ k + B * q ≤ ρ ^ k *
      (3 * (1 + (k : ℝ) * h / ρ) + 2 * Real.sqrt (2 * ((k : ℝ) * h / ρ) * ((k : ℝ) * h / ρ + 2))) := by
  have _ := hB0
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhpos : 0 < h := by linarith
  have hpow : ρ ^ k = ρ ^ (k - 1) * ρ := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  set u : ℝ := (k : ℝ) * h / ρ
  set D₀ : ℝ := 2 * ρ / (k : ℝ)
  have hD₀pos : 0 < D₀ := by positivity
  have hG0 :
      (3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) * ((k : ℝ) * ρ ^ (k - 1))
        = ρ ^ k * (3 * u + 2 + 2 * Real.sqrt (2 * u * (u + 2))) := by
    have hsqrt0 : Real.sqrt (2 * h * (h + D₀)) = (ρ / (k : ℝ)) * Real.sqrt (2 * u * (u + 2)) := by
      have hinner : 2 * h * (h + D₀) = (ρ / (k : ℝ)) ^ 2 * (2 * u * (u + 2)) := by
        dsimp [u, D₀]
        field_simp
      rw [hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hlin0 : 3 * h + D₀ = (ρ / (k : ℝ)) * (3 * u + 2) := by
      dsimp [u, D₀]
      field_simp
    rw [hsqrt0, hlin0, hpow]
    field_simp
  have hBq : B * q ≤ ρ ^ k * (3 * u + 2 + 2 * Real.sqrt (2 * u * (u + 2))) := by
    rcases le_or_gt D D₀ with hle | hgt
    · have hmono :
          3 * h + D + 2 * Real.sqrt (2 * h * (h + D))
            ≤ 3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀)) := by
        have h1 : Real.sqrt (2 * h * (h + D)) ≤ Real.sqrt (2 * h * (h + D₀)) :=
          Real.sqrt_le_sqrt (by nlinarith)
        linarith
      calc B * q
          ≤ (3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) * ((k : ℝ) * ρ ^ (k - 1)) :=
            mul_le_mul (hB.trans hmono) hq1 hq0 (by positivity)
        _ = ρ ^ k * (3 * u + 2 + 2 * Real.sqrt (2 * u * (u + 2))) := hG0
    · have hDpos : 0 < D := hD₀pos.trans hgt
      have hqD : q ≤ 2 * ρ ^ k / D := hq2 hDpos.ne'
      have hG_anti :
          (3 * h + D + 2 * Real.sqrt (2 * h * (h + D))) / D
            ≤ (3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) / D₀ := by
        have hratio : h / D ≤ h / D₀ :=
          div_le_div_of_nonneg_left hhpos.le hD₀pos hgt.le
        have hsq_div :
            ∀ x : ℝ, 0 < x → Real.sqrt (2 * h * (h + x)) / x = Real.sqrt (2 * ((h / x) ^ 2 + h / x)) := by
          intro x hx
          calc Real.sqrt (2 * h * (h + x)) / x
              = Real.sqrt (2 * h * (h + x)) / Real.sqrt (x ^ 2) := by rw [Real.sqrt_sq hx.le]
            _ = Real.sqrt (2 * h * (h + x) / x ^ 2) := (Real.sqrt_div (by positivity) _).symm
            _ = Real.sqrt (2 * ((h / x) ^ 2 + h / x)) := by congr 1; field_simp
        have h1 : Real.sqrt (2 * h * (h + D)) / D ≤ Real.sqrt (2 * h * (h + D₀)) / D₀ := by
          rw [hsq_div D hDpos, hsq_div D₀ hD₀pos]
          apply Real.sqrt_le_sqrt
          have hnn : 0 ≤ h / D := by positivity
          nlinarith
        have h2 : (3 * h + D) / D ≤ (3 * h + D₀) / D₀ := by
          have e1 : (3 * h + D) / D = 3 * (h / D) + 1 := by field_simp
          have e2 : (3 * h + D₀) / D₀ = 3 * (h / D₀) + 1 := by field_simp
          linarith
        have eD :
            (3 * h + D + 2 * Real.sqrt (2 * h * (h + D))) / D
              = (3 * h + D) / D + 2 * (Real.sqrt (2 * h * (h + D)) / D) := by ring
        have eD₀ :
            (3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) / D₀
              = (3 * h + D₀) / D₀ + 2 * (Real.sqrt (2 * h * (h + D₀)) / D₀) := by ring
        rw [eD, eD₀]
        linarith
      have hD₀_conv :
          ((3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) / D₀) * (2 * ρ ^ k)
            = (3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) * ((k : ℝ) * ρ ^ (k - 1)) := by
        rw [hpow]
        dsimp [D₀]
        field_simp
      calc B * q
          ≤ (3 * h + D + 2 * Real.sqrt (2 * h * (h + D))) * (2 * ρ ^ k / D) :=
            mul_le_mul hB hqD hq0 (by positivity)
        _ = ((3 * h + D + 2 * Real.sqrt (2 * h * (h + D))) / D) * (2 * ρ ^ k) := by ring
        _ ≤ ((3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) / D₀) * (2 * ρ ^ k) :=
            mul_le_mul_of_nonneg_right hG_anti (by positivity)
        _ = (3 * h + D₀ + 2 * Real.sqrt (2 * h * (h + D₀))) * ((k : ℝ) * ρ ^ (k - 1)) := hD₀_conv
        _ = ρ ^ k * (3 * u + 2 + 2 * Real.sqrt (2 * u * (u + 2))) := hG0
  linarith

end DividedDiffCrossover

section BinomialAndEnvelopes

private lemma one_add_quad_le_pow {t : ℝ} (ht : 0 ≤ t) :
    ∀ n : ℕ, 1 + (n : ℝ) * t + ((n : ℝ) * ((n : ℝ) - 1) / 2) * t ^ 2 ≤ (1 + t) ^ n
  | 0 => by simp
  | m + 1 => by
      have ih := one_add_quad_le_pow ht m
      have h1t : 0 ≤ 1 + t := by linarith
      have hmul : (1 + (m : ℝ) * t + ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 2) * (1 + t)
          ≤ (1 + t) ^ m * (1 + t) := mul_le_mul_of_nonneg_right ih h1t
      have hm_nn : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        rcases m with _ | m
        · simp
        · have : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) = ((m : ℝ) + 1) * (m : ℝ) := by
            push_cast
            ring
          rw [this]
          positivity
      have ht3 : 0 ≤ ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 3 := by positivity
      have hstep :
          1 + ((m + 1 : ℕ) : ℝ) * t + (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * t ^ 2
            ≤ (1 + (m : ℝ) * t + ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 2) * (1 + t) := by
        push_cast
        linarith
      calc 1 + ((m + 1 : ℕ) : ℝ) * t + (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * t ^ 2
          ≤ (1 + (m : ℝ) * t + ((m : ℝ) * ((m : ℝ) - 1) / 2) * t ^ 2) * (1 + t) := hstep
        _ ≤ (1 + t) ^ m * (1 + t) := hmul
        _ = (1 + t) ^ (m + 1) := by rw [pow_succ]

theorem pow_le_inv_sq_of_ge_two {ρ : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ ^ k ≤ 1 / (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2 := by
  set t : ℝ := (1 - ρ) / ρ
  have ht : 0 ≤ t := by positivity
  have h1t : 1 + t = ρ⁻¹ := by
    dsimp [t]
    field_simp
    ring
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbin := one_add_quad_le_pow ht k
  rw [h1t, inv_pow] at hbin
  have hquad :
      (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2
        ≤ 1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2 := by
    have hdiff :
        1 + (k : ℝ) * t + ((k : ℝ) * ((k : ℝ) - 1) / 2) * t ^ 2
          - (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2
          = ((k : ℝ) * ((k : ℝ) - 2) / 4) * t ^ 2 := by
      have hkt : (k : ℝ) * (1 - ρ) / ρ = (k : ℝ) * t := by
        dsimp [t]
        ring
      rw [hkt]
      ring
    have hnn : 0 ≤ ((k : ℝ) * ((k : ℝ) - 2) / 4) * t ^ 2 := by
      have hksub : 0 ≤ (k : ℝ) - 2 := by linarith
      positivity
    linarith
  have hle_inv : (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2 ≤ (ρ ^ k)⁻¹ := hquad.trans hbin
  have hden_pos : 0 < (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2 := by positivity
  have hpow_pos : 0 < ρ ^ k := pow_pos hρ0 k
  rw [le_div_iff₀ hden_pos]
  calc ρ ^ k * (1 + ((k : ℝ) * (1 - ρ) / ρ) / 2) ^ 2
      ≤ ρ ^ k * (ρ ^ k)⁻¹ := mul_le_mul_of_nonneg_left hle_inv hpow_pos.le
    _ = 1 := mul_inv_cancel₀ hpow_pos.ne'

theorem euclidean_endpoint_ineq {u ℓ y : ℝ}
    (hu : 0 ≤ u) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / (1 + u / 2) ^ 2) :
    y * (Real.sqrt (u * (u + 2)) + ℓ * (1 + u)) + (1 / 4) * y ^ 2 * (1 - ℓ) ≤ 1 + ℓ := by
  have hu2 : 0 < u + 2 := by linarith
  set x : ℝ := Real.sqrt (u / (u + 2))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxsq : x ^ 2 = u / (u + 2) := Real.sq_sqrt (by positivity)
  have hx1 : x < 1 := by
    rw [show x = Real.sqrt (u / (u + 2)) from rfl, Real.sqrt_lt' (by norm_num)]
    rw [div_lt_iff₀ hu2]
    linarith
  have h1x2 : 1 - x ^ 2 = 2 / (u + 2) := by
    rw [hxsq]
    field_simp
    ring
  have h1x2_pos : 0 < 1 - x ^ 2 := by
    rw [h1x2]
    positivity
  have hyx : y ≤ (1 - x ^ 2) ^ 2 := by
    have heq : 1 / (1 + u / 2) ^ 2 = (1 - x ^ 2) ^ 2 := by
      rw [h1x2]
      field_simp
      ring
    linarith
  have hsqrt_x : Real.sqrt (u * (u + 2)) = 2 * x / (1 - x ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, mul_pow, h1x2, hxsq]
    field_simp
  have h1u_x : 1 + u = (1 + x ^ 2) / (1 - x ^ 2) := by
    rw [h1x2, hxsq]
    field_simp
    ring
  have h_one : y * (Real.sqrt (u * (u + 2)) + (1 + u)) ≤ 2 := by
    have hpoly : 27 / 16 - (1 - x) * (1 + x) ^ 3
        = (2 * x - 1) ^ 2 * (4 * x ^ 2 + 12 * x + 11) / 16 := by ring
    have hpoly_nn : 0 ≤ (2 * x - 1) ^ 2 * (4 * x ^ 2 + 12 * x + 11) / 16 := by positivity
    calc y * (Real.sqrt (u * (u + 2)) + (1 + u))
        ≤ (1 - x ^ 2) ^ 2 * (Real.sqrt (u * (u + 2)) + (1 + u)) :=
          mul_le_mul_of_nonneg_right hyx (by positivity)
      _ = (1 - x ^ 2) ^ 2 * (2 * x / (1 - x ^ 2) + (1 + x ^ 2) / (1 - x ^ 2)) := by
          rw [hsqrt_x, h1u_x]
      _ = (1 - x) * (1 + x) ^ 3 := by
          field_simp [h1x2_pos.ne']
          ring
      _ ≤ 27 / 16 := by linarith
      _ ≤ 2 := by norm_num
  have h_zero : y * Real.sqrt (u * (u + 2)) + (1 / 4) * y ^ 2 ≤ 1 := by
    have hterm1 : y * Real.sqrt (u * (u + 2)) ≤ 2 * x * (1 - x ^ 2) := by
      calc y * Real.sqrt (u * (u + 2))
          ≤ (1 - x ^ 2) ^ 2 * Real.sqrt (u * (u + 2)) :=
            mul_le_mul_of_nonneg_right hyx (Real.sqrt_nonneg _)
        _ = (1 - x ^ 2) ^ 2 * (2 * x / (1 - x ^ 2)) := by rw [hsqrt_x]
        _ = 2 * x * (1 - x ^ 2) := by
            field_simp [h1x2_pos.ne']
    have hterm2 : y ^ 2 ≤ (1 - x ^ 2) ^ 4 := by
      have : y ^ 2 ≤ ((1 - x ^ 2) ^ 2) ^ 2 := by nlinarith
      linarith
    have hmain : 2 * x * (1 - x ^ 2) + (1 / 4) * (1 - x ^ 2) ^ 4 ≤ 1 := by
      rcases le_or_gt x (1 / 2) with hx_half | hx_half
      · have hA : 2 * x * (1 - x ^ 2) ≤ 3 / 4 := by
          have hid : 3 / 4 - 2 * x * (1 - x ^ 2)
              = (1 - 2 * x) * (3 - 2 * x - 4 * x ^ 2) / 4 := by ring
          have hfac1 : 0 ≤ 1 - 2 * x := by linarith
          have hfac2 : 0 ≤ 3 - 2 * x - 4 * x ^ 2 := by nlinarith
          nlinarith
        have hB : (1 - x ^ 2) ^ 4 ≤ 1 := by
          have hle1 : 1 - x ^ 2 ≤ 1 := by nlinarith
          calc (1 - x ^ 2) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ h1x2_pos.le hle1 4
            _ = 1 := by norm_num
        linarith
      · have hA : 2 * x * (1 - x ^ 2) ≤ 4 / 5 := by
          have hid : 4 - 27 * x ^ 2 * (1 - x ^ 2) ^ 2
              = (1 - 3 * x ^ 2) ^ 2 * (4 - 3 * x ^ 2) := by ring
          have h43 : 0 ≤ 4 - 3 * x ^ 2 := by nlinarith
          have hsq_bound : 27 * x ^ 2 * (1 - x ^ 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (1 - 3 * x ^ 2)]
          have hprod_nn : 0 ≤ 2 * x * (1 - x ^ 2) := by positivity
          have hsq45 : (2 * x * (1 - x ^ 2)) ^ 2 ≤ (4 / 5) ^ 2 := by nlinarith
          nlinarith
        have hB : (1 / 4) * (1 - x ^ 2) ^ 4 ≤ 1 / 5 := by
          have hle34 : 1 - x ^ 2 ≤ 3 / 4 := by nlinarith
          have hpow34 : (1 - x ^ 2) ^ 4 ≤ (3 / 4) ^ 4 :=
            pow_le_pow_left₀ h1x2_pos.le hle34 4
          linarith
        linarith
    linarith
  have hconvex :
      y * (Real.sqrt (u * (u + 2)) + ℓ * (1 + u)) + (1 / 4) * y ^ 2 * (1 - ℓ)
        = (1 - ℓ) * (y * Real.sqrt (u * (u + 2)) + (1 / 4) * y ^ 2)
          + ℓ * (y * (Real.sqrt (u * (u + 2)) + (1 + u))) := by ring
  rw [hconvex]
  have h1ℓ : 0 ≤ 1 - ℓ := by linarith
  nlinarith

private lemma banach_sqrt2_bounds :
    3 + 2 * Real.sqrt 2 ≤ 35 / 6 ∧ 3 - 2 * Real.sqrt 2 ≤ 1 / 5 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma banach_rational_envelope {v : ℝ} (hv1 : 1 ≤ v) :
    8 * ((35 / 6) * (v ^ 3 / (1 + v) ^ 4) + (1 / 5) * (v / (1 + v) ^ 4)) ≤ 128599 / 25920 := by
  have hvpos : 0 < v := by linarith
  have h1vpos : 0 < 1 + v := by linarith
  have hden_pos : 0 < (1 + v) ^ 4 := by positivity
  rcases le_or_gt v 2 with hv2 | hv2
  · have hv3 : v ^ 3 / (1 + v) ^ 4 ≤ 8 / 81 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have hid : 8 * (1 + v) ^ 4 - 81 * v ^ 3
          = (2 - v) * (v ^ 2 * (33 - 8 * v) + 18 * v + 4) := by ring
      have hfac : 0 ≤ v ^ 2 * (33 - 8 * v) + 18 * v + 4 := by
        have : 0 ≤ 33 - 8 * v := by linarith
        positivity
      have hprod : 0 ≤ (2 - v) * (v ^ 2 * (33 - 8 * v) + 18 * v + 4) :=
        mul_nonneg (by linarith) hfac
      linarith
    have hv1_rat : v / (1 + v) ^ 4 ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have hid : (1 + v) ^ 4 - 16 * v = (v - 1) * (v ^ 3 + 5 * v ^ 2 + 11 * v - 1) := by ring
      have hfac : 0 ≤ v ^ 3 + 5 * v ^ 2 + 11 * v - 1 := by
        have : 0 ≤ v ^ 3 + 5 * v ^ 2 + 10 * v := by positivity
        linarith
      have hprod : 0 ≤ (v - 1) * (v ^ 3 + 5 * v ^ 2 + 11 * v - 1) :=
        mul_nonneg (by linarith) hfac
      linarith
    linarith
  · have hv3 : v ^ 3 / (1 + v) ^ 4 ≤ 27 / 256 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have hid : 27 * (1 + v) ^ 4 - 256 * v ^ 3
          = (v - 3) ^ 2 * (27 * v ^ 2 + 14 * v + 3) := by ring
      have hfac : 0 ≤ (v - 3) ^ 2 * (27 * v ^ 2 + 14 * v + 3) := by positivity
      linarith
    have hv1_rat : v / (1 + v) ^ 4 ≤ 2 / 81 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]
      have hid : 2 * (1 + v) ^ 4 - 81 * v
          = (v - 2) * (2 * v ^ 3 + 12 * v ^ 2 + 36 * v - 1) := by ring
      have hfac : 0 ≤ 2 * v ^ 3 + 12 * v ^ 2 + 36 * v - 1 := by
        have : 0 ≤ 2 * v ^ 3 + 12 * v ^ 2 + 35 * v := by positivity
        linarith
      have hprod : 0 ≤ (v - 2) * (2 * v ^ 3 + 12 * v ^ 2 + 36 * v - 1) :=
        mul_nonneg (by linarith) hfac
      linarith
    linarith

theorem banach_higher_power_envelope {u y : ℝ}
    (hu : 0 ≤ u) (hy0 : 0 ≤ y) (hy : y ≤ 1 / (1 + u / 2) ^ 2) :
    y * (3 * (1 + u) + 2 * Real.sqrt (2 * u * (u + 2))) ≤ 128599 / 25920 := by
  have _ := hy0
  set S : ℝ := Real.sqrt (u * (u + 2))
  have hSnn : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = u * (u + 2) := Real.sq_sqrt (by positivity)
  set v : ℝ := 1 + u + S
  have hv1 : 1 ≤ v := by linarith
  have hvpos : 0 < v := by linarith
  have h1vpos : 0 < 1 + v := by linarith
  have h1u : 2 * v * (1 + u) = v ^ 2 + 1 := by
    have : v ^ 2 + 1 - 2 * v * (1 + u) = S ^ 2 - u * (u + 2) := by
      dsimp [v]
      ring
    linarith
  have hSv : 2 * v * S = v ^ 2 - 1 := by
    have : v ^ 2 - 1 - 2 * v * S = u * (u + 2) - S ^ 2 := by
      dsimp [v]
      ring
    linarith
  have hu2v : 4 * v * (1 + u / 2) = (1 + v) ^ 2 := by
    linarith [h1u]
  have hsqrt2_mul : Real.sqrt (2 * u * (u + 2)) = Real.sqrt 2 * S := by
    rw [show 2 * u * (u + 2) = 2 * (u * (u + 2)) by ring, Real.sqrt_mul (by norm_num)]
  have hstep1 :
      y * (3 * (1 + u) + 2 * Real.sqrt (2 * u * (u + 2)))
        ≤ (1 / (1 + u / 2) ^ 2) * (3 * (1 + u) + 2 * Real.sqrt (2 * u * (u + 2))) :=
    mul_le_mul_of_nonneg_right hy (by positivity)
  have hrewrite :
      (1 / (1 + u / 2) ^ 2) * (3 * (1 + u) + 2 * Real.sqrt (2 * u * (u + 2)))
        = 8 * ((3 + 2 * Real.sqrt 2) * (v ^ 3 / (1 + v) ^ 4)
            + (3 - 2 * Real.sqrt 2) * (v / (1 + v) ^ 4)) := by
    rw [hsqrt2_mul]
    have h1u' : 1 + u = (v ^ 2 + 1) / (2 * v) := by
      field_simp
      linarith [h1u]
    have hS' : S = (v ^ 2 - 1) / (2 * v) := by
      field_simp
      linarith [hSv]
    have hu2' : 1 + u / 2 = (1 + v) ^ 2 / (4 * v) := by
      field_simp
      linarith [hu2v]
    rw [h1u', hS', hu2']
    field_simp
    ring
  have ⟨hc_hi, hc_lo⟩ := banach_sqrt2_bounds
  have hstep2 :
      8 * ((3 + 2 * Real.sqrt 2) * (v ^ 3 / (1 + v) ^ 4)
          + (3 - 2 * Real.sqrt 2) * (v / (1 + v) ^ 4))
        ≤ 8 * ((35 / 6) * (v ^ 3 / (1 + v) ^ 4) + (1 / 5) * (v / (1 + v) ^ 4)) := by
    have ht1 : (3 + 2 * Real.sqrt 2) * (v ^ 3 / (1 + v) ^ 4)
        ≤ (35 / 6) * (v ^ 3 / (1 + v) ^ 4) :=
      mul_le_mul_of_nonneg_right hc_hi (by positivity)
    have ht2 : (3 - 2 * Real.sqrt 2) * (v / (1 + v) ^ 4)
        ≤ (1 / 5) * (v / (1 + v) ^ 4) :=
      mul_le_mul_of_nonneg_right hc_lo (by positivity)
    linarith
  have hstep3 := banach_rational_envelope hv1
  linarith

theorem banach_const_lt_five : (128599 : ℝ) / 25920 < 5 := by
  norm_num

theorem five_lt_two_mul_exp_one : (5 : ℝ) < 2 * Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

theorem square_zero_slack_ge {s ℓ : ℝ} (hs : 0 < s) (hℓ : 0 ≤ ℓ) :
    2 + 2 * ℓ ≤ 2 + 1 / s + ℓ ^ 2 * s := by
  have _ := hℓ
  have hdiff : (2 + 1 / s + ℓ ^ 2 * s) - (2 + 2 * ℓ) = (1 - ℓ * s) ^ 2 / s := by
    field_simp
    ring
  have hnn : 0 ≤ (1 - ℓ * s) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
  linarith

end BinomialAndEnvelopes

end TruthMines.QuadraticKreissPowerBounds
