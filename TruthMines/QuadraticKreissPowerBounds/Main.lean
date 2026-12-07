import Mathlib.Analysis.Normed.Module.FiniteDimension
import TruthMines.QuadraticKreissPowerBounds.FirstPower
import TruthMines.QuadraticKreissPowerBounds.ScalarBounds
import TruthMines.QuadraticKreissPowerBounds.Triangular2x2

/-!
# The Sharp Quadratic Kreiss Power Bound

Main theorems formalizing `experiments/quadratic-kreiss-power-bounds/README.md`:

- **Two-dimensional Euclidean fixed-`K` envelope (`norm_pow_le_sharpKreissBound_dim2`,
  `euclideanFixedKEnvelope_eq`)**:
  for every `1 ≤ K`, `P_2(2, K) = 2(K + √(K^2 - 1))`, attained at the first power by the
  square-zero operator `squareZeroOp (sharpKreissBound K)`.
- **Sharp Euclidean Kreiss multiplier (`powerSup_div_kreissConstant_lt_four`,
  `euclideanKreissMultiplier_eq_four`)**:
  `M(A) / 𝒦(A) < 4` for every finite-Kreiss-constant operator on `EuclideanSpace ℂ (Fin 2)`, and
  `C_2(2) = 4`.
- **Arbitrary-dimension Hilbert quadratic theorem (`norm_pow_le_sharpKreissBound_hilbert_quadratic`)**:
  for every bounded operator `A` on a complex Hilbert space annihilated by a quadratic polynomial,
  `IsKreissBounded A K` (`1 ≤ K`) implies `‖A ^ k‖ ≤ 2(K + √(K^2 - 1))` for all `k : ℕ`.
- **Arbitrary-dimension Banach quadratic theorem (`norm_pow_le_banach_quadratic`) and 2D
  arbitrary-norm corollary (`powerSup_div_kreissConstant_le_arbitrary_norm_dim2`)**:
  for every bounded operator `A` on a complex Banach space annihilated by a quadratic polynomial,
  `IsKreissBounded A K` (`1 ≤ K`) implies `‖A ^ k‖ ≤ (128599 / 25920) * K < 5 * K`, whence
  `4 ≤ C(2) ≤ 128599 / 25920 < 5 < 2 * Real.exp 1`.
-/

set_option autoImplicit false

open scoped ENNReal InnerProductSpace

namespace TruthMines.QuadraticKreissPowerBounds

section ScalingHelper

private lemma one_sub_mul_le_pow {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n
  | 0 => by simp
  | m + 1 => by
      have ih := one_sub_mul_le_pow hε0 hε1 m
      have h1ε : 0 ≤ 1 - ε := by linarith
      have hmul : (1 - (m : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ m * (1 - ε) :=
        mul_le_mul_of_nonneg_right ih h1ε
      have hquad : 0 ≤ (m : ℝ) * ε ^ 2 := by positivity
      calc 1 - ((m + 1 : ℕ) : ℝ) * ε
          ≤ (1 - (m : ℝ) * ε) * (1 - ε) := by push_cast; linarith
        _ ≤ (1 - ε) ^ m * (1 - ε) := hmul
        _ = (1 - ε) ^ (m + 1) := by rw [pow_succ]

/-- If `η ^ k * x ≤ M` for all `η ∈ (0, 1)` with `0 ≤ M`, then `x ≤ M`. -/
private theorem le_of_mul_pow_le_for_Ioo {x M : ℝ} (k : ℕ) (hM : 0 ≤ M)
    (h : ∀ η : ℝ, 0 < η → η < 1 → η ^ k * x ≤ M) : x ≤ M := by
  by_contra hgt
  push Not at hgt
  have hxpos : 0 < x := by linarith
  rcases k with _ | m
  · have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    simp only [pow_zero, one_mul] at hhalf
    linarith
  · set n : ℕ := m + 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos m
    set ε : ℝ := min (1 / 2) ((x - M) / (2 * (n : ℝ) * x))
    have hε_pos : 0 < ε := by
      have h1 : (0 : ℝ) < 1 / 2 := by norm_num
      have h2 : 0 < (x - M) / (2 * (n : ℝ) * x) := div_pos (by linarith) (by positivity)
      exact lt_min h1 h2
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε_le_rhs : ε ≤ (x - M) / (2 * (n : ℝ) * x) := min_le_right _ _
    have hη0 : 0 < 1 - ε := by linarith
    have hη1 : 1 - ε < 1 := by linarith
    have hbound := h (1 - ε) hη0 hη1
    have hbern := one_sub_mul_le_pow hε_pos.le (by linarith) n
    have hstep1 : (1 - (n : ℝ) * ε) * x ≤ (1 - ε) ^ n * x :=
      mul_le_mul_of_nonneg_right hbern hxpos.le
    have hmul_ε : (n : ℝ) * ε * x ≤ (x - M) / 2 := by
      have hden : 0 < 2 * (n : ℝ) * x := by positivity
      have h1 : ε * (2 * (n : ℝ) * x) ≤ x - M := (le_div_iff₀ hden).mp hε_le_rhs
      linarith
    linarith

private lemma clm_smul_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (T : E →L[ℂ] E) (n : ℕ) : (c • T) ^ n = c ^ n • T ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ]
    ext x
    simp [mul_apply_eq_comp, smul_smul, mul_comm]

end ScalingHelper

section EuclideanDim2

private theorem norm_pow_upperTriOp_le_of_lt_one {a b c : ℂ} {K : ℝ} {k : ℕ}
    (hK1 : 1 ≤ K) (hA : IsKreissBounded (upperTriOp a b c) K)
    (hca : ‖c‖ ≤ ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k) :
    ‖upperTriOp a b c ^ k‖ ≤ sharpKreissBound K := by
  have hKpos : 0 < K := by linarith
  have hPpos : 0 < sharpKreissBound K := sharpKreissBound_pos hK1
  have hP2 : 2 ≤ sharpKreissBound K := two_le_sharpKreissBound hK1
  set ρ : ℝ := ‖a‖
  rcases eq_or_lt_of_le (norm_nonneg a) with hρ0 | hρpos
  · have ha0 : a = 0 := norm_eq_zero.mp hρ0.symm
    have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm (by linarith [hca]) (norm_nonneg c))
    have hsq : upperTriOp a b c = squareZeroOp b := by simp [ha0, hc0, squareZeroOp]
    rw [hsq, squareZeroOp_pow_eq_zero b hk, norm_zero]
    exact hPpos.le
  · set h : ℝ := 1 - ρ
    have hh : 0 < h := by linarith
    set D : ℝ := ‖a - c‖
    have hD : 0 ≤ D := norm_nonneg _
    have hKinv_le : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
    have hKinv_nn : 0 ≤ K⁻¹ := inv_nonneg.mpr hKpos.le
    have hrad_nn : 0 ≤ 1 - K⁻¹ ^ 2 := by nlinarith
    set ℓ : ℝ := Real.sqrt (1 - K⁻¹ ^ 2)
    have hℓ0 : 0 ≤ ℓ := Real.sqrt_nonneg _
    have hℓsq : ℓ ^ 2 = 1 - K⁻¹ ^ 2 := Real.sq_sqrt hrad_nn
    have hℓ1 : ℓ ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    have hrad_s : ∀ s : ℝ, 0 < s →
        ‖b‖ / K ≤ Real.sqrt (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
          Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s := by
      intro s hs
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
      let ω : ℂ := a / (ρ : ℂ)
      have hω_norm : ‖ω‖ = 1 := by
        dsimp only [ω]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρpos.le, div_self hρpos.ne']
      let z : ℂ := ((1 + s : ℝ) : ℂ) * ω
      have hz_norm : ‖z‖ = 1 + s := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω_norm, mul_one]
      have hz1 : 1 < ‖z‖ := by rw [hz_norm]; linarith
      have hza_eq : z - a = ((s + h : ℝ) : ℂ) * ω := by
        have ha_eq : a = (ρ : ℂ) * ω := by
          dsimp only [ω]
          field_simp [hρc]
        conv_lhs => rw [ha_eq]
        dsimp only [z, h]
        push_cast
        ring
      have hza_norm : ‖z - a‖ = s + h := by
        rw [hza_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω_norm,
          mul_one]
      have hzc_le : ‖z - c‖ ≤ s + h + D := by
        have hsplit : z - c = (z - a) + (a - c) := by ring
        calc ‖z - c‖ = ‖(z - a) + (a - c)‖ := by rw [hsplit]
          _ ≤ ‖z - a‖ + ‖a - c‖ := norm_add_le _ _
          _ = s + h + D := by rw [hza_norm]
      have hzc_ge : s + h ≤ ‖z - c‖ := by
        have hrev : ‖z‖ - ‖c‖ ≤ ‖z - c‖ := norm_sub_norm_le z c
        linarith [hz_norm, hca]
      have hza_pos : 0 < ‖z - a‖ := by linarith
      have hzc_pos : 0 < ‖z - c‖ := by linarith
      have hza_ne : z ≠ a := sub_ne_zero.mp (norm_ne_zero_iff.mp hza_pos.ne')
      have hzc_ne : z ≠ c := sub_ne_zero.mp (norm_ne_zero_iff.mp hzc_pos.ne')
      have hbound := (hA z hz1).2
      rw [hz_norm, add_sub_cancel_left, resolvent_upperTriOp hza_ne hzc_ne] at hbound
      let L : ℝ := K / s
      have hLpos : 0 < L := div_pos hKpos hs
      have hnorm_le : ‖upperTriOp (z - a)⁻¹ (b / ((z - a) * (z - c))) (z - c)⁻¹‖ ≤ L := by
        dsimp only [L]
        rw [le_div_iff₀ hs, mul_comm]
        exact hbound
      have hua : ‖(z - a)⁻¹‖ ≤ L := by
        rw [norm_inv, hza_norm]
        dsimp only [L]
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hs]
        nlinarith only [hK1, hs, hh]
      have hwc : ‖(z - c)⁻¹‖ ≤ L := by
        rw [norm_inv]
        dsimp only [L]
        rw [inv_eq_one_div, div_le_div_iff₀ hzc_pos hs]
        nlinarith only [hK1, hs, hh, hzc_ge]
      have hiff := (opNorm_upperTriOp_le_iff hLpos hua hwc).mp hnorm_le
      have hfac_a : L ^ 2 * ‖z - a‖ ^ 2 - 1 =
          (K ^ 2 / s ^ 2) * (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) := by
        rw [hza_norm]
        dsimp only [L]
        rw [hℓsq]
        field_simp [hs.ne', hKpos.ne']
        ring
      have hfac_c_le : L ^ 2 * ‖z - c‖ ^ 2 - 1 ≤
          (K ^ 2 / s ^ 2) * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) := by
        have hsq_c : ‖z - c‖ ^ 2 ≤ (s + h + D) ^ 2 := by nlinarith only [hzc_pos, hzc_le]
        have hstep : L ^ 2 * ‖z - c‖ ^ 2 - 1 ≤ L ^ 2 * (s + h + D) ^ 2 - 1 := by
          nlinarith only [hsq_c, sq_nonneg L]
        have heq : L ^ 2 * (s + h + D) ^ 2 - 1 =
            (K ^ 2 / s ^ 2) * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) := by
          dsimp only [L]
          rw [hℓsq]
          field_simp [hs.ne', hKpos.ne']
          ring
        linarith
      have hfa_nn : 0 ≤ L ^ 2 * ‖z - a‖ ^ 2 - 1 := by
        rw [hfac_a]; positivity
      have hscale : 0 < ‖z - a‖ ^ 2 * ‖z - c‖ ^ 2 := by positivity
      have hmul_eq :
          (‖z - a‖ ^ 2 * ‖z - c‖ ^ 2) * (L ^ 2 * ‖b / ((z - a) * (z - c))‖ ^ 2) =
            L ^ 2 * ‖b‖ ^ 2 := by
        rw [norm_div, norm_mul]
        field_simp [hza_pos.ne', hzc_pos.ne']
      have hmul_rhs :
          (‖z - a‖ ^ 2 * ‖z - c‖ ^ 2) * ((L ^ 2 - ‖(z - a)⁻¹‖ ^ 2) * (L ^ 2 - ‖(z - c)⁻¹‖ ^ 2)) =
            (L ^ 2 * ‖z - a‖ ^ 2 - 1) * (L ^ 2 * ‖z - c‖ ^ 2 - 1) := by
        rw [norm_inv, norm_inv]
        field_simp [hza_pos.ne', hzc_pos.ne']
      have hscaled : L ^ 2 * ‖b‖ ^ 2 ≤ (L ^ 2 * ‖z - a‖ ^ 2 - 1) * (L ^ 2 * ‖z - c‖ ^ 2 - 1) := by
        have := mul_le_mul_of_nonneg_left hiff hscale.le
        rw [hmul_eq, hmul_rhs] at this
        exact this
      have hsq_b : (‖b‖ / K) ^ 2 ≤
          (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
            ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s ^ 2 := by
        have h1 : (K ^ 2 / s ^ 2) * ‖b‖ ^ 2 ≤
            ((K ^ 2 / s ^ 2) * (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2)) *
              ((K ^ 2 / s ^ 2) * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)) := by
          have hL2 : L ^ 2 = K ^ 2 / s ^ 2 := by dsimp only [L]; ring
          calc (K ^ 2 / s ^ 2) * ‖b‖ ^ 2
              = L ^ 2 * ‖b‖ ^ 2 := by rw [hL2]
            _ ≤ (L ^ 2 * ‖z - a‖ ^ 2 - 1) * (L ^ 2 * ‖z - c‖ ^ 2 - 1) := hscaled
            _ ≤ ((K ^ 2 / s ^ 2) * (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2)) *
                ((K ^ 2 / s ^ 2) * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)) := by
                rw [← hfac_a]
                exact mul_le_mul_of_nonneg_left hfac_c_le hfa_nn
        have hK4 : 0 < K ^ 4 / s ^ 2 := by positivity
        have hrew : (K ^ 4 / s ^ 2) * (‖b‖ / K) ^ 2 = (K ^ 2 / s ^ 2) * ‖b‖ ^ 2 := by
          field_simp [hKpos.ne', hs.ne']
        have hrew2 : (K ^ 4 / s ^ 2) *
            ((h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
              ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s ^ 2) =
            ((K ^ 2 / s ^ 2) * (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2)) *
              ((K ^ 2 / s ^ 2) * ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)) := by
          field_simp [hKpos.ne', hs.ne']
        rw [← hrew, ← hrew2] at h1
        exact le_of_mul_le_mul_left h1 hK4
      have hrhs_sq :
          (Real.sqrt (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
            Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s) ^ 2 =
          (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
            ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s ^ 2 := by
        rw [div_pow, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2),
          Real.sq_sqrt (by positivity : 0 ≤ (h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2)]
      rw [← hrhs_sq] at hsq_b
      have hrhs_nn : 0 ≤ Real.sqrt (h ^ 2 + 2 * h * s + ℓ ^ 2 * s ^ 2) *
          Real.sqrt ((h + D) ^ 2 + 2 * (h + D) * s + ℓ ^ 2 * s ^ 2) / s := by positivity
      nlinarith only [hsq_b, hrhs_nn, div_nonneg (norm_nonneg b) hKpos.le]
    have hrad := radial_factorization_bound hh hD hℓ0 hrad_s
    have hq1 : ‖dividedDiff a c k‖ ≤ (k : ℝ) * ρ ^ (k - 1) :=
      norm_dividedDiff_le_mul le_rfl hca k
    have hq2 : D ≠ 0 → ‖dividedDiff a c k‖ ≤ 2 * ρ ^ k / D := by
      intro hDne
      have hne : a ≠ c := fun heq => hDne (by simp [D, heq])
      exact norm_dividedDiff_le_div le_rfl hca hne k
    have hcross := euclidean_divided_diff_crossover hk hρpos ha1 rfl hD hℓ0
      (div_nonneg (norm_nonneg b) hKpos.le) hrad (norm_nonneg _) hq1 hq2
    set u : ℝ := (k : ℝ) * h / ρ
    set y : ℝ := ρ ^ k
    have hu : 0 ≤ u := by positivity
    have hy0 : 0 ≤ y := pow_nonneg hρpos.le k
    have hy1 : y ≤ 1 := pow_le_one₀ hρpos.le ha1.le
    have hy_bin : y ≤ 1 / (1 + u / 2) ^ 2 := pow_le_inv_sq_of_ge_two hk hρpos ha1
    have hend := euclidean_endpoint_ineq hu hℓ0 hℓ1 hy0 hy_bin
    set P : ℝ := sharpKreissBound K
    have hP_eq : P = 2 * K * (1 + ℓ) := sharpKreissBound_eq_two_mul_one_add hK1
    have hinv_ell : K⁻¹ ^ 2 / (1 + ℓ) = 1 - ℓ := inv_sq_div_one_add_ell hK1
    have h1l_pos : 0 < 1 + ℓ := by linarith
    have hy2P : 2 * K * ((1 / 4) * y ^ 2 * (1 - ℓ)) = y ^ 2 / P := by
      rw [← hinv_ell, hP_eq]
      field_simp [hKpos.ne', h1l_pos.ne']
      ring
    have hbq_le : ‖b * dividedDiff a c k‖ ≤ P - y ^ 2 / P := by
      have hbq_eq : ‖b * dividedDiff a c k‖ = K * ((‖b‖ / K) * ‖dividedDiff a c k‖) := by
        rw [norm_mul]
        field_simp [hKpos.ne']
      have h1 : ‖b * dividedDiff a c k‖ ≤
          2 * K * (y * (Real.sqrt (u * (u + 2)) + ℓ * (1 + u))) := by
        rw [hbq_eq]
        have := mul_le_mul_of_nonneg_left hcross hKpos.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left hend (by positivity : 0 ≤ 2 * K)
      have h2' : 2 * K * (y * (Real.sqrt (u * (u + 2)) + ℓ * (1 + u))) +
          2 * K * ((1 / 4) * y ^ 2 * (1 - ℓ)) ≤ 2 * K * (1 + ℓ) := by
        linarith
      rw [hy2P, ← hP_eq] at h2'
      linarith
    have hPbq : P * ‖b * dividedDiff a c k‖ ≤ P ^ 2 - y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hbq_le hPpos.le
      have hrhs : P * (P - y ^ 2 / P) = P ^ 2 - y ^ 2 := by
        field_simp [hPpos.ne']
      linarith
    have hP2y2_nn : 0 ≤ P ^ 2 - y ^ 2 := by nlinarith only [hP2, hy0, hy1]
    have hPbq_sq : P ^ 2 * ‖b * dividedDiff a c k‖ ^ 2 ≤ (P ^ 2 - y ^ 2) ^ 2 := by
      have h1 : (P * ‖b * dividedDiff a c k‖) ^ 2 ≤ (P ^ 2 - y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hPpos.le (norm_nonneg _)) hPbq 2
      linarith [mul_pow P ‖b * dividedDiff a c k‖ 2]
    have hak_norm : ‖a ^ k‖ = y := by rw [norm_pow]
    have hck_le : ‖c ^ k‖ ≤ y := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg c) hca k
    have hak_leP : ‖a ^ k‖ ≤ P := by linarith
    have hck_leP : ‖c ^ k‖ ≤ P := by linarith
    have hdiag_le : P ^ 2 - y ^ 2 ≤ P ^ 2 - ‖c ^ k‖ ^ 2 := by
      nlinarith only [hck_le, norm_nonneg (c ^ k)]
    have hprod_le : P ^ 2 * ‖b * dividedDiff a c k‖ ^ 2 ≤
        (P ^ 2 - ‖a ^ k‖ ^ 2) * (P ^ 2 - ‖c ^ k‖ ^ 2) := by
      rw [hak_norm]
      calc P ^ 2 * ‖b * dividedDiff a c k‖ ^ 2
          ≤ (P ^ 2 - y ^ 2) * (P ^ 2 - y ^ 2) := by linarith [sq (P ^ 2 - y ^ 2)]
        _ ≤ (P ^ 2 - y ^ 2) * (P ^ 2 - ‖c ^ k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiag_le hP2y2_nn
    rw [upperTriOp_pow]
    exact (opNorm_upperTriOp_le_iff hPpos hak_leP hck_leP).mpr hprod_le

/-- **Sharp two-dimensional Euclidean Kreiss power bound**: for every `1 ≤ K`, every operator `A`
on `EuclideanSpace ℂ (Fin 2)` with `IsKreissBounded A K`, and every `k : ℕ`,
`‖A ^ k‖ ≤ sharpKreissBound K = 2 * (K + √(K ^ 2 - 1))`. -/
theorem norm_pow_le_sharpKreissBound_dim2
    {A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} {K : ℝ}
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K) (k : ℕ) :
    ‖A ^ k‖ ≤ sharpKreissBound K := by
  match k with
  | 0 =>
    rw [pow_zero]
    exact (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2))).trans
      (by linarith [two_le_sharpKreissBound hK1])
  | 1 =>
    rw [pow_one]
    exact norm_le_sharpKreissBound_of_hilbert hK1 hA
  | k + 2 =>
    obtain ⟨U, a, b, c, hca, hU⟩ := exists_schur_upperTriOp A
    have hT_K : IsKreissBounded (upperTriOp a b c) K := by
      rw [← hU]
      exact (isKreissBounded_conjIsometry U).mpr hA
    have ha_le1 : ‖a‖ ≤ 1 :=
      norm_le_one_of_mem_spectrum_of_isKreissBounded hT_K (mem_spectrum_upperTriOp_left a b c)
    have hnorm_pow : ‖A ^ (k + 2)‖ = ‖upperTriOp a b c ^ (k + 2)‖ := by
      rw [← hU, ← map_pow, TruthMines.Core.norm_conjIsometry]
    rw [hnorm_pow]
    refine le_of_mul_pow_le_for_Ioo (k + 2) (sharpKreissBound_pos hK1).le fun η hη0 hη1 => ?_
    have hη_K : IsKreissBounded ((η : ℂ) • upperTriOp a b c) K :=
      isKreissBounded_smul_of_mem_Ioo hη0 hη1 hT_K
    rw [upperTriOp_smul] at hη_K
    have hca' : ‖(η : ℂ) * c‖ ≤ ‖(η : ℂ) * a‖ := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hca (norm_nonneg _)
    have ha1' : ‖(η : ℂ) * a‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]
      nlinarith
    have hbound := norm_pow_upperTriOp_le_of_lt_one hK1 hη_K hca' ha1' (by omega : 2 ≤ k + 2)
    rw [← upperTriOp_smul, clm_smul_pow, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hη0.le] at hbound
    exact hbound

/-- **Exact fixed-`K` Euclidean Kreiss power envelope**: for every `1 ≤ K`,
`P_2(2, K) = 2 * (K + √(K ^ 2 - 1))`, attained at `k = 1` by `squareZeroOp (sharpKreissBound K)`. -/
theorem euclideanFixedKEnvelope_eq {K : ℝ} (hK1 : 1 ≤ K) :
    euclideanFixedKEnvelope K = ENNReal.ofReal (sharpKreissBound K) := by
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun hKA => iSup_le fun k => ?_
    have hA : IsKreissBounded A K := (kreissConstant_le_ofReal_iff (by linarith)).mp hKA
    exact ENNReal.ofReal_le_ofReal (norm_pow_le_sharpKreissBound_dim2 hK1 hA k)
  · set b : ℝ := sharpKreissBound K
    have hb2 : 2 ≤ b := two_le_sharpKreissBound hK1
    have hb0 : 0 ≤ b := by linarith
    have hK_sq0 : kreissConstant (squareZeroOp (b : ℂ)) ≤ ENNReal.ofReal K :=
      (kreissConstant_squareZeroOp_le_iff hb0 hK1).mpr le_rfl
    have hsup : powerSup (squareZeroOp (b : ℂ)) = ENNReal.ofReal b := by
      rw [powerSup_squareZeroOp hb0, max_eq_right (by linarith)]
    calc ENNReal.ofReal b = powerSup (squareZeroOp (b : ℂ)) := hsup.symm
      _ ≤ euclideanFixedKEnvelope K :=
          le_iSup₂ (f := fun (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            (_ : kreissConstant A ≤ ENNReal.ofReal K) => powerSup A)
            (squareZeroOp (b : ℂ)) hK_sq0

/-- Every finite-Kreiss-constant `2 × 2` Euclidean operator has `M(A) / 𝒦(A) < 4`. -/
theorem powerSup_div_kreissConstant_lt_four
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hfin : kreissConstant A ≠ ⊤) :
    powerSup A / kreissConstant A < 4 := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin 2)) :=
    ⟨⟨WithLp.toLp 2 ![1, 0], 0, fun h => by
      have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) h
      simp at h0⟩⟩
  set K : ℝ := (kreissConstant A).toReal
  have hA : IsKreissBounded A K := isKreissBounded_toReal hfin
  have hK1 : 1 ≤ K := one_le_of_isKreissBounded hA
  have hKpos : 0 < K := by linarith
  have hKA_eq : kreissConstant A = ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin).symm
  have hpow_le : powerSup A ≤ ENNReal.ofReal (sharpKreissBound K) :=
    iSup_le fun k => ENNReal.ofReal_le_ofReal (norm_pow_le_sharpKreissBound_dim2 hK1 hA k)
  calc powerSup A / kreissConstant A
      ≤ ENNReal.ofReal (sharpKreissBound K) / ENNReal.ofReal K := by
        rw [hKA_eq]
        exact ENNReal.div_le_div_right hpow_le (ENNReal.ofReal K)
    _ = ENNReal.ofReal (sharpKreissBound K / K) :=
        (ENNReal.ofReal_div_of_pos hKpos).symm
    _ < ENNReal.ofReal 4 :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).mpr
          (sharpKreissBound_div_lt_four hK1)
    _ = 4 := by norm_num

/-- **Sharp two-dimensional Euclidean Kreiss multiplier**: `C_2(2) = 4`. -/
theorem euclideanKreissMultiplier_eq_four : euclideanKreissMultiplier = 4 := by
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun hfin => ?_
    exact (powerSup_div_kreissConstant_lt_four A hfin).le
  · by_contra hlt
    push Not at hlt
    have hfin : euclideanKreissMultiplier ≠ ⊤ := ne_top_of_lt hlt
    set m : ℝ := euclideanKreissMultiplier.toReal
    have hm_eq : euclideanKreissMultiplier = ENNReal.ofReal m := (ENNReal.ofReal_toReal hfin).symm
    have hm_lt : m < 4 := by
      have h1 : ENNReal.ofReal m < ENNReal.ofReal 4 := by simpa [hm_eq] using hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4)).mp h1
    set b : ℝ := max 3 (16 / (4 - m) + 1)
    have hb3 : 3 ≤ b := le_max_left _ _
    have hb2 : 2 < b := by linarith
    have hb0 : 0 ≤ b := by linarith
    have hb_big : 16 / (4 - m) < b := by
      have : 16 / (4 - m) + 1 ≤ b := le_max_right _ _
      linarith
    have hK_eq : kreissConstant (squareZeroOp (b : ℂ)) =
        ENNReal.ofReal ((b ^ 2 + 4) / (4 * b)) := by
      rw [kreissConstant_squareZeroOp_eq hb0]
      simp [not_le.mpr hb2]
    have hK_fin : kreissConstant (squareZeroOp (b : ℂ)) ≠ ⊤ := by
      rw [hK_eq]
      exact ENNReal.ofReal_ne_top
    have hP_eq : powerSup (squareZeroOp (b : ℂ)) = ENNReal.ofReal b := by
      rw [powerSup_squareZeroOp hb0, max_eq_right (by linarith)]
    have hden_pos : 0 < (b ^ 2 + 4) / (4 * b) := by positivity
    have hratio : powerSup (squareZeroOp (b : ℂ)) / kreissConstant (squareZeroOp (b : ℂ)) =
        ENNReal.ofReal (4 * b ^ 2 / (b ^ 2 + 4)) := by
      rw [hP_eq, hK_eq, ← ENNReal.ofReal_div_of_pos hden_pos]
      congr 1
      have hne : b ^ 2 + 4 ≠ 0 := by positivity
      field_simp [hne, (show b ≠ 0 by linarith)]
    have hgt : m < 4 * b ^ 2 / (b ^ 2 + 4) := by
      have h16 : 16 < b * (4 - m) := (div_lt_iff₀ (by linarith)).mp hb_big
      have hb_lt_sq : b < b ^ 2 + 4 := by nlinarith
      have h16' : 16 < (4 - m) * (b ^ 2 + 4) := by nlinarith
      rw [lt_div_iff₀ (by positivity : 0 < b ^ 2 + 4)]
      linarith
    have hle : ENNReal.ofReal (4 * b ^ 2 / (b ^ 2 + 4)) ≤ ENNReal.ofReal m := by
      rw [← hratio, ← hm_eq]
      exact le_iSup₂ (f := fun (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (_ : kreissConstant A ≠ ⊤) => powerSup A / kreissConstant A)
        (squareZeroOp (b : ℂ)) hK_fin
    have hgt_enn : ENNReal.ofReal m < ENNReal.ofReal (4 * b ^ 2 / (b ^ 2 + 4)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hgt
    exact not_lt_of_ge hle hgt_enn

end EuclideanDim2

section HilbertQuadratic

/-- Explicit linear isometry equivalence from the span of an orthonormal pair `{e₁, e₂}` in a
complex Hilbert space onto `EuclideanSpace ℂ (Fin 2)`. -/
private noncomputable def orthonormalPairEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (e₁ e₂ : H)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0) :
    (Submodule.span ℂ ({e₁, e₂} : Set H)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  have h21 : ⟪e₂, e₁⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hmem₁ : e₁ ∈ Submodule.span ℂ ({e₁, e₂} : Set H) :=
    Submodule.subset_span (by simp)
  have hmem₂ : e₂ ∈ Submodule.span ℂ ({e₁, e₂} : Set H) :=
    Submodule.subset_span (by simp)
  have hdecomp : ∀ x : Submodule.span ℂ ({e₁, e₂} : Set H),
      x.1 = ⟪e₁, x.1⟫_ℂ • e₁ + ⟪e₂, x.1⟫_ℂ • e₂ := by
    intro x
    have hx := x.2
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨α, β, hab⟩
    rw [← hab]
    simp [inner_add_right, inner_smul_right, he₁, he₂, horth, h21]
  { toFun := fun x => WithLp.toLp 2 ![⟪e₁, x.1⟫_ℂ, ⟪e₂, x.1⟫_ℂ]
    invFun := fun y => ⟨y 0 • e₁ + y 1 • e₂,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hmem₁) (Submodule.smul_mem _ _ hmem₂)⟩
    left_inv := fun x => Subtype.ext (hdecomp x).symm
    right_inv := fun y => by
      ext i
      fin_cases i <;>
        simp [inner_add_right, inner_smul_right, he₁, he₂, horth, h21]
    map_add' := fun x y => by
      ext i
      fin_cases i <;> simp [inner_add_right]
    map_smul' := fun c x => by
      ext i
      fin_cases i <;> simp [inner_smul_right]
    norm_map' := fun x => by
      have hsq : ‖WithLp.toLp 2 ![⟪e₁, x.1⟫_ℂ, ⟪e₂, x.1⟫_ℂ]‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change ‖⟪e₁, x.1⟫_ℂ‖ ^ 2 + ‖⟪e₂, x.1⟫_ℂ‖ ^ 2 = ‖x.1‖ ^ 2
        conv_rhs => rw [hdecomp x]
        rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
          map_zero, mul_zero, add_zero, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one]
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 ![⟪e₁, x.1⟫_ℂ, ⟪e₂, x.1⟫_ℂ]‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
      change ‖WithLp.toLp 2 ![⟪e₁, x.1⟫_ℂ, ⟪e₂, x.1⟫_ℂ]‖ = ‖x‖
      nlinarith }

private theorem norm_pow_apply_le_of_unit_hilbert_quadratic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {a c : ℂ} {K : ℝ}
    (hfac : (A - a • (1 : H →L[ℂ] H)) * (A - c • (1 : H →L[ℂ] H)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K) (k : ℕ)
    {e₁ : H} (he₁_norm : ‖e₁‖ = 1) :
    ‖(A ^ k) e₁‖ ≤ sharpKreissBound K := by
  have hP2 : 2 ≤ sharpKreissBound K := two_le_sharpKreissBound hK1
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at he₁_norm
    norm_num at he₁_norm
  set lam : ℂ := ⟪e₁, A e₁⟫_ℂ with hlam_def
  set w : H := A e₁ - lam • e₁ with hw_def
  by_cases hw : w = 0
  · have heig : A e₁ = lam • e₁ := sub_eq_zero.mp hw
    have hlam_spec : lam ∈ spectrum ℂ A :=
      TruthMines.Core.mem_spectrum_of_eigenvector A he₁_ne heig
    have hlam_le : ‖lam‖ ≤ 1 := norm_le_one_of_mem_spectrum_of_isKreissBounded hA hlam_spec
    have hpow_e₁ : ∀ n : ℕ, (A ^ n) e₁ = lam ^ n • e₁ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig, smul_smul, pow_succ]
    rw [hpow_e₁ k, norm_smul, norm_pow, he₁_norm, mul_one]
    have hpow_le1 : ‖lam‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hlam_le
    linarith
  · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    set e₂ : H := ((‖w‖ : ℂ)⁻¹) • w with he₂_def
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [he₂_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ hnw]
    have horth : ⟪e₁, e₂⟫_ℂ = 0 := by
      have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, he₁_norm]
        simp
      rw [he₂_def, inner_smul_right, hw_def, inner_sub_right, inner_smul_right, h11, mul_one,
        hlam_def, sub_self, mul_zero]
    let W : Submodule ℂ H := Submodule.span ℂ ({e₁, e₂} : Set H)
    have he₁W : e₁ ∈ W := Submodule.subset_span (by simp)
    have he₂W : e₂ ∈ W := Submodule.subset_span (by simp)
    have hwe₂ : (‖w‖ : ℂ) • e₂ = w := by
      rw [he₂_def, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnw), one_smul]
    have hAe₁_eq : A e₁ = lam • e₁ + (‖w‖ : ℂ) • e₂ := by
      rw [hwe₂, hw_def]
      abel
    have hAe₁W : A e₁ ∈ W := by
      rw [hAe₁_eq]
      exact W.add_mem (W.smul_mem _ he₁W) (W.smul_mem _ he₂W)
    have hAAe₁ : A (A e₁) = (a + c) • A e₁ - (a * c) • e₁ := by
      have hfac' : A * A - a • A - c • A + (a * c) • (1 : H →L[ℂ] H) = 0 := by
        rw [← hfac, sub_mul, mul_sub, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
          smul_mul_smul_comm, mul_one]
        abel
      have h0 := congrArg (fun (L : H →L[ℂ] H) => L e₁) hfac'
      simp only [add_apply, sub_apply, smul_apply, mul_apply_eq_comp, one_apply_eq_self,
        zero_apply] at h0
      apply sub_eq_zero.mp
      rw [add_smul, ← h0]
      abel
    have hAwW : A w ∈ W := by
      have hAw : A w = A (A e₁) - lam • A e₁ := by
        rw [hw_def, map_sub, map_smul A lam e₁]
      rw [hAw, hAAe₁]
      exact W.sub_mem (W.sub_mem (W.smul_mem _ hAe₁W) (W.smul_mem _ he₁W))
        (W.smul_mem _ hAe₁W)
    have hAe₂W : A e₂ ∈ W := by
      rw [he₂_def, map_smul A ((‖w‖ : ℂ)⁻¹) w]
      exact W.smul_mem _ hAwW
    have hW_inv : ∀ x ∈ W, A x ∈ W := by
      intro x hx
      rw [Submodule.mem_span_pair] at hx
      rcases hx with ⟨α, β, rfl⟩
      rw [map_add, map_smul A α e₁, map_smul A β e₂]
      exact W.add_mem (W.smul_mem _ hAe₁W) (W.smul_mem _ hAe₂W)
    let U : W ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      orthonormalPairEquiv e₁ e₂ he₁_norm he₂_norm horth
    have : FiniteDimensional ℂ W := Module.Finite.equiv U.symm.toLinearEquiv
    let AW : W →L[ℂ] W := TruthMines.Core.restrictInvariant A hW_inv
    have hAW_K : IsKreissBounded AW K := isKreissBounded_restrictInvariant hW_inv hA
    have hU_K : IsKreissBounded (TruthMines.Core.conjIsometry U AW) K :=
      (isKreissBounded_conjIsometry U).mpr hAW_K
    have hpow_le : ‖AW ^ k‖ ≤ sharpKreissBound K := by
      have h1 := norm_pow_le_sharpKreissBound_dim2 hK1 hU_K k
      rwa [← map_pow, TruthMines.Core.norm_conjIsometry] at h1
    let e₁W : W := ⟨e₁, he₁W⟩
    have hact : (A ^ k) e₁ = ((AW ^ k) e₁W : H) :=
      (TruthMines.Core.restrictInvariant_pow_apply A hW_inv k e₁W).symm
    calc ‖(A ^ k) e₁‖ = ‖((AW ^ k) e₁W : H)‖ := by rw [hact]
      _ = ‖(AW ^ k) e₁W‖ := rfl
      _ ≤ ‖AW ^ k‖ * ‖e₁W‖ := (AW ^ k).le_opNorm e₁W
      _ = ‖AW ^ k‖ * 1 := by change ‖AW ^ k‖ * ‖e₁‖ = ‖AW ^ k‖ * 1; rw [he₁_norm]
      _ = ‖AW ^ k‖ := mul_one _
      _ ≤ sharpKreissBound K := hpow_le

/-- **Arbitrary-dimension Hilbert quadratic theorem**: if `A` is a bounded operator on a complex
Hilbert space annihilated by a nonzero polynomial of degree at most `2`, and `IsKreissBounded A K`
with `1 ≤ K`, then `‖A ^ k‖ ≤ sharpKreissBound K = 2 * (K + √(K ^ 2 - 1))` for all `k : ℕ`. -/
theorem norm_pow_le_sharpKreissBound_hilbert_quadratic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {K : ℝ}
    (hquad : IsAnnihilatedByQuadratic A) (hK1 : 1 ≤ K) (hA : IsKreissBounded A K) (k : ℕ) :
    ‖A ^ k‖ ≤ sharpKreissBound K := by
  have hPpos : 0 < sharpKreissBound K := sharpKreissBound_pos hK1
  obtain ⟨a, c, hfac⟩ := (isAnnihilatedByQuadratic_iff_exists_roots A).mp hquad
  refine ContinuousLinearMap.opNorm_le_bound _ hPpos.le fun v => ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    set e₁ : H := ((‖v‖ : ℂ)⁻¹) • v
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hnv]
    have hv_eq : v = (‖v‖ : ℂ) • e₁ := by
      dsimp only [e₁]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnv), one_smul]
    have hunit := norm_pow_apply_le_of_unit_hilbert_quadratic hfac hK1 hA k he₁_norm
    calc ‖(A ^ k) v‖
        = ‖(A ^ k) ((‖v‖ : ℂ) • e₁)‖ := by conv_lhs => rw [hv_eq]
      _ = ‖(A ^ k) e₁‖ * ‖v‖ := by
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v), mul_comm]
      _ ≤ sharpKreissBound K * ‖v‖ := mul_le_mul_of_nonneg_right hunit (norm_nonneg v)

end HilbertQuadratic

section BanachQuadratic

private theorem quadratic_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (a c : ℂ) :
    (A - c • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) =
      (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) := by
  ext x
  simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul,
    smul_sub, smul_smul, mul_comm c a]
  abel

private theorem pow_eq_smul_one_add_dividedDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A : E →L[ℂ] E} {a c : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0) (n : ℕ) :
    A ^ n = c ^ n • (1 : E →L[ℂ] E) + dividedDiff a c n • (A - c • (1 : E →L[ℂ] E)) := by
  have hmul : A * (A - c • (1 : E →L[ℂ] E)) = a • (A - c • (1 : E →L[ℂ] E)) := by
    have h1 : A * (A - c • (1 : E →L[ℂ] E)) - a • (A - c • (1 : E →L[ℂ] E)) = 0 := by
      simpa [sub_mul, smul_mul_assoc, one_mul] using hfac
    exact sub_eq_zero.mp h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_add, mul_smul_comm, mul_one, mul_smul_comm, hmul, smul_smul,
      dividedDiff_succ, add_smul, pow_succ']
    have hA : c ^ n • A = (c * c ^ n) • (1 : E →L[ℂ] E) + c ^ n • (A - c • (1 : E →L[ℂ] E)) := by
      rw [smul_sub, smul_smul, mul_comm c (c ^ n), add_sub_cancel]
    rw [hA, mul_comm (dividedDiff a c n) a]
    abel

private theorem sub_smul_eq_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c z : ℂ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hz : z ∈ resolventSet ℂ A) :
    A - c • (1 : E →L[ℂ] E) =
      ((z - a) * (z - c)) • resolvent A z - (z - a) • (1 : E →L[ℂ] E) := by
  have hident :
      (algebraMap ℂ (E →L[ℂ] E) z - A) * (A - c • (1 : E →L[ℂ] E)) =
        ((z - a) * (z - c)) • (1 : E →L[ℂ] E) -
          (z - a) • (algebraMap ℂ (E →L[ℂ] E) z - A) := by
    have h1 : algebraMap ℂ (E →L[ℂ] E) z - A =
        (z - a) • (1 : E →L[ℂ] E) - (A - a • (1 : E →L[ℂ] E)) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_smul]
      abel
    rw [h1, sub_mul, hfac, sub_zero, smul_mul_assoc, one_mul, ← h1,
      Algebra.algebraMap_eq_smul_one, mul_smul, smul_sub, smul_sub, sub_smul z c, smul_sub]
    abel
  have hmul := congrArg (resolvent A z * ·) hident
  rw [← mul_assoc, TruthMines.Core.resolvent_mul_eq_one hz, one_mul, mul_sub, mul_smul_comm,
    mul_one, mul_smul_comm, TruthMines.Core.resolvent_mul_eq_one hz] at hmul
  exact hmul

private theorem norm_pow_banach_of_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} {a c : ℂ} {K : ℝ} {k : ℕ}
    (hfac : (A - a • (1 : E →L[ℂ] E)) * (A - c • (1 : E →L[ℂ] E)) = 0)
    (hK1 : 1 ≤ K) (hA : IsKreissBounded A K)
    (hca : ‖c‖ ≤ ‖a‖) (ha1 : ‖a‖ < 1) (hk : 2 ≤ k) :
    ‖A ^ k‖ ≤ (128599 / 25920) * K := by
  have hKpos : 0 < K := by linarith
  set ρ : ℝ := ‖a‖
  rcases eq_or_lt_of_le (norm_nonneg a) with hρ0 | hρpos
  · have ha0 : a = 0 := norm_eq_zero.mp hρ0.symm
    have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm (by linarith [hca]) (norm_nonneg c))
    have hsq : A ^ 2 = 0 := by
      rw [sq]
      simpa [ha0, hc0] using hfac
    have hpow0 : A ^ k = 0 := by
      rw [← Nat.add_sub_of_le hk, pow_add, hsq, zero_mul]
    rw [hpow0, norm_zero]
    positivity
  · set h : ℝ := 1 - ρ
    have hh : 0 < h := by linarith
    set D : ℝ := ‖a - c‖
    have hD : 0 ≤ D := norm_nonneg _
    have hrad_s : ∀ s : ℝ, 0 < s →
        ‖A - c • (1 : E →L[ℂ] E)‖ / K ≤ (h + s) * (h + D + s) / s + (h + s) := by
      intro s hs
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρpos.ne'
      let ω : ℂ := a / (ρ : ℂ)
      have hω_norm : ‖ω‖ = 1 := by
        dsimp only [ω]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρpos.le, div_self hρpos.ne']
      let z : ℂ := ((1 + s : ℝ) : ℂ) * ω
      have hz_norm : ‖z‖ = 1 + s := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω_norm, mul_one]
      have hz1 : 1 < ‖z‖ := by rw [hz_norm]; linarith
      have hza_eq : z - a = ((s + h : ℝ) : ℂ) * ω := by
        have ha_eq : a = (ρ : ℂ) * ω := by
          dsimp only [ω]
          field_simp [hρc]
        conv_lhs => rw [ha_eq]
        dsimp only [z, h]
        push_cast
        ring
      have hza_norm : ‖z - a‖ = h + s := by
        rw [hza_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hω_norm,
          mul_one]
        ring
      have hzc_le : ‖z - c‖ ≤ h + D + s := by
        have hsplit : z - c = (z - a) + (a - c) := by ring
        calc ‖z - c‖ = ‖(z - a) + (a - c)‖ := by rw [hsplit]
          _ ≤ ‖z - a‖ + ‖a - c‖ := norm_add_le _ _
          _ = h + s + D := by rw [hza_norm]
          _ = h + D + s := by ring
      obtain ⟨hres, hbound⟩ := hA z hz1
      rw [hz_norm, add_sub_cancel_left] at hbound
      have hres_le : ‖resolvent A z‖ ≤ K / s := by
        rw [le_div_iff₀ hs, mul_comm]
        exact hbound
      have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hnorm : ‖A - c • (1 : E →L[ℂ] E)‖ ≤
          K * ((h + s) * (h + D + s) / s + (h + s)) := by
        rw [sub_smul_eq_resolvent hfac hres]
        calc ‖((z - a) * (z - c)) • resolvent A z - (z - a) • (1 : E →L[ℂ] E)‖
            ≤ ‖((z - a) * (z - c)) • resolvent A z‖ + ‖(z - a) • (1 : E →L[ℂ] E)‖ :=
              norm_sub_le _ _
          _ = ‖z - a‖ * ‖z - c‖ * ‖resolvent A z‖ + ‖z - a‖ * ‖(1 : E →L[ℂ] E)‖ := by
              rw [norm_smul, norm_mul, norm_smul]
          _ ≤ (h + s) * (h + D + s) * (K / s) + (h + s) * 1 := by
              have h1 : ‖z - a‖ * ‖z - c‖ * ‖resolvent A z‖ ≤
                  (h + s) * (h + D + s) * (K / s) := by
                rw [hza_norm]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hzc_le (by linarith))
                  hres_le (norm_nonneg _) (by positivity)
              have h2 : ‖z - a‖ * ‖(1 : E →L[ℂ] E)‖ ≤ (h + s) * 1 := by
                rw [hza_norm]
                exact mul_le_mul_of_nonneg_left hid1 (by linarith)
              linarith
          _ ≤ (h + s) * (h + D + s) * (K / s) + K * (h + s) := by nlinarith
          _ = K * ((h + s) * (h + D + s) / s + (h + s)) := by ring
      rw [div_le_iff₀ hKpos]
      linarith
    have hrad := banach_radial_bound hh hD hrad_s
    have hq1 : ‖dividedDiff a c k‖ ≤ (k : ℝ) * ρ ^ (k - 1) :=
      norm_dividedDiff_le_mul le_rfl hca k
    have hq2 : D ≠ 0 → ‖dividedDiff a c k‖ ≤ 2 * ρ ^ k / D := by
      intro hDne
      have hne : a ≠ c := fun heq => hDne (by simp [D, heq])
      exact norm_dividedDiff_le_div le_rfl hca hne k
    have hcross := banach_divided_diff_crossover hk hρpos ha1 rfl hD
      (div_nonneg (norm_nonneg _) hKpos.le) hrad (norm_nonneg _) hq1 hq2
    set u : ℝ := (k : ℝ) * h / ρ
    have hy_bin : ρ ^ k ≤ 1 / (1 + u / 2) ^ 2 := pow_le_inv_sq_of_ge_two hk hρpos ha1
    have henv := banach_higher_power_envelope (by positivity : 0 ≤ u) (pow_nonneg hρpos.le k) hy_bin
    have hcomb : ρ ^ k + (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖ ≤ 128599 / 25920 :=
      hcross.trans henv
    have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖A ^ k‖
        = ‖c ^ k • (1 : E →L[ℂ] E) + dividedDiff a c k • (A - c • (1 : E →L[ℂ] E))‖ := by
          rw [pow_eq_smul_one_add_dividedDiff hfac k]
      _ ≤ ‖c ^ k • (1 : E →L[ℂ] E)‖ + ‖dividedDiff a c k • (A - c • (1 : E →L[ℂ] E))‖ :=
          norm_add_le _ _
      _ = ‖c‖ ^ k * ‖(1 : E →L[ℂ] E)‖ + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
          rw [norm_smul, norm_pow, norm_smul]
      _ ≤ ρ ^ k * 1 + ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
          have hc_pow : ‖c‖ ^ k ≤ ρ ^ k := pow_le_pow_left₀ (norm_nonneg c) hca k
          have h1 : ‖c‖ ^ k * ‖(1 : E →L[ℂ] E)‖ ≤ ρ ^ k * 1 :=
            mul_le_mul hc_pow hid1 (norm_nonneg _) (pow_nonneg hρpos.le k)
          linarith
      _ ≤ K * (ρ ^ k + (‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖) := by
          have hrew : K * ((‖A - c • (1 : E →L[ℂ] E)‖ / K) * ‖dividedDiff a c k‖) =
              ‖dividedDiff a c k‖ * ‖A - c • (1 : E →L[ℂ] E)‖ := by
            field_simp [hKpos.ne']
          have hK_rho : ρ ^ k ≤ K * ρ ^ k := by nlinarith [pow_nonneg hρpos.le k]
          linarith
      _ ≤ K * (128599 / 25920) := mul_le_mul_of_nonneg_left hcomb hKpos.le
      _ = (128599 / 25920) * K := by ring

/-- **Arbitrary-dimension Banach quadratic theorem**: if `A` is a bounded operator on a complex
Banach space annihilated by a nonzero polynomial of degree at most `2`, and `IsKreissBounded A K`
with `1 ≤ K`, then `‖A ^ k‖ ≤ (128599 / 25920) * K` for all `k : ℕ`. -/
theorem norm_pow_le_banach_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : E →L[ℂ] E} {K : ℝ}
    (hquad : IsAnnihilatedByQuadratic A) (hK1 : 1 ≤ K) (hA : IsKreissBounded A K) (k : ℕ) :
    ‖A ^ k‖ ≤ (128599 / 25920) * K := by
  have hKpos : 0 < K := by linarith
  match k with
  | 0 =>
    rw [pow_zero]
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  | 1 =>
    rw [pow_one]
    have h1 := norm_le_four_mul_of_banach hK1 hA
    linarith
  | k + 2 =>
    obtain ⟨a, c, hfac⟩ := (isAnnihilatedByQuadratic_iff_exists_roots A).mp hquad
    have hdeg1 : ∀ r : ℂ, A - r • (1 : E →L[ℂ] E) = 0 →
        ‖A ^ (k + 2)‖ ≤ (128599 / 25920) * K := by
      intro r hr
      have hAr : A = r • (1 : E →L[ℂ] E) := sub_eq_zero.mp hr
      by_cases hnt : Nontrivial E
      · obtain ⟨v, hv⟩ := exists_ne (0 : E)
        have heig : A v = r • v := by rw [hAr]; simp
        have hr_le : ‖r‖ ≤ 1 := norm_le_one_of_mem_spectrum_of_isKreissBounded hA
          (TruthMines.Core.mem_spectrum_of_eigenvector A hv heig)
        rw [hAr, smul_pow, one_pow, norm_smul, norm_pow]
        have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have hpow : ‖r‖ ^ (k + 2) ≤ 1 := pow_le_one₀ (norm_nonneg r) hr_le
        have hprod : ‖r‖ ^ (k + 2) * ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
          (mul_le_mul hpow h1 (norm_nonneg _) zero_le_one).trans (by norm_num)
        linarith
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have hzero : A ^ (k + 2) = 0 := Subsingleton.elim _ _
        rw [hzero, norm_zero]
        positivity
    by_cases ha_eq : A - a • (1 : E →L[ℂ] E) = 0
    · exact hdeg1 a ha_eq
    · by_cases hc_eq : A - c • (1 : E →L[ℂ] E) = 0
      · exact hdeg1 c hc_eq
      · have hmem_spec : ∀ r s : ℂ,
            (A - r • (1 : E →L[ℂ] E)) * (A - s • (1 : E →L[ℂ] E)) = 0 →
            A - s • (1 : E →L[ℂ] E) ≠ 0 → ‖r‖ ≤ 1 := by
          intro r s hfs hsne
          have hex : ∃ x : E, (A - s • (1 : E →L[ℂ] E)) x ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hsne (ContinuousLinearMap.ext hall)
          obtain ⟨x, hx⟩ := hex
          have heig : A ((A - s • (1 : E →L[ℂ] E)) x) = r • ((A - s • (1 : E →L[ℂ] E)) x) := by
            have h0 := congrArg (fun (L : E →L[ℂ] E) => L x) hfs
            simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, zero_apply] at h0
            exact sub_eq_zero.mp h0
          exact norm_le_one_of_mem_spectrum_of_isKreissBounded hA
            (TruthMines.Core.mem_spectrum_of_eigenvector A hx heig)
        have ha_le1 : ‖a‖ ≤ 1 := hmem_spec a c hfac hc_eq
        have hfac_sw : (A - c • (1 : E →L[ℂ] E)) * (A - a • (1 : E →L[ℂ] E)) = 0 := by
          rw [quadratic_comm, hfac]
        have hc_le1 : ‖c‖ ≤ 1 := hmem_spec c a hfac_sw ha_eq
        have hord : ∃ a₀ c₀ : ℂ, ‖c₀‖ ≤ ‖a₀‖ ∧ ‖a₀‖ ≤ 1 ∧
            (A - a₀ • (1 : E →L[ℂ] E)) * (A - c₀ • (1 : E →L[ℂ] E)) = 0 := by
          rcases le_total ‖c‖ ‖a‖ with hle | hle
          · exact ⟨a, c, hle, ha_le1, hfac⟩
          · exact ⟨c, a, hle, hc_le1, hfac_sw⟩
        obtain ⟨a₀, c₀, hca, ha1, hfac₀⟩ := hord
        refine le_of_mul_pow_le_for_Ioo (k + 2) (by positivity) fun η hη0 hη1 => ?_
        have hηA : IsKreissBounded ((η : ℂ) • A) K := isKreissBounded_smul_of_mem_Ioo hη0 hη1 hA
        have hfac' : ((η : ℂ) • A - ((η : ℂ) * a₀) • (1 : E →L[ℂ] E)) *
            ((η : ℂ) • A - ((η : ℂ) * c₀) • (1 : E →L[ℂ] E)) = 0 := by
          have h1 : (η : ℂ) • A - ((η : ℂ) * a₀) • (1 : E →L[ℂ] E) =
              (η : ℂ) • (A - a₀ • (1 : E →L[ℂ] E)) := by rw [smul_sub, smul_smul]
          have h2 : (η : ℂ) • A - ((η : ℂ) * c₀) • (1 : E →L[ℂ] E) =
              (η : ℂ) • (A - c₀ • (1 : E →L[ℂ] E)) := by rw [smul_sub, smul_smul]
          rw [h1, h2, smul_mul_smul_comm, hfac₀, smul_zero]
        have hca' : ‖(η : ℂ) * c₀‖ ≤ ‖(η : ℂ) * a₀‖ := by
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left hca (norm_nonneg _)
        have ha1' : ‖(η : ℂ) * a₀‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]
          nlinarith
        have hbound := norm_pow_banach_of_lt_one hfac' hK1 hηA hca' ha1' (by omega : 2 ≤ k + 2)
        rw [smul_pow, norm_smul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hη0.le] at hbound
        exact hbound

/-- **Two-dimensional arbitrary-norm Kreiss multiplier upper bound**: on any two-dimensional
complex normed space `E`, every finite-Kreiss-constant operator `A` satisfies
`M(A) / 𝒦(A) ≤ 128599 / 25920 < 5 < 2 * Real.exp 1`. -/
theorem powerSup_div_kreissConstant_le_arbitrary_norm_dim2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = 2) (A : E →L[ℂ] E) (hfin : kreissConstant A ≠ ⊤) :
    powerSup A / kreissConstant A ≤ ENNReal.ofReal (128599 / 25920) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℂ) (M := E)).mp (by omega)
  set K : ℝ := (kreissConstant A).toReal
  have hA : IsKreissBounded A K := isKreissBounded_toReal hfin
  have hK1 : 1 ≤ K := one_le_of_isKreissBounded hA
  have hKpos : 0 < K := by linarith
  have hquad : IsAnnihilatedByQuadratic A :=
    isAnnihilatedByQuadratic_of_finrank_le_two (by omega) A
  have hKA_eq : kreissConstant A = ENNReal.ofReal K := (ENNReal.ofReal_toReal hfin).symm
  have hpow_le : powerSup A ≤ ENNReal.ofReal ((128599 / 25920) * K) :=
    iSup_le fun k => ENNReal.ofReal_le_ofReal (norm_pow_le_banach_quadratic hquad hK1 hA k)
  calc powerSup A / kreissConstant A
      ≤ ENNReal.ofReal ((128599 / 25920) * K) / ENNReal.ofReal K := by
        rw [hKA_eq]
        exact ENNReal.div_le_div_right hpow_le (ENNReal.ofReal K)
    _ = ENNReal.ofReal (((128599 / 25920) * K) / K) :=
        (ENNReal.ofReal_div_of_pos hKpos).symm
    _ = ENNReal.ofReal (128599 / 25920) := by
        rw [mul_div_cancel_right₀ _ hKpos.ne']

end BanachQuadratic

end TruthMines.QuadraticKreissPowerBounds
