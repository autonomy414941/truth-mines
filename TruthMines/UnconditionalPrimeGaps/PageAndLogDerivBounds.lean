import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import TruthMines.UnconditionalPrimeGaps.ZeroFreeRegion

/-!
# Classical `L(s, χ)` Zero-Free Region, Landau–Page Uniqueness, and Log-Derivative Bounds

Establishes:
1. `LFunction_zero_free_region`: for every modulus `q ≥ 2` and nonprincipal `χ : DirichletCharacter ℂ q`,
   `LFunction χ s ≠ 0` on `s.re ≥ 1 - cZFR / logScale q s.im` whenever `χ ^ 2 ≠ 1 ∨ s.im ≠ 0`.
2. `LFunction_changeLevel_ne_zero_of_re_pos` and `LFunction_ne_zero_of_conductor_zfr`: nonvanishing
   lifts from `χ.primitiveCharacter` to `χ` across the half-plane `0 < s.re`.
3. `landau_page_at_most_one_exceptional`: among all primitive quadratic characters of conductor
   `2 ≤ d ≤ Q₁`, at most one can have a real zero in `[1 - cZFR / (2 * logScale Q₁ 0), 1)`.
4. `norm_logDeriv_regZeta_le_of_zfr` and `norm_neg_logDeriv_LFunction_le_of_zfr`: explicit
   polynomial-in-`logScale` bounds on `-ζ'/ζ(s) - 1/(s - 1)` and `-L'/L(s, χ)` across half the
   zero-free region, ready for contour shifting in `PerronAndPNT`.
-/

set_option autoImplicit false

open scoped BigOperators LSeries.notation ComplexConjugate
open Complex DirichletCharacter ArithmeticFunction Metric Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Scale monotonicity and shift lemmas -/

lemma log_eight_million_le_twenty_three : Real.log 8000000 ≤ 23 := by
  have hle : (8000000 : ℝ) ≤ (2 : ℝ) ^ 23 := by norm_num
  exact (Real.log_le_log (by norm_num) hle).trans (by exact_mod_cast log_two_pow_le 23)

lemma log_ninety_six_million_le_twenty_seven : Real.log 96000000 ≤ 27 := by
  have hle : (96000000 : ℝ) ≤ (2 : ℝ) ^ 27 := by norm_num
  exact (Real.log_le_log (by norm_num) hle).trans (by exact_mod_cast log_two_pow_le 27)

lemma logScale_mono_left {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hle : q₁ ≤ q₂) (t : ℝ) :
    logScale q₁ t ≤ logScale q₂ t := by
  dsimp [logScale]
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq₁)
  have hq_le : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hle
  have ht_pos : 0 < |t| + 4 := by linarith [abs_nonneg t]
  linarith [Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hq_le ht_pos.le)]

lemma logScale_mono_abs {q : ℕ} (hq : 1 ≤ q) {t₁ t₂ : ℝ} (hle : |t₁| ≤ |t₂|) :
    logScale q t₁ ≤ logScale q t₂ := by
  dsimp [logScale]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have ht_le : |t₁| + 4 ≤ |t₂| + 4 := by linarith
  linarith [Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left ht_le hq_pos.le)]

lemma logScale_sq_zero_le_two_mul {Q₁ : ℕ} (hQ₁ : 1 ≤ Q₁) (t : ℝ) :
    logScale (Q₁ ^ 2) 0 ≤ 2 * logScale Q₁ t := by
  dsimp [logScale]
  have hQ_pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ₁)
  have h1 : ((Q₁ ^ 2 : ℕ) : ℝ) * (|0| + 4) ≤ ((Q₁ : ℝ) * (|t| + 4)) ^ 2 := by
    rw [abs_zero, zero_add]
    push_cast
    have ht : (4 : ℝ) ≤ (|t| + 4) ^ 2 := by nlinarith [abs_nonneg t]
    nlinarith
  have hlog : Real.log (((Q₁ ^ 2 : ℕ) : ℝ) * (|0| + 4)) ≤
      Real.log (((Q₁ : ℝ) * (|t| + 4)) ^ 2) := by
    have hpos : (0 : ℝ) < ((Q₁ ^ 2 : ℕ) : ℝ) * (|0| + 4) := by
      rw [abs_zero, zero_add]; push_cast; positivity
    exact Real.log_le_log hpos h1
  rw [Real.log_pow] at hlog
  push_cast at hlog ⊢
  linarith

lemma logScale_shift_le {q : ℕ} (hq : 1 ≤ q) {t u : ℝ} (hu : |u - t| ≤ 1) :
    logScale q u ≤ (4 / 3) * logScale q t := by
  have h60 : 60 ≤ logScale q t := sixty_le_logScale hq t
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have habs : |u| ≤ |t| + 1 := by
    have := abs_add_le (u - t) t
    rw [sub_add_cancel] at this
    linarith
  have hmul : (q : ℝ) * (|u| + 4) ≤ 2 * ((q : ℝ) * (|t| + 4)) := by
    nlinarith [abs_nonneg t]
  have hlog : Real.log ((q : ℝ) * (|u| + 4)) ≤
      Real.log 2 + Real.log ((q : ℝ) * (|t| + 4)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) hmul
  have hlog2 : Real.log 2 ≤ 1 := by simpa only [pow_one, Nat.cast_one] using log_two_pow_le 1
  have h1 : logScale q u ≤ logScale q t + 1 := by dsimp [logScale]; linarith
  linarith

/-! ### 2. Classical Zero-Free Region for `L(s, χ)` -/

private lemma zeta_real_point_upper_bound {Lsc : ℝ} (hL60 : 60 ≤ Lsc) :
    let η : ℝ := 1 / 50000
    let σ₀ : ℝ := 1 + η / Lsc
    (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤
      50000 * Lsc + 384 * (2 * (Lsc / 32 + 5) + 42) := by
  intro η σ₀
  have hL_pos : 0 < Lsc := by linarith
  have hη_pos : 0 < η := by norm_num [η]
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right 1 (div_pos hη_pos hL_pos)
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀, η]
    have : (1 : ℝ) / 50000 / Lsc ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
    linarith
  have hb0 := (re_neg_logDeriv_riemannZeta_bounds (s₀ := (σ₀ : ℂ))
    (by simp [hσ₀_gt1]) (by simp [hσ₀_le2])).1
  have hpole0 : (1 / ((σ₀ : ℂ) - 1)).re = 50000 * Lsc := by
    have : ((σ₀ : ℂ) - 1) = ((η / Lsc : ℝ) : ℂ) := by dsimp [σ₀]; push_cast; ring
    rw [this, one_div, ← Complex.ofReal_inv, ofReal_re, inv_div]; dsimp [η]; ring
  have hlogL : Real.log Lsc ≤ Lsc / 32 + 5 := log_le_div_thirty_two_add_five hL_pos
  have hlog0 : Real.log (32 * (|(σ₀ : ℂ).im| + 4) ^ 2 / ((σ₀ : ℂ).re - 1) ^ 2) ≤
      2 * (Lsc / 32 + 5) + 42 := by
    simp only [ofReal_im, abs_zero, zero_add, ofReal_re]
    have hsub : σ₀ - 1 = η / Lsc := by dsimp [σ₀]; ring
    rw [hsub]
    have heq : 32 * (4 : ℝ) ^ 2 / (η / Lsc) ^ 2 = 32 * 16 * Lsc ^ 2 * (50000 : ℝ) ^ 2 := by
      dsimp [η]; field_simp [hL_pos.ne']; ring
    rw [heq, Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    have hlog16 : Real.log 16 ≤ 5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (16 : ℝ) ≤ 32)).trans log_thirty_two_le_five
    push_cast; linarith [log_thirty_two_le_five, log_fifty_thousand_le_sixteen]
  linarith [hb0, hpole0, hlog0]

private lemma LFunction_nonquad_contradiction {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hsq : χ ^ 2 ≠ 1) {s : ℂ}
    {Lsc η σ₀ : ℝ} (hL60 : 60 ≤ Lsc) (hL_pos : 0 < Lsc) (hη : η = 1 / 50000)
    (hσ₀ : σ₀ = 1 + η / Lsc) (hσ₀_gt1 : 1 < σ₀) (hσ₀_le2 : σ₀ ≤ 2)
    (hlogL : Real.log Lsc ≤ Lsc / 32 + 5)
    (hlog_qt : Real.log ((q : ℝ) * (|s.im| + 4)) = Lsc - 60)
    (h0_fin : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤
      50000 * Lsc + 384 * (2 * (Lsc / 32 + 5) + 42))
    (h1_fin : (-deriv (LFunction χ) ((σ₀ : ℂ) + I * (s.im : ℂ)) /
      LFunction χ ((σ₀ : ℂ) + I * (s.im : ℂ))).re ≤
      384 * (Lsc + Lsc / 32) - (1000000 / 21 : ℝ) * Lsc) : False := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq1)
  let s₂ : ℂ := (σ₀ : ℂ) + 2 * I * (s.im : ℂ)
  have h341 := (re_three_four_one_char_nonneg χ hσ₀_gt1 s.im).1 hsq
  have hs₂_im_re : (2 * I * (s.im : ℂ)).re = 0 := by
    simp only [mul_re, re_ofNat, I_re, mul_zero, im_ofNat, I_im, mul_one, sub_self,
      zero_mul, ofReal_im]
  have hs₂_gt1 : 1 < s₂.re := by
    dsimp [s₂]; rw [hs₂_im_re, add_zero]; exact hσ₀_gt1
  have hs₂_le2 : s₂.re ≤ 2 := by
    dsimp [s₂]; rw [hs₂_im_re, add_zero]; exact hσ₀_le2
  have hb2 := (re_neg_logDeriv_LFunction_bounds (χ := χ ^ 2) hq hsq (s₀ := s₂)
    hs₂_gt1 hs₂_le2).1
  have hlog_M2 : Real.log (6 * (q : ℝ) * (|s₂.im| + 4) / (s₂.re - 1)) ≤
      Lsc + Lsc / 32 + 5 := by
    have hs2re : s₂.re - 1 = η / Lsc := by
      dsimp [s₂]; rw [hs₂_im_re, add_zero, hσ₀]; ring
    have hs2im : |s₂.im| + 4 ≤ 2 * (|s.im| + 4) := by
      have : s₂.im = 2 * s.im := by
        dsimp [s₂]
        simp only [zero_add, mul_im, re_ofNat, I_im, mul_one, im_ofNat,
          I_re, mul_zero, add_zero, ofReal_re, ofReal_im]
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg s.im]
    rw [hs2re]
    have hη_pos : 0 < η := by rw [hη]; norm_num
    have hle : 6 * (q : ℝ) * (|s₂.im| + 4) / (η / Lsc) ≤
        6 * 2 * 50000 * ((q : ℝ) * (|s.im| + 4)) * Lsc := by
      have hid : 6 * (q : ℝ) * (2 * (|s.im| + 4)) / (η / Lsc) =
          6 * 2 * 50000 * ((q : ℝ) * (|s.im| + 4)) * Lsc := by
        rw [hη]; field_simp [hL_pos.ne']
      rw [← hid]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2im (by positivity)) (by positivity)
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), hlog_qt]
    have hlog6 : Real.log 6 ≤ 5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 32)).trans log_thirty_two_le_five
    have hlog2 : Real.log 2 ≤ 1 := by simpa only [pow_one, Nat.cast_one] using log_two_pow_le 1
    linarith [log_fifty_thousand_le_sixteen]
  have hs₂_eq : (σ₀ : ℂ) + 2 * I * (s.im : ℂ) = s₂ := rfl
  rw [hs₂_eq] at h341
  linarith [h341, h0_fin, h1_fin, hb2, hlog_M2, hL60]

/-- **Classical Zero-Free Region for `L(s, χ)`**:
For `q ≥ 2` and nonprincipal `χ : DirichletCharacter ℂ q`, `LFunction χ s ≠ 0` whenever
`s.re ≥ 1 - cZFR / logScale q s.im` and `χ ^ 2 ≠ 1 ∨ s.im ≠ 0`. -/
theorem LFunction_zero_free_region {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 - cZFR / logScale q s.im ≤ s.re) (hcond : χ ^ 2 ≠ 1 ∨ s.im ≠ 0) :
    LFunction χ s ≠ 0 := by
  by_cases hge1 : 1 ≤ s.re
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge1
  push Not at hge1
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq1)
  let Lsc : ℝ := logScale q s.im
  have hL60 : 60 ≤ Lsc := sixty_le_logScale hq1 s.im
  have hL_pos : 0 < Lsc := by linarith
  let η : ℝ := 1 / 50000
  let σ₀ : ℝ := 1 + η / Lsc
  have hη_pos : 0 < η := by norm_num [η]
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right 1 (div_pos hη_pos hL_pos)
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀, η]
    have : (1 : ℝ) / 50000 / Lsc ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
    linarith
  have h0_fin : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤
      50000 * Lsc + 384 * (2 * (Lsc / 32 + 5) + 42) :=
    zeta_real_point_upper_bound hL60
  have hlogL : Real.log Lsc ≤ Lsc / 32 + 5 := log_le_div_thirty_two_add_five hL_pos
  have hlog_qt : Real.log ((q : ℝ) * (|s.im| + 4)) = Lsc - 60 := by dsimp [Lsc, logScale]; ring
  intro hLs0
  let s₀ : ℂ := (σ₀ : ℂ) + I * (s.im : ℂ)
  let s₂ : ℂ := (σ₀ : ℂ) + 2 * I * (s.im : ℂ)
  have hs_dist : s ∈ closedBall s₀ (1 / 6) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - s₀ = ((s.re - σ₀ : ℝ) : ℂ) := by dsimp [s₀]; apply Complex.ext <;> simp
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have h1 : -(s.re - σ₀) ≤ (η + cZFR) / Lsc := by dsimp [σ₀]; rw [add_div]; linarith
    refine h1.trans ?_
    dsimp [η, cZFR]; rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
  have hzero_pull : (1000000 / 21 : ℝ) * Lsc ≤ ((s₀ - s)⁻¹).re := by
    have hdiff : s₀ - s = ((σ₀ - s.re : ℝ) : ℂ) := by dsimp [s₀]; apply Complex.ext <;> simp
    rw [hdiff, ← Complex.ofReal_inv, ofReal_re, ← one_div]
    have hub : σ₀ - s.re ≤ (21 / 1000000 : ℝ) / Lsc := by
      have : σ₀ - s.re ≤ (η + cZFR) / Lsc := by dsimp [σ₀]; rw [add_div]; linarith
      dsimp [η, cZFR] at this; linarith
    calc (1000000 / 21 : ℝ) * Lsc = 1 / ((21 / 1000000 : ℝ) / Lsc) := by field_simp
      _ ≤ 1 / (σ₀ - s.re) := one_div_le_one_div_of_le (by linarith) hub
  have hlog_M1 : Real.log (6 * (q : ℝ) * (|s₀.im| + 4) / (s₀.re - 1)) ≤ Lsc + Lsc / 32 := by
    have hs0im : s₀.im = s.im := by dsimp [s₀]; simp
    have hs0re : s₀.re - 1 = η / Lsc := by dsimp [s₀, σ₀]; simp
    rw [hs0im, hs0re]
    have heq : 6 * (q : ℝ) * (|s.im| + 4) / (η / Lsc) =
        6 * 50000 * ((q : ℝ) * (|s.im| + 4)) * Lsc := by
      dsimp [η]; field_simp [hL_pos.ne']
    rw [heq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      hlog_qt]
    have hlog6 : Real.log 6 ≤ 5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 32)).trans log_thirty_two_le_five
    linarith [log_fifty_thousand_le_sixteen]
  have hb1 := (re_neg_logDeriv_LFunction_bounds hq hχ
    (by dsimp [s₀]; simp [hσ₀_gt1]) (by dsimp [s₀]; simp [hσ₀_le2])).2.1 s hs_dist hLs0
  have h1_fin : (-deriv (LFunction χ) s₀ / LFunction χ s₀).re ≤
      384 * (Lsc + Lsc / 32) - (1000000 / 21 : ℝ) * Lsc := by
    linarith [hb1, hlog_M1, hzero_pull]
  by_cases hsq : χ ^ 2 = 1
  · have htim : s.im ≠ 0 := hcond.resolve_left (not_not.mpr hsq)
    by_cases ht_ge : (1 / 2 : ℝ) * (η / Lsc) ≤ |s.im|
    · have h341 := (re_three_four_one_char_nonneg χ hσ₀_gt1 s.im).2 hsq
      have hb2 := (re_neg_logDeriv_riemannZeta_bounds (s₀ := s₂)
        (by dsimp [s₂]; simp [hσ₀_gt1]) (by dsimp [s₂]; simp [hσ₀_le2])).1
      have hpole2 : (1 / (s₂ - 1)).re ≤ 25000 * Lsc := by
        have heq : s₂ - 1 = ((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ) := by
          dsimp [s₂, σ₀]; push_cast; ring
        rw [heq, one_div, Complex.inv_re]
        have h2im : η / Lsc ≤ |2 * s.im| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        have h2sq : (η / Lsc) ^ 2 ≤ (2 * s.im) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h2im 2
          rwa [sq_abs] at this
        have hnsq : 2 * (η / Lsc) ^ 2 ≤
            Complex.normSq (((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ)) := by
          rw [Complex.normSq_apply]; simp; nlinarith
        have hre_num : (((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ)).re = η / Lsc := by simp
        rw [hre_num]
        have hηL_pos : 0 < η / Lsc := div_pos hη_pos hL_pos
        calc (η / Lsc) / Complex.normSq (((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ))
            ≤ (η / Lsc) / (2 * (η / Lsc) ^ 2) :=
              div_le_div_of_nonneg_left hηL_pos.le (by positivity) hnsq
          _ = 25000 * Lsc := by dsimp [η]; field_simp [hL_pos.ne']; ring
      have hlog2 : Real.log (32 * (|s₂.im| + 4) ^ 2 / (s₂.re - 1) ^ 2) ≤
          2 * Lsc + 2 * (Lsc / 32 + 5) + 5 := by
        have hs2re : s₂.re - 1 = η / Lsc := by dsimp [s₂, σ₀]; simp
        have hs2im : |s₂.im| + 4 ≤ 2 * (|s.im| + 4) := by
          have : s₂.im = 2 * s.im := by dsimp [s₂]; simp
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg s.im]
        rw [hs2re]
        have hle : 32 * (|s₂.im| + 4) ^ 2 / (η / Lsc) ^ 2 ≤
            32 * 4 * ((q : ℝ) * (|s.im| + 4)) ^ 2 * Lsc ^ 2 * (50000 : ℝ) ^ 2 := by
          have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            nlinarith
          have hsq1 : (|s₂.im| + 4) ^ 2 ≤ 4 * ((q : ℝ) * (|s.im| + 4)) ^ 2 := by
            have h1 : (|s₂.im| + 4) ^ 2 ≤ 4 * (|s.im| + 4) ^ 2 := by nlinarith [abs_nonneg s₂.im]
            have h2 : (|s.im| + 4) ^ 2 ≤ ((q : ℝ) * (|s.im| + 4)) ^ 2 := by
              rw [mul_pow]; nlinarith [sq_nonneg (|s.im| + 4)]
            linarith
          have hid : 32 * (4 * ((q : ℝ) * (|s.im| + 4)) ^ 2) / (η / Lsc) ^ 2 =
              32 * 4 * ((q : ℝ) * (|s.im| + 4)) ^ 2 * Lsc ^ 2 * (50000 : ℝ) ^ 2 := by
            dsimp [η]; field_simp [hL_pos.ne']
          rw [← hid]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        refine (Real.log_le_log (by positivity) hle).trans ?_
        rw [Real.log_mul (by positivity) (by norm_num),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow, Real.log_pow, Real.log_pow, hlog_qt]
        have hlog4 : Real.log 4 ≤ 5 :=
          (Real.log_le_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 32)).trans log_thirty_two_le_five
        push_cast; linarith [log_thirty_two_le_five, log_fifty_thousand_le_sixteen]
      linarith [h341, h0_fin, h1_fin, hb2, hpole2, hlog2, hL60]
    · push Not at ht_ge
      have hpos_real := re_zeta_add_quadratic_nonneg (χ := χ) hsq hσ₀_gt1
      have hconj_ne : s ≠ conj s := by
        intro heq
        have := congrArg Complex.im heq
        simp at this
        exact htim (by linarith)
      have hconj_zero : LFunction χ (conj s) = 0 := by
        rw [LFunction_conj_of_sq_eq_one hχ hsq s, hLs0, _root_.map_zero]
      have hs_ball_real : s ∈ closedBall (σ₀ : ℂ) (1 / 6) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsp : s - (σ₀ : ℂ) = ((s.re - σ₀ : ℝ) : ℂ) + (s.im : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsp]
        have h1 : ‖((s.re - σ₀ : ℝ) : ℂ) + (s.im : ℂ) * I‖ ≤ |s.re - σ₀| + |s.im| := by
          refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_I, mul_one]
        have hre_le : |s.re - σ₀| ≤ (21 / 1000000 : ℝ) / Lsc := by
          rw [abs_of_neg (by linarith)]
          have : -(s.re - σ₀) ≤ (η + cZFR) / Lsc := by dsimp [σ₀]; rw [add_div]; linarith
          dsimp [η, cZFR] at this; linarith
        have him_le : |s.im| ≤ (10 / 1000000 : ℝ) / Lsc := by
          dsimp [η] at ht_ge
          have heq_num : (1 / 2 : ℝ) * ((1 : ℝ) / 50000 / Lsc) = (10 / 1000000 : ℝ) / Lsc := by
            ring
          linarith
        have hsum : (21 / 1000000 : ℝ) / Lsc + (10 / 1000000 : ℝ) / Lsc ≤ 1 / 6 := by
          rw [← add_div, div_le_div_iff₀ hL_pos (by norm_num)]; linarith
        linarith
      have hcs_ball_real : conj s ∈ closedBall (σ₀ : ℂ) (1 / 6) := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hs_ball_real ⊢
        have : conj s - (σ₀ : ℂ) = conj (s - (σ₀ : ℂ)) := by simp
        rwa [this, Complex.norm_conj]
      have hbL := (re_neg_logDeriv_LFunction_bounds hq hχ (s₀ := (σ₀ : ℂ))
        (by simp [hσ₀_gt1]) (by simp [hσ₀_le2])).2.2
        s hs_ball_real (conj s) hcs_ball_real hconj_ne hLs0 hconj_zero
      have hlog_M0 : Real.log (6 * (q : ℝ) * (|(σ₀ : ℂ).im| + 4) / ((σ₀ : ℂ).re - 1)) ≤
          Lsc + Lsc / 32 := by
        simp only [ofReal_im, abs_zero, zero_add, ofReal_re]
        have hsub : σ₀ - 1 = η / Lsc := by dsimp [σ₀]; ring
        rw [hsub]
        have hle : 6 * (q : ℝ) * 4 / (η / Lsc) ≤
            6 * 50000 * ((q : ℝ) * (|s.im| + 4)) * Lsc := by
          have hid : 6 * (q : ℝ) * (|s.im| + 4) / (η / Lsc) =
              6 * 50000 * ((q : ℝ) * (|s.im| + 4)) * Lsc := by
            dsimp [η]; field_simp [hL_pos.ne']
          rw [← hid]
          exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg s.im]) (by positivity)
        refine (Real.log_le_log (by positivity) hle).trans ?_
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by norm_num) (by norm_num), hlog_qt]
        have hlog6 : Real.log 6 ≤ 5 :=
          (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 32)).trans log_thirty_two_le_five
        linarith [log_fifty_thousand_le_sixteen]
      have hpull_one : (4 / 5 : ℝ) * (1000000 / 21 : ℝ) * Lsc ≤ (((σ₀ : ℂ) - s)⁻¹).re := by
        rw [Complex.inv_re]
        have hre_pos : 0 < σ₀ - s.re := by linarith
        have hη_le : η / Lsc ≤ σ₀ - s.re := by dsimp [σ₀]; linarith
        have him_le : |s.im| ≤ (1 / 2 : ℝ) * (σ₀ - s.re) := by linarith
        have him_sq : s.im ^ 2 ≤ (1 / 4 : ℝ) * (σ₀ - s.re) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg s.im) him_le 2
          rw [sq_abs] at this; linarith
        have hnsq : Complex.normSq ((σ₀ : ℂ) - s) ≤ (5 / 4 : ℝ) * (σ₀ - s.re) ^ 2 := by
          rw [Complex.normSq_apply]; simp; linarith
        have hnsq_pos : 0 < Complex.normSq ((σ₀ : ℂ) - s) :=
          Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => by
            have := congrArg Complex.re h; simp at this; linarith))
        have hub : σ₀ - s.re ≤ (21 / 1000000 : ℝ) / Lsc := by
          have : σ₀ - s.re ≤ (η + cZFR) / Lsc := by dsimp [σ₀]; rw [add_div]; linarith
          dsimp [η, cZFR] at this; linarith
        have hre_sub : ((σ₀ : ℂ) - s).re = σ₀ - s.re := by simp
        rw [hre_sub]
        calc (4 / 5 : ℝ) * (1000000 / 21 : ℝ) * Lsc
            = (4 / 5 : ℝ) * (1 / ((21 / 1000000 : ℝ) / Lsc)) := by field_simp
          _ ≤ (4 / 5 : ℝ) * (1 / (σ₀ - s.re)) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hre_pos hub) (by norm_num)
          _ = (σ₀ - s.re) / ((5 / 4 : ℝ) * (σ₀ - s.re) ^ 2) := by field_simp [hre_pos.ne']
          _ ≤ (σ₀ - s.re) / Complex.normSq ((σ₀ : ℂ) - s) :=
              div_le_div_of_nonneg_left hre_pos.le hnsq_pos hnsq
      have hpull_conj : (((σ₀ : ℂ) - conj s)⁻¹).re = (((σ₀ : ℂ) - s)⁻¹).re := by
        have : (σ₀ : ℂ) - conj s = conj ((σ₀ : ℂ) - s) := by simp
        rw [this, ← map_inv₀, Complex.conj_re]
      linarith [hpos_real, h0_fin, hbL, hlog_M0, hpull_one, hpull_conj, hL60]
  · exact LFunction_nonquad_contradiction hq hsq hL60 hL_pos rfl rfl hσ₀_gt1 hσ₀_le2 hlogL hlog_qt h0_fin h1_fin

/-! ### 3. Lifting nonvanishing from primitive characters and Landau–Page uniqueness -/

/-- For any nonprincipal Dirichlet character `χ₀` mod `d` lifted via `changeLevel hd` (`d ∣ q`)
and `0 < s.re`, nonvanishing of `LFunction χ₀ s` implies nonvanishing of
`LFunction (changeLevel hd χ₀) s`. -/
theorem LFunction_changeLevel_ne_zero_of_re_pos {d q : ℕ} [NeZero d] [NeZero q]
    (hd : d ∣ q) {χ₀ : DirichletCharacter ℂ d} (hχ₀ : χ₀ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) (h0 : LFunction χ₀ s ≠ 0) :
    LFunction (changeLevel hd χ₀) s ≠ 0 := by
  rw [LFunction_changeLevel hd χ₀ (.inl hχ₀)]
  refine mul_ne_zero h0 (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hχp_le : ‖χ₀ (p : ZMod d)‖ ≤ 1 := by
    by_cases hu : IsUnit (p : ZMod d)
    · rw [← hu.unit_spec, DirichletCharacter.unit_norm_eq_one]
    · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
  have hpow_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re]
    calc (p : ℝ) ^ (-s.re) < (p : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (neg_lt_zero.mpr hs)
      _ = 1 := Real.rpow_zero _
  have hprod_lt : ‖χ₀ (p : ZMod d) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖χ₀ (p : ZMod d)‖ * ‖(p : ℂ) ^ (-s)‖
        ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right hχp_le (norm_nonneg _)
      _ < 1 := by linarith
  refine sub_ne_zero.mpr (fun h1 => ?_)
  have := congrArg norm h1.symm
  rw [norm_one] at this
  linarith

/-- Nonvanishing of `LFunction χ s` (`0 < s.re`, `χ ≠ 1`) from primitive-character nonvanishing
on conductors `2 ≤ d ≤ Q₁` not divisible by `p_bad`. -/
theorem LFunction_ne_zero_of_conductor_zfr {q Q₁ p_bad : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hcond_le : χ.conductor ≤ Q₁) (hndvd : ¬ (p_bad ∣ χ.conductor))
    {s : ℂ} (hs : 0 < s.re)
    (hprim_zfr : ∀ (d : ℕ) [NeZero d], 2 ≤ d → d ≤ Q₁ → ¬ (p_bad ∣ d) →
      ∀ (χ₀ : DirichletCharacter ℂ d), IsPrimitive χ₀ → LFunction χ₀ s ≠ 0) :
    LFunction χ s ≠ 0 := by
  have hne0 : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd_ne1 : χ.conductor ≠ 1 := fun h1 => hχ (eq_one_iff_conductor_eq_one.mpr h1)
  have hd_ne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hd2 : 2 ≤ χ.conductor := by omega
  have hprim : IsPrimitive χ.primitiveCharacter := primitiveCharacter_isPrimitive χ
  have hχ₀_ne : χ.primitiveCharacter ≠ 1 := by
    intro h1
    have hcond1 : χ.primitiveCharacter.conductor = 1 := by
      rw [h1]; exact @conductor_one ℂ _ χ.conductor hne0
    rw [isPrimitive_def] at hprim
    omega
  rw [← changeLevel_primitiveCharacter χ]
  exact @LFunction_changeLevel_ne_zero_of_re_pos χ.conductor q hne0 _ χ.conductor_dvd_level
    χ.primitiveCharacter hχ₀_ne s hs
    (@hprim_zfr χ.conductor hne0 hd2 hcond_le hndvd χ.primitiveCharacter hprim)

private lemma exists_nonneg_real_one_add_quadratic {Q : ℕ} [NeZero Q]
    {ψ : DirichletCharacter ℂ Q} (hsq : ψ ^ 2 = 1) (x : ZMod Q) :
    ∃ r : ℝ, 0 ≤ r ∧ 1 + ψ x = (r : ℂ) := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsq x with h | h | h
  · exact ⟨1, by norm_num, by simp [h]⟩
  · exact ⟨2, by norm_num, by rw [h]; push_cast; ring⟩
  · exact ⟨0, by norm_num, by simp [h]⟩

lemma re_four_quadratic_nonneg {Q : ℕ} [NeZero Q]
    {ψ₁ ψ₂ : DirichletCharacter ℂ Q} (hsq₁ : ψ₁ ^ 2 = 1) (hsq₂ : ψ₂ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        (-deriv (LFunction ψ₁) (σ : ℂ) / LFunction ψ₁ (σ : ℂ)).re +
        (-deriv (LFunction ψ₂) (σ : ℂ) / LFunction ψ₂ (σ : ℂ)).re +
        (-deriv (LFunction (ψ₁ * ψ₂)) (σ : ℂ) / LFunction (ψ₁ * ψ₂) (σ : ℂ)).re := by
  have hs0 : 1 < (σ : ℂ).re := by simp [hσ]
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0,
      neg_logDeriv_LFunction_eq_LSeries ψ₁ hs0,
      neg_logDeriv_LFunction_eq_LSeries ψ₂ hs0,
      neg_logDeriv_LFunction_eq_LSeries (ψ₁ * ψ₂) hs0]
  have hsum0 := hasSum_re (LSeriesSummable_vonMangoldt hs0).hasSum
  have hsum1 := hasSum_re (LSeriesSummable_twist_vonMangoldt ψ₁ hs0).hasSum
  have hsum2 := hasSum_re (LSeriesSummable_twist_vonMangoldt ψ₂ hs0).hasSum
  have hsum3 := hasSum_re (LSeriesSummable_twist_vonMangoldt (ψ₁ * ψ₂) hs0).hasSum
  dsimp only [LSeries]
  rw [← (((hsum0.add hsum1).add hsum2).add hsum3).tsum_eq]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hcp : ((n : ℂ) ^ (σ : ℂ))⁻¹ = ((n : ℝ) ^ (-σ) : ℝ) := by
    rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      Complex.ofReal_cpow hn_pos.le]
  change 0 ≤ (LSeries.term ↗Λ (σ : ℂ) n).re +
      (LSeries.term (↗ψ₁ * ↗Λ) (σ : ℂ) n).re +
      (LSeries.term (↗ψ₂ * ↗Λ) (σ : ℂ) n).re +
      (LSeries.term (↗(ψ₁ * ψ₂) * ↗Λ) (σ : ℂ) n).re
  rw [← add_re, ← add_re, ← add_re]
  simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, MulChar.mul_apply, div_eq_mul_inv, hcp]
  have hfac : (Λ n : ℂ) * ((n : ℝ) ^ (-σ) : ℝ) +
      ψ₁ (n : ZMod Q) * (Λ n : ℂ) * ((n : ℝ) ^ (-σ) : ℝ) +
      ψ₂ (n : ZMod Q) * (Λ n : ℂ) * ((n : ℝ) ^ (-σ) : ℝ) +
      ψ₁ (n : ZMod Q) * ψ₂ (n : ZMod Q) * (Λ n : ℂ) * ((n : ℝ) ^ (-σ) : ℝ) =
      ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
        ((1 + ψ₁ (n : ZMod Q)) * (1 + ψ₂ (n : ZMod Q))) := by
    push_cast; ring
  rw [hfac]
  rcases exists_nonneg_real_one_add_quadratic hsq₁ (n : ZMod Q) with ⟨r₁, hr₁, heq₁⟩
  rcases exists_nonneg_real_one_add_quadratic hsq₂ (n : ZMod Q) with ⟨r₂, hr₂, heq₂⟩
  rw [heq₁, heq₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ofReal_re]
  have hΛ : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
  positivity

/-- **Landau–Page Uniqueness Theorem**:
At most one primitive quadratic character of conductor `2 ≤ d ≤ Q₁` can have a real zero in
`[1 - cZFR / (2 * logScale Q₁ 0), 1)`. -/
theorem landau_page_at_most_one_exceptional {Q₁ d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (hQ₁ : 1 ≤ Q₁) (hd₁ : 2 ≤ d₁) (hd₁_le : d₁ ≤ Q₁) (hd₂ : 2 ≤ d₂) (hd₂_le : d₂ ≤ Q₁)
    {χ₁ : DirichletCharacter ℂ d₁} {χ₂ : DirichletCharacter ℂ d₂}
    (hprim₁ : IsPrimitive χ₁) (hprim₂ : IsPrimitive χ₂)
    (hsq₁ : χ₁ ^ 2 = 1) (hsq₂ : χ₂ ^ 2 = 1)
    {β₁ β₂ : ℝ} (hβ₁ : 1 - cZFR / (2 * logScale Q₁ 0) ≤ β₁) (hz₁ : LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₂ : 1 - cZFR / (2 * logScale Q₁ 0) ≤ β₂) (hz₂ : LFunction χ₂ (β₂ : ℂ) = 0) :
    ∃ h : d₁ = d₂, h ▸ χ₁ = χ₂ := by
  by_contra hne
  have hχ₁_ne : χ₁ ≠ 1 := by
    intro h1; rw [isPrimitive_def, h1, conductor_one] at hprim₁; omega
  have hχ₂_ne : χ₂ ≠ 1 := by
    intro h1; rw [isPrimitive_def, h1, conductor_one] at hprim₂; omega
  have hβ₁_lt : β₁ < 1 := by
    by_contra hge; push Not at hge
    exact LFunction_ne_zero_of_one_le_re χ₁ (.inl hχ₁_ne) (by simpa using hge) hz₁
  have hβ₂_lt : β₂ < 1 := by
    by_contra hge; push Not at hge
    exact LFunction_ne_zero_of_one_le_re χ₂ (.inl hχ₂_ne) (by simpa using hge) hz₂
  let Q : ℕ := d₁ * d₂
  have hQ2 : 2 ≤ Q := by dsimp [Q]; nlinarith
  have hQ_le : Q ≤ Q₁ ^ 2 := by dsimp [Q]; rw [sq]; exact Nat.mul_le_mul hd₁_le hd₂_le
  have : NeZero Q := ⟨by omega⟩
  let ψ₁ : DirichletCharacter ℂ Q := changeLevel (Nat.dvd_mul_right d₁ d₂) χ₁
  let ψ₂ : DirichletCharacter ℂ Q := changeLevel (Nat.dvd_mul_left d₂ d₁) χ₂
  have hψ₁_ne : ψ₁ ≠ 1 := fun h => hχ₁_ne ((changeLevel_eq_one_iff _).mp h)
  have hψ₂_ne : ψ₂ ≠ 1 := fun h => hχ₂_ne ((changeLevel_eq_one_iff _).mp h)
  have hψ₁_sq : ψ₁ ^ 2 = 1 := by
    dsimp [ψ₁]; rw [← map_pow, hsq₁, map_one]
  have hψ₂_sq : ψ₂ ^ 2 = 1 := by
    dsimp [ψ₂]; rw [← map_pow, hsq₂, map_one]
  have hψ12_ne : ψ₁ * ψ₂ ≠ 1 := by
    intro hmul
    have heq : ψ₁ = ψ₂ := by
      calc ψ₁ = ψ₁ * (ψ₂ ^ 2) := by rw [hψ₂_sq, mul_one]
        _ = (ψ₁ * ψ₂) * ψ₂ := by rw [sq, mul_assoc]
        _ = ψ₂ := by rw [hmul, one_mul]
    have hd_eq : d₁ = d₂ := by
      calc d₁ = χ₁.conductor := hprim₁.symm
        _ = ψ₁.conductor := (conductor_changeLevel _ _).symm
        _ = ψ₂.conductor := by rw [heq]
        _ = χ₂.conductor := conductor_changeLevel _ _
        _ = d₂ := hprim₂
    subst hd_eq
    have hχ_eq : χ₁ = χ₂ := changeLevel_injective (Nat.dvd_mul_right d₁ d₁) heq
    exact hne ⟨rfl, hχ_eq⟩
  have hψ₁_z : LFunction ψ₁ (β₁ : ℂ) = 0 := by
    dsimp [ψ₁]
    rw [LFunction_changeLevel (Nat.dvd_mul_right d₁ d₂) χ₁ (.inl hχ₁_ne), hz₁, zero_mul]
  have hψ₂_z : LFunction ψ₂ (β₂ : ℂ) = 0 := by
    dsimp [ψ₂]
    rw [LFunction_changeLevel (Nat.dvd_mul_left d₂ d₁) χ₂ (.inl hχ₂_ne), hz₂, zero_mul]
  let L₁ : ℝ := logScale (Q₁ ^ 2) 0
  have hQ₁_sq1 : 1 ≤ Q₁ ^ 2 := by nlinarith
  have hL₁_60 : 60 ≤ L₁ := sixty_le_logScale hQ₁_sq1 0
  have hL₁_pos : 0 < L₁ := by linarith
  have hL₁_le : L₁ ≤ 2 * logScale Q₁ 0 := logScale_sq_zero_le_two_mul hQ₁ 0
  have hβ₁_L₁ : 1 - cZFR / L₁ ≤ β₁ := by
    have : cZFR / L₁ ≥ cZFR / (2 * logScale Q₁ 0) :=
      div_le_div_of_nonneg_left cZFR_pos.le hL₁_pos hL₁_le
    linarith
  have hβ₂_L₁ : 1 - cZFR / L₁ ≤ β₂ := by
    have : cZFR / L₁ ≥ cZFR / (2 * logScale Q₁ 0) :=
      div_le_div_of_nonneg_left cZFR_pos.le hL₁_pos hL₁_le
    linarith
  let η : ℝ := 1 / 50000
  let σ₀ : ℝ := 1 + η / L₁
  have hη_pos : 0 < η := by norm_num [η]
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right 1 (div_pos hη_pos hL₁_pos)
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀, η]
    have : (1 : ℝ) / 50000 / L₁ ≤ 1 := (div_le_one hL₁_pos).mpr (by linarith)
    linarith
  have h4pos := re_four_quadratic_nonneg hψ₁_sq hψ₂_sq hσ₀_gt1
  have h0_fin := zeta_real_point_upper_bound hL₁_60
  have hlog_MQ : Real.log (6 * (Q : ℝ) * (|(σ₀ : ℂ).im| + 4) / ((σ₀ : ℂ).re - 1)) ≤
      L₁ + L₁ / 32 := by
    simp only [ofReal_im, abs_zero, zero_add, ofReal_re]
    have hsub : σ₀ - 1 = η / L₁ := by dsimp [σ₀]; ring
    rw [hsub]
    have hQ_cast : (Q : ℝ) ≤ ((Q₁ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hQ_le
    have hle : 6 * (Q : ℝ) * 4 / (η / L₁) ≤
        6 * 50000 * (((Q₁ ^ 2 : ℕ) : ℝ) * 4) * L₁ := by
      have hid : 6 * ((Q₁ ^ 2 : ℕ) : ℝ) * 4 / (η / L₁) =
          6 * 50000 * (((Q₁ ^ 2 : ℕ) : ℝ) * 4) * L₁ := by
        dsimp [η]; field_simp [hL₁_pos.ne']
      rw [← hid]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (Real.log_le_log (by positivity) hle).trans ?_
    have hlog_Q1 : Real.log (((Q₁ ^ 2 : ℕ) : ℝ) * 4) = L₁ - 60 := by
      dsimp [L₁, logScale]; simp
    have hQ1_pos : (0 : ℝ) < ((Q₁ ^ 2 : ℕ) : ℝ) * 4 := by
      have : (1 : ℝ) ≤ ((Q₁ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hQ₁_sq1
      linarith
    rw [Real.log_mul (by positivity) hL₁_pos.ne',
      Real.log_mul (by norm_num) hQ1_pos.ne',
      Real.log_mul (by norm_num) (by norm_num), hlog_Q1]
    have hlog6 : Real.log 6 ≤ 5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 32)).trans log_thirty_two_le_five
    have hlogL₁ : Real.log L₁ ≤ L₁ / 32 + 5 := log_le_div_thirty_two_add_five hL₁_pos
    linarith [log_fifty_thousand_le_sixteen]
  have hball_β : ∀ {β : ℝ}, 1 - cZFR / L₁ ≤ β → β < 1 →
      (β : ℂ) ∈ closedBall (σ₀ : ℂ) (1 / 6) ∧
      (1000000 / 21 : ℝ) * L₁ ≤ (((σ₀ : ℂ) - (β : ℂ))⁻¹).re := by
    intro β hβ_ge hβ_lt
    have hub : σ₀ - β ≤ (21 / 1000000 : ℝ) / L₁ := by
      have : σ₀ - β ≤ (η + cZFR) / L₁ := by dsimp [σ₀]; rw [add_div]; linarith
      dsimp [η, cZFR] at this; linarith
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
      refine hub.trans ?_
      rw [div_le_div_iff₀ hL₁_pos (by norm_num)]; linarith
    · rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, ofReal_re, ← one_div]
      calc (1000000 / 21 : ℝ) * L₁ = 1 / ((21 / 1000000 : ℝ) / L₁) := by field_simp
        _ ≤ 1 / (σ₀ - β) := one_div_le_one_div_of_le (by linarith) hub
  rcases hball_β hβ₁_L₁ hβ₁_lt with ⟨hb₁_mem, hpull₁⟩
  rcases hball_β hβ₂_L₁ hβ₂_lt with ⟨hb₂_mem, hpull₂⟩
  have hb_ψ₁ := (re_neg_logDeriv_LFunction_bounds hQ2 hψ₁_ne (s₀ := (σ₀ : ℂ))
    (by simp [hσ₀_gt1]) (by simp [hσ₀_le2])).2.1 (β₁ : ℂ) hb₁_mem hψ₁_z
  have hb_ψ₂ := (re_neg_logDeriv_LFunction_bounds hQ2 hψ₂_ne (s₀ := (σ₀ : ℂ))
    (by simp [hσ₀_gt1]) (by simp [hσ₀_le2])).2.1 (β₂ : ℂ) hb₂_mem hψ₂_z
  have hb_ψ12 := (re_neg_logDeriv_LFunction_bounds hQ2 hψ12_ne (s₀ := (σ₀ : ℂ))
    (by simp [hσ₀_gt1]) (by simp [hσ₀_le2])).1
  linarith [h4pos, h0_fin, hb_ψ₁, hb_ψ₂, hb_ψ12, hlog_MQ, hpull₁, hpull₂, hL₁_60]

/-! ### 4. Explicit Log-Derivative Bounds Inside Half the Zero-Free Region -/

/-- Explicit polynomial-in-`logScale` bound on `deriv regZeta s / regZeta s`
(which equals `1 / (s - 1) + deriv riemannZeta s / riemannZeta s` for `s ≠ 1`) throughout
`1 - cZFR / (8 * logScale 1 s.im) ≤ s.re ≤ 2`. -/
theorem norm_logDeriv_regZeta_le_of_zfr {s : ℂ}
    (hs_lo : 1 - cZFR / (8 * logScale 1 s.im) ≤ s.re) (hs_hi : s.re ≤ 2) :
    ‖deriv regZeta s / regZeta s‖ ≤ 400000000 * (logScale 1 s.im) ^ 2 := by
  let Lsc : ℝ := logScale 1 s.im
  have hL60 : 60 ≤ Lsc := sixty_le_logScale le_rfl s.im
  have hL_pos : 0 < Lsc := by linarith
  let r₀ : ℝ := cZFR / (4 * Lsc)
  have hr₀_pos : 0 < r₀ := div_pos cZFR_pos (by positivity)
  have hr₀_small : 2 * r₀ ≤ 1 / 100 := by
    dsimp [r₀, cZFR]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlogL : Real.log Lsc ≤ Lsc / 32 + 5 := log_le_div_thirty_two_add_five hL_pos
  have hlog_t4 : Real.log (|s.im| + 4) = Lsc - 60 := by dsimp [Lsc, logScale]; simp
  let M : ℝ := 32 * (|s.im| + 4) ^ 2 * (8000000 * Lsc) ^ 2
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    have h1 : (16 : ℝ) ≤ (|s.im| + 4) ^ 2 := by nlinarith [abs_nonneg s.im]
    have h2 : (1 : ℝ) ≤ (8000000 * Lsc) ^ 2 := by nlinarith
    nlinarith
  have hlogM : Real.log M ≤ 3 * Lsc := by
    dsimp [M]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by norm_num) hL_pos.ne', hlog_t4]
    push_cast; linarith [log_thirty_two_le_five, log_eight_million_le_twenty_three]
  by_cases hnear : s.re ≤ 1 + (3 / 2 : ℝ) * r₀
  · let s₁ : ℂ := ((1 + (1 / 2 : ℝ) * r₀ : ℝ) : ℂ) + I * (s.im : ℂ)
    have hs_mem : s ∈ closedBall s₁ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - s₁ = ((s.re - (1 + (1 / 2 : ℝ) * r₀) : ℝ) : ℂ) := by
        dsimp [s₁]; apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hlo' : 1 - (1 / 2 : ℝ) * r₀ ≤ s.re := by
        have : cZFR / (8 * Lsc) = (1 / 2 : ℝ) * r₀ := by dsimp [r₀]; ring
        linarith
      constructor <;> linarith
    have hnz : ∀ z ∈ ball s₁ (2 * r₀), regZeta z ≠ 0 := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      rcases eq_or_ne z 1 with rfl | hz1
      · rw [regZeta_one]; exact one_ne_zero
      rw [regZeta_of_ne_one hz1]
      refine mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_zero_free_region ?_)
      have hdist : ‖z - s₁‖ ≤ 2 * r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have him_diff : |z.im - s.im| ≤ 1 := by
        have h1 : |z.im - s₁.im| ≤ ‖z - s₁‖ := by
          simpa [sub_im] using Complex.abs_im_le_norm (z - s₁)
        have hs1im : s₁.im = s.im := by dsimp [s₁]; simp
        rw [hs1im] at h1; linarith
      have hLz : logScale 1 z.im ≤ (4 / 3 : ℝ) * Lsc := logScale_shift_le le_rfl him_diff
      have hre_diff : |z.re - s₁.re| ≤ 2 * r₀ := by
        have := Complex.abs_re_le_norm (z - s₁)
        simpa [sub_re] using this.trans hdist
      have hs1re : s₁.re = 1 + (1 / 2 : ℝ) * r₀ := by dsimp [s₁]; simp
      have hz_re : 1 - (3 / 2 : ℝ) * r₀ ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
      have hLz_pos : 0 < logScale 1 z.im := logScale_pos le_rfl z.im
      have hc_le : (3 / 2 : ℝ) * r₀ ≤ cZFR / logScale 1 z.im := by
        have h1 : (3 / 2 : ℝ) * r₀ = cZFR / ((8 / 3 : ℝ) * Lsc) := by dsimp [r₀]; ring
        rw [h1]
        refine div_le_div_of_nonneg_left cZFR_pos.le hLz_pos ?_
        linarith
      linarith
    have hs₁_ne1 : s₁ ≠ 1 := by
      intro h1; have := congrArg Complex.re h1; dsimp [s₁] at this; simp at this; linarith
    have hs₁_gt1 : 1 < s₁.re := by dsimp [s₁]; simp; positivity
    have hs₁_le2 : s₁.re ≤ 2 := by dsimp [s₁]; simp; linarith
    have hδ1 : s₁.re - 1 = (1 / 8000000 : ℝ) / Lsc := by
      dsimp [s₁, r₀, cZFR]; simp; ring
    have hinv_s₁ : ‖(regZeta s₁)⁻¹‖ ≤ 2 * (8000000 * Lsc) ^ 2 := by
      rw [regZeta_of_ne_one hs₁_ne1, mul_inv, norm_mul, norm_inv]
      have hδ_pos : 0 < s₁.re - 1 := sub_pos.mpr hs₁_gt1
      have h1 : s₁.re - 1 ≤ ‖s₁ - 1‖ := by
        have := (le_abs_self (s₁ - 1).re).trans (Complex.abs_re_le_norm (s₁ - 1))
        simpa [sub_re] using this
      have h1' : ‖s₁ - 1‖⁻¹ ≤ 1 / (s₁.re - 1) := by rw [one_div]; exact inv_anti₀ hδ_pos h1
      have h2 := inv_norm_riemannZeta_le hs₁_gt1
      have h2' : 1 + 1 / (s₁.re - 1) ≤ 2 / (s₁.re - 1) := by
        have : 1 ≤ 1 / (s₁.re - 1) := (le_div_iff₀ hδ_pos).mpr (by linarith)
        have hsp : 2 / (s₁.re - 1) = 1 / (s₁.re - 1) + 1 / (s₁.re - 1) := by ring
        linarith
      calc ‖s₁ - 1‖⁻¹ * ‖(riemannZeta s₁)⁻¹‖
          ≤ (1 / (s₁.re - 1)) * (2 / (s₁.re - 1)) :=
            mul_le_mul h1' (h2.trans h2') (norm_nonneg _) (by positivity)
        _ = 2 * (8000000 * Lsc) ^ 2 := by rw [hδ1]; field_simp [hL_pos.ne']
    have hbound : ∀ z ∈ ball s₁ (2 * r₀), ‖regZeta z / regZeta s₁‖ ≤ M := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      have hdist : ‖z - s₁‖ ≤ 2 * r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hz_re : 1 / 2 ≤ z.re := by
        have h1 : |z.re - s₁.re| ≤ ‖z - s₁‖ := by
          simpa [sub_re] using Complex.abs_re_le_norm (z - s₁)
        have hs1re : s₁.re = 1 + (1 / 2 : ℝ) * r₀ := by dsimp [s₁]; simp
        linarith [(abs_le.mp (h1.trans hdist)).1]
      have hz_norm : ‖z‖ ≤ |s.im| + 5 / 2 := by
        have hs1_norm : ‖s₁‖ ≤ s₁.re + |s.im| := by
          have hs1im : s₁.im = s.im := by dsimp [s₁]; simp
          calc ‖s₁‖ = ‖(s₁.re : ℂ) + (s₁.im : ℂ) * I‖ := by rw [re_add_im]
            _ ≤ ‖(s₁.re : ℂ)‖ + ‖(s₁.im : ℂ) * I‖ := norm_add_le _ _
            _ = s₁.re + |s.im| := by
                rw [hs1im, norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
                  norm_real, Real.norm_eq_abs, norm_I, mul_one]
        have hs1re : s₁.re = 1 + (1 / 2 : ℝ) * r₀ := by dsimp [s₁]; simp
        calc ‖z‖ = ‖(z - s₁) + s₁‖ := by ring_nf
          _ ≤ ‖z - s₁‖ + ‖s₁‖ := norm_add_le _ _
          _ ≤ |s.im| + 5 / 2 := by linarith
      have hnum : ‖regZeta z‖ ≤ 16 * (|s.im| + 4) ^ 2 := by
        have := norm_regZeta_le_of_half_le_re hz_re
        nlinarith [abs_nonneg s.im, norm_nonneg z]
      rw [div_eq_mul_inv, norm_mul]
      calc ‖regZeta z‖ * ‖(regZeta s₁)⁻¹‖
          ≤ (16 * (|s.im| + 4) ^ 2) * (2 * (8000000 * Lsc) ^ 2) :=
            mul_le_mul hnum hinv_s₁ (norm_nonneg _) (by positivity)
        _ = M := by dsimp [M]; ring
    have hld := landau_logDeriv_bound_zero_free (R := 2 * r₀) (r := r₀)
      (by linarith) hr₀_pos.le (by linarith) hM_ge1
      differentiable_regZeta.differentiableOn hnz hbound hs_mem
    calc ‖deriv regZeta s / regZeta s‖
        ≤ 16 * Real.log M * (2 * r₀) / (2 * r₀ - r₀) ^ 2 := hld
      _ ≤ 16 * (3 * Lsc) * (2 * r₀) / (2 * r₀ - r₀) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = 384000000 * Lsc ^ 2 := by dsimp [r₀, cZFR]; field_simp [hL_pos.ne']; ring
      _ ≤ 400000000 * Lsc ^ 2 := by nlinarith
  · push Not at hnear
    have hs_gt1 : 1 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := fun h => by subst h; simp at hs_gt1
    let R : ℝ := s.re - 1
    have hR_pos : 0 < R := sub_pos.mpr hs_gt1
    have hR_le1 : R ≤ 1 := by dsimp [R]; linarith
    have hs_mem : s ∈ closedBall s 0 := Metric.mem_closedBall_self le_rfl
    have hnz : ∀ z ∈ ball s R, regZeta z ≠ 0 := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      rcases eq_or_ne z 1 with rfl | hz1
      · rw [regZeta_one]; exact one_ne_zero
      rw [regZeta_of_ne_one hz1]
      have hdist : ‖z - s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : 1 ≤ z.re := by
        have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa [sub_re] using Complex.abs_re_le_norm (z - s)
        have := (abs_le.mp (h1.trans hdist)).1
        dsimp [R] at this; linarith
      exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_one_le_re hre)
    have hinv_R : 1 / R ≤ 4000000 * Lsc := by
      have hr : r₀ ≤ R := by dsimp [R]; linarith
      calc 1 / R ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀_pos hr
        _ = 4000000 * Lsc := by dsimp [r₀, cZFR]; field_simp [hL_pos.ne']; ring
    have hinv_s : ‖(regZeta s)⁻¹‖ ≤ 2 * (8000000 * Lsc) ^ 2 := by
      rw [regZeta_of_ne_one hs_ne1, mul_inv, norm_mul, norm_inv]
      have h1 : R ≤ ‖s - 1‖ := by
        have := (le_abs_self (s - 1).re).trans (Complex.abs_re_le_norm (s - 1))
        simpa [R, sub_re] using this
      have h1' : ‖s - 1‖⁻¹ ≤ 1 / R := by rw [one_div]; exact inv_anti₀ hR_pos h1
      have h2 : ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / R := inv_norm_riemannZeta_le hs_gt1
      have h2' : 1 + 1 / R ≤ 2 / R := by
        have : 1 ≤ 1 / R := (le_div_iff₀ hR_pos).mpr (by linarith)
        have hsp : 2 / R = 1 / R + 1 / R := by ring
        linarith
      have hsq_R : (1 / R) ^ 2 ≤ (4000000 * Lsc) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv_R 2
      calc ‖s - 1‖⁻¹ * ‖(riemannZeta s)⁻¹‖
          ≤ (1 / R) * (2 / R) :=
            mul_le_mul h1' (h2.trans h2') (norm_nonneg _) (by positivity)
        _ = 2 * (1 / R) ^ 2 := by ring
        _ ≤ 2 * (4000000 * Lsc) ^ 2 := by linarith
        _ ≤ 2 * (8000000 * Lsc) ^ 2 := by nlinarith
    have hbound : ∀ z ∈ ball s R, ‖regZeta z / regZeta s‖ ≤ M := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      have hdist : ‖z - s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hz_re : 1 / 2 ≤ z.re := by
        have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa [sub_re] using Complex.abs_re_le_norm (z - s)
        have := (abs_le.mp (h1.trans hdist)).1
        dsimp [R] at this; linarith
      have hz_norm : ‖z‖ ≤ |s.im| + 3 := by
        have hs_norm : ‖s‖ ≤ s.re + |s.im| := by
          calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * I‖ := by rw [re_add_im]
            _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
            _ = s.re + |s.im| := by
                rw [norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
                  norm_real, Real.norm_eq_abs, norm_I, mul_one]
        calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
          _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
          _ ≤ |s.im| + 3 := by linarith
      have hnum : ‖regZeta z‖ ≤ 16 * (|s.im| + 4) ^ 2 := by
        have := norm_regZeta_le_of_half_le_re hz_re
        nlinarith [abs_nonneg s.im, norm_nonneg z]
      rw [div_eq_mul_inv, norm_mul]
      calc ‖regZeta z‖ * ‖(regZeta s)⁻¹‖
          ≤ (16 * (|s.im| + 4) ^ 2) * (2 * (8000000 * Lsc) ^ 2) :=
            mul_le_mul hnum hinv_s (norm_nonneg _) (by positivity)
        _ = M := by dsimp [M]; ring
    have hld := landau_logDeriv_bound_zero_free (R := R) (r := 0)
      hR_pos le_rfl hR_pos hM_ge1
      differentiable_regZeta.differentiableOn hnz hbound hs_mem
    have hsimp_R : 16 * Real.log M * R / (R - 0) ^ 2 = 16 * Real.log M * (1 / R) := by
      field_simp [hR_pos.ne']; ring
    rw [hsimp_R] at hld
    calc ‖deriv regZeta s / regZeta s‖
        ≤ 16 * Real.log M * (1 / R) := hld
      _ ≤ (16 * (3 * Lsc)) * (4000000 * Lsc) :=
          mul_le_mul (by linarith) hinv_R (by positivity) (by positivity)
      _ ≤ 400000000 * Lsc ^ 2 := by nlinarith

/-- Explicit polynomial-in-`logScale` bound on `-deriv (LFunction χ) s / LFunction χ s`
across `1 - cZFR / (8 * logScale Q₁ s.im) ≤ s.re ≤ 2` whenever `LFunction χ` is zero-free on
`z.re ≥ 1 - cZFR / (2 * logScale Q₁ z.im)`. -/
theorem norm_neg_logDeriv_LFunction_le_of_zfr {q Q₁ : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hQ₁ : 1 ≤ Q₁) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hzfr : ∀ z : ℂ, 1 - cZFR / (2 * logScale Q₁ z.im) ≤ z.re → LFunction χ z ≠ 0)
    {s : ℂ} (hs_lo : 1 - cZFR / (8 * logScale Q₁ s.im) ≤ s.re) (hs_hi : s.re ≤ 2) :
    ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤
      200000000 * (logScale q s.im + logScale Q₁ s.im) * logScale Q₁ s.im := by
  rw [neg_div, norm_neg]
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq1)
  let LQ : ℝ := logScale Q₁ s.im
  let Lq : ℝ := logScale q s.im
  have hLQ60 : 60 ≤ LQ := sixty_le_logScale hQ₁ s.im
  have hLq60 : 60 ≤ Lq := sixty_le_logScale hq1 s.im
  have hLQ_pos : 0 < LQ := by linarith
  let r₀ : ℝ := cZFR / (4 * LQ)
  have hr₀_pos : 0 < r₀ := div_pos cZFR_pos (by positivity)
  have hr₀_small : 2 * r₀ ≤ 1 / 100 := by
    dsimp [r₀, cZFR]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlogLQ : Real.log LQ ≤ LQ / 32 + 5 := log_le_div_thirty_two_add_five hLQ_pos
  have hlog_qt : Real.log ((q : ℝ) * (|s.im| + 4)) = Lq - 60 := by dsimp [Lq, logScale]; ring
  let M : ℝ := 96000000 * ((q : ℝ) * (|s.im| + 4)) * LQ
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have ht4 : (4 : ℝ) ≤ |s.im| + 4 := by linarith [abs_nonneg s.im]
    have hqt : (8 : ℝ) ≤ (q : ℝ) * (|s.im| + 4) := by nlinarith
    nlinarith
  have hlogM : Real.log M ≤ Lq + LQ := by
    dsimp [M]
    rw [Real.log_mul (by positivity) hLQ_pos.ne',
      Real.log_mul (by norm_num) (by positivity), hlog_qt]
    linarith [log_ninety_six_million_le_twenty_seven]
  by_cases hnear : s.re ≤ 1 + (3 / 2 : ℝ) * r₀
  · let s₁ : ℂ := ((1 + (1 / 2 : ℝ) * r₀ : ℝ) : ℂ) + I * (s.im : ℂ)
    have hs_mem : s ∈ closedBall s₁ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - s₁ = ((s.re - (1 + (1 / 2 : ℝ) * r₀) : ℝ) : ℂ) := by
        dsimp [s₁]; apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hlo' : 1 - (1 / 2 : ℝ) * r₀ ≤ s.re := by
        have : cZFR / (8 * LQ) = (1 / 2 : ℝ) * r₀ := by dsimp [r₀]; ring
        linarith
      constructor <;> linarith
    have hnz : ∀ z ∈ ball s₁ (2 * r₀), LFunction χ z ≠ 0 := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      refine hzfr z ?_
      have hdist : ‖z - s₁‖ ≤ 2 * r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have him_diff : |z.im - s.im| ≤ 1 := by
        have h1 : |z.im - s₁.im| ≤ ‖z - s₁‖ := by
          simpa [sub_im] using Complex.abs_im_le_norm (z - s₁)
        have hs1im : s₁.im = s.im := by dsimp [s₁]; simp
        rw [hs1im] at h1; linarith
      have hLz : logScale Q₁ z.im ≤ (4 / 3 : ℝ) * LQ := logScale_shift_le hQ₁ him_diff
      have hre_diff : |z.re - s₁.re| ≤ 2 * r₀ := by
        have := Complex.abs_re_le_norm (z - s₁)
        simpa [sub_re] using this.trans hdist
      have hs1re : s₁.re = 1 + (1 / 2 : ℝ) * r₀ := by dsimp [s₁]; simp
      have hz_re : 1 - (3 / 2 : ℝ) * r₀ ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
      have hc_le : (3 / 2 : ℝ) * r₀ ≤ cZFR / (2 * logScale Q₁ z.im) := by
        have h1 : (3 / 2 : ℝ) * r₀ = cZFR / ((8 / 3 : ℝ) * LQ) := by dsimp [r₀]; ring
        have hLz_pos : 0 < logScale Q₁ z.im := logScale_pos hQ₁ z.im
        rw [h1]
        refine div_le_div_of_nonneg_left cZFR_pos.le (by positivity) ?_
        linarith
      linarith
    have hs₁_gt1 : 1 < s₁.re := by dsimp [s₁]; simp; positivity
    have hs₁_le2 : s₁.re ≤ 2 := by dsimp [s₁]; simp; linarith
    have hinv_s₁ : ‖(LFunction χ s₁)⁻¹‖ ≤ 16000000 * LQ := by
      have hδ_pos : 0 < s₁.re - 1 := sub_pos.mpr hs₁_gt1
      have h1 := inv_norm_LFunction_le χ hs₁_gt1
      have h2 : 1 ≤ 1 / (s₁.re - 1) := (le_div_iff₀ hδ_pos).mpr (by linarith)
      have hsp : 2 / (s₁.re - 1) = 1 / (s₁.re - 1) + 1 / (s₁.re - 1) := by ring
      have hδ1 : s₁.re - 1 = (1 / 8000000 : ℝ) / LQ := by dsimp [s₁, r₀, cZFR]; simp; ring
      calc ‖(LFunction χ s₁)⁻¹‖ ≤ 2 / (s₁.re - 1) := by linarith
        _ = 16000000 * LQ := by rw [hδ1]; field_simp [hLQ_pos.ne']; ring
    have hbound : ∀ z ∈ ball s₁ (2 * r₀), ‖LFunction χ z / LFunction χ s₁‖ ≤ M := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      have hdist : ‖z - s₁‖ ≤ 2 * r₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hz_re : 1 / 2 ≤ z.re := by
        have h1 : |z.re - s₁.re| ≤ ‖z - s₁‖ := by
          simpa [sub_re] using Complex.abs_re_le_norm (z - s₁)
        have hs1re : s₁.re = 1 + (1 / 2 : ℝ) * r₀ := by dsimp [s₁]; simp
        linarith [(abs_le.mp (h1.trans hdist)).1]
      have hz_norm : ‖z‖ ≤ 2 * (|s.im| + 4) := by
        have hs1_norm : ‖s₁‖ ≤ s₁.re + |s.im| := by
          have hs1im : s₁.im = s.im := by dsimp [s₁]; simp
          calc ‖s₁‖ = ‖(s₁.re : ℂ) + (s₁.im : ℂ) * I‖ := by rw [re_add_im]
            _ ≤ ‖(s₁.re : ℂ)‖ + ‖(s₁.im : ℂ) * I‖ := norm_add_le _ _
            _ = s₁.re + |s.im| := by
                rw [hs1im, norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
                  norm_real, Real.norm_eq_abs, norm_I, mul_one]
        have hs1re : s₁.re = 1 + (1 / 2 : ℝ) * r₀ := by dsimp [s₁]; simp
        calc ‖z‖ = ‖(z - s₁) + s₁‖ := by ring_nf
          _ ≤ ‖z - s₁‖ + ‖s₁‖ := norm_add_le _ _
          _ ≤ 2 * (|s.im| + 4) := by linarith [abs_nonneg s.im]
      have hinv_re : 1 + 1 / z.re ≤ 3 := by
        have : 1 / z.re ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith
      have hnum : ‖LFunction χ z‖ ≤ 6 * ((q : ℝ) * (|s.im| + 4)) := by
        have h1 := norm_LFunction_le_of_re_pos hq hχ (by linarith : 0 < z.re)
        calc ‖LFunction χ z‖ ≤ (q : ℝ) * ‖z‖ * (1 + 1 / z.re) := h1
          _ ≤ (q : ℝ) * (2 * (|s.im| + 4)) * 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hz_norm hq_pos.le) hinv_re
                (by positivity) (by positivity)
          _ = 6 * ((q : ℝ) * (|s.im| + 4)) := by ring
      rw [div_eq_mul_inv, norm_mul]
      calc ‖LFunction χ z‖ * ‖(LFunction χ s₁)⁻¹‖
          ≤ (6 * ((q : ℝ) * (|s.im| + 4))) * (16000000 * LQ) :=
            mul_le_mul hnum hinv_s₁ (norm_nonneg _) (by positivity)
        _ = M := by dsimp [M]; ring
    have hld := landau_logDeriv_bound_zero_free (R := 2 * r₀) (r := r₀)
      (by linarith) hr₀_pos.le (by linarith) hM_ge1
      (differentiable_LFunction hχ).differentiableOn hnz hbound hs_mem
    calc ‖deriv (LFunction χ) s / LFunction χ s‖
        ≤ 16 * Real.log M * (2 * r₀) / (2 * r₀ - r₀) ^ 2 := hld
      _ ≤ 16 * (Lq + LQ) * (2 * r₀) / (2 * r₀ - r₀) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = 128000000 * (Lq + LQ) * LQ := by dsimp [r₀, cZFR]; field_simp [hLQ_pos.ne']; ring
      _ ≤ 200000000 * (Lq + LQ) * LQ := by nlinarith
  · push Not at hnear
    have hs_gt1 : 1 < s.re := by linarith
    let R : ℝ := s.re - 1
    have hR_pos : 0 < R := sub_pos.mpr hs_gt1
    have hR_le1 : R ≤ 1 := by dsimp [R]; linarith
    have hs_mem : s ∈ closedBall s 0 := Metric.mem_closedBall_self le_rfl
    have hnz : ∀ z ∈ ball s R, LFunction χ z ≠ 0 := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      have hdist : ‖z - s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : 1 ≤ z.re := by
        have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa [sub_re] using Complex.abs_re_le_norm (z - s)
        have := (abs_le.mp (h1.trans hdist)).1
        dsimp [R] at this; linarith
      exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hre
    have hinv_R : 1 / R ≤ 4000000 * LQ := by
      have hr : r₀ ≤ R := by dsimp [R]; linarith
      calc 1 / R ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀_pos hr
        _ = 4000000 * LQ := by dsimp [r₀, cZFR]; field_simp [hLQ_pos.ne']; ring
    have hinv_s : ‖(LFunction χ s)⁻¹‖ ≤ 16000000 * LQ := by
      have h1 : ‖(LFunction χ s)⁻¹‖ ≤ 1 + 1 / R := inv_norm_LFunction_le χ hs_gt1
      have h2 : 1 ≤ 1 / R := (le_div_iff₀ hR_pos).mpr (by linarith)
      have hsp : 2 / R = 1 / R + 1 / R := by ring
      calc ‖(LFunction χ s)⁻¹‖ ≤ 2 / R := by linarith
        _ = 2 * (1 / R) := by ring
        _ ≤ 2 * (4000000 * LQ) := by linarith
        _ ≤ 16000000 * LQ := by linarith
    have hbound : ∀ z ∈ ball s R, ‖LFunction χ z / LFunction χ s‖ ≤ M := by
      intro z hz_open
      have hz := Metric.ball_subset_closedBall hz_open
      have hdist : ‖z - s‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hz_re : 1 / 2 ≤ z.re := by
        have h1 : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa [sub_re] using Complex.abs_re_le_norm (z - s)
        have := (abs_le.mp (h1.trans hdist)).1
        dsimp [R] at this; linarith
      have hz_norm : ‖z‖ ≤ 2 * (|s.im| + 4) := by
        have hs_norm : ‖s‖ ≤ s.re + |s.im| := by
          calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * I‖ := by rw [re_add_im]
            _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
            _ = s.re + |s.im| := by
                rw [norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
                  norm_real, Real.norm_eq_abs, norm_I, mul_one]
        calc ‖z‖ = ‖(z - s) + s‖ := by ring_nf
          _ ≤ ‖z - s‖ + ‖s‖ := norm_add_le _ _
          _ ≤ 2 * (|s.im| + 4) := by linarith [abs_nonneg s.im]
      have hinv_re : 1 + 1 / z.re ≤ 3 := by
        have : 1 / z.re ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith
      have hnum : ‖LFunction χ z‖ ≤ 6 * ((q : ℝ) * (|s.im| + 4)) := by
        have h1 := norm_LFunction_le_of_re_pos hq hχ (by linarith : 0 < z.re)
        calc ‖LFunction χ z‖ ≤ (q : ℝ) * ‖z‖ * (1 + 1 / z.re) := h1
          _ ≤ (q : ℝ) * (2 * (|s.im| + 4)) * 3 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hz_norm hq_pos.le) hinv_re
                (by positivity) (by positivity)
          _ = 6 * ((q : ℝ) * (|s.im| + 4)) := by ring
      rw [div_eq_mul_inv, norm_mul]
      calc ‖LFunction χ z‖ * ‖(LFunction χ s)⁻¹‖
          ≤ (6 * ((q : ℝ) * (|s.im| + 4))) * (16000000 * LQ) :=
            mul_le_mul hnum hinv_s (norm_nonneg _) (by positivity)
        _ = M := by dsimp [M]; ring
    have hld := landau_logDeriv_bound_zero_free (R := R) (r := 0)
      hR_pos le_rfl hR_pos hM_ge1
      (differentiable_LFunction hχ).differentiableOn hnz hbound hs_mem
    have hsimp_R : 16 * Real.log M * R / (R - 0) ^ 2 = 16 * Real.log M * (1 / R) := by
      field_simp [hR_pos.ne']; ring
    rw [hsimp_R] at hld
    calc ‖deriv (LFunction χ) s / LFunction χ s‖
        ≤ 16 * Real.log M * (1 / R) := hld
      _ ≤ (16 * (Lq + LQ)) * (4000000 * LQ) :=
          mul_le_mul (by linarith) hinv_R (by positivity) (by positivity)
      _ ≤ 200000000 * (Lq + LQ) * LQ := by nlinarith

end TruthMines.UnconditionalPrimeGaps
