/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.RiemannZetaFullHeightLogDeriv

/-!
# Page's Non-Real & Two-Character Zero Repulsion and Uniform Full-Height Non-Exceptional `L'/L` Strip Bound

This twenty-first module of the `GoldbachConjecture` flagship campaign builds on
`RiemannZetaFullHeightLogDeriv.lean` (`two_zeros_repulsion_on_ball`, `dslope_zero_of_mul_zeros`, and
`riemannZeta₁_bounds_near_one`) to establish Page's theorem across all moduli `1 ≤ q ≤ Q_*`:
outside at most one primitive real quadratic character `χ_exc` (`5 ≤ r`), **every** nontrivial
character `χ` mod `q` (`q ≤ Q_*`) is zero-free and satisfies a uniform polynomial-logarithmic
`‖L'(s, χ) / L(s, χ)‖` bound across **all** heights `s.im ∈ ℝ` (including `s.im = 0`).
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology

/-! ## 3. Page's Non-Real & Two-Character Zero Repulsion and Uniform Non-Exceptional `L'/L` Strip Bound -/

/-- Conjugate symmetry of `DirichletCharacter.LFunction χ` for any nontrivial quadratic character
`χ ^ 2 = 1` across `0 < s.re`: `L(conj s, χ) = conj (L(s, χ))`. -/
theorem LFunction_conj_of_quadratic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ_sq : χ ^ 2 = 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction χ s) := by
  have hs_conj : 0 < (starRingEnd ℂ s).re := by simpa using hs
  rw [(LFunction_eq_mul_mellin_charStepSum hχ hs_conj).1,
    (LFunction_eq_mul_mellin_charStepSum hχ hs_conj).2,
    (LFunction_eq_mul_mellin_charStepSum hχ hs).1,
    (LFunction_eq_mul_mellin_charStepSum hχ hs).2,
    map_mul, ← integral_conj]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht_pos : 0 < t := zero_lt_one.trans ht
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  rw [map_mul, map_sum]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    rw [conj_dirichletCharacter_apply]
    have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hχ_sq)
    rw [hinv]
  · rw [Complex.cpow_def_of_ne_zero htC, Complex.cpow_def_of_ne_zero htC,
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log ht_pos.le, Complex.conj_ofReal,
      map_neg, map_add, map_one]

/-- Pointwise evaluation of a cross-level product `(changeLevel hd₁ χ₁ * changeLevel hd₂ χ₂)` at
any natural number `m`: agrees identically with `χ₁ m * χ₂ m`. -/
theorem mul_changeLevel_natCast_eq {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) (m : ℕ) :
    ((DirichletCharacter.changeLevel (Nat.dvd_mul_right q₁ q₂) χ₁) *
        (DirichletCharacter.changeLevel (Nat.dvd_mul_left q₂ q₁) χ₂))
      (m : ZMod (q₁ * q₂)) =
      χ₁ (m : ZMod q₁) * χ₂ (m : ZMod q₂) := by
  rw [MulChar.mul_apply]
  by_cases hcop : Nat.Coprime m (q₁ * q₂)
  · rcases Nat.coprime_mul_iff_right.mp hcop with ⟨hc₁, hc₂⟩
    have hic₁ : IsCoprime (m : ℤ) (q₁ * q₂) := Nat.isCoprime_iff_coprime.mpr hcop
    have heq₁ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁
      (Nat.dvd_mul_right q₁ q₂) hic₁
    have heq₂ := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂
      (Nat.dvd_mul_left q₂ q₁) hic₁
    simpa only [Int.cast_natCast] using congrArg₂ (· * ·) heq₁ heq₂
  · have hnu : ¬ IsUnit (m : ZMod (q₁ * q₂)) :=
      fun hu => hcop ((ZMod.isUnit_iff_coprime m (q₁ * q₂)).mp hu)
    rw [MulChar.map_nonunit _ hnu, zero_mul]
    rw [Nat.coprime_mul_iff_right, not_and_or] at hcop
    rcases hcop with hnc₁ | hnc₂
    · have hnu₁ : ¬ IsUnit (m : ZMod q₁) :=
        fun hu => hnc₁ ((ZMod.isUnit_iff_coprime m q₁).mp hu)
      rw [MulChar.map_nonunit χ₁ hnu₁, zero_mul]
    · have hnu₂ : ¬ IsUnit (m : ZMod q₂) :=
        fun hu => hnc₂ ((ZMod.isUnit_iff_coprime m q₂).mp hu)
      rw [MulChar.map_nonunit χ₂ hnu₂, mul_zero]

private lemma re_neg_log_one_add_real_nonneg {a ε : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hε : |ε| ≤ 1) :
    0 ≤ (-Complex.log (1 - (a : ℂ))).re +
        (-Complex.log (1 - (a : ℂ) * (ε : ℂ))).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp [abs_of_nonneg ha₀, ha₁]
  have hac₁ : ‖(a : ℂ) * (ε : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀,
      Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  rw [← (Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₀).add
    (Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₁) |>.tsum_eq]
  refine tsum_nonneg fun n => ?_
  rcases n.eq_zero_or_pos with rfl | _
  · simp
  · simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.div_natCast_re,
      Complex.ofReal_re, mul_pow, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    have hεn : |ε ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ε) hε
    have h1_εn : 0 ≤ 1 + ε ^ n := by linarith [(abs_le.mp hεn).1]
    have han : 0 ≤ a ^ n := pow_nonneg ha₀ n
    nlinarith

private lemma re_neg_log_four_factor_real_nonneg {a ε₁ ε₂ : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hε₁ : |ε₁| ≤ 1) (hε₂ : |ε₂| ≤ 1) :
    0 ≤ (-Complex.log (1 - (a : ℂ))).re +
        (-Complex.log (1 - (a : ℂ) * (ε₁ : ℂ))).re +
        (-Complex.log (1 - (a : ℂ) * (ε₂ : ℂ))).re +
        (-Complex.log (1 - (a : ℂ) * ((ε₁ * ε₂ : ℝ) : ℂ))).re := by
  have hε₃ : |ε₁ * ε₂| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg ε₁, abs_nonneg ε₂]
  have hac₀ : ‖(a : ℂ)‖ < 1 := by simp [abs_of_nonneg ha₀, ha₁]
  have hac₁ : ‖(a : ℂ) * (ε₁ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀, Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  have hac₂ : ‖(a : ℂ) * (ε₂ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀, Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  have hac₃ : ‖(a : ℂ) * ((ε₁ * ε₂ : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha₀, Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  rw [← (((Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₀).add
    (Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₁)).add
    (Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₂)).add
    (Complex.hasSum_re <| Complex.hasSum_taylorSeries_neg_log hac₃) |>.tsum_eq]
  refine tsum_nonneg fun n => ?_
  rcases n.eq_zero_or_pos with rfl | _
  · simp
  · simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.div_natCast_re,
      Complex.ofReal_re, mul_pow, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    have h₁ : |ε₁ ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hε₁
    have h₂ : |ε₂ ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hε₂
    have hp₁ : 0 ≤ 1 + ε₁ ^ n := by linarith [(abs_le.mp h₁).1]
    have hp₂ : 0 ≤ 1 + ε₂ ^ n := by linarith [(abs_le.mp h₂).1]
    have han : 0 ≤ a ^ n := pow_nonneg ha₀ n
    have hid : a ^ n + a ^ n * ε₁ ^ n + a ^ n * ε₂ ^ n + a ^ n * (ε₁ ^ n * ε₂ ^ n) =
        a ^ n * ((1 + ε₁ ^ n) * (1 + ε₂ ^ n)) := by ring
    rw [hid]
    exact mul_nonneg han (mul_nonneg hp₁ hp₂)

private lemma summable_neg_log_one_sub_prime_cpow' {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : Nat.Primes => -Complex.log (1 - (p : ℂ) ^ (-s)) := by
  have hbound : ∀ p : Nat.Primes, ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
    intro p
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  refine (Nat.Primes.summable_rpow.mpr (by linarith)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hbound |>.of_norm.clog_one_sub.neg

/-- **Real-Axis Euler-Product Lower Bound `1 ≤ ‖ζ(1 + x) L(1 + x, χ)‖`** (`x > 0`, `χ ^ 2 = 1`),
completely free of mod-$q$ ramification loss. -/
theorem one_le_norm_riemannZeta_mul_LFunction_of_quadratic {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_sq : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    1 ≤ ‖riemannZeta (1 + (x : ℂ)) * DirichletCharacter.LFunction χ (1 + (x : ℂ))‖ := by
  have hs : 1 < (1 + (x : ℂ)).re := by simp [hx]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← riemannZeta_eulerProduct_exp_log hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ hs,
    ← Complex.exp_add, Complex.norm_exp, Complex.add_re, Real.one_le_exp_iff]
  have H₀ := summable_neg_log_one_sub_prime_cpow' hs
  have H₁ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ hs
  rw [Complex.re_tsum H₀, Complex.re_tsum H₁,
    ← (Complex.hasSum_re H₀.hasSum).summable.tsum_add (Complex.hasSum_re H₁.hasSum).summable]
  refine tsum_nonneg fun p : Nat.Primes => ?_
  have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  let a : ℝ := ((p : ℕ) : ℝ) ^ (-(1 + x))
  have ha₀ : 0 ≤ a := Real.rpow_nonneg hp_pos.le _
  have ha₁ : a < 1 := by
    dsimp [a]; rw [Real.rpow_neg hp_pos.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hp2) (by linarith))
  have haC : ((p : ℕ) : ℂ) ^ (-(1 + (x : ℂ))) = (a : ℂ) := by
    dsimp [a]; rw [Complex.ofReal_cpow hp_pos.le, Complex.ofReal_natCast]; congr 1; push_cast; ring
  obtain ⟨hχ_real, hχ_abs⟩ := ofReal_re_apply_of_quadratic hχ_sq ((p : ℕ) : ZMod q)
  rw [haC, ← hχ_real, mul_comm ((χ ((p : ℕ) : ZMod q)).re : ℂ) (a : ℂ)]
  exact re_neg_log_one_add_real_nonneg ha₀ ha₁ hχ_abs

/-- **Landau Four-Factor Real-Axis Euler-Product Lower Bound**
`1 ≤ ‖ζ(1 + x) L(1 + x, χ₁) L(1 + x, χ₂) L(1 + x, χ̃₁ χ̃₂)‖` (`x > 0`, `χ₁² = 1`, `χ₂² = 1`),
completely free of mod-$(q₁ q₂)$ ramification loss. -/
theorem one_le_norm_riemannZeta_mul_three_LFunctions_of_quadratic
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    letI : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
    let ψ : DirichletCharacter ℂ (q₁ * q₂) :=
      (DirichletCharacter.changeLevel (Nat.dvd_mul_right q₁ q₂) χ₁) *
        (DirichletCharacter.changeLevel (Nat.dvd_mul_left q₂ q₁) χ₂)
    1 ≤ ‖riemannZeta (1 + (x : ℂ)) *
        DirichletCharacter.LFunction χ₁ (1 + (x : ℂ)) *
        DirichletCharacter.LFunction χ₂ (1 + (x : ℂ)) *
        DirichletCharacter.LFunction ψ (1 + (x : ℂ))‖ := by
  let _ : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  intro ψ
  have hs : 1 < (1 + (x : ℂ)).re := by simp [hx]
  rw [DirichletCharacter.LFunction_eq_LSeries χ₁ hs,
    DirichletCharacter.LFunction_eq_LSeries χ₂ hs,
    DirichletCharacter.LFunction_eq_LSeries ψ hs,
    ← riemannZeta_eulerProduct_exp_log hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ₁ hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log χ₂ hs,
    ← DirichletCharacter.LSeries_eulerProduct_exp_log ψ hs,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp, Complex.add_re, Complex.add_re, Complex.add_re, Real.one_le_exp_iff]
  have H₀ := summable_neg_log_one_sub_prime_cpow' hs
  have H₁ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ₁ hs
  have H₂ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow χ₂ hs
  have H₃ := DirichletCharacter.summable_neg_log_one_sub_mul_prime_cpow ψ hs
  have hs₀ := (Complex.hasSum_re H₀.hasSum).summable
  have hs₁ := (Complex.hasSum_re H₁.hasSum).summable
  have hs₂ := (Complex.hasSum_re H₂.hasSum).summable
  have hs₃ := (Complex.hasSum_re H₃.hasSum).summable
  rw [Complex.re_tsum H₀, Complex.re_tsum H₁, Complex.re_tsum H₂, Complex.re_tsum H₃,
    ← hs₀.tsum_add hs₁, ← (hs₀.add hs₁).tsum_add hs₂, ← ((hs₀.add hs₁).add hs₂).tsum_add hs₃]
  refine tsum_nonneg fun p : Nat.Primes => ?_
  have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  let a : ℝ := ((p : ℕ) : ℝ) ^ (-(1 + x))
  have ha₀ : 0 ≤ a := Real.rpow_nonneg hp_pos.le _
  have ha₁ : a < 1 := by
    dsimp [a]; rw [Real.rpow_neg hp_pos.le, inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hp2) (by linarith))
  have haC : ((p : ℕ) : ℂ) ^ (-(1 + (x : ℂ))) = (a : ℂ) := by
    dsimp [a]; rw [Complex.ofReal_cpow hp_pos.le, Complex.ofReal_natCast]; congr 1; push_cast; ring
  obtain ⟨hχ₁_real, hχ₁_abs⟩ := ofReal_re_apply_of_quadratic h₁ ((p : ℕ) : ZMod q₁)
  obtain ⟨hχ₂_real, hχ₂_abs⟩ := ofReal_re_apply_of_quadratic h₂ ((p : ℕ) : ZMod q₂)
  set ε₁ : ℝ := (χ₁ ((p : ℕ) : ZMod q₁)).re
  set ε₂ : ℝ := (χ₂ ((p : ℕ) : ZMod q₂)).re
  have h₁_eq : χ₁ ((p : ℕ) : ZMod q₁) = (ε₁ : ℂ) := hχ₁_real.symm
  have h₂_eq : χ₂ ((p : ℕ) : ZMod q₂) = (ε₂ : ℂ) := hχ₂_real.symm
  have hψ_eq : ψ ((p : ℕ) : ZMod (q₁ * q₂)) = ((ε₁ * ε₂ : ℝ) : ℂ) := by
    change ((DirichletCharacter.changeLevel (Nat.dvd_mul_right q₁ q₂) χ₁) *
        (DirichletCharacter.changeLevel (Nat.dvd_mul_left q₂ q₁) χ₂))
      ((p : ℕ) : ZMod (q₁ * q₂)) = _
    rw [mul_changeLevel_natCast_eq, h₁_eq, h₂_eq, Complex.ofReal_mul]
  rw [haC, hψ_eq, h₁_eq, h₂_eq,
    mul_comm (ε₁ : ℂ) (a : ℂ),
    mul_comm (ε₂ : ℂ) (a : ℂ),
    mul_comm ((ε₁ * ε₂ : ℝ) : ℂ) (a : ℂ)]
  exact re_neg_log_four_factor_real_nonneg ha₀ ha₁ hχ₁_abs hχ₂_abs

private lemma LFunction_ne_zero_of_low_im_quadratic_nonreal {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ_sq : χ ^ 2 = 1)
    {s : ℂ} (hsim_ne : s.im ≠ 0) (hs_lt1 : s.re < 1)
    (hsim_low : |s.im| ≤ (1 / (10 ^ 6 : ℝ)) / (1 + Real.log ((12 * q : ℕ) : ℝ)) ^ 3)
    (hs_re_lo : 1 - (1 / (10 ^ 6 : ℝ)) / (1 + Real.log ((12 * q : ℕ) : ℝ)) ^ 3 ≤ s.re)
    (hzero : DirichletCharacter.LFunction χ s = 0) : False := by
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  set ℒ₀ : ℝ := 1 + Real.log ((12 * q : ℕ) : ℝ)
  have h12q_ge12 : 12 ≤ 12 * q := by omega
  have hℒ₀_ge2 : 2 ≤ ℒ₀ := by
    have he : Real.exp 1 ≤ ((12 * q : ℕ) : ℝ) := by
      have h12 : (12 : ℝ) ≤ ((12 * q : ℕ) : ℝ) := Nat.cast_le.mpr h12q_ge12
      linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hl; dsimp [ℒ₀]; linarith
  have hℒ₀_pos : 0 < ℒ₀ := by linarith
  set δ₀ : ℝ := (1 / (10 ^ 6 : ℝ)) / ℒ₀ ^ 3
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  set G : ℂ → ℂ := fun z => riemannZeta₁ z * DirichletCharacter.LFunction χ z
  have hG_diff : Differentiable ℂ G :=
    differentiable_riemannZeta₁.mul (DirichletCharacter.differentiable_LFunction hχ)
  set s₀ : ℂ := 1 + (δ₀ : ℂ)
  set R : ℝ := 1 / (2 * ℒ₀)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hℒ₀_cube_ge8 : (8 : ℝ) ≤ ℒ₀ ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ ℒ₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hℒ₀_ge2 3
  have hδ₀_le_R : 3 * δ₀ ≤ R / 4 := by
    have h1 : 3 * δ₀ = (3 / (10 ^ 6 : ℝ)) / ℒ₀ ^ 3 := by dsimp [δ₀]; ring
    have h2 : R / 4 = 1 / (8 * ℒ₀) := by dsimp [R]; field_simp [hℒ₀_pos.ne']; ring
    rw [h1, h2, div_le_div_iff₀ (pow_pos hℒ₀_pos 3) (by positivity)]
    have hℒ₀2 : 4 ≤ ℒ₀ ^ 2 := by nlinarith
    have hcube : ℒ₀ ^ 3 = ℒ₀ * ℒ₀ ^ 2 := by ring
    rw [hcube]; nlinarith
  have hs_pos : 0 < s.re := by
    have : δ₀ ≤ 1 / 8 := by
      dsimp [δ₀]; rw [div_le_iff₀ (pow_pos hℒ₀_pos 3)]
      linarith
    linarith
  have hconj_zero : DirichletCharacter.LFunction χ (starRingEnd ℂ s) = 0 := by
    rw [LFunction_conj_of_quadratic hχ hχ_sq hs_pos, hzero, map_zero]
  have hs_ne_conj : starRingEnd ℂ s ≠ s := by
    intro heq
    have him := congrArg Complex.im heq
    simp at him
    exact hsim_ne (by linarith)
  have hG_s : G s = 0 := by simp [G, hzero]
  have hG_conj : G (starRingEnd ℂ s) = 0 := by simp [G, hconj_zero]
  have hdslope0 : dslope G s (starRingEnd ℂ s) = 0 := by
    rw [dslope_of_ne _ hs_ne_conj, slope_def_field, hG_conj, hG_s, sub_self, zero_div]
  have hs_dist : ‖s - s₀‖ ≤ 3 * δ₀ := by
    have h1 : ‖s - s₀‖ ≤ |(s - s₀).re| + |(s - s₀).im| := Complex.norm_le_abs_re_add_abs_im _
    have hre : |(s - s₀).re| ≤ 2 * δ₀ := by
      simp only [s₀, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have him : |(s - s₀).im| = |s.im| := by simp [s₀]
    linarith
  have hconj_dist : ‖starRingEnd ℂ s - s₀‖ ≤ 3 * δ₀ := by
    have heq : starRingEnd ℂ s - s₀ = starRingEnd ℂ (s - s₀) := by simp [s₀]
    rw [heq, Complex.norm_conj]; exact hs_dist
  have hs_in : s ∈ closedBall s₀ (R / 4) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hconj_in : starRingEnd ℂ s ∈ closedBall s₀ (R / 4) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hG_bound : ∀ z ∈ closedBall s₀ R, ‖G z‖ ≤ 210 * ℒ₀ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hR_le4 : R ≤ 1 / 4 := by
      dsimp [R]; exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith)).trans_eq (by norm_num)
    have hδ₀_le8 : δ₀ ≤ 1 / 8 := by
      dsimp [δ₀]; rw [div_le_iff₀ (pow_pos hℒ₀_pos 3)]
      linarith
    have hz_re_diff : |z.re - (1 + δ₀)| ≤ R := by
      have h := (Complex.abs_re_le_norm (z - s₀)).trans hz
      simpa [s₀] using h
    have hz_half : (1 / 2 : ℝ) ≤ z.re := by linarith [(abs_le.mp hz_re_diff).1]
    have hz_norm2 : ‖z‖ ≤ 2 := by
      have h1 : ‖z‖ ≤ ‖s₀‖ + ‖z - s₀‖ := by
        simpa only [add_sub_cancel] using norm_add_le s₀ (z - s₀)
      have hs₀_norm : ‖s₀‖ = 1 + δ₀ := by
        have : s₀ = ((1 + δ₀ : ℝ) : ℂ) := by dsimp [s₀]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hz1_norm : ‖1 - z‖ ≤ 3 := by
      calc
        ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 1 + 2 := by rw [norm_one]; linarith
        _ = 3 := by norm_num
    have hzeta1 : ‖riemannZeta₁ z‖ ≤ 14 := by
      have hb := riemannZeta₁_bounds_near_one hz_half
      nlinarith [norm_nonneg z, norm_nonneg (1 - z)]
    set U_z : ℕ := q * (Nat.ceil ‖z‖ + 4)
    have hUz_le : U_z ≤ 12 * q := by
      dsimp [U_z]
      have hc : Nat.ceil ‖z‖ ≤ 2 := Nat.ceil_le.mpr (by push_cast; exact hz_norm2)
      nlinarith
    have hUz1 : 1 ≤ U_z := Nat.mul_pos hq_pos (by omega)
    have hLU_le : 1 + Real.log (U_z : ℝ) ≤ ℒ₀ := by
      dsimp [ℒ₀]
      linarith [Real.log_le_log (Nat.cast_pos.mpr hUz1) (Nat.cast_le.mpr hUz_le)]
    have hLU_pos : 0 < 1 + Real.log (U_z : ℝ) := by
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr hUz1)]
    have hz_strip : 1 - 1 / (1 + Real.log (U_z : ℝ)) ≤ z.re := by
      have h1 : R ≤ 1 / (1 + Real.log (U_z : ℝ)) := by
        dsimp [R]
        exact one_div_le_one_div_of_le hLU_pos (by linarith)
      linarith [(abs_le.mp hz_re_diff).1]
    have hL : ‖DirichletCharacter.LFunction χ z‖ ≤ 15 * ℒ₀ :=
      (norm_LFunction_le_log_of_nontriv hχ hz_half hz_strip).trans
        (mul_le_mul_of_nonneg_left hLU_le (by norm_num))
    dsimp [G]; rw [norm_mul]
    calc
      ‖riemannZeta₁ z‖ * ‖DirichletCharacter.LFunction χ z‖
          ≤ 14 * (15 * ℒ₀) := mul_le_mul hzeta1 hL (norm_nonneg _) (by norm_num)
      _ = 210 * ℒ₀ := by ring
  have hrep := two_zeros_repulsion_on_ball hG_diff hR_pos (by positivity)
    hG_bound hs_in hconj_in hG_s hdslope0
  have hs₀_lo : δ₀ ≤ ‖G s₀‖ := by
    have hs₀_ne1 : s₀ ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      simp [s₀] at hre; linarith
    have hz1_eq : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
      have h := riemannZeta_eq_inv_sub_mul hs₀_ne1
      have hsub : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀_ne1
      calc
        riemannZeta₁ s₀ = (s₀ - 1) * ((s₀ - 1)⁻¹ * riemannZeta₁ s₀) := by
          field_simp [hsub]
        _ = (s₀ - 1) * riemannZeta s₀ := by rw [← h]
    dsimp [G]; rw [hz1_eq, mul_assoc, norm_mul]
    have hsub_s₀ : ‖s₀ - 1‖ = δ₀ := by
      have : s₀ - 1 = (δ₀ : ℂ) := by dsimp [s₀]; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hδ₀_pos.le]
    rw [hsub_s₀]
    exact le_mul_of_one_le_right hδ₀_pos.le
      (one_le_norm_riemannZeta_mul_LFunction_of_quadratic hχ_sq hδ₀_pos)
  have hdist1 : ‖s₀ - s‖ ≤ 3 * δ₀ := by rw [norm_sub_rev]; exact hs_dist
  have hdist2 : ‖s₀ - starRingEnd ℂ s‖ ≤ 3 * δ₀ := by rw [norm_sub_rev]; exact hconj_dist
  have hup :
      ‖s₀ - s‖ * ‖s₀ - starRingEnd ℂ s‖ * (8 * (210 * ℒ₀) / R ^ 2) ≤
        60480 * δ₀ ^ 2 * ℒ₀ ^ 3 := by
    have hm : ‖s₀ - s‖ * ‖s₀ - starRingEnd ℂ s‖ ≤ (3 * δ₀) * (3 * δ₀) :=
      mul_le_mul hdist1 hdist2 (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 8 * (210 * ℒ₀) / R ^ 2)
    refine hm2.trans_eq ?_
    dsimp [R]; field_simp [hℒ₀_pos.ne']; ring
  have hcomb : δ₀ ≤ 60480 * δ₀ ^ 2 * ℒ₀ ^ 3 := hs₀_lo.trans (hrep.trans hup)
  have heval : 60480 * δ₀ ^ 2 * ℒ₀ ^ 3 = (60480 / (10 ^ 6 : ℝ)) * δ₀ := by
    dsimp [δ₀]; field_simp [(pow_pos hℒ₀_pos 3).ne']
  rw [heval] at hcomb
  nlinarith

/-- **Page's Non-Real Zero Exclusion for Quadratic Dirichlet $L$-Functions**:
for **every** modulus `q ≥ 1` (`[NeZero q]`), **every** nontrivial quadratic character
`χ : DirichletCharacter ℂ q` (`χ ≠ 1`, `χ ^ 2 = 1`), and **every** non-real `s : ℂ` (`s.im ≠ 0`),
if `1 - (1 / 10^22) / (1 + Real.log ((q * (Nat.ceil |s.im| + 12) : ℕ) : ℝ)) ^ 11 ≤ s.re`,
then `DirichletCharacter.LFunction χ s ≠ 0`. -/
theorem LFunction_ne_zero_of_polylog_strip_quadratic_nonreal {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ_sq : χ ^ 2 = 1)
    {s : ℂ} (hsim_ne : s.im ≠ 0)
    (hs_strip :
      1 - (1 / (10 ^ 22 : ℝ)) /
          (1 + Real.log ((q * (Nat.ceil |s.im| + 12) : ℕ) : ℝ)) ^ 11 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  by_cases hs_ge1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs_ge1
  push Not at hs_ge1
  intro hzero
  have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  set V : ℕ := q * (Nat.ceil |s.im| + 12)
  set ℒ : ℝ := 1 + Real.log (V : ℝ)
  have hV_ge12 : 12 ≤ V := by
    dsimp [V]; calc 12 = 1 * 12 := by ring
      _ ≤ q * (Nat.ceil |s.im| + 12) := Nat.mul_le_mul hq_pos (by omega)
  have hℒ_ge2 : 2 ≤ ℒ := by
    have he : Real.exp 1 ≤ (V : ℝ) := by
      have h12 : (12 : ℝ) ≤ (V : ℝ) := Nat.cast_le.mpr hV_ge12
      linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hl; dsimp [ℒ]; linarith
  have hℒ_pos : 0 < ℒ := by linarith
  set ℒ₀ : ℝ := 1 + Real.log ((12 * q : ℕ) : ℝ)
  have h12q_ge12 : 12 ≤ 12 * q := by omega
  have hℒ₀_ge2 : 2 ≤ ℒ₀ := by
    have he : Real.exp 1 ≤ ((12 * q : ℕ) : ℝ) := by
      have h12 : (12 : ℝ) ≤ ((12 * q : ℕ) : ℝ) := Nat.cast_le.mpr h12q_ge12
      linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hl; dsimp [ℒ₀]; linarith
  have hℒ₀_pos : 0 < ℒ₀ := by linarith
  have hℒ₀_le_ℒ : ℒ₀ ≤ ℒ := by
    dsimp [ℒ₀, ℒ, V]
    have hle : 12 * q ≤ q * (Nat.ceil |s.im| + 12) := by nlinarith
    linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < 12 * q)) (Nat.cast_le.mpr hle)]
  set δ₀ : ℝ := (1 / (10 ^ 6 : ℝ)) / ℒ₀ ^ 3
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  by_cases hsim_low : |s.im| ≤ δ₀
  · -- Conjugate-pair repulsion on `G z = riemannZeta₁ z * LFunction χ z` around `s₀ = 1 + δ₀`.
    have hs_re_lo : 1 - δ₀ ≤ s.re := by
      change 1 - (1 / (10 ^ 22 : ℝ)) / ℒ ^ 11 ≤ s.re at hs_strip
      have h1 : (1 / (10 ^ 22 : ℝ)) / ℒ ^ 11 ≤ δ₀ := by
        dsimp [δ₀]
        rw [div_le_div_iff₀ (pow_pos hℒ_pos 11) (pow_pos hℒ₀_pos 3)]
        have hp : ℒ₀ ^ 3 ≤ ℒ ^ 11 :=
          (pow_le_pow_left₀ hℒ₀_pos.le hℒ₀_le_ℒ 3).trans
            (pow_le_pow_right₀ (by linarith) (by decide))
        exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
      linarith
    exact LFunction_ne_zero_of_low_im_quadratic_nonreal hχ hχ_sq hsim_ne hs_ge1 hsim_low hs_re_lo hzero
  · -- Moderate/high height `|s.im| > δ₀ ≥ (1 / 10^6) / ℒ^3`: `3`–`4`–`1` closes the strip.
    push Not at hsim_low
    set δ : ℝ := 1 - s.re
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_le : δ ≤ (1 / (10 ^ 22 : ℝ)) / ℒ ^ 11 := by
      change 1 - (1 / (10 ^ 22 : ℝ)) / ℒ ^ 11 ≤ s.re at hs_strip
      dsimp [δ]; linarith
    have hℒ11_ge1 : 1 ≤ ℒ ^ 11 := one_le_pow₀ (by linarith)
    have hδ_tiny : δ ≤ 1 / (10 ^ 22 : ℝ) := hδ_le.trans (div_le_self (by norm_num) hℒ11_ge1)
    set y : ℝ := s.im
    set x : ℝ := 4 * δ
    have hx_pos : 0 < x := by dsimp [x]; positivity
    have hx_le1 : x ≤ 1 := by dsimp [x]; linarith
    -- Horizontal MVT on `LFunction χ` across `[s.re, 1 + x]`.
    set U_y : ℕ := q * (Nat.ceil |y| + 8)
    have hUy_le_V : U_y ≤ V := by dsimp [U_y, V, y]; exact Nat.mul_le_mul_left q (by omega)
    have hUy1 : 1 ≤ U_y := Nat.mul_pos hq_pos (by omega)
    have hLUy_pos : 0 < 1 + Real.log (U_y : ℝ) := by
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr hUy1)]
    have hLUy_le_ℒ : 1 + Real.log (U_y : ℝ) ≤ ℒ := by
      dsimp [ℒ]; linarith [Real.log_le_log (Nat.cast_pos.mpr hUy1) (Nat.cast_le.mpr hUy_le_V)]
    have hσ_dVP : 1 - 1 / (1 + Real.log (U_y : ℝ)) ≤ s.re := by
      have h1 : δ ≤ 1 / (1 + Real.log (U_y : ℝ)) := by
        have h2 : 1 + Real.log (U_y : ℝ) ≤ ℒ ^ 11 :=
          hLUy_le_ℒ.trans (by nth_rw 1 [← pow_one ℒ]; exact pow_le_pow_right₀ (by linarith) (by decide))
        have h3 : (1 / (10 ^ 22 : ℝ)) / ℒ ^ 11 ≤ 1 / (1 + Real.log (U_y : ℝ)) := by
          rw [div_le_div_iff₀ (pow_pos hℒ_pos 11) hLUy_pos]; nlinarith
        exact hδ_le.trans h3
      dsimp [δ] at h1; linarith
    have hmvt := norm_LFunction_sub_le_of_horizontal_strip hχ (σ := s.re) (σ' := 1 + x) y
      (by dsimp [δ] at hδ_tiny; linarith) (by linarith) (by linarith) hσ_dVP
    have hs_decomp : (s.re : ℂ) + Complex.I * (y : ℂ) = s := by
      dsimp [y]; rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hs_decomp, hzero, sub_zero] at hmvt
    have hmid_le :
        ‖DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ≤
          375 * δ * ℒ ^ 2 := by
      have hcast : ((1 + x : ℝ) : ℂ) + Complex.I * (y : ℂ) =
          1 + (x : ℂ) + Complex.I * (y : ℂ) := by push_cast; ring
      rw [hcast] at hmvt
      have hlen : 1 + x - s.re = 5 * δ := by dsimp [x, δ]; ring
      rw [hlen] at hmvt
      have hpow : (1 + Real.log (U_y : ℝ)) ^ 2 ≤ ℒ ^ 2 :=
        pow_le_pow_left₀ hLUy_pos.le hLUy_le_ℒ 2
      nlinarith
    have hfirst_le : ‖riemannZeta (1 + (x : ℂ))‖ ≤ 2 / x := by
      have h1 := norm_riemannZeta_one_add_le hx_pos
      have h2 : 1 ≤ 1 / x := (one_le_div hx_pos).mpr hx_le1
      linarith [show 1 / x + 1 / x = 2 / x by ring]
    set z₃ : ℂ := 1 + (x : ℂ) + 2 * Complex.I * (y : ℂ)
    have hz₃_re : 1 < z₃.re := by dsimp [z₃]; simp [hx_pos]
    have hz₃_im_val : z₃.im = 2 * y := by dsimp [z₃]; simp
    have hz₃_im_ne : z₃.im ≠ 0 := by
      rw [hz₃_im_val]; exact mul_ne_zero two_ne_zero hsim_ne
    have hthird_raw := norm_riemannZeta_le_of_one_lt_re_im_ne_zero hz₃_re hz₃_im_ne
    have hthird_le : ‖riemannZeta z₃‖ ≤ 2 * (10 ^ 6 : ℝ) * ℒ ^ 3 := by
      set U₃ : ℕ := Nat.ceil ‖z₃‖ + 4
      change ‖riemannZeta z₃‖ ≤ 4 + Real.log (U₃ : ℝ) + 2 / |z₃.im| at hthird_raw
      have hy_ge : (1 / (10 ^ 6 : ℝ)) / ℒ ^ 3 ≤ |y| := by
        have h1 : (1 / (10 ^ 6 : ℝ)) / ℒ ^ 3 ≤ δ₀ := by
          dsimp [δ₀]
          exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hℒ₀_pos 3)
            (pow_le_pow_left₀ hℒ₀_pos.le hℒ₀_le_ℒ 3)
        exact h1.trans hsim_low.le
      have h2im : 2 / |z₃.im| ≤ (10 ^ 6 : ℝ) * ℒ ^ 3 := by
        rw [hz₃_im_val, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hinv : 1 / |y| ≤ (10 ^ 6 : ℝ) * ℒ ^ 3 := by
          have hy_pos : 0 < |y| := abs_pos.mpr hsim_ne
          rw [div_le_iff₀ hy_pos]
          have hm := (div_le_iff₀ (pow_pos hℒ_pos 3)).mp
            (show (1 / (10 ^ 6 : ℝ)) / ℒ ^ 3 ≤ |y| from hy_ge)
          linarith
        linarith [show 2 / (2 * |y|) = 1 / |y| by field_simp [(abs_pos.mpr hsim_ne).ne']]
      have hz₃_norm : ‖z₃‖ ≤ 2 * |y| + 2 := by
        have h1 : ‖z₃‖ ≤ |z₃.re| + |z₃.im| := Complex.norm_le_abs_re_add_abs_im z₃
        have h2 : z₃.re = 1 + x := by dsimp [z₃]; simp
        rw [h2, hz₃_im_val, abs_of_pos (by linarith), abs_mul, abs_of_pos (by norm_num)] at h1
        linarith
      have hU₃_le : (U₃ : ℝ) ≤ 2 * (V : ℝ) := by
        have hc : Nat.ceil ‖z₃‖ ≤ 2 * Nat.ceil |y| + 2 :=
          Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil |y|])
        dsimp [U₃, V, y]
        have hmul : Nat.ceil ‖z₃‖ + 4 ≤ 2 * (q * (Nat.ceil |s.im| + 12)) := by nlinarith
        exact_mod_cast hmul
      have hU₃_pos : (0 : ℝ) < (U₃ : ℝ) := by
        dsimp [U₃]; exact_mod_cast (by omega : 0 < Nat.ceil ‖z₃‖ + 4)
      have hlog_U₃ : Real.log (U₃ : ℝ) ≤ ℒ := by
        have hl := Real.log_le_log hU₃_pos hU₃_le
        rw [Real.log_mul (by norm_num) (by positivity)] at hl
        have hl2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [ℒ]; linarith
      have hℒ_le3 : ℒ ≤ ℒ ^ 3 := by
        nth_rw 1 [← pow_one ℒ]; exact pow_le_pow_right₀ (by linarith) (by decide)
      have h1_le3 : (1 : ℝ) ≤ ℒ ^ 3 := one_le_pow₀ (by linarith)
      linarith
    have h341 := norm_riemannZeta_product_ge_one_of_quadratic hχ_sq hx_pos y
    rw [norm_mul, norm_mul, norm_pow, norm_pow] at h341
    have hprod_le :
        ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 *
            ‖DirichletCharacter.LFunction χ (1 + (x : ℂ) + Complex.I * (y : ℂ))‖ ^ 4 *
            ‖riemannZeta z₃‖ ≤
          (2 / x) ^ 3 * (375 * δ * ℒ ^ 2) ^ 4 * (2 * (10 ^ 6 : ℝ) * ℒ ^ 3) := by
      refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfirst_le 3)
        (pow_le_pow_left₀ (norm_nonneg _) hmid_le 4) (by positivity) (by positivity))
        hthird_le (norm_nonneg _) (by positivity)
    have hsimp :
        (2 / x) ^ 3 * (375 * δ * ℒ ^ 2) ^ 4 * (2 * (10 ^ 6 : ℝ) * ℒ ^ 3) =
          ((375 ^ 4 * 2 * (10 ^ 6 : ℝ) / 8 : ℝ)) * (δ * ℒ ^ 11) := by
      dsimp [x]; field_simp [hδ_pos.ne']; ring
    have hδL : δ * ℒ ^ 11 ≤ 1 / (10 ^ 22 : ℝ) :=
      (le_div_iff₀ (pow_pos hℒ_pos 11)).mp hδ_le
    have hlt1 : ((375 ^ 4 * 2 * (10 ^ 6 : ℝ) / 8 : ℝ)) * (δ * ℒ ^ 11) < 1 := by
      calc
        ((375 ^ 4 * 2 * (10 ^ 6 : ℝ) / 8 : ℝ)) * (δ * ℒ ^ 11)
            ≤ ((375 ^ 4 * 2 * (10 ^ 6 : ℝ) / 8 : ℝ)) * (1 / (10 ^ 22 : ℝ)) :=
              mul_le_mul_of_nonneg_left hδL (by norm_num)
        _ < 1 := by norm_num
    linarith [h341.trans (hprod_le.trans_eq hsimp)]

/-- **Landau's Two-Character Real-Zero Repulsion Theorem**:
if `χ₁` mod `q₁` and `χ₂` mod `q₂` are nontrivial quadratic characters whose lifts to `q₁ * q₂`
are distinct (`changeLevel hd₁ χ₁ * changeLevel hd₂ χ₂ ≠ 1`), then `L(β₁, χ₁)` and `L(β₂, χ₂)`
cannot both vanish in `[1 - (1 / 10^9) / (1 + log(12 q₁ q₂))^5, ∞)`. -/
theorem landau_two_quadratic_real_zero_repulsion
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1)
    (hprod_ne :
      letI : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
      (DirichletCharacter.changeLevel (Nat.dvd_mul_right q₁ q₂) χ₁) *
        (DirichletCharacter.changeLevel (Nat.dvd_mul_left q₂ q₁) χ₂) ≠ 1)
    {β₁ β₂ : ℝ}
    (hβ₁ : 1 - (1 / (10 ^ 9 : ℝ)) /
        (1 + Real.log ((12 * q₁ * q₂ : ℕ) : ℝ)) ^ 5 ≤ β₁)
    (hβ₂ : 1 - (1 / (10 ^ 9 : ℝ)) /
        (1 + Real.log ((12 * q₁ * q₂ : ℕ) : ℝ)) ^ 5 ≤ β₂)
    (hz₁ : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hz₂ : DirichletCharacter.LFunction χ₂ (β₂ : ℂ) = 0) :
    False := by
  let _ : NeZero (q₁ * q₂) := ⟨Nat.mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  set ψ : DirichletCharacter ℂ (q₁ * q₂) :=
    (DirichletCharacter.changeLevel (Nat.dvd_mul_right q₁ q₂) χ₁) *
      (DirichletCharacter.changeLevel (Nat.dvd_mul_left q₂ q₁) χ₂)
  have hβ₁_lt1 : β₁ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₁ (Or.inl hχ₁) (by simpa using hge) hz₁
  have hβ₂_lt1 : β₂ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂ (Or.inl hχ₂) (by simpa using hge) hz₂
  have hq₁_pos : 1 ≤ q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hq₂_pos : 1 ≤ q₂ := Nat.pos_of_ne_zero (NeZero.ne q₂)
  set ℒ_Q : ℝ := 1 + Real.log ((12 * q₁ * q₂ : ℕ) : ℝ)
  have h12Q : 12 ≤ 12 * q₁ * q₂ := by nlinarith
  have hℒQ_ge2 : 2 ≤ ℒ_Q := by
    have he : Real.exp 1 ≤ ((12 * q₁ * q₂ : ℕ) : ℝ) := by
      have h12 : (12 : ℝ) ≤ ((12 * q₁ * q₂ : ℕ) : ℝ) := Nat.cast_le.mpr h12Q
      linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hl; dsimp [ℒ_Q]; linarith
  have hℒQ_pos : 0 < ℒ_Q := by linarith
  set δ_L : ℝ := (1 / (10 ^ 9 : ℝ)) / ℒ_Q ^ 5
  have hδL_pos : 0 < δ_L := by dsimp [δ_L]; positivity
  set R : ℝ := 1 / (2 * ℒ_Q)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set s₀ : ℂ := 1 + (δ_L : ℂ)
  let A : ℂ → ℂ := fun z => riemannZeta₁ z * DirichletCharacter.LFunction χ₁ z
  let B : ℂ → ℂ := fun z => DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction ψ z
  let G : ℂ → ℂ := fun z => A z * B z
  have hA_diff : Differentiable ℂ A :=
    differentiable_riemannZeta₁.mul (DirichletCharacter.differentiable_LFunction hχ₁)
  have hB_diff : Differentiable ℂ B :=
    (DirichletCharacter.differentiable_LFunction hχ₂).mul
      (DirichletCharacter.differentiable_LFunction hprod_ne)
  have hG_diff : Differentiable ℂ G := hA_diff.mul hB_diff
  obtain ⟨hG0₁, hdslope0⟩ := dslope_zero_of_mul_zeros hA_diff hB_diff
    (ρ₁ := (β₁ : ℂ)) (ρ₂ := (β₂ : ℂ)) (by simp [A, hz₁]) (by simp [B, hz₂])
  have h2δL_le_R4 : 2 * δ_L ≤ R / 4 := by
    have h1 : 2 * δ_L = (2 / (10 ^ 9 : ℝ)) / ℒ_Q ^ 5 := by dsimp [δ_L]; ring
    have h2 : R / 4 = 1 / (8 * ℒ_Q) := by dsimp [R]; field_simp [hℒQ_pos.ne']; ring
    rw [h1, h2, div_le_div_iff₀ (pow_pos hℒQ_pos 5) (by positivity)]
    have h4 : 16 ≤ ℒ_Q ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ ℒ_Q ^ 4 := pow_le_pow_left₀ (by norm_num) hℒQ_ge2 4
    have h5 : ℒ_Q ^ 5 = ℒ_Q * ℒ_Q ^ 4 := by ring
    rw [h5]; nlinarith
  have hdist₁ : ‖(β₁ : ℂ) - s₀‖ ≤ 2 * δ_L := by
    have : (β₁ : ℂ) - s₀ = ((β₁ - (1 + δ_L) : ℝ) : ℂ) := by dsimp [s₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    change 1 - δ_L ≤ β₁ at hβ₁; linarith
  have hdist₂ : ‖(β₂ : ℂ) - s₀‖ ≤ 2 * δ_L := by
    have : (β₂ : ℂ) - s₀ = ((β₂ - (1 + δ_L) : ℝ) : ℂ) := by dsimp [s₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    change 1 - δ_L ≤ β₂ at hβ₂; linarith
  have hρ₁_in : (β₁ : ℂ) ∈ closedBall s₀ (R / 4) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hρ₂_in : (β₂ : ℂ) ∈ closedBall s₀ (R / 4) := by
    rw [mem_closedBall, dist_eq_norm]; linarith
  have hG_bound : ∀ z ∈ closedBall s₀ R, ‖G z‖ ≤ 47250 * ℒ_Q ^ 3 := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hR_le4 : R ≤ 1 / 4 := by
      dsimp [R]; exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by linarith)).trans_eq (by norm_num)
    have hδL_le8 : δ_L ≤ 1 / 8 := by
      dsimp [δ_L]; rw [div_le_iff₀ (pow_pos hℒQ_pos 5)]
      have : (8 : ℝ) ≤ ℒ_Q ^ 5 := by
        calc (8 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ ℒ_Q ^ 3 := pow_le_pow_left₀ (by norm_num) hℒQ_ge2 3
          _ ≤ ℒ_Q ^ 5 := pow_le_pow_right₀ (by linarith) (by decide)
      linarith
    have hz_re_diff : |z.re - (1 + δ_L)| ≤ R := by
      have h := (Complex.abs_re_le_norm (z - s₀)).trans hz
      simpa [s₀] using h
    have hz_half : (1 / 2 : ℝ) ≤ z.re := by linarith [(abs_le.mp hz_re_diff).1]
    have hz_norm2 : ‖z‖ ≤ 2 := by
      have h1 : ‖z‖ ≤ ‖s₀‖ + ‖z - s₀‖ := by
        simpa only [add_sub_cancel] using norm_add_le s₀ (z - s₀)
      have hs₀_norm : ‖s₀‖ = 1 + δ_L := by
        have : s₀ = ((1 + δ_L : ℝ) : ℂ) := by dsimp [s₀]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hz1_norm : ‖1 - z‖ ≤ 3 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 3 := by rw [norm_one]; linarith
    have hzeta1 : ‖riemannZeta₁ z‖ ≤ 14 := by
      have hb := riemannZeta₁_bounds_near_one hz_half
      nlinarith [norm_nonneg z, norm_nonneg (1 - z)]
    have hL_bound_aux : ∀ {m : ℕ} [NeZero m] {φ : DirichletCharacter ℂ m},
        φ ≠ 1 → m ≤ q₁ * q₂ → ‖DirichletCharacter.LFunction φ z‖ ≤ 15 * ℒ_Q := by
      intro m _ φ hφ hm_le
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
      set U_z : ℕ := m * (Nat.ceil ‖z‖ + 4)
      have hUz_le : U_z ≤ 12 * q₁ * q₂ := by
        dsimp [U_z]
        have hc : Nat.ceil ‖z‖ ≤ 2 := Nat.ceil_le.mpr (by push_cast; exact hz_norm2)
        nlinarith
      have hUz1 : 1 ≤ U_z := Nat.mul_pos hm_pos (by omega)
      have hLU_pos : 0 < 1 + Real.log (U_z : ℝ) := by
        linarith [Real.log_nonneg (Nat.one_le_cast.mpr hUz1)]
      have hLU_le : 1 + Real.log (U_z : ℝ) ≤ ℒ_Q := by
        dsimp [ℒ_Q]
        linarith [Real.log_le_log (Nat.cast_pos.mpr hUz1) (Nat.cast_le.mpr hUz_le)]
      have hz_strip : 1 - 1 / (1 + Real.log (U_z : ℝ)) ≤ z.re := by
        have h1 : R ≤ 1 / (1 + Real.log (U_z : ℝ)) := by
          dsimp [R]; exact one_div_le_one_div_of_le hLU_pos (by linarith)
        linarith [(abs_le.mp hz_re_diff).1]
      exact (norm_LFunction_le_log_of_nontriv hφ hz_half hz_strip).trans
        (mul_le_mul_of_nonneg_left hLU_le (by norm_num))
    have hL₁ := hL_bound_aux hχ₁ (Nat.le_mul_of_pos_right q₁ hq₂_pos)
    have hL₂ := hL_bound_aux hχ₂ (Nat.le_mul_of_pos_left q₂ hq₁_pos)
    have hL₃ := hL_bound_aux hprod_ne le_rfl
    dsimp [G, A, B]; rw [norm_mul, norm_mul, norm_mul]
    calc
      (‖riemannZeta₁ z‖ * ‖DirichletCharacter.LFunction χ₁ z‖) *
          (‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction ψ z‖)
          ≤ (14 * (15 * ℒ_Q)) * ((15 * ℒ_Q) * (15 * ℒ_Q)) :=
            mul_le_mul (mul_le_mul hzeta1 hL₁ (norm_nonneg _) (by norm_num))
              (mul_le_mul hL₂ hL₃ (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = 47250 * ℒ_Q ^ 3 := by ring
  have hrep := two_zeros_repulsion_on_ball hG_diff hR_pos (by positivity)
    hG_bound hρ₁_in hρ₂_in hG0₁ hdslope0
  have hs₀_lo : δ_L ≤ ‖G s₀‖ := by
    have hs₀_ne1 : s₀ ≠ 1 := by
      intro h1; have hre := congrArg Complex.re h1; simp [s₀] at hre; linarith
    have hz1_eq : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by
      have h := riemannZeta_eq_inv_sub_mul hs₀_ne1
      have hsub : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀_ne1
      calc
        riemannZeta₁ s₀ = (s₀ - 1) * ((s₀ - 1)⁻¹ * riemannZeta₁ s₀) := by field_simp [hsub]
        _ = (s₀ - 1) * riemannZeta s₀ := by rw [← h]
    have hmul : G s₀ = (s₀ - 1) *
        (riemannZeta s₀ * DirichletCharacter.LFunction χ₁ s₀ *
          DirichletCharacter.LFunction χ₂ s₀ * DirichletCharacter.LFunction ψ s₀) := by
      dsimp [G, A, B]; rw [hz1_eq]; ring
    rw [hmul, norm_mul]
    have hsub_s₀ : ‖s₀ - 1‖ = δ_L := by
      have : s₀ - 1 = (δ_L : ℂ) := by dsimp [s₀]; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hδL_pos.le]
    rw [hsub_s₀]
    exact le_mul_of_one_le_right hδL_pos.le
      (one_le_norm_riemannZeta_mul_three_LFunctions_of_quadratic h₁ h₂ hδL_pos)
  have hd₁ : ‖s₀ - (β₁ : ℂ)‖ ≤ 2 * δ_L := by rw [norm_sub_rev]; exact hdist₁
  have hd₂ : ‖s₀ - (β₂ : ℂ)‖ ≤ 2 * δ_L := by rw [norm_sub_rev]; exact hdist₂
  have hup :
      ‖s₀ - (β₁ : ℂ)‖ * ‖s₀ - (β₂ : ℂ)‖ * (8 * (47250 * ℒ_Q ^ 3) / R ^ 2) ≤
        6048000 * δ_L ^ 2 * ℒ_Q ^ 5 := by
    have hm : ‖s₀ - (β₁ : ℂ)‖ * ‖s₀ - (β₂ : ℂ)‖ ≤ (2 * δ_L) * (2 * δ_L) :=
      mul_le_mul hd₁ hd₂ (norm_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 8 * (47250 * ℒ_Q ^ 3) / R ^ 2)
    refine hm2.trans_eq ?_
    dsimp [R]; field_simp [hℒQ_pos.ne']; ring
  have hcomb : δ_L ≤ 6048000 * δ_L ^ 2 * ℒ_Q ^ 5 := hs₀_lo.trans (hrep.trans hup)
  have heval : 6048000 * δ_L ^ 2 * ℒ_Q ^ 5 = (6048000 / (10 ^ 9 : ℝ)) * δ_L := by
    dsimp [δ_L]; field_simp [(pow_pos hℒQ_pos 5).ne']
  rw [heval] at hcomb
  nlinarith

def legendreModFiveInt (x : ZMod 5) : ℤ :=
  if x ^ 2 = 0 then 0 else if x ^ 2 = 1 then 1 else -1

private lemma legendreModFiveInt_one : legendreModFiveInt 1 = 1 := by decide
private lemma legendreModFiveInt_zero : legendreModFiveInt 0 = 0 := by decide
private lemma legendreModFiveInt_two : legendreModFiveInt 2 = -1 := by decide
private lemma legendreModFiveInt_mul :
    ∀ x y : ZMod 5, legendreModFiveInt (x * y) = legendreModFiveInt x * legendreModFiveInt y := by
  decide
private lemma legendreModFiveInt_sq_of_ne_zero :
    ∀ x : ZMod 5, x ≠ 0 → legendreModFiveInt x * legendreModFiveInt x = 1 := by
  decide

/-- Concrete primitive real quadratic Dirichlet character modulo `5` (the Legendre symbol mod `5`),
used as the fallback witness in Page's theorem when no exceptional zero exists below `Q_*`. -/
def legendreCharModFive : DirichletCharacter ℂ 5 where
  toFun x := (legendreModFiveInt x : ℂ)
  map_one' := by rw [legendreModFiveInt_one]; simp
  map_mul' x y := by rw [legendreModFiveInt_mul]; push_cast; rfl
  map_nonunit' x hx := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hx0 : x = 0 := by
      by_contra hne
      exact hx (IsUnit.mk0 x hne)
    subst hx0; rw [legendreModFiveInt_zero]; simp

@[simp]
theorem legendreCharModFive_apply (x : ZMod 5) :
    legendreCharModFive x = (legendreModFiveInt x : ℂ) := rfl

theorem legendreCharModFive_isPrimitive_and_quadratic :
    legendreCharModFive ≠ 1 ∧
      legendreCharModFive.IsPrimitive ∧
      legendreCharModFive ^ 2 = 1 := by
  have h2_ne0 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hne : legendreCharModFive ≠ 1 := by
    intro h1
    have h2 : legendreCharModFive (2 : ZMod 5) = (1 : DirichletCharacter ℂ 5) (2 : ZMod 5) :=
      congrFun (congrArg DFunLike.coe h1) 2
    have hu2 : IsUnit (2 : ZMod 5) := IsUnit.mk0 _ h2_ne0
    rw [MulChar.one_apply hu2, legendreCharModFive_apply, legendreModFiveInt_two] at h2
    norm_num at h2
  have hprim : legendreCharModFive.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : legendreCharModFive.conductor ∣ 5 := legendreCharModFive.conductor_dvd_level
    rcases (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd) with hc1 | hc5
    · exfalso
      exact hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1)
    · exact hc5
  have hsq : legendreCharModFive ^ 2 = 1 := by
    ext x
    rw [MulChar.pow_apply' _ two_ne_zero, sq, MulChar.one_apply x.isUnit,
      legendreCharModFive_apply, ← Int.cast_mul,
      legendreModFiveInt_sq_of_ne_zero (x : ZMod 5) x.ne_zero]
    simp
  exact ⟨hne, hprim, hsq⟩

private lemma LFunction_primitiveCharacter_eq_zero_of_zero {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hz : DirichletCharacter.LFunction χ s = 0) :
    let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ.primitiveCharacter s = 0 := by
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim_ne : χ.primitiveCharacter ≠ 1 := by
    intro h1
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h1, map_one]
  have hcl := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inl hprim_ne) (s := s)
  rw [χ.changeLevel_primitiveCharacter] at hcl
  rw [hz] at hcl
  have hprod_ne : (∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hlt1 : ‖χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        Complex.neg_re]
      have h1 : ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤ 1 := by
        simpa using DirichletCharacter.norm_le_one χ.primitiveCharacter p
      have h2 : (p : ℝ) ^ (-s.re) < 1 := by
        rw [Real.rpow_neg hp_pos.le, inv_lt_one_iff₀]
        exact Or.inr (Real.one_lt_rpow (by exact_mod_cast hpr.two_le) hs)
      calc
        ‖χ.primitiveCharacter (p : ZMod χ.conductor)‖ * (p : ℝ) ^ (-s.re)
            ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le _)
        _ < 1 := by linarith
    intro hsub0
    have heq1 : χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℂ) ^ (-s) = 1 :=
      (sub_eq_zero.mp hsub0).symm
    rw [heq1, norm_one] at hlt1
    exact lt_irrefl _ hlt1
  exact (mul_eq_zero.mp hcl.symm).resolve_right hprod_ne

private lemma nonvanishing_and_logDeriv_of_full_strip
    {Q_star q : ℕ} [NeZero q] (hQs : 2 ≤ Q_star) (hq1 : 1 ≤ q) (hq_le_Qs : q ≤ Q_star)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hfull_zf : ∀ u : ℂ,
      1 - (1 / (10 ^ 22 : ℝ)) /
          (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |u.im| + 12) : ℕ) : ℝ)) ^ 11 ≤ u.re →
      DirichletCharacter.LFunction χ u ≠ 0)
    {s : ℂ}
    (hs_strip :
      1 - (1 / (4 * (10 ^ 22 : ℝ))) /
          (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |s.im| + 14) : ℕ) : ℝ)) ^ 11 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        (10 ^ 27 : ℝ) *
          (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |s.im| + 14) : ℕ) : ℝ)) ^ 12 := by
  -- Now prove both `LFunction χ s ≠ 0` and the Landau Borel–Carathéodory `L'/L` bound at `s`.
  set V : ℕ := Q_star ^ 2 * (Nat.ceil |s.im| + 14)
  set ℒ : ℝ := 1 + Real.log (V : ℝ)
  have hQ2_pos : 0 < Q_star ^ 2 := by nlinarith
  have hV1 : 1 ≤ V := Nat.mul_pos hQ2_pos (by omega : 0 < Nat.ceil |s.im| + 14)
  have hℒ_ge1 : 1 ≤ ℒ := by dsimp [ℒ]; linarith [Real.log_nonneg (Nat.one_le_cast.mpr hV1)]
  have hℒ_pos : 0 < ℒ := lt_of_lt_of_le zero_lt_one hℒ_ge1
  have hℒ11_ge1 : 1 ≤ ℒ ^ 11 := one_le_pow₀ hℒ_ge1
  have hℒ12_ge1 : 1 ≤ ℒ ^ 12 := one_le_pow₀ hℒ_ge1
  set δ : ℝ := (1 / (10 ^ 22 : ℝ)) / ℒ ^ 11
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_tiny : δ ≤ 1 / (10 ^ 22 : ℝ) := div_le_self (by norm_num) hℒ11_ge1
  have hs_nz : DirichletCharacter.LFunction χ s ≠ 0 := by
    refine hfull_zf s ?_
    set Vs12 : ℕ := Q_star ^ 2 * (Nat.ceil |s.im| + 12)
    have hVs12_pos : 1 ≤ Vs12 := Nat.mul_pos hQ2_pos (by omega : 0 < Nat.ceil |s.im| + 12)
    have hVs12_le : Vs12 ≤ V := Nat.mul_le_mul_left (Q_star ^ 2) (by omega)
    set L_s : ℝ := 1 + Real.log (Vs12 : ℝ)
    have hLs_pos : 0 < L_s := by
      dsimp [L_s]
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr hVs12_pos)]
    have hLs_le : L_s ≤ ℒ := by
      dsimp [L_s, ℒ]
      linarith [Real.log_le_log (Nat.cast_pos.mpr hVs12_pos) (Nat.cast_le.mpr hVs12_le)]
    have h1 : (1 / (4 * (10 ^ 22 : ℝ))) / ℒ ^ 11 ≤ (1 / (10 ^ 22 : ℝ)) / L_s ^ 11 := by
      rw [div_le_div_iff₀ (pow_pos hℒ_pos 11) (pow_pos hLs_pos 11)]
      have hp := pow_le_pow_left₀ hLs_pos.le hLs_le 11
      linarith
    change 1 - (1 / (4 * (10 ^ 22 : ℝ))) / ℒ ^ 11 ≤ s.re at hs_strip
    linarith
  refine ⟨hs_nz, ?_⟩
  by_cases hs_gt_s₀ : 1 + (1 / 4 : ℝ) * δ < s.re
  · have hs_gt1 : 1 < s.re := by linarith
    have h1 := norm_logDeriv_LFunction_le_of_one_lt_re χ hs_gt1
    have hdiv : 1 / (s.re - 1) ≤ 4 * (10 ^ 22 : ℝ) * ℒ ^ 11 := by
      have h2 : 1 / (s.re - 1) ≤ 1 / ((1 / 4 : ℝ) * δ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 1 / ((1 / 4 : ℝ) * δ) = 4 * (10 ^ 22 : ℝ) * ℒ ^ 11 := by
        dsimp [δ]; field_simp [(pow_pos hℒ_pos 11).ne']
      exact h2.trans_eq h3
    have hℒ11_le12 : ℒ ^ 11 ≤ ℒ ^ 12 := pow_le_pow_right₀ hℒ_ge1 (by decide)
    nlinarith
  push Not at hs_gt_s₀
  set R : ℝ := (3 / 4 : ℝ) * δ
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set s₀ : ℂ := ((1 + (1 / 4 : ℝ) * δ : ℝ) : ℂ) + Complex.I * (s.im : ℂ)
  have hs₀_re : s₀.re = 1 + (1 / 4 : ℝ) * δ := by simp [s₀]
  have hs₀_im : s₀.im = s.im := by simp [s₀]
  have hs_mem : s ∈ closedBall s₀ ((3 / 4 : ℝ) * R) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : s - s₀ = ((s.re - (1 + (1 / 4 : ℝ) * δ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith : s.re - (1 + (1 / 4 : ℝ) * δ) ≤ 0)]
    have hs_strip' : 1 - (1 / 4 : ℝ) * δ ≤ s.re := by
      have heq_δ : (1 / 4 : ℝ) * δ = (1 / (4 * (10 ^ 22 : ℝ))) / ℒ ^ 11 := by dsimp [δ]; ring
      rw [heq_δ]; exact hs_strip
    dsimp [R]; linarith
  have hnz_ball : ∀ u ∈ ball s₀ R, DirichletCharacter.LFunction χ u ≠ 0 := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    have hu_re_diff : |u.re - s₀.re| < R :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - s₀)) hu
    have hu_im_diff : |u.im - s.im| < R :=
      lt_of_le_of_lt (by simpa [hs₀_im] using Complex.abs_im_le_norm (u - s₀)) hu
    have hu_ceil : Nat.ceil |u.im| + 12 ≤ Nat.ceil |s.im| + 14 := by
      have hc : Nat.ceil |u.im| ≤ Nat.ceil |s.im| + 1 :=
        Nat.ceil_le.mpr (by
          have htri := abs_add_le s.im (u.im - s.im)
          simp only [add_sub_cancel] at htri
          dsimp [R] at hu_im_diff; push_cast; linarith [Nat.le_ceil |s.im|])
      omega
    set Vu12 : ℕ := Q_star ^ 2 * (Nat.ceil |u.im| + 12)
    have hVu12_pos : 1 ≤ Vu12 := Nat.mul_pos hQ2_pos (by omega : 0 < Nat.ceil |u.im| + 12)
    have hVu12_le : Vu12 ≤ V := Nat.mul_le_mul_left (Q_star ^ 2) hu_ceil
    set L_u : ℝ := 1 + Real.log (Vu12 : ℝ)
    have hLu_pos : 0 < L_u := by
      dsimp [L_u]
      linarith [Real.log_nonneg (Nat.one_le_cast.mpr hVu12_pos)]
    have hLu_le : L_u ≤ ℒ := by
      dsimp [L_u, ℒ]
      linarith [Real.log_le_log (Nat.cast_pos.mpr hVu12_pos) (Nat.cast_le.mpr hVu12_le)]
    have hu_strip : 1 - (1 / (10 ^ 22 : ℝ)) / L_u ^ 11 ≤ u.re := by
      have h1 : δ ≤ (1 / (10 ^ 22 : ℝ)) / L_u ^ 11 := by
        dsimp [δ]
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hLu_pos 11)
          (pow_le_pow_left₀ hLu_pos.le hLu_le 11)
      have hre_lo := (abs_lt.mp hu_re_diff).1
      rw [hs₀_re] at hre_lo; dsimp [R] at hre_lo; linarith
    exact hfull_zf u hu_strip
  have hs₀_inv : ‖(DirichletCharacter.LFunction χ s₀)⁻¹‖ ≤ 5 * (10 ^ 22 : ℝ) * ℒ ^ 11 := by
    have hs₀_gt1 : 1 < s₀.re := by rw [hs₀_re]; linarith
    have h1 := norm_inv_LFunction_le_of_one_lt_re χ hs₀_gt1
    have hsub : s₀.re - 1 = (1 / 4 : ℝ) * δ := by rw [hs₀_re]; ring
    rw [hsub] at h1
    have hdiv : 1 / ((1 / 4 : ℝ) * δ) = 4 * (10 ^ 22 : ℝ) * ℒ ^ 11 := by
      dsimp [δ]; field_simp [(pow_pos hℒ_pos 11).ne']
    rw [hdiv] at h1; nlinarith
  set M : ℝ := 85 + 12 * Real.log ℒ
  have hM_pos : 0 < M := by dsimp [M]; linarith [Real.log_nonneg hℒ_ge1]
  have hgrowth : ∀ u ∈ ball s₀ R,
      ‖DirichletCharacter.LFunction χ u / DirichletCharacter.LFunction χ s₀‖ ≤ Real.exp M := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu
    have hu_re_diff : |u.re - s₀.re| < R :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (u - s₀)) hu
    have hu_im_diff : |u.im - s.im| < R :=
      lt_of_le_of_lt (by simpa [hs₀_im] using Complex.abs_im_le_norm (u - s₀)) hu
    have hu_half : (1 / 2 : ℝ) ≤ u.re := by
      have h1 := (abs_lt.mp hu_re_diff).1; rw [hs₀_re] at h1; dsimp [R] at h1; linarith
    have hu_norm : ‖u‖ ≤ |s.im| + 3 := by
      have h1 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      have h2 : |u.re| ≤ 2 := abs_le.mpr
        ⟨by have := (abs_lt.mp hu_re_diff).1; rw [hs₀_re] at this; dsimp [R] at this; linarith,
         by have := (abs_lt.mp hu_re_diff).2; rw [hs₀_re] at this; dsimp [R] at this; linarith⟩
      have h3 : |u.im| ≤ |s.im| + 1 := by
        have htri := abs_add_le s.im (u.im - s.im)
        simp only [add_sub_cancel] at htri; dsimp [R] at hu_im_diff; linarith
      linarith
    set U_u : ℕ := q * (Nat.ceil ‖u‖ + 4)
    have hUu_le : U_u ≤ V := by
      dsimp [U_u, V]
      have hc : Nat.ceil ‖u‖ + 4 ≤ Nat.ceil |s.im| + 14 := by
        have h1 : Nat.ceil ‖u‖ ≤ Nat.ceil |s.im| + 3 :=
          Nat.ceil_le.mpr (by push_cast; linarith [Nat.le_ceil |s.im|])
        omega
      refine Nat.mul_le_mul (hq_le_Qs.trans ?_) hc
      simpa [sq] using Nat.le_mul_of_pos_right Q_star (by omega : 0 < Q_star)
    have hUu1 : 1 ≤ U_u := Nat.mul_pos hq1 (by omega)
    have hLU_ge1 : 1 ≤ 1 + Real.log (U_u : ℝ) :=
      by linarith [Real.log_nonneg (Nat.one_le_cast.mpr hUu1)]
    have hLU_le : 1 + Real.log (U_u : ℝ) ≤ ℒ := by
      dsimp [ℒ]; linarith [Real.log_le_log (Nat.cast_pos.mpr hUu1) (Nat.cast_le.mpr hUu_le)]
    have hu_strip_U : 1 - 1 / (1 + Real.log (U_u : ℝ)) ≤ u.re := by
      have h1 : (1 / 2 : ℝ) * δ ≤ 1 / (1 + Real.log (U_u : ℝ)) := by
        have hle11 : 1 + Real.log (U_u : ℝ) ≤ ℒ ^ 11 :=
          hLU_le.trans (by nth_rw 1 [← pow_one ℒ]; exact pow_le_pow_right₀ hℒ_ge1 (by decide))
        dsimp [δ]
        rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hℒ_pos 11) (lt_of_lt_of_le zero_lt_one hLU_ge1)]
        nlinarith
      have hre_lo := (abs_lt.mp hu_re_diff).1
      rw [hs₀_re] at hre_lo; dsimp [R] at hre_lo; linarith
    have hLu_bound : ‖DirichletCharacter.LFunction χ u‖ ≤ 15 * ℒ :=
      (norm_LFunction_le_log_of_nontriv hχ hu_half hu_strip_U).trans
        (mul_le_mul_of_nonneg_left hLU_le (by norm_num))
    have hexp_M : 75 * (10 ^ 22 : ℝ) * ℒ ^ 12 ≤ Real.exp M := by
      dsimp [M]
      rw [Real.exp_add, show (12 : ℝ) * Real.log ℒ = ((12 : ℕ) : ℝ) * Real.log ℒ by norm_num,
        Real.exp_nat_mul, Real.exp_log hℒ_pos]
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp85 : (2 : ℝ) ^ 85 ≤ Real.exp 85 := by
        rw [show (85 : ℝ) = ((85 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) hexp1 85
      have hnum : (75 * (10 ^ 22 : ℝ)) ≤ (2 : ℝ) ^ 85 := by norm_num
      exact mul_le_mul_of_nonneg_right (hnum.trans hexp85) (pow_nonneg hℒ_pos.le 12)
    rw [div_eq_mul_inv, norm_mul]
    calc
      ‖DirichletCharacter.LFunction χ u‖ * ‖(DirichletCharacter.LFunction χ s₀)⁻¹‖
          ≤ (15 * ℒ) * (5 * (10 ^ 22 : ℝ) * ℒ ^ 11) :=
            mul_le_mul hLu_bound hs₀_inv (norm_nonneg _) (by positivity)
      _ = 75 * (10 ^ 22 : ℝ) * ℒ ^ 12 := by
            rw [show (15 * ℒ) * (5 * (10 ^ 22 : ℝ) * ℒ ^ 11) =
              75 * (10 ^ 22 : ℝ) * (ℒ ^ 11 * ℒ) by ring, ← pow_succ]
      _ ≤ Real.exp M := hexp_M
  obtain ⟨_, hlogD⟩ := landau_logDeriv_and_inv_bound_on_ball hR_pos hM_pos
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hnz_ball hgrowth s hs_mem
  have hM_le : M ≤ 97 * ℒ := by
    dsimp [M]; linarith [Real.log_le_sub_one_of_pos hℒ_pos]
  have h1 : 112 * M / R ≤ 112 * (97 * ℒ) / R :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hR_pos.le
  have h2 : 112 * (97 * ℒ) / R = ((112 * 97 * 4 / 3 : ℝ) * (10 ^ 22 : ℝ)) * ℒ ^ 12 := by
    dsimp [R, δ]; field_simp [(pow_pos hℒ_pos 11).ne']
  have h3 : ((112 * 97 * 4 / 3 : ℝ) * (10 ^ 22 : ℝ)) ≤ (10 ^ 27 : ℝ) := by norm_num
  exact hlogD.trans (h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right h3 (pow_nonneg hℒ_pos.le 12))))

/-- **Page's Theorem & Uniform Full-Height Non-Exceptional `L'/L` Strip Bound Across `1 ≤ q ≤ Q_*`**:
for **every** `Q_star ≥ 2`, there exist a conductor `r ≥ 5` (`NeZero r`) and a primitive real
quadratic character `χ_exc : DirichletCharacter ℂ r` (`χ_exc.IsPrimitive`, `χ_exc ^ 2 = 1`) such
that for **every** `q ∈ Icc 1 Q_star` (`[NeZero q]`), **every** nontrivial non-exceptional
character `χ : DirichletCharacter ℂ q` (`χ ≠ 1`,
`χ ≠ if hdvd : r ∣ q then changeLevel hdvd χ_exc else 1`), and **every** `s : ℂ` (at **all**
heights `s.im ∈ ℝ`, including `s.im = 0`) satisfying
`1 - (1 / (4 * 10^22)) / (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |s.im| + 14) : ℕ) : ℝ)) ^ 11 ≤ s.re`,
we have both `DirichletCharacter.LFunction χ s ≠ 0` and
`‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
  10 ^ 27 * (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |s.im| + 14) : ℕ) : ℝ)) ^ 12`. -/
theorem exists_exceptionalCharacter_uniform_logDeriv_strip (Q_star : ℕ) (hQs : 2 ≤ Q_star) :
    ∃ (r : ℕ) (_ : NeZero r) (χ_exc : DirichletCharacter ℂ r),
      5 ≤ r ∧ χ_exc.IsPrimitive ∧ χ_exc ^ 2 = 1 ∧
      ∀ (q : ℕ) [NeZero q], q ∈ Icc 1 Q_star →
        ∀ (χ : DirichletCharacter ℂ q),
          χ ≠ 1 →
          χ ≠ (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1) →
          ∀ (s : ℂ),
            1 - (1 / (4 * (10 ^ 22 : ℝ))) /
                (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |s.im| + 14) : ℕ) : ℝ)) ^ 11 ≤ s.re →
            DirichletCharacter.LFunction χ s ≠ 0 ∧
              ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
                (10 ^ 27 : ℝ) *
                  (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |s.im| + 14) : ℕ) : ℝ)) ^ 12 := by
  -- Page's real-zero threshold `δ_P` for moduli `q ≤ Q_star`.
  let δ_P : ℝ := (1 / (10 ^ 9 : ℝ)) / (1 + Real.log ((12 * Q_star ^ 2 : ℕ) : ℝ)) ^ 5
  have h12Qs : 12 ≤ 12 * Q_star ^ 2 := by nlinarith
  have hLQ_ge2 : 2 ≤ 1 + Real.log ((12 * Q_star ^ 2 : ℕ) : ℝ) := by
    have he : Real.exp 1 ≤ ((12 * Q_star ^ 2 : ℕ) : ℝ) := by
      have h12 : (12 : ℝ) ≤ ((12 * Q_star ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h12Qs
      linarith [Real.exp_one_lt_d9]
    have hl := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at hl; linarith
  have hδP_pos : 0 < δ_P := by dsimp [δ_P]; positivity
  have hδP_lt_half : δ_P < 1 / 2 := by
    dsimp [δ_P]
    have h1 : 1 ≤ (1 + Real.log ((12 * Q_star ^ 2 : ℕ) : ℝ)) ^ 5 := one_le_pow₀ (by linarith)
    exact lt_of_le_of_lt (div_le_self (by norm_num) h1) (by norm_num)
  -- Either some quadratic character mod `q₀ ≤ Q_star` has a real zero in `[1 - δ_P, 1)` or none does.
  have hex_or_none :
      (∃ (q₀ : ℕ) (_ : NeZero q₀) (χ₀ : DirichletCharacter ℂ q₀) (β₀ : ℝ),
        q₀ ∈ Icc 1 Q_star ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧ 1 - δ_P ≤ β₀ ∧
        DirichletCharacter.LFunction χ₀ (β₀ : ℂ) = 0) ∨
      (∀ (q₀ : ℕ) [NeZero q₀], q₀ ∈ Icc 1 Q_star →
        ∀ (χ₀ : DirichletCharacter ℂ q₀), χ₀ ≠ 1 → χ₀ ^ 2 = 1 →
          ∀ (β₀ : ℝ), 1 - δ_P ≤ β₀ → DirichletCharacter.LFunction χ₀ (β₀ : ℂ) ≠ 0) := by
    by_cases h : ∃ (q₀ : ℕ) (_ : NeZero q₀) (χ₀ : DirichletCharacter ℂ q₀) (β₀ : ℝ),
        q₀ ∈ Icc 1 Q_star ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧ 1 - δ_P ≤ β₀ ∧
        DirichletCharacter.LFunction χ₀ (β₀ : ℂ) = 0
    · exact Or.inl h
    · refine Or.inr fun q₀ _ hq₀ χ₀ hχ₀ hsq₀ β₀ hβ₀ hz => h ⟨q₀, inferInstance, χ₀, β₀, hq₀, hχ₀, hsq₀, hβ₀, hz⟩
  -- Unify both cases into a witness `(r, χ_exc)` for which no non-exceptional quadratic character has a real zero in `[1 - δ_P, 1)`.
  have hwitness :
      ∃ (r : ℕ) (_ : NeZero r) (χ_exc : DirichletCharacter ℂ r),
        5 ≤ r ∧ χ_exc.IsPrimitive ∧ χ_exc ^ 2 = 1 ∧
        ∀ (q : ℕ) [NeZero q], q ∈ Icc 1 Q_star →
          ∀ (χ : DirichletCharacter ℂ q),
            χ ≠ 1 →
            χ ≠ (if hdvd : r ∣ q then DirichletCharacter.changeLevel hdvd χ_exc else 1) →
            χ ^ 2 = 1 →
            ∀ (β : ℝ), 1 - δ_P ≤ β → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
    rcases hex_or_none with ⟨q₀, hnz₀, χ₀, β₀, hq₀, hχ₀, hsq₀, hβ₀, hz₀⟩ | hnone
    · let _ : NeZero q₀ := hnz₀
      let r : ℕ := χ₀.conductor
      let _ : NeZero r := ⟨χ₀.conductor_ne_zero⟩
      let χ_exc : DirichletCharacter ℂ r := χ₀.primitiveCharacter
      have hprim : χ_exc.IsPrimitive := χ₀.primitiveCharacter_isPrimitive
      have hχexc_ne1 : χ_exc ≠ 1 := by
        intro h1; apply hχ₀
        have h1' : χ₀.primitiveCharacter = 1 := h1
        rw [← χ₀.changeLevel_primitiveCharacter, h1', map_one]
      have hsq_exc : χ_exc ^ 2 = 1 :=
        DirichletCharacter.changeLevel_injective χ₀.conductor_dvd_level
          (by rw [map_pow, χ₀.changeLevel_primitiveCharacter, hsq₀, map_one])
      have hβ₀_pos : 0 < β₀ := by linarith
      have hz_exc : DirichletCharacter.LFunction χ_exc (β₀ : ℂ) = 0 :=
        LFunction_primitiveCharacter_eq_zero_of_zero hχ₀ (by simpa using hβ₀_pos) hz₀
      have hr5 : 5 ≤ r := five_le_modulus_of_LFunction_real_zero hχexc_ne1 hβ₀_pos hz_exc
      refine ⟨r, inferInstance, χ_exc, hr5, hprim, hsq_exc, ?_⟩
      intro q _ hq χ hχ hne_exc hsq β hβ hz_β
      -- Show `changeLevel χ₀ * changeLevel χ ≠ 1` mod `q₀ * q`.
      let _ : NeZero (q₀ * q) := ⟨Nat.mul_ne_zero (NeZero.ne q₀) (NeZero.ne q)⟩
      have hprod_ne :
          (DirichletCharacter.changeLevel (Nat.dvd_mul_right q₀ q) χ₀) *
            (DirichletCharacter.changeLevel (Nat.dvd_mul_left q q₀) χ) ≠ 1 := by
        intro hprod1
        have heq_lifts :
            DirichletCharacter.changeLevel (Nat.dvd_mul_right q₀ q) χ₀ =
              DirichletCharacter.changeLevel (Nat.dvd_mul_left q q₀) χ := by
          have hm : ((DirichletCharacter.changeLevel (Nat.dvd_mul_right q₀ q) χ₀) *
              (DirichletCharacter.changeLevel (Nat.dvd_mul_left q q₀) χ)) *
              (DirichletCharacter.changeLevel (Nat.dvd_mul_left q q₀) χ) =
              1 * (DirichletCharacter.changeLevel (Nat.dvd_mul_left q q₀) χ) :=
            congrArg (· * DirichletCharacter.changeLevel (Nat.dvd_mul_left q q₀) χ) hprod1
          rw [one_mul, mul_assoc, ← map_mul,
            show χ * χ = χ ^ 2 from (sq χ).symm, hsq, map_one, mul_one] at hm
          exact hm
        have hcond_eq : r = χ.conductor := by
          have hc1 := χ₀.conductor_changeLevel (Nat.dvd_mul_right q₀ q)
          have hc2 := χ.conductor_changeLevel (Nat.dvd_mul_left q q₀)
          dsimp [r]; rw [← hc1, heq_lifts, hc2]
        have hdvd_rq : r ∣ q := hcond_eq ▸ χ.conductor_dvd_level
        apply hne_exc
        simp only [hdvd_rq, ↓reduceDIte]
        apply DirichletCharacter.changeLevel_injective (Nat.dvd_mul_left q q₀)
        rw [← heq_lifts]
        have htr₁ : DirichletCharacter.changeLevel (Nat.dvd_mul_left q q₀)
            (DirichletCharacter.changeLevel hdvd_rq χ_exc) =
            DirichletCharacter.changeLevel (dvd_trans hdvd_rq (Nat.dvd_mul_left q q₀))
              χ₀.primitiveCharacter := by
          dsimp [χ_exc]; rw [← DirichletCharacter.changeLevel_trans]
        have htr₂ : DirichletCharacter.changeLevel (Nat.dvd_mul_right q₀ q) χ₀ =
            DirichletCharacter.changeLevel (dvd_trans χ₀.conductor_dvd_level (Nat.dvd_mul_right q₀ q))
              χ₀.primitiveCharacter := by
          conv_lhs => rw [← χ₀.changeLevel_primitiveCharacter]
          rw [← DirichletCharacter.changeLevel_trans]
        rw [htr₁, htr₂]
      -- Monotonicity of `1 - (1 / 10^9) / (1 + log(12 q₀ q))^5 ≤ 1 - δ_P`.
      have h12qq : 12 * q₀ * q ≤ 12 * Q_star ^ 2 := by
        rcases mem_Icc.mp hq₀ with ⟨_, hq₀_hi⟩
        rcases mem_Icc.mp hq with ⟨_, hq_hi⟩
        nlinarith
      have hLqq_pos : 0 < 1 + Real.log ((12 * q₀ * q : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((12 * q₀ * q : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne q₀)))
            (Nat.pos_of_ne_zero (NeZero.ne q)))
        linarith [Real.log_nonneg h1]
      have hLqq_le : 1 + Real.log ((12 * q₀ * q : ℕ) : ℝ) ≤
          1 + Real.log ((12 * Q_star ^ 2 : ℕ) : ℝ) := by
        have hp : (0 : ℝ) < ((12 * q₀ * q : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne q₀)))
            (Nat.pos_of_ne_zero (NeZero.ne q)))
        linarith [Real.log_le_log hp (Nat.cast_le.mpr h12qq)]
      have hδ_ge : δ_P ≤ (1 / (10 ^ 9 : ℝ)) / (1 + Real.log ((12 * q₀ * q : ℕ) : ℝ)) ^ 5 := by
        dsimp [δ_P]
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hLqq_pos 5)
          (pow_le_pow_left₀ hLqq_pos.le hLqq_le 5)
      exact landau_two_quadratic_real_zero_repulsion hχ₀ hχ hsq₀ hsq hprod_ne
        (by linarith) (by linarith) hz₀ hz_β
    · obtain ⟨_, hprim5, hsq5⟩ := legendreCharModFive_isPrimitive_and_quadratic
      exact ⟨5, inferInstance, legendreCharModFive, le_rfl, hprim5, hsq5,
        fun q _ hq χ hχ _ hsq β hβ => hnone q hq χ hχ hsq β hβ⟩
  rcases hwitness with ⟨r, hnz_r, χ_exc, hr5, hprim_exc, hsq_exc, hno_real_zero⟩
  let _ : NeZero r := hnz_r
  refine ⟨r, inferInstance, χ_exc, hr5, hprim_exc, hsq_exc, ?_⟩
  intro q _ hq χ hχ hne_exc s hs_strip
  rcases mem_Icc.mp hq with ⟨hq1, hq_le_Qs⟩
  -- Helper: zero-freeness of `LFunction χ` across the full `1 / 10^22` strip at all heights `u.im ∈ ℝ`.
  have hfull_zf : ∀ u : ℂ,
      1 - (1 / (10 ^ 22 : ℝ)) /
          (1 + Real.log ((Q_star ^ 2 * (Nat.ceil |u.im| + 12) : ℕ) : ℝ)) ^ 11 ≤ u.re →
      DirichletCharacter.LFunction χ u ≠ 0 := by
    intro u hu_strip
    have hqu_le : q * (Nat.ceil |u.im| + 12) ≤ Q_star ^ 2 * (Nat.ceil |u.im| + 12) := by
      refine Nat.mul_le_mul_right _ (hq_le_Qs.trans ?_)
      simpa [sq] using Nat.le_mul_of_pos_right Q_star (by omega : 0 < Q_star)
    have hq8_le : q * (Nat.ceil |u.im| + 8) ≤ Q_star ^ 2 * (Nat.ceil |u.im| + 12) := by
      have h1 : q * (Nat.ceil |u.im| + 8) ≤ q * (Nat.ceil |u.im| + 12) :=
        Nat.mul_le_mul_left q (by omega)
      exact h1.trans hqu_le
    set ℒ_U : ℝ := 1 + Real.log ((Q_star ^ 2 * (Nat.ceil |u.im| + 12) : ℕ) : ℝ)
    have hℒU_ge1 : 1 ≤ ℒ_U := by
      dsimp [ℒ_U]
      have h1 : (1 : ℝ) ≤ ((Q_star ^ 2 * (Nat.ceil |u.im| + 12) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.mul_pos (Nat.pow_pos (by omega : 0 < Q_star)) (Nat.succ_pos _))
      linarith [Real.log_nonneg h1]
    have hℒU_pos : 0 < ℒ_U := lt_of_lt_of_le zero_lt_one hℒU_ge1
    by_cases hsq : χ ^ 2 = 1
    · by_cases hu_im0 : u.im = 0
      · -- Real point `u = (u.re : ℂ)`: covered by `hno_real_zero` since `(1 / 10^22) / ℒ_U^11 ≤ δ_P`.
        have hu_eq : u = (u.re : ℂ) := by apply Complex.ext <;> simp [hu_im0]
        rw [hu_eq]
        have h12_eq : Nat.ceil |u.im| + 12 = 12 := by simp [hu_im0]
        have hδ_le_P : (1 / (10 ^ 22 : ℝ)) / ℒ_U ^ 11 ≤ δ_P := by
          dsimp [ℒ_U, δ_P]; rw [h12_eq, Nat.mul_comm (Q_star ^ 2) 12]
          set L₀ := 1 + Real.log ((12 * Q_star ^ 2 : ℕ) : ℝ)
          have hL₀_pos : 0 < L₀ := by linarith
          rw [div_le_div_iff₀ (pow_pos hL₀_pos 11) (pow_pos hL₀_pos 5)]
          have hp : L₀ ^ 5 ≤ L₀ ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
          exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
        exact hno_real_zero q hq χ hχ hne_exc hsq u.re (by linarith)
      · -- Non-real `u.im ≠ 0`: covered by `LFunction_ne_zero_of_polylog_strip_quadratic_nonreal`.
        set L_q : ℝ := 1 + Real.log ((q * (Nat.ceil |u.im| + 12) : ℕ) : ℝ)
        have hLq_pos : 0 < L_q := by
          dsimp [L_q]
          have h1 : (1 : ℝ) ≤ ((q * (Nat.ceil |u.im| + 12) : ℕ) : ℝ) :=
            Nat.one_le_cast.mpr (Nat.mul_pos hq1 (by omega))
          linarith [Real.log_nonneg h1]
        have hLq_le : L_q ≤ ℒ_U := by
          dsimp [L_q, ℒ_U]
          linarith [Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hq1 (by omega)))
            (Nat.cast_le.mpr hqu_le)]
        have hstrip_q : 1 - (1 / (10 ^ 22 : ℝ)) / L_q ^ 11 ≤ u.re := by
          have h1 : (1 / (10 ^ 22 : ℝ)) / ℒ_U ^ 11 ≤ (1 / (10 ^ 22 : ℝ)) / L_q ^ 11 :=
            div_le_div_of_nonneg_left (by norm_num) (pow_pos hLq_pos 11)
              (pow_le_pow_left₀ hLq_pos.le hLq_le 11)
          linarith
        exact LFunction_ne_zero_of_polylog_strip_quadratic_nonreal hχ hsq hu_im0 hstrip_q
    · -- Non-quadratic `χ ^ 2 ≠ 1`: covered by `LFunction_ne_zero_of_polylog_strip_nonquadratic`.
      set L_8 : ℝ := 1 + Real.log ((q * (Nat.ceil |u.im| + 8) : ℕ) : ℝ)
      have hL8_ge1 : 1 ≤ L_8 := by
        dsimp [L_8]
        have h1 : (1 : ℝ) ≤ ((q * (Nat.ceil |u.im| + 8) : ℕ) : ℝ) :=
          Nat.one_le_cast.mpr (Nat.mul_pos hq1 (by omega))
        linarith [Real.log_nonneg h1]
      have hL8_pos : 0 < L_8 := lt_of_lt_of_le zero_lt_one hL8_ge1
      have hL8_le : L_8 ≤ ℒ_U := by
        dsimp [L_8, ℒ_U]
        linarith [Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hq1 (by omega)))
          (Nat.cast_le.mpr hq8_le)]
      have hstrip_8 : 1 - (1 / (10 ^ 12 : ℝ)) / L_8 ^ 9 ≤ u.re := by
        have h1 : (1 / (10 ^ 22 : ℝ)) / ℒ_U ^ 11 ≤ (1 / (10 ^ 12 : ℝ)) / L_8 ^ 9 := by
          rw [div_le_div_iff₀ (pow_pos hℒU_pos 11) (pow_pos hL8_pos 9)]
          have hp : L_8 ^ 9 ≤ ℒ_U ^ 11 :=
            (pow_le_pow_left₀ hL8_pos.le hL8_le 9).trans
              (pow_le_pow_right₀ hℒU_ge1 (by decide))
          exact mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
        linarith
      exact LFunction_ne_zero_of_polylog_strip_nonquadratic hsq hstrip_8
  exact nonvanishing_and_logDeriv_of_full_strip hQs hq1 hq_le_Qs hχ hfull_zf hs_strip

end TruthMines.GoldbachConjecture

end
