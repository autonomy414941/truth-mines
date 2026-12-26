module

public import TruthMines.Results.Depolarizing.Short

@[expose] public section

/-!
# Long products

On translating the real segment upwards by `10s`, every factor of the
wave has modulus at most `1 - 4s²`. The two side integrals are negligible
relative to the full product, even at the largest block length.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

variable {ι : Type*} {m : ℕ} {s : ℝ} {a : ι → ℝ} {A : Finset ι}

private theorem wave_bound {z : ℂ} {r : ℝ}
    (hh : ∀ i ∈ A, ‖1+(a i:ℂ)*Complex.I*z‖ ≤ r) :
    ‖wave A a z‖ ≤ r ^ A.card := by
  rw [wave, norm_prod]
  simpa only [Finset.prod_const] using Finset.prod_le_prod₀ (s := A)
    (f := fun i => ‖1+(a i:ℂ)*Complex.I*z‖) (g := fun _ => r)
    (fun _ _ => norm_nonneg _) hh

private theorem factor_bound (h : Scale m s) {x b : ℝ} (hx : |x| ≤ 1) (hb : s ≤ b)
    (hb' : b ≤ 4*s) :
    ‖1 + (b:ℂ) * Complex.I * ((x:ℂ) + ((10*s:ℝ):ℂ) * Complex.I)‖ ≤ 1 - 4*s^2 := by
  let z : ℂ := 1 + (b:ℂ) * Complex.I * ((x:ℂ) + ((10*s:ℝ):ℂ) * Complex.I)
  have he : ‖z‖^2 = (1-10*b*s)^2 + (b*x)^2 := by
    simp only [z, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hp := h.pos
  have hs := h.small
  have h1 : (b*x)^2 ≤ b^2 := by
    rw [mul_pow]
    nlinarith [mul_nonneg (sq_nonneg b) (show 0 ≤ 1-x^2 by
      nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2])]
  have h2 : (10*b*s)^2 ≤ b*s := by
    nlinarith [mul_nonneg (show 0 ≤ b*s by nlinarith) (show 0 ≤ 1-100*b*s by nlinarith)]
  change ‖z‖ ≤ _
  have hh : ‖z‖^2 ≤ 1 - 8*s^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hb' (show 0 ≤ b by linarith)]
  nlinarith [norm_nonneg z, sq_nonneg (s^2), show 0 ≤ 1-4*s^2 by nlinarith]

private theorem weighted_side (h : Scale m s) (ha : ∀ i ∈ A, s ≤ a i ∧ a i ≤ 4*s)
    (hn : A.card ≤ 2^m) {x y : ℝ} (hx : |x| = 1) (hy : |y| ≤ 10*s) :
    ‖taper m (x+y*Complex.I) * wave A a (x+y*Complex.I)‖ ≤
      1/10000 * (1-4*s^2)^A.card := by
  have hw : ‖wave A a (x+y*Complex.I)‖ ≤ 2^A.card := by
    apply wave_bound
    intro i hi
    have hu := ha i hi
    have hp := h.pos
    have hs := h.small
    apply (norm_add_le ..).trans
    rw [norm_one, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ a i)]
    have hb := norm_add_le (x:ℂ) (y*Complex.I)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, hx] at hb
    nlinarith
  have hm : 100 ≤ 2^m := h.large.trans (Nat.lt_two_pow_self (n := m)).le
  have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hm
  have hr : (3:ℝ)/4 ≤ 1-4*s^2 := by nlinarith [h.pos,h.small]
  rw [norm_mul]
  calc
    _ ≤ (1/4:ℝ)^(2^m:ℕ) * 2^(2^m:ℕ) := by
      exact mul_le_mul (taper_side h hx hy)
        (hw.trans (pow_le_pow_right₀ (by norm_num) hn)) (norm_nonneg _) (by positivity)
    _ = (2/3:ℝ)^(2^m:ℕ) * (3/4:ℝ)^(2^m:ℕ) := by rw [← mul_pow, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_mul (ht.trans (by norm_num))
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans
        (pow_le_pow_left₀ (by norm_num) hr _)) (by positivity) (by norm_num)

private theorem side_integral (h : Scale m s) (ha : ∀ i ∈ A, s ≤ a i ∧ a i ≤ 4*s)
    (hn : A.card ≤ 2^m) {x : ℝ} (hx : |x| = 1) :
    ‖∫ y in (0:ℝ)..10*s, taper m (x+y*Complex.I) * wave A a (x+y*Complex.I)‖ ≤
      s/1000 * (1-4*s^2)^A.card := by
  have hp := h.pos
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun _ => 1/10000 * (1-4*s^2)^A.card) (by positivity) _ intervalIntegrable_const)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    exact le_of_eq (by ring)
  · filter_upwards with y hy
    exact weighted_side h ha hn hx (by rw [abs_of_pos hy.1]; exact hy.2)

private theorem top_integral (h : Scale m s) (ha : ∀ i ∈ A, s ≤ a i ∧ a i ≤ 4*s) :
    ‖∫ x in (-1:ℝ)..1, taper m (x+((10*s:ℝ):ℂ)*Complex.I) *
      wave A a (x+((10*s:ℝ):ℂ)*Complex.I)‖ ≤
      (1+s/100)*mass m * (1-4*s^2)^A.card := by
  let g := fun x => weight m ((1-s/500)*x) + s/10000
  have hg : Continuous g := by unfold g weight; fun_prop
  have hi : Continuous (fun x => g x * (1-4*s^2)^A.card) := hg.mul continuous_const
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le
    (by norm_num) _ (hi.intervalIntegrable ..))
  · rw [intervalIntegral.integral_mul_const]
    apply mul_le_mul_of_nonneg_right (mass_dilate h)
    exact pow_nonneg (by nlinarith [h.pos,h.small]) _
  · filter_upwards with x hx
    have hh : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
    have hb := taper_top h hh (y := 10*s) (by rw [abs_of_pos (by linarith [h.pos] : 0 < 10*s)])
    rw [norm_mul]
    apply mul_le_mul hb _ (norm_nonneg _) ((norm_nonneg _).trans hb)
    exact wave_bound (fun i hi => factor_bound h hh (ha i hi).1 (ha i hi).2)

private theorem rect (F : ℂ → ℂ) (hF : Differentiable ℂ F) (y : ℝ) :
    ‖∫ x in (-1:ℝ)..1, F x‖ ≤ ‖∫ x in (-1:ℝ)..1, F (x+y*Complex.I)‖ +
      ‖∫ u in (0:ℝ)..y, F ((-1:ℝ)+u*Complex.I)‖ +
      ‖∫ u in (0:ℝ)..y, F ((1:ℝ)+u*Complex.I)‖ := by
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (-1) (1+y*Complex.I) hF.differentiableOn
  simp only [Complex.neg_re, Complex.one_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.neg_im, Complex.one_im, Complex.add_im, Complex.mul_im, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero,
    zero_add, neg_zero, Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one] at he ⊢
  let d := ∫ x in (-1:ℝ)..1, F x
  let t := ∫ x in (-1:ℝ)..1, F (x+y*Complex.I)
  let l := ∫ u in (0:ℝ)..y, F (-1+u*Complex.I)
  let r := ∫ u in (0:ℝ)..y, F (1+u*Complex.I)
  change d - t + Complex.I • r - Complex.I • l = 0 at he
  change ‖d‖ ≤ ‖t‖ + ‖l‖ + ‖r‖
  rw [show d = t + Complex.I • l - Complex.I • r by linear_combination he]
  apply (norm_sub_le ..).trans
  rw [norm_smul, Complex.norm_I, one_mul]
  exact add_le_add_left (by simpa only [norm_smul, Complex.norm_I, one_mul] using norm_add_le t (Complex.I • l)) _

theorem avg_wave_long (h : Scale m s) (ha : ∀ i ∈ A, s ≤ a i ∧ a i ≤ 4*s)
    (hk : 1/10 ≤ (A.card:ℝ)*s) (hn : A.card ≤ 2^m) :
    |avg m (fun x => wave A a x)| ≤ (1-s^2/100000)^A.card := by
  rw [avg_re m (wave A a) (wave_holo A a).continuous, abs_div, abs_of_pos (mass_pos h),
    div_le_iff₀ (mass_pos h)]
  apply (Complex.abs_re_le_norm _).trans
  let F := fun z => taper m z * wave A a z
  have hF : Differentiable ℂ F := by
    unfold F
    exact Differentiable.mul (by unfold taper; fun_prop) (wave_holo A a)
  apply (rect F hF (10*s)).trans
  apply (add_le_add (add_le_add (top_integral h ha)
    (side_integral h ha hn (x := -1) (by norm_num)))
    (side_integral h ha hn (x := 1) (by norm_num))).trans
  have hp := h.pos
  have hq := h.small
  have h0 : 0 ≤ 1 - 4*s^2 := by nlinarith
  have h1 := pow_gap h0 (by nlinarith : 1-4*s^2 ≤ 1-s^2/100000)
    (by nlinarith) A.card
  have h2 : 1+s/10 ≤ 1+(A.card:ℝ)*((1-s^2/100000)-(1-4*s^2)) := by
    linarith [mul_le_mul_of_nonneg_right hk hp.le]
  have h3 := (mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 A.card)).trans h1
  apply le_trans _ (mul_le_mul_of_nonneg_right h3 (mass_pos h).le)
  linarith [mul_le_mul_of_nonneg_right (mass_low h) (mul_nonneg hp.le (pow_nonneg h0 A.card)),
    mul_nonneg hp.le (pow_nonneg h0 A.card)]

/-- The moment loss holds through degree `2^m`, starting at degree two. -/
theorem avg_wave (h : Scale m s) (ha : ∀ i ∈ A, s ≤ a i ∧ a i ≤ 4*s)
    (hk : 2 ≤ A.card) (hn : A.card ≤ 2^m) :
    |avg m (fun x => wave A a x)| ≤ (1-s^2/100000)^A.card := by
  rcases le_total ((A.card:ℝ)*s) (1/10) with hh|hh
  · exact avg_wave_short h ha hh hk
  · exact avg_wave_long h ha hh hn


end TruthMines.Results.Depolarizing
