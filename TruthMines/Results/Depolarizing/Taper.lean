module

public import TruthMines.Results.Depolarizing.Scale

@[expose] public section

/-!
# Translating the averaging polynomial

The first variation in an imaginary direction is purely imaginary. Keeping
this cancellation allows us to pay only a small dilation of the real weight.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators

variable {m : ℕ} {s : ℝ}

private theorem first_order (w : ℂ) (k : ℕ) (h : k * ‖w‖ ≤ 1/2) :
    ‖(1+w)^k - 1‖ ≤ 2 * k * ‖w‖ ∧
    ‖(1+w)^k - 1 - k * w‖ ≤ ((k:ℝ) * ‖w‖)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at h ⊢
    have hw := norm_nonneg w
    obtain ⟨hb, hc⟩ := ih (by nlinarith)
    have hpow : ‖(1+w)^k‖ ≤ 2 := by
      have hh := norm_add_le ((1+w)^k - 1) 1
      rw [sub_add_cancel, norm_one] at hh
      linarith
    have hmul := mul_le_mul_of_nonneg_right hpow hw
    constructor
    · rw [show (1+w)^(k+1) - 1 = ((1+w)^k - 1) + (1+w)^k * w by rw [pow_succ]; ring]
      apply (norm_add_le ..).trans
      rw [norm_mul]
      linarith
    · rw [show (1+w)^(k+1) - 1 - ((k:ℂ)+1)*w =
          ((1+w)^k - 1 - k*w) + ((1+w)^k - 1)*w by rw [pow_succ]; ring]
      apply (norm_add_le ..).trans
      rw [norm_mul]
      nlinarith [mul_le_mul_of_nonneg_right hb hw, sq_nonneg ‖w‖]

private theorem ratio_estimate (h : Scale m s) {x y : ℝ}
    (hx : 1/4 ≤ |x|) (hy : |y| ≤ 10*s) :
    ∃ z : ℂ, ((x:ℂ) + y*Complex.I)^(2*m) = ((x^(2*m) : ℝ):ℂ) * z ∧
      ‖z-1‖ ≤ 2/1000000 ∧ |z.re - 1| ≤ 1/1000000000000 := by
  have hx0 : 0 < |x| := by linarith
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast abs_pos.mp hx0
  let w := ((y / x : ℝ):ℂ) * Complex.I
  have hw : ‖w‖ ≤ 40 * s := by
    simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, Complex.norm_I, mul_one]
    rw [div_le_iff₀ hx0]
    nlinarith [h.pos]
  have hw' : ((2*m : ℕ):ℝ) * ‖w‖ ≤ 1/1000000 := by
    push_cast
    linarith [h.size, mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) m)]
  obtain ⟨h1,h2⟩ := first_order w (2*m) (by linarith)
  refine ⟨(1+w)^(2*m), ?_, ?_, ?_⟩
  · rw [Complex.ofReal_pow, ← mul_pow]
    congr 1
    unfold w
    push_cast
    field_simp
  · have hm := Nat.cast_nonneg (α := ℝ) (2*m)
    have hnn := mul_nonneg hm (norm_nonneg w)
    linarith
  · have hr := (Complex.abs_re_le_norm _).trans h2
    have hi : (((2*m : ℕ):ℂ) * w).re = 0 := by simp [w]
    rw [Complex.sub_re, hi, sub_zero, Complex.sub_re, Complex.one_re] at hr
    exact hr.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*m)) (norm_nonneg w)])

private theorem ratio_shrink {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) {z : ℂ}
    (h1 : ‖z-1‖ ≤ 2/1000000) (h2 : |z.re - 1| ≤ 1/1000000000000) :
    ‖1-(t:ℂ)*z‖ ≤ 1 - (1-1/100000000000) * t := by
  have e : ‖1-(t:ℂ)*z‖ ^ 2 = (1-t)^2 - 2*t*(1-t)*(z.re - 1) + t^2 * ‖z-1‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h3 : -2*t*(1-t)*(z.re-1) ≤ 2*t*(1-t)/1000000000000 := by
    nlinarith [mul_nonneg (mul_nonneg ht (show 0 ≤ 1-t by linarith))
      (show 0 ≤ z.re - 1 + 1/1000000000000 from by linarith [(abs_le.mp h2).1])]
  have h4 : t^2 * ‖z-1‖^2 ≤ t^2 * 4 / 1000000000000 := by
    have hh : ‖z-1‖^2 ≤ 4/1000000000000 := by nlinarith [norm_nonneg (z-1)]
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  nlinarith [show 0 ≤ t*(1/2-t) by exact mul_nonneg ht (by linarith), norm_nonneg (1-(t:ℂ)*z)]

theorem Scale.shrink (h : Scale m s) : (1-s/500)^(2*m) ≤ 1 - 1/100000000000 := by
  have hh := pow_gap (x := 1-s/500) (y := 1) (by linarith [h.small])
    (by linarith [h.pos]) le_rfl (2*m)
  rw [one_pow] at hh
  push_cast at hh
  rw [show 1 + 2 * (m:ℝ) * (1-(1-s/500)) = 1+1/25000000000 by linarith [h.size]] at hh
  linarith

theorem taper_side (h : Scale m s) {x y : ℝ} (hx : |x| = 1) (hy : |y| ≤ 10*s) :
    ‖taper m (x + y*Complex.I)‖ ≤ (1/4:ℝ)^(2^m : ℕ) := by
  obtain ⟨z,hz,hz',-⟩ := ratio_estimate h (x := x) (by linarith) hy
  rw [← Even.pow_abs (even_two_mul m) x, hx, one_pow, Complex.ofReal_one, one_mul] at hz
  rw [taper, norm_pow, hz, norm_sub_rev]
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

private theorem scale_times (h : Scale m s) {x : ℝ} (_hx : |x| ≤ 1) :
    |(1-s/500)*x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 1-s/500 by linarith [h.small])]
  nlinarith [abs_nonneg x, h.pos]

private theorem taper_small (h : Scale m s) {x y : ℝ} (hx : |x| ≤ 1/4) (hy : |y| ≤ 10*s) :
    ‖taper m (x + y*Complex.I)‖ ≤ weight m ((1-s/500)*x) + s/10000 := by
  let z : ℂ := x + y*Complex.I
  have hz : ‖z‖ ≤ 1/3 := by
    refine (norm_add_le ..).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
    linarith [h.small]
  have hw : ((2^m:ℕ):ℝ) * ‖z‖^(2*m) ≤ s/1000000 := by
    push_cast
    calc
      _ ≤ (2:ℝ)^m * (1/3:ℝ)^(2*m) := by gcongr
      _ = (2 * (1/3:ℝ)^2)^m := by rw [pow_mul, mul_pow]
      _ ≤ (1/2:ℝ)^m := by gcongr; norm_num
      _ ≤ _ := h.tiny
  have ht := weight_large h ((scale_times h (show |x| ≤ 1 by linarith)).trans
    (show |x| ≤ 1/2 by linarith))
  rw [taper, norm_pow]
  calc
    _ ≤ (1+‖z‖^(2*m))^(2^m:ℕ) := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [← norm_pow, ← norm_one (α := ℂ)]
      exact norm_sub_le ..
    _ ≤ _ := by
      have hh := pow_small (a := ‖z‖^(2*m)) (by positivity) (2^m) (by linarith [h.small])
      linarith [h.pos]

theorem taper_top (h : Scale m s) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 10*s) :
    ‖taper m (x + y*Complex.I)‖ ≤ weight m ((1-s/500)*x) + s/10000 := by
  rcases le_total |x| (1/4) with hx0 | hx0
  · exact taper_small h hx0 hy
  obtain ⟨z,hz,hz',hz''⟩ := ratio_estimate h hx0 hy
  have ht : 0 ≤ x^(2*m) := (even_two_mul m).pow_nonneg x
  have ht' : x^(2*m) ≤ 1 := by
    rw [← Even.pow_abs (even_two_mul m)]
    exact pow_le_one₀ (abs_nonneg _) hx
  rw [taper, norm_pow, hz]
  rcases le_total (x^(2*m)) (1/2) with hi|hi
  · apply le_add_of_le_of_nonneg _ (by linarith [h.pos])
    unfold weight
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (ratio_shrink ht hi hz' hz'').trans
    rw [mul_pow]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right h.shrink ht) _
  · have hb : ‖1-(x:ℂ)^(2*m) * z‖ ≤ 3/4 := by
      rw [← Complex.ofReal_pow]
      let t := x^(2*m)
      rw [show 1-(t:ℂ)*z = ((1-t:ℝ):ℂ) - (t:ℂ)*(z-1) by push_cast; ring]
      apply (norm_sub_le ..).trans
      dsimp only [t]
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, abs_of_nonneg ht,
        abs_of_nonneg (sub_nonneg.mpr ht')]
      nlinarith [norm_nonneg (z-1)]
    rw [Complex.ofReal_pow]
    have hn := pow_gap (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num : (3:ℝ)/4 ≤ 1) le_rfl (2^m)
    rw [one_pow] at hn
    have hh : (3/4:ℝ)^(2^m:ℕ) ≤ s/10000 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1 + ((2^m:ℕ):ℝ)*(1-3/4) by positivity)
      apply hn.trans
      linarith [h.big, h.pos]
    exact le_add_of_nonneg_of_le (weight_nn ((scale_times h hx).trans hx))
      ((pow_le_pow_left₀ (norm_nonneg _) hb _).trans hh)


end TruthMines.Results.Depolarizing
