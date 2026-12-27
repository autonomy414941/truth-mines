module

public import Scratch15.Ramp

public section

noncomputable section
set_option autoImplicit false
namespace Projection.Abel

variable {b : ℕ → ℂ} {r : ℕ} {δ C : ℝ}

theorem HasPower.norm_on (h : HasPower (polygon b) r δ C)
    {X t : ℝ} (hx : 1 ≤ X) (ht : t ≤ X) :
    ‖polygon b t‖ ≤ (C+r)*X^2 := by
  obtain ⟨hδ,hδ',hc,he⟩ := h
  rcases le_or_gt t 0 with hn|hp
  · rw [polygon_zero _ hn, norm_zero]
    positivity
  have hpw : t ^ ((2:ℝ)-δ) ≤ X^2 := by
    have hh := Real.rpow_le_rpow hp.le ht (show 0 ≤ 2-δ by linarith)
    refine hh.trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hx
      (show (2:ℝ)-δ ≤ 2 by linarith)
  have hr : ‖(r:ℂ)*t^2/2‖ ≤ r * X^2 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hp, Complex.norm_ofNat]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 2)
      (Nat.cast_nonneg (α := ℝ) r)
    linarith only [hh, show 0 ≤ (r:ℝ)*X^2 by positivity]
  have ha := norm_sub_le_norm_sub_add_norm_sub (polygon b t) ((r:ℂ)*t^2/2) 0
  rw [sub_zero, sub_zero] at ha
  rw [add_mul]
  exact ha.trans (add_le_add ((he t hp).trans (mul_le_mul_of_nonneg_left hpw hc)) hr)

theorem HasPower.jump_le (h : HasPower (polygon b) r δ C) {n : ℕ} (hn : n ≠ 0) :
    ‖b n‖ ≤ 8*(C+r)*(n:ℝ)^4 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  let y := Real.log n
  let u := 1/(2*n:ℝ)
  have hu : u ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr (by linarith)
  have hu' : 0 < u := by unfold u; positivity
  have hy : y ≤ (n:ℝ)-1 := Real.log_le_sub_one_of_pos hn'
  have he : ‖b n / (2*n^2:ℂ)‖ ≤
      ‖polygon b (y+u) + polygon b (y-u)‖ + ‖2*polygon b y‖ := by
    exact (congrArg norm (kink b hn).symm).trans_le (norm_sub_le _ _)
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_mul,
    Complex.norm_ofNat] at he
  have hi := norm_add_le (polygon b (y+u)) (polygon b (y-u))
  have ha := h.norm_on hn1 (by linarith : y+u ≤ (n:ℝ))
  have hb := h.norm_on hn1 (by linarith : y-u ≤ (n:ℝ))
  have hc := h.norm_on hn1 (by linarith : y ≤ (n:ℝ))
  have ht : ‖b n‖/(2*(n:ℝ)^2) ≤ 4*((C+r)*(n:ℝ)^2) := by
    linarith only [he,hi,ha,hb,hc]
  have hz := (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ)^2)).mp ht
  linarith only [hz]

theorem HasPower.summable (h : HasPower (polygon b) r δ C)
    {s : ℂ} (hs : 6 ≤ s.re) : LSeriesSummable b s := by
  have ha := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left
    (8*(C+(r:ℝ)))
  refine Summable.of_norm_bounded ha ?_
  intro n
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · simp [hn]
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1 : (n:ℝ)^6 ≤ (n:ℝ)^s.re := by
    exact_mod_cast Real.rpow_le_rpow_of_exponent_le hn1 hs
  refine (div_le_div₀ ((norm_nonneg _).trans (h.jump_le hn)) (h.jump_le hn)
    (by positivity) h1).trans_eq ?_
  field_simp

end Projection.Abel
