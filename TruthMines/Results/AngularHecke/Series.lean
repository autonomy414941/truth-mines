module
public import TruthMines.Results.AngularHecke.Statement
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TruthMines.Results.AngularHecke

private theorem product_bound {x y N : ℝ} (hN : 1 ≤ N) (h : x ^ 2 + y ^ 2 ≤ 6 * N) :
    |x + 1 / 2| * |y + 1 / 2| ≤ 7 * N := by
  rw [← abs_mul, abs_le]
  constructor
  · nlinarith [sq_nonneg (x + y + 1), sq_nonneg (x - y)]
  · nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]

private theorem real_bound {x y : ℝ} (ha : 0 < x + y * Real.sqrt 2)
    (hb : |x - y * Real.sqrt 2| ≤ x + y * Real.sqrt 2)
    (hc : x + y * Real.sqrt 2 < (1 + Real.sqrt 2) ^ 2 * |x - y * Real.sqrt 2|) :
    x ^ 2 + y ^ 2 ≤ 6 * |(x + y * Real.sqrt 2) * (x - y * Real.sqrt 2)| := by
  have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt' : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have h₁ : (1 + Real.sqrt 2) ^ 2 ≤ 6 := by nlinarith
  have h₂ := hc.trans_le (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h₃
  rw [abs_mul, abs_of_pos ha]
  have he : (x + y * Real.sqrt 2) ^ 2 + (x - y * Real.sqrt 2) ^ 2 =
      2 * x ^ 2 + 4 * y ^ 2 := by
    linear_combination 2 * y ^ 2 * hrt
  nlinarith [mul_le_mul_of_nonneg_left h₂.le ha.le]

private theorem shift_pos (a : ℤ) : 0 < |(a : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 a with h | h
  · have ha : (0 : ℝ) ≤ a := by exact_mod_cast h
    exact abs_pos.mpr (by linarith)
  · have ha : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    exact abs_pos.mpr (by linarith)

private theorem term_bound (x y : ℤ) {N : ℝ} (hN : 1 ≤ N)
    (h : (x : ℝ)^2 + (y : ℝ)^2 ≤ 6 * N) {s : ℂ} (hs : 1 < s.re)
    {u : ℂ} (hu : u.re = 0) :
    ‖Complex.exp u / (N : ℂ) ^ s‖ ≤
      7 ^ s.re * ((1 / |(x : ℝ) + 1 / 2| ^ s.re) * (1 / |(y : ℝ) + 1 / 2| ^ s.re)) := by
  rw [norm_div, Complex.norm_exp, hu, Real.exp_zero,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < N),
    div_mul_div_comm, one_mul, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    ← mul_div_assoc, mul_one]
  have hx := shift_pos x
  have hy := shift_pos y
  have hp : 0 < N := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) hp.le]
  exact Real.rpow_le_rpow (by positivity) (product_bound hN h) (by linarith)

theorem series_summable (D : FieldCase) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (term D k s) := by
  have ht := (Real.summable_one_div_int_add_rpow (1/2) s.re).mpr hs
  refine Summable.of_norm_bounded
    ((ht.mul_of_nonneg ht (fun i => by change 0 ≤ 1 / |(i : ℝ) + 1/2| ^ s.re; positivity)
      (fun i => by change 0 ≤ 1 / |(i : ℝ) + 1/2| ^ s.re; positivity)).mul_left (7 ^ s.re)) ?_
  rintro ⟨x,y⟩
  cases D <;> simp only [term] <;> split
  · rename_i h
    have hx : 1 ≤ (x : ℝ) := by
      have hx' : 0 < x := by exact_mod_cast h.1
      exact_mod_cast (show 1 ≤ x by omega)
    apply term_bound x y (by nlinarith) (by nlinarith) hs
    simp [Complex.mul_re, Complex.mul_im]
  · rw [norm_zero]; positivity
  · rename_i h
    have he : (x + y * Real.sqrt 2) * (x - y * Real.sqrt 2) =
        ((x ^ 2 - 2 * y ^ 2 : ℤ) : ℝ) := by
      push_cast
      linear_combination -(y : ℝ) ^ 2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hp : 0 < |(x : ℝ) - y * Real.sqrt 2| :=
      pos_of_mul_pos_right (h.1.trans h.2.2) (sq_nonneg _)
    have hn : 0 < |(x + y * Real.sqrt 2) * (x - y * Real.sqrt 2)| := by
      rw [abs_mul, abs_of_pos h.1]
      exact mul_pos h.1 hp
    have hn' : 1 ≤ |(x + y * Real.sqrt 2) * (x - y * Real.sqrt 2)| := by
      rw [he] at hn ⊢
      have hnz : 0 < |x ^ 2 - 2 * y ^ 2| := by exact_mod_cast hn
      exact_mod_cast (show 1 ≤ |x ^ 2 - 2 * y ^ 2| by omega)
    apply term_bound x y hn' (real_bound h.1 h.2.1 h.2.2) hs
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  · rw [norm_zero]; positivity

theorem unique_continuation {D : FieldCase} {L L' : ℕ → ℂ → ℂ}
    (h : ExtendsSeries D L) (h' : ExtendsSeries D L') {k : ℕ} (hk : 0 < k) :
    L k = L' k := by
  apply AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => (h k hk).1.analyticAt z) (fun z _ => (h' k hk).1.analyticAt z) (z₀ := 2)
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num))] with s hs
  exact ((h k hk).2 s hs).unique ((h' k hk).2 s hs)

end TruthMines.Results.AngularHecke
