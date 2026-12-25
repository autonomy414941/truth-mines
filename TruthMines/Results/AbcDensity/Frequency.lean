module

public import TruthMines.Results.AbcDensity.Margins

/-!
# Choosing the number of primes in each coordinate

With a supply A/log x and available logarithmic height s(1−a)x,
use the integer part of their geometric mean. The case a = 1
uses the empty product.
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {A B s σ a x : ℝ}

def frequency (A s a : ℝ) := √(A*s*(1-a))

lemma frequency_nonneg (A s a : ℝ) : 0 ≤ frequency A s a := sqrt_nonneg _

lemma frequency_le (ha : 0 < a) (ha' : a ≤ 1) (hA : A ≤ 2) (hs : 0 < s) (hs' : s < 1) :
    frequency A s a ≤ 2 := by
  have hh : A*s*(1-a) ≤ 2*1*1 := by gcongr; linarith
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩

private lemma step_square (ha : a ≤ 1) (hA : 0 < A) (hs : 0 < s) (hx : 1 < x) :
    (steps (frequency A s a) x:ℝ)^2 ≤ A/log x * (s*(1-a)*x) := by
  have hh := log_pos hx
  refine (pow_le_pow_left₀ (by positivity) (steps_le (frequency_nonneg A s a) x) 2).trans_eq ?_
  rw [mul_pow,scale_square hx,frequency,sq_sqrt
    (mul_nonneg (mul_pos hA hs).le (sub_nonneg.mpr ha))]
  ring

private lemma height_limit (ha : a ≤ 1) (hB : 0 < B) (hs : s < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, n = steps (frequency A s a) x → (n:ℝ) ≤ 2*√x →
      n*(B*log x) + s*(1-a)*x ≤ (1-a)*x := by
  rcases ha.eq_or_lt with rfl | hl
  · filter_upwards with x
    intro n hn _
    simp [hn,steps,frequency]
  filter_upwards [little_support hB (mul_pos (sub_pos.mpr hs) (sub_pos.mpr hl)),
    eventually_gt_atTop (1:ℝ)] with x he hx
  intro n _ hn
  have := log_pos hx
  have h := (mul_le_mul_of_nonneg_right hn (show 0 ≤ B * log x by positivity)).trans he
  linarith

theorem plan_limit (ha : 0 < a) (ha' : a ≤ 1) (hA : 0 < A) (hA' : A ≤ 2) (hB : 0 < B)
    (hs : 0 < s) (hs' : s < 1) (hσ : 0 < σ) :
    ∀ᶠ X : ℝ in atTop,
      Plan a X (X^σ) (B*log (log X)) (A/log (log X))
        (steps (frequency A s a) (log X)) (s*(1-a)*log X) := by
  filter_upwards [tendsto_log_atTop.eventually (height_limit (A := A) ha' hB hs'),
    tendsto_log_atTop.eventually (little_support hB hσ),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 1),
    tendsto_log_atTop.eventually_gt_atTop 1,eventually_gt_atTop (1:ℝ)] with X hh hu hx hl hx'
  have hn := steps_sqrt (frequency_nonneg ..) (frequency_le ha ha' hA' hs hs') hl hx
  have hp := zero_lt_one.trans hx'
  refine ⟨⟨hh _ rfl hn,?_⟩,mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr ha'))
    (log_pos hx').le,step_square ha' hA hs hl⟩
  have := log_pos hl
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_rpow hp]
  exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans hu

end TruthMines.Results.AbcDensity
