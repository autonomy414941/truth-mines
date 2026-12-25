module

public import TruthMines.Results.AbcDensity.Frequency

/-!
# The summed secondary exponents

Each gain contributes twice the number of selected primes to the
logarithm, up to logarithmic errors. An arbitrary fixed loss outside
the exponential can be absorbed as well.
-/

@[expose] public section

open Filter Real

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {x a b c r K : ℝ}

lemma gain (ha : 0 ≤ a) (ha' : a ≤ 2) (hx : 16 ≤ x) (hl : 1 ≤ log x) :
    2*a*scale x - 4 - 2*log x ≤ log (bonus (steps a x)) := by
  let n := steps a x
  have hn : (n:ℝ) ≤ 2 * √x := steps_sqrt ha ha' (by linarith) hl
  have hn' : a * scale x < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have hu : (n:ℝ) + 1 ≤ x := by
    nlinarith only [hn,hx,sq_sqrt (by linarith : 0 ≤ x),sq_nonneg (√x-2)]
  have he := log_le_log (by positivity) hu
  change _ ≤ log (bonus n)
  rw [bonus,log_div (by positivity) (by positivity),log_exp,log_pow]
  norm_num
  linarith

theorem gain_limit (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hc : 0 ≤ c) (hc' : c ≤ 2) (hr : r < 2*(a+b+c)) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, K * exp (r * scale x) <
      bonus (steps c x) * bonus (steps b x) * bonus (steps a x) := by
  have hd := sub_pos.mpr hr
  filter_upwards [eventually_ge_atTop (16:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_atTop.eventually_gt_atTop (12+log K),little_log
      (show 0 < (2*(a+b+c)-r)/7 by positivity)] with x hx hl hk hu
  have hi := bonus_pos (steps a x)
  have hj := bonus_pos (steps b x)
  have hh := bonus_pos (steps c x)
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul hK.ne' (by positivity),
    log_exp,log_mul (by positivity) hi.ne',log_mul hh.ne' hj.ne']
  linarith only [hk,hu,gain ha ha' hx hl,gain hb hb' hx hl,gain hc hc' hx hl]

end TruthMines.Results.AbcDensity
