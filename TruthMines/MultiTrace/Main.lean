module

public import TruthMines.MultiTrace.Regime

/-!
# Large-alphabet capacity of multiple deletion traces

The leading term counts the input sites seen at least once. The additive
loss is the mask entropy rate minus the entropy rate of the alignment.
For growing trace counts up to an explicit multiple of the log alphabet
size, the residual loss is asymptotic to log(2) times the probability
that two consecutive positions share no reader.
-/

@[expose] public section

namespace TruthMines.MultiTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel

open Filter Topology

variable {t : ℕ}

namespace Parameter

variable (p : Parameter)

lemma scaled_error_limit {T : ℕ → ℕ} (ht : ∀ᶠ q in atTop, 0 < T q)
    (hs : ∀ᶠ q in atTop, (T q:ℝ) ≤ p.slope * log q) :
    Tendsto (fun q : ℕ => (p.leading q (T q) - p.capacity q (T q)) / p.base^(T q) -
      p.loss (T q) / p.base^(T q)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show
    Tendsto (fun q : ℕ => -tolerance q) atTop (𝓝 0) by simpa using tolerance_limit.neg)
    tolerance_limit
  · filter_upwards [eventually_gt_atTop 0,ht,hs] with q hq h₁ h₂
    exact (abs_le.mp (p.accuracy hq h₁ h₂)).1
  filter_upwards [eventually_gt_atTop 0,ht,hs] with q hq h₁ h₂
  exact (abs_le.mp (p.accuracy hq h₁ h₂)).2

/-- Fixed, positive number of traces, with arbitrary fixed deletion probability
in (0,1). The infimum in the limit has explicit brackets in `alignment_bounds`. -/
theorem capacity_limit (ht : 0 < t) :
    Tendsto (fun q : ℕ => (1-p.d^t)*log q - p.capacity q t) atTop
      (𝓝 (-(t:ℝ)*noise p.d - p.alignmentRate t)) := by
  have he := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p.slope_pos
  have hu := p.scaled_error_limit (T := fun _ => t) (Eventually.of_forall fun _ => ht)
    (he.eventually (eventually_ge_atTop (t:ℝ)))
  have hh := (hu.mul_const (p.base^t)).add_const (p.loss t)
  simpa only [sub_mul,div_mul_cancel₀ _ (pow_pos p.base_pos t).ne',sub_add_cancel,zero_mul,
    zero_add,leading,loss] using hh

/-- Joint limit, with no requirement that T be monotone. -/
theorem capacity_many {T : ℕ → ℕ} (ht : Tendsto T atTop atTop)
    (hs : ∀ᶠ q in atTop, (T q:ℝ) ≤ p.slope * log q) :
    Tendsto (fun q : ℕ =>
      ((1-p.d^(T q))*log q - p.capacity q (T q)) / (p.d*(2-p.d))^(T q))
      atTop (𝓝 (log 2)) := by
  have hu := p.scaled_error_limit (ht.eventually (eventually_gt_atTop 0)) hs
  simpa only [Function.comp_def,sub_add_cancel,zero_add,leading,base] using
    hu.add (p.many_limit.comp ht)

end Parameter

end

end TruthMines.MultiTrace
