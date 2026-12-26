module

public import TruthMines.Results.MultiTrace.Statement
import TruthMines.Results.MultiTrace.Regime

/-!
# Proofs for large-alphabet capacity of multiple deletion traces
-/

noncomputable section

namespace TruthMines.Results.MultiTrace

open Finset Real LargeAlphabetDeletion RepeatChannel Filter Topology

private lemma scaled_error_limit (p : Parameter) {T : ℕ → ℕ}
    (ht : ∀ᶠ q in atTop, 0 < T q)
    (hs : ∀ᶠ q in atTop, (T q:ℝ) ≤ p.slope * log q) :
    Tendsto (fun q : ℕ => (p.leading q (T q) - p.capacity q (T q)) / p.base^(T q) -
      p.loss (T q) / p.base^(T q)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show
    Tendsto (fun q : ℕ => -Parameter.tolerance q) atTop (𝓝 0) by
      simpa using Parameter.tolerance_limit.neg)
    Parameter.tolerance_limit
  · filter_upwards [eventually_gt_atTop 0,ht,hs] with q hq h₁ h₂
    exact (abs_le.mp (p.accuracy hq h₁ h₂)).1
  filter_upwards [eventually_gt_atTop 0,ht,hs] with q hq h₁ h₂
  exact (abs_le.mp (p.accuracy hq h₁ h₂)).2

/-- Fixed, positive number of traces, with arbitrary fixed deletion probability
in (0,1). The infimum in the limit has explicit brackets in `alignment_bounds`. -/
public theorem capacity_limit : Claim.capacity_limit := by
  intro p t ht
  have he := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p.slope_pos
  have hu := scaled_error_limit p (T := fun _ => t) (Eventually.of_forall fun _ => ht)
    (he.eventually (eventually_ge_atTop (t:ℝ)))
  have hh := (hu.mul_const (p.base^t)).add_const (p.loss t)
  simpa only [sub_mul,div_mul_cancel₀ _ (pow_pos p.base_pos t).ne',sub_add_cancel,zero_mul,
    zero_add,Parameter.leading,Parameter.loss] using hh

/-- Joint limit, with no requirement that T be monotone. -/
public theorem capacity_many : Claim.capacity_many := by
  intro p T ht hs
  have hu := scaled_error_limit p (ht.eventually (eventually_gt_atTop 0)) hs
  simpa only [Function.comp_def,sub_add_cancel,zero_add,Parameter.leading,Parameter.base] using
    hu.add (p.many_limit.comp ht)

end TruthMines.Results.MultiTrace
