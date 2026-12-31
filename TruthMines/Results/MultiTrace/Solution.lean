module

public import TruthMines.Results.MultiTrace.Statement
import TruthMines.Results.MultiTrace.Regime

/-!
# Proofs for large-alphabet capacity of multiple deletion traces
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace

namespace TruthMines.Results.MultiTrace

open Finset Real LargeAlphabetDeletion Filter Topology

private lemma scaled_error_limit (p : Parameter) {T : ℕ → ℕ}
    (ht : ∀ᶠ q in atTop, 0 < T q)
    (hs : ∀ᶠ q in atTop, (T q:ℝ) ≤ (Parameter.slope p) * log q) :
    Tendsto (fun q : ℕ => ((Parameter.leading p) q (T q) - (Parameter.capacity p) q (T q)) / (Parameter.base p)^(T q) -
      (Parameter.loss p) (T q) / (Parameter.base p)^(T q)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show
    Tendsto (fun q : ℕ => -Parameter.tolerance q) atTop (𝓝 0) by
      simpa using Parameter.tolerance_limit.neg)
    Parameter.tolerance_limit
  · filter_upwards [eventually_gt_atTop 0,ht,hs] with q hq h₁ h₂
    exact (abs_le.mp ((Parameter.accuracy p) hq h₁ h₂)).1
  filter_upwards [eventually_gt_atTop 0,ht,hs] with q hq h₁ h₂
  exact (abs_le.mp ((Parameter.accuracy p) hq h₁ h₂)).2

/-- Fixed, positive number of traces, with arbitrary fixed deletion probability
in (0,1). The infimum in the limit has explicit brackets in `alignment_bounds`. -/
public theorem capacity_limit : Claim.capacity_limit := by
  intro p t ht
  have he := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (Parameter.slope_pos p)
  have hu := scaled_error_limit p (T := fun _ => t) (Eventually.of_forall fun _ => ht)
    (he.eventually (eventually_ge_atTop (t:ℝ)))
  have hh := (hu.mul_const ((Parameter.base p)^t)).add_const ((Parameter.loss p) t)
  simpa only [sub_mul,div_mul_cancel₀ _ (pow_pos (Parameter.base_pos p) t).ne',sub_add_cancel,zero_mul,
    zero_add,Parameter.leading,Parameter.loss] using hh

/-- Joint limit, with no requirement that T be monotone. -/
public theorem capacity_many : Claim.capacity_many := by
  intro p T ht hs
  have hu := scaled_error_limit p (ht.eventually (eventually_gt_atTop 0)) hs
  simpa only [Function.comp_def,sub_add_cancel,zero_add,Parameter.leading,Parameter.base] using
    hu.add ((Parameter.many_limit p).comp ht)

end TruthMines.Results.MultiTrace
