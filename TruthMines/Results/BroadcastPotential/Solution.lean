module

public import TruthMines.Results.BroadcastPotential.Statement
import TruthMines.Results.BroadcastPotential.Population
import TruthMines.Results.BroadcastPotential.Transfer

/-!
# Proofs for Broadcast Potential Lower Bound
-/

namespace TruthMines.Results.BroadcastPotential

open TruthMines.Core.GameTheory ShapleyNetworkGame Finset Real

public theorem potentialOptimal_lower : Claim.potentialOptimal_lower := by
  refine ⟨capacity 1, fun n hn => ?_⟩
  obtain ⟨m, hm, hl, hu⟩ := fit n hn
  obtain ⟨a, ha⟩ := attainable hm hl
  have hp := (opt_bounds hm a).1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 < log (log (log n)) := log_pos (by linarith [depth_lower hm hl])
  refine ⟨Players m a, inferInstance, inferInstance, broadcast m a, ha, rfl, fun _ => rfl,
    cost_strict hm a, hp, hlog, ?_, ?_⟩
  · exact (broadcast m a).exists_rosenthalMinimizer
  intro σ hs
  have hmin : Minimum (broadcast m a) σ := hs
  refine ⟨hmin.nash, (div_le_div_iff₀ (by positivity) hp).mpr ?_⟩
  have h₁ := mul_le_mul_of_nonneg_right (loglog_estimate hm hl hu) hp.le
  have h₂ := mul_le_mul_of_nonneg_right (broadcast_ratio hm hmin) hlog.le
  linarith

end TruthMines.Results.BroadcastPotential
