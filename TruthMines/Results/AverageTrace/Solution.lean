module

public import TruthMines.Results.AverageTrace.Statement
import TruthMines.Results.AverageTrace.Reconstruction

/-!
# Proofs for average-case deletion trace reconstruction
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace

namespace TruthMines.Results.AverageTrace

open Real Filter

/-- For every fixed deletion probability strictly between zero and one,
and all sufficiently large n, a deterministic decoder recovers an iid fair
binary word with failure probability at most 1/n. The number of independent
traces is at most exp(10^44 (log log n)^131). -/
public theorem average_trace_reconstruction : Claim.average_trace_reconstruction := by
  intro p
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := tendsto_nat_ceil_atTop.comp hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hh).eventually (eventually_ge_atTop 1),
    hs.eventually (reconstruction p)] with n hn hl ht hr
  let s := ⌈log n⌉₊
  have he := (log_le_iff_le_exp (by exact_mod_cast hn : 0 < (n:ℝ))).mp
    (show log n ≤ s from Nat.le_ceil _)
  obtain ⟨decode,hd⟩ := hr n he
  refine ⟨budget s (depth s),decode,sample_count hl rfl ht,hd.trans ?_⟩
  rw [exp_neg,one_div]
  exact inv_anti₀ (by exact_mod_cast hn) he

end TruthMines.Results.AverageTrace
