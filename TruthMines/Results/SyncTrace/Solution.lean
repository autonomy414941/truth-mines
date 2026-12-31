module

public import TruthMines.Results.SyncTrace.Statement
import TruthMines.Results.SyncTrace.Finite
import TruthMines.Results.SyncTrace.Moments
import TruthMines.Results.SyncTrace.Tail

/-!
# Proofs for worst-case trace reconstruction over oblivious synchronization channels
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace
open TruthMines.Core.InformationTheory.UniformAverage (ind ind_nonneg ind_le_one)

namespace TruthMines.Results.SyncTrace

open Finset Real Filter AverageTrace
open scoped ComplexConjugate

/-- For every fixed binary block channel with a common length law,
a finite positive exponential moment and different expected one counts,
one deterministic decoder for each sufficiently large length n works
simultaneously for all words of that length. It uses at most
exp(11 (log n)^131) independent traces and has exponentially small error.
This is a sample bound, with no bound on decoding time. -/
public theorem sync_trace_reconstruction : Claim.sync_trace_reconstruction := by
  intro D h hne
  obtain ⟨H,hH,hr⟩ := h.regular hne
  obtain ⟨c,K,hc,_,ht⟩ := h.exponential
  obtain ⟨a,ha,hs⟩ := BlockChannel.exponential_sum hc
  refine ⟨a,ha,?_⟩
  have hh := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hr,hs,finite_eventually H hH,BlockChannel.log_power_small hc,
    hh.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp hh).eventually (eventually_ge_atTop 1),
    hh.eventually (eventually_ge_atTop K)] with n hn he hf hu h₀ hl hK
  obtain ⟨decode,hd⟩ := hf.2 _ hn
  refine ⟨samples (log n),decode,hf.1,fun x hx => ?_⟩
  have hb := D.batch_compare (F := fun u => ind (decode u ≠ x))
    (fun _ => ⟨ind_nonneg _,ind_le_one _⟩) x (samples (log n)) n
  rw [hx] at hb
  exact hb.trans ((add_le_add (hd x hx)
    (BlockChannel.discard_le h₀ hl hu hf.1 hK (ht n))).trans he)

end TruthMines.Results.SyncTrace
