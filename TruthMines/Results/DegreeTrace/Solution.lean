module

public import TruthMines.Results.DegreeTrace.Statement
import TruthMines.Results.DegreeTrace.HardPair
import TruthMines.Results.DegreeTrace.Scale

/-!
# Proofs for a stretched-exponential lower bound for degree-sequence reconstruction
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace

namespace TruthMines.Results.DegreeTrace

open Finset Real Filter AverageTrace
open scoped Nat

/-- For every fixed deletion probability in (0,1), and every sufficiently
large number of vertices, a single pair of graphs with different degree
sequences forces error strictly above one third on one input for every
randomized estimator using at most exp(c (n / log⁵ n)^(1/9)) traces. -/
public theorem degree_sequence_lower_bound : Claim.degree_sequence_lower_bound := by
  intro p
  have hd : 0 < divisor p := by linarith [divisor_large p]
  refine ⟨1/(24*divisor p),by positivity,?_⟩
  filter_upwards [scales p] with n hn
  obtain ⟨s,l,hs,hl,hlog,hb,hr⟩ := hn
  obtain ⟨G,F,hne,h⟩ := fixed_size p hs hl hlog hb
  exact ⟨G,F,hne,fun t ht => h t (ht.trans (exp_le_exp.mpr hr))⟩

end TruthMines.Results.DegreeTrace
