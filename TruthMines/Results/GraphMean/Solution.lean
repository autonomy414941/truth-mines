module

public import TruthMines.Results.GraphMean.Statement
import TruthMines.Results.GraphMean.Budget

/-!
# Proofs for sharp mean-based complexity of ordered graph reconstruction
-/

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace

namespace TruthMines.Results.GraphMean

open Finset Real Filter AverageTrace
open scoped ComplexConjugate

/-- At each fixed deletion probability in (0,1), the cost of ordered
graph reconstruction from approximate means is exp(Θ(√n)). The upper
bound also counts samples, with error at most exp(-n) for each graph.
The hard pair is close even for the vector expanded by output size. -/
public theorem mean_cost : Claim.mean_cost := by
  intro p
  have ha := attenuation_pos p
  have hb := exponent_pos p
  refine ⟨attenuation p/16,9+2*(exponent p+4),by positivity,by positivity,?_⟩
  filter_upwards [window_eventually 0,close_pair p] with n hn hc
  obtain ⟨s,h,_⟩ := hn
  refine ⟨upper_cost h p,?_,hc⟩
  obtain ⟨G,F,hne,hu⟩ := hc
  exact fun _ ht hT => impossible h.npos hne hu ht hT

end TruthMines.Results.GraphMean
