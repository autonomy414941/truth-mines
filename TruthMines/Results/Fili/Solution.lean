module

public import TruthMines.Results.Fili.Statement
import TruthMines.Results.Fili.Counterexample

/-!
# Solutions for Counterexamples to Fili's Conjecture and Dimitrov's Height Bounds
-/

namespace TruthMines.Results.Fili

public theorem many_small_integers : Claim.many_small_integers :=
  fun p hp => many_small_integers_proof p hp

public theorem many_radicals : Claim.many_radicals :=
  fun p hp {_} hn => many_radicals_proof p hp hn

public theorem fili_counterexample : Claim.fili_counterexample :=
  fun p hp => fili_counterexample_proof p hp

end TruthMines.Results.Fili
