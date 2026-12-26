module

public import TruthMines.Results.FractionLattices.Statement
import TruthMines.Results.FractionLattices.Subgroup
import TruthMines.Results.FractionLattices.Rounding
import TruthMines.Results.FractionLattices.Cycles
import TruthMines.Results.FractionLattices.Progression
import TruthMines.Results.FractionLattices.Conjecture

/-!
# Solutions for Row-Quotient Fraction Lattices and the Perturbation Conjecture
-/

namespace TruthMines.Results.FractionLattices

public theorem subgroup : Claim.subgroup :=
  fun ht hb a d => subgroup_proof ht hb a d

public theorem fraction_code : Claim.fraction_code :=
  fun ht hb a d => fraction_code_proof ht hb a d

public theorem fraction_bound : Claim.fraction_bound :=
  fun ht hb a d => fraction_bound_proof ht hb a d

public theorem cycle41 : Claim.cycle41 :=
  cycle41_proof

public theorem cycle73 : Claim.cycle73 :=
  cycle73_proof

public theorem progression : Claim.progression :=
  fun j => progression_proof j

public theorem comparison : Claim.comparison :=
  fun j M hM => comparison_proof j M hM

public theorem bohman_perturbation : Claim.bohman_perturbation :=
  fun k ℓ => Bohman.perturbation k ℓ

public theorem bohman_independent_subgroup : Claim.bohman_independent_subgroup :=
  fun k ℓ => Bohman.independent_subgroup k ℓ

end TruthMines.Results.FractionLattices
