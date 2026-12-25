module

public import TruthMines.Results.RamseyMultiplicity.Statement
import TruthMines.Results.RamseyMultiplicity.QuadraticSeparation
import TruthMines.Results.RamseyMultiplicity.QuadraticLimit
import TruthMines.Results.RamseyMultiplicity.QuadraticRigidity

/-!
# Proofs for Ramsey Multiplicity of Cliques
-/

namespace TruthMines.Results.RamseyMultiplicity

public theorem tendsto_minDensity : Claim.tendsto_minDensity := tendsto_minDensity_proof

public theorem multiplicity_uniform : Claim.multiplicity_uniform := multiplicity_uniform_proof

public theorem multiplicity_large : Claim.multiplicity_large := multiplicity_large_proof

public theorem multiplicity_uniform_neighbourhood : Claim.multiplicity_uniform_neighbourhood :=
  multiplicity_uniform_neighbourhood_proof

public theorem combined_peak : Claim.combined_peak := combined_peak_proof

public theorem combined_lt_peak : Claim.combined_lt_peak := combined_lt_peak_proof

public theorem neighbourhood_gain : Claim.neighbourhood_gain := neighbourhood_gain_proof

public theorem quadratic_minimum : Claim.quadratic_minimum := quadratic_minimum_proof

public theorem quadratic_equality_iff : Claim.quadratic_equality_iff :=
  fun Q n hn => quadratic_equality_iff_proof Q n hn

public theorem quadratic_uniform_optimum : Claim.quadratic_uniform_optimum :=
  quadratic_uniform_optimum_proof

public theorem blowup_minimum : Claim.blowup_minimum := blowup_minimum_proof

public theorem optimum_tendsto : Claim.optimum_tendsto := optimum_tendsto_proof

public theorem quadraticLimit_bounds : Claim.quadraticLimit_bounds := quadraticLimit_bounds_proof

public theorem quadratic_isolation : Claim.quadratic_isolation :=
  fun Q n hn => quadratic_isolation_proof Q n hn

public theorem least_alphabet : Claim.least_alphabet := least_alphabet_proof

public theorem neighbourhood_improves_iff : Claim.neighbourhood_improves_iff :=
  neighbourhood_improves_iff_proof

public theorem multiplicity_below_blowups : Claim.multiplicity_below_blowups := by
  intro t ht hc r hr
  exact multiplicity_below_blowups_proof t ht hc hr

end TruthMines.Results.RamseyMultiplicity
