module

public import TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds.Statement
import TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds.SharpAbcLayerExponentsAndTheorem1Upgrade

/-!
# Proofs for Prime Values of Ramanujan's `τ`-Function and Sharp `abc` Layer Exponents

Proves all three headline claims in
`TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds.Statement`.
-/

set_option autoImplicit false

namespace TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds

public theorem ramanujanTauOddSquareParity_settled :
    Claim.ramanujanTauOddSquareParity_settled :=
  odd_ramanujanTau_iff_exists_odd_sq

public theorem ramanujanTauAbcAllLayers2Over9Bound_settled :
    Claim.ramanujanTauAbcAllLayers2Over9Bound_settled :=
  fun hAbc _ hH k hk η hη ↦ abc_all_layers_prime_value_count_bound hAbc hH k hk η hη

public theorem ramanujanTauTheorem1HalfLogUpgrade_settled :
    Claim.ramanujanTauTheorem1HalfLogUpgrade_settled :=
  ramanujanTau_theorem_1_log_upgrade

end TruthMines.Results.RamanujanTauPrimeValuesAndAbcBounds
