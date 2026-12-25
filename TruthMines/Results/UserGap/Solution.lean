module

public import TruthMines.Results.UserGap.Statement
import TruthMines.Results.UserGap.Gap

/-!
# Proofs for Strict Entropy Gap for Uniquely Decodable Binary Adder Codes
-/

namespace TruthMines.Results.UserGap

public theorem binary_adder_gap : Claim.binary_adder_gap :=
  fun h hh => binary_adder_gap_proof h hh

end TruthMines.Results.UserGap
