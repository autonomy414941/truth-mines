module

public import TruthMines.Results.SquarefulTriples.Statement
import TruthMines.Results.SquarefulTriples.SignedSecondary

/-!
# Proofs for a Two-Term Asymptotic for Squareful Triples
-/

namespace TruthMines.Results.SquarefulTriples

public theorem secondaryConstant_neg : Claim.secondaryConstant_neg :=
  _root_.SquarefulTriples.secondaryConstant_neg

public theorem signed_secondary : Claim.signed_secondary :=
  _root_.SquarefulTriples.signed_secondary

public theorem secondary_limit : Claim.secondary_limit :=
  _root_.SquarefulTriples.secondary_limit

public theorem eventually_below : Claim.eventually_below :=
  _root_.SquarefulTriples.eventually_below

public theorem browning_van_valckenborgh : Claim.browning_van_valckenborgh :=
  _root_.SquarefulTriples.browning_van_valckenborgh

end TruthMines.Results.SquarefulTriples
