module

public import TruthMines.Results.BapatQPermanent.Statement
import TruthMines.Results.BapatQPermanent.Certificate

/-!
# Solutions for the Order-272 Real q-Permanent Counterexample Certificate
-/

namespace TruthMines.Results.BapatQPermanent

public theorem certificate : Claim.certificate :=
  fun z hd hp hw => certificate_proof z hd hp hw

public theorem pad_zero : Claim.pad_zero :=
  fun z => pad_zero_proof z

public theorem lift_counterexample : Claim.lift_counterexample :=
  fun {_ _} z h {_} hN => lift_counterexample_proof z h hN

end TruthMines.Results.BapatQPermanent
