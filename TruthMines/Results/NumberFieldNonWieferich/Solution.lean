module

public import TruthMines.Results.NumberFieldNonWieferich.Statement
import TruthMines.Results.NumberFieldNonWieferich.Questions

set_option autoImplicit false

/-!
# Solutions for `TruthMines.Results.NumberFieldNonWieferich`

Public theorem proofs discharging `TruthMines.Results.NumberFieldNonWieferich.Claim`.
-/

namespace TruthMines.Results.NumberFieldNonWieferich

public theorem numberFieldNonWieferichProgressionBound : Claim.numberFieldNonWieferichProgressionBound :=
  TruthMines.NumberFieldNonWieferich.numberFieldNonWieferichProgressionBound_proved

public theorem numberFieldNonWieferichProgressionBoundMasser : Claim.numberFieldNonWieferichProgressionBoundMasser :=
  TruthMines.NumberFieldNonWieferich.numberFieldNonWieferichProgressionBoundMasser_proved

public theorem numberFieldNonWieferichInfiniteIff : Claim.numberFieldNonWieferichInfiniteIff :=
  TruthMines.NumberFieldNonWieferich.numberFieldNonWieferichInfiniteIff_proved

end TruthMines.Results.NumberFieldNonWieferich
