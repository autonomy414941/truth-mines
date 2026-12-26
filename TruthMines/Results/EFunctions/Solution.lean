module

public import TruthMines.Results.EFunctions.Statement
import TruthMines.Results.EFunctions.Main
import TruthMines.Results.EFunctions.Applications
import TruthMines.Results.EFunctions.BesselDigits

/-!
# Solution: The Subspace Theorem for values of strict E-functions
-/

noncomputable section

namespace TruthMines.Results.EFunctions

open TruthMines.EFunctions

public theorem subspace_theorem : Claim.subspace_theorem :=
  TruthMines.EFunctions.subspace_theorem

public theorem integerProduct : Claim.integerProduct :=
  TruthMines.EFunctions.integerProduct

public theorem product_field : Claim.product_field :=
  TruthMines.EFunctions.product_field

public theorem combined_disjoint : Claim.combined_disjoint :=
  TruthMines.EFunctions.combined_disjoint

public theorem complexity_growth : Claim.complexity_growth :=
  fun hb hx ha => TruthMines.EFunctions.complexity_growth hb hx ha

public theorem prefix_distance : Claim.prefix_distance :=
  fun hb hx ha K C => TruthMines.EFunctions.prefix_distance hb hx ha K C

public theorem bessel_digit_growth : Claim.bessel_digit_growth :=
  fun hb => TruthMines.EFunctions.Bessel.digit_growth hb

end TruthMines.Results.EFunctions
