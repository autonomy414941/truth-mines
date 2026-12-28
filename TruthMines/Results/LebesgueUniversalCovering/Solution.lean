module

public import TruthMines.Results.LebesgueUniversalCovering.Statement
import TruthMines.Results.LebesgueUniversalCovering.MainBound
import TruthMines.Results.LebesgueUniversalCovering.GentleStageBound

/-!
# Solution for the Five-Stage Upper Bound on Lebesgue's Universal Covering Problem

Proves all six settled `Claim.*` theorems declared in
`TruthMines.Results.LebesgueUniversalCovering.Statement` from the five-stage kernel-verified
universal cover construction in `MainBound` and `GentleStageBound`.
-/

set_option autoImplicit false

namespace TruthMines.Results.LebesgueUniversalCovering

/-- Proof of `Claim.exists_convex_universal_cover_lt_gentle_bound`. -/
public theorem exists_convex_universal_cover_lt_gentle_bound :
    Claim.exists_convex_universal_cover_lt_gentle_bound :=
  TruthMines.LebesgueUniversalCovering.exists_convex_universal_cover_lt_gentle_bound

/-- Proof of `Claim.lebesgueUniversalCoverConstant_lt_gentle_bound`. -/
public theorem lebesgueUniversalCoverConstant_lt_gentle_bound :
    Claim.lebesgueUniversalCoverConstant_lt_gentle_bound :=
  TruthMines.LebesgueUniversalCovering.lebesgueUniversalCoverConstant_lt_gentle_bound

/-- Proof of `Claim.lebesgueUniversalCoverConstant_lt_gibbs_bound`. -/
public theorem lebesgueUniversalCoverConstant_lt_gibbs_bound :
    Claim.lebesgueUniversalCoverConstant_lt_gibbs_bound :=
  TruthMines.LebesgueUniversalCovering.lebesgueUniversalCoverConstant_lt_gibbs_bound

/-- Proof of `Claim.convexLebesgueUniversalCoverConstant_lt_gentle_bound`. -/
public theorem convexLebesgueUniversalCoverConstant_lt_gentle_bound :
    Claim.convexLebesgueUniversalCoverConstant_lt_gentle_bound :=
  TruthMines.LebesgueUniversalCovering.convexLebesgueUniversalCoverConstant_lt_gentle_bound

/-- Proof of `Claim.convexLebesgueUniversalCoverConstant_lt_uyar_bound`. -/
public theorem convexLebesgueUniversalCoverConstant_lt_uyar_bound :
    Claim.convexLebesgueUniversalCoverConstant_lt_uyar_bound :=
  TruthMines.LebesgueUniversalCovering.convexLebesgueUniversalCoverConstant_lt_uyar_bound

/-- Proof of `Claim.lebesgueUniversalCoverConstant_lt_uyar_bound`. -/
public theorem lebesgueUniversalCoverConstant_lt_uyar_bound :
    Claim.lebesgueUniversalCoverConstant_lt_uyar_bound :=
  TruthMines.LebesgueUniversalCovering.lebesgueUniversalCoverConstant_lt_uyar_bound

end TruthMines.Results.LebesgueUniversalCovering
