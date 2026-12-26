module

public import TruthMines.Results.Zolotarev.Statement
import TruthMines.Results.Zolotarev.Upper
import TruthMines.Results.Zolotarev.Sharpness
import TruthMines.Results.Zolotarev.OrderLower

/-!
# Solution: Sharp projection exponent for Zolotarev distances
-/

noncomputable section

namespace TruthMines.Results.Zolotarev

public theorem weighted : Claim.weighted :=
  fun h hp hμ hν hD hf => h.weighted hp hμ hν hD hf

public theorem operator : Claim.operator :=
  fun h hp hq hμ hν hf => h.operator hp hq hμ hν hf

public theorem comparison : Claim.comparison :=
  fun h hp hq hμ hν hf => TruthMines.Zolotarev.comparison h hp hq hμ hν hf

public theorem sharpness : Claim.sharpness :=
  fun hd hp => TruthMines.Zolotarev.sharpness hd hp

public theorem order_lower : Claim.order_lower :=
  by intro d _ _ hp; exact TruthMines.Zolotarev.order_lower d hp

end TruthMines.Results.Zolotarev
