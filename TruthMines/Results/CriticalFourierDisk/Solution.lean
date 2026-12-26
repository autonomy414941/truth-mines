module

public import TruthMines.Results.CriticalFourierDisk.Statement
import TruthMines.Results.CriticalFourierDisk.Upper
import TruthMines.Results.CriticalFourierDisk.Lower

/-!
# Solution: Critical transport on the ball from Fourier distance
-/

noncomputable section

namespace TruthMines.Results.CriticalFourierDisk

public theorem upper : Claim.upper :=
  by intro d _ _ hh hp; exact TruthMines.CriticalFourierDisk.upper d hh hp

public theorem lower : Claim.lower :=
  by intro d _ _ hh hp; exact TruthMines.CriticalFourierDisk.lower d hh hp

end TruthMines.Results.CriticalFourierDisk
