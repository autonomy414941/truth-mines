module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions
public import Mathlib.Topology.Order.Basic

/-!
# Statement: The zero-error feedback corner of the binary multiplying channel

Specification for `scaled_limit` and `corner_limit`, along with `boundary`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Pulse

open Real TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Supremal forward rate in bits per use when the reverse
rate is at least 1−d, in the closure of perfectly decoded
fixed-length feedback codes. -/
def boundary (d : ℝ) :=
  sSup {a : ℝ | ZeroErrorPair (a*log 2) ((1-d)*log 2)}

end TruthMines.BMC.Pulse

namespace TruthMines.Results.BlackwellPulse

open Filter Real TruthMines.BMC.Pulse
open scoped Topology

def Claim.scaled_limit : Prop :=
  Tendsto (fun u : ℝ ↦ boundary (exp (-u)) * log u / (exp (-u)*u)) atTop (𝓝 1)

/-- Exact first-order asymptotic for the adaptive zero-error boundary. -/
def Claim.corner_limit : Prop :=
  Tendsto (fun d ↦ boundary d * log (log (1/d)) / (d * log (1/d))) (𝓝[>] 0) (𝓝 1)

end TruthMines.Results.BlackwellPulse
