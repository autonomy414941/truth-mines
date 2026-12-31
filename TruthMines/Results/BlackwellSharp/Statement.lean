module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions
public import Mathlib.Topology.Order.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Statement: Exact second-order asymptotics of Blackwell's multiplying channel

Specification for `corner_limit`, along with `boundary`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open Real TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner

/-- Supremal forward rate in nats per channel use, at a reverse
rate of at least 1−d bits per use. -/
def boundary (d : ℝ) := sSup {a : ℝ | Rates a ((1-d)*log 2) 1}

end TruthMines.BMC.Corner.Sharp

namespace TruthMines.Results.BlackwellSharp

open Filter Real TruthMines.BMC.Corner.Sharp
open scoped Topology

/-- The feedback gain over half the binary entropy has coefficient
one in nats. The deficit d is measured in bits. -/
def Claim.corner_limit : Prop :=
  Tendsto (fun d ↦ (boundary d - binEntropy d / 2) / (d * √d)) (𝓝[>] 0) (𝓝 1)

end TruthMines.Results.BlackwellSharp
