module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.RateDefinitions
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Statement: Shannon's inner region is not zero-error achievable

Specification for `zeroErrorPair_weighted`, `shannon_point_separation`, and
`shannon_inner_fails_zero_error`, using the shared Core `ZeroErrorPair`, and defines `shannonInner`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- Shannon's inner region for the binary multiplying channel,
with nonnegative rates in nats. The variables x,y are the
probabilities of sending one under independent inputs. -/
def shannonInner : Set (ℝ × ℝ) :=
  convexHull ℝ {p | ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
    p.1 ∈ Set.Icc 0 (y * binEntropy x) ∧ p.2 ∈ Set.Icc 0 (x * binEntropy y)}

end TruthMines.BMC

namespace TruthMines.Results.BlackwellShannon

open Real TruthMines.BMC TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

/-- A supporting half-plane for every adaptive zero-error code. -/
def Claim.zeroErrorPair_weighted : Prop :=
  ∀ {r s : ℝ}, ZeroErrorPair r s → 3*r + 7*s ≤ 7.073 * log 2

/-- At input-one probabilities 31/32 and 1/2, the pair of
independent-input conditional mutual informations is achievable
with vanishing error and excluded even from the closure with
zero error. -/
def Claim.shannon_point_separation : Prop :=
  let r := (1/2) * binEntropy (31/32)
  let s := (31/32) * binEntropy (1/2)
  Corner.Rates r s 1 ∧ ¬ ZeroErrorPair r s

def Claim.shannon_inner_fails_zero_error : Prop :=
  ¬ shannonInner ⊆ {p | ZeroErrorPair p.1 p.2}

end TruthMines.Results.BlackwellShannon
