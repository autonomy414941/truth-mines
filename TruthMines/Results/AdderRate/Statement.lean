module

public import TruthMines.Results.IntegerAdder.Statement
public import Mathlib.Data.Fintype.Prod

/-!
# Statements for a sum-rate converse for the zero-error binary adder

Declares `Claim.binary_adder_log` (finite-length natural-log converse) and
`Claim.binary_adder_capacity` (zero-error sum capacity upper bound in bits).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Real IntegerAdder

/-- Finite-length bound in nats. The two inputs can have different sizes
and arbitrary dependencies between coordinates within each word. -/
def Claim.binary_adder_log : Prop :=
  ∀ {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {X : A → I → Letter 0} {Y : B → I → Letter 0},
    Decodes X Y →
    log (Fintype.card (A × B)) ≤ Fintype.card I * (1.025793168 : ℝ)

/-- Zero-error sum capacity in bits per channel use, with both encoders
using the binary alphabet and the receiver observing integer sums. -/
def Claim.binary_adder_capacity : Prop :=
  capacity 0 ≤ 1.479906718

end TruthMines.Results.AdderRate
