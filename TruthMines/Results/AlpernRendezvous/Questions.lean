module

public import TruthMines.Results.AlpernRendezvous.Statement

/-!
# Open Questions for Alpern's Symmetric Rendezvous Value on the Line

The three settled bound theorems (`alpernSymmetricRendezvousLowerBound`,
`alpernDirectedRendezvousLowerBound`, and `alpernSymmetricRendezvousUpperBound`) live in
`Statement.lean` and `Solution.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.AlpernRendezvous

/-- **Han–Du–Vera–Zuluaga Symmetric Rendezvous Conjecture (`R^s = 4.25`)**:
Does Alpern's symmetric rendezvous value on the line equal `17 / 4 = 4.25`, as conjectured by
Han, Du, Vera, and Zuluaga (*Operations Research* 56(3), 2008)? -/
def AlpernSymmetricRendezvousConjecture : Prop :=
  symmetricRendezvousValue = ENNReal.ofReal (17 / 4)

/-- **Open Question (`R_U = 4.25`)**:
Does the directed-line symmetric rendezvous value `R_U` also equal `17 / 4 = 4.25` (matching
the conjectured value of `R^s`)? -/
def AlpernDirectedRendezvousValueQuestion : Prop :=
  directedRendezvousValue = ENNReal.ofReal (17 / 4)

end TruthMines.Results.AlpernRendezvous
