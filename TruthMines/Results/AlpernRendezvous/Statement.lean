module

public import TruthMines.Results.AlpernRendezvous.Statement.Defs

/-!
# Statements for Alpern's Symmetric Rendezvous Value on the Line

Declares the three settled bounds on Alpern's symmetric rendezvous value `R^s` and directed-line
rendezvous value `R_U` (beating Han–Du–Vera–Zuluaga, *Operations Research* 56(3), 2008).
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

namespace TruthMines.Results.AlpernRendezvous

/-- **Alpern Symmetric Rendezvous Lower Bound (`4199 / 1000 = 4.199`)**:
Alpern's symmetric rendezvous value on the line satisfies `R^s ≥ 4.199`, improving the
18-year lower bound `4.1520` of Han–Du–Vera–Zuluaga (*Operations Research* 2008) by `0.0470`. -/
def Claim.alpernSymmetricRendezvousLowerBound : Prop :=
  ENNReal.ofReal (4199 / 1000) ≤ symmetricRendezvousValue

/-- **Alpern Directed-Line Rendezvous Lower Bound (`4199 / 1000 = 4.199`)**:
The directed-line symmetric rendezvous value satisfies `R_U ≥ 4.199`, improving the `4.1520`
directed-line lower bound of Han–Du–Vera–Zuluaga (2008) by `0.0470`. -/
def Claim.alpernDirectedRendezvousLowerBound : Prop :=
  ENNReal.ofReal (4199 / 1000) ≤ directedRendezvousValue

/-- **Alpern Symmetric Rendezvous Upper Bound (`425452 / 100000 = 4.25452`)**:
Alpern's symmetric rendezvous value on the line satisfies `R^s ≤ 4.25452`, improving the
18-year upper bound `4.2574` of Han–Du–Vera–Zuluaga (*Operations Research* 2008) by `0.00288`. -/
def Claim.alpernSymmetricRendezvousUpperBound : Prop :=
  symmetricRendezvousValue ≤ ENNReal.ofReal (425452 / 100000)

end TruthMines.Results.AlpernRendezvous
