module

public import TruthMines.Results.AgreementExtraction.Statement

/-!
# Sequential specifications and sets of calls with incompatible solo replies
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

variable {P V I : Type}

/-- The issued calls have all obtained their initialized solo replies.
The last argument is the set of actors yet to call. -/
inductive Clean (f : Table P V) (t : Test P V I) :
    History P V → Finset I → Prop
  | init : Clean f t t.init t.active
  | issue {h s i} : Clean f t h s → i ∈ s →
      f h (t.call i) = f t.init (t.call i) →
      Clean f t (t.call i :: h) (s.erase i)

def Blocked (f : Table P V) (t : Test P V I) : Prop :=
  ∀ h, ¬Clean f t h ∅

end TruthMines.Results.AgreementExtraction
