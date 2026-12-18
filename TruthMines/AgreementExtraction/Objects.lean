module

public import TruthMines.Core.Distributed.LinearizableObjects
public import Mathlib.Data.Fintype.EquivFin

/-!
# Sequential specifications and sets of calls with incompatible solo replies
-/

@[expose] public noncomputable section

namespace TruthMines.AgreementExtraction

open scoped Classical
open Finset Function

export Core.Distributed.LinearizableObjects (History Table answers DLSA)

namespace DLSA
export Core.Distributed.LinearizableObjects.DLSA (first)
end DLSA

variable {P V I : Type}

/-- Only the actors in `active` call the instance. Other actors keep their inputs. -/
structure Test (P V I : Type) where
  init : History P V
  active : Finset I
  call : I → P × V
  apart : Set.InjOn (fun i => (call i).1) ↑active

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

end TruthMines.AgreementExtraction
