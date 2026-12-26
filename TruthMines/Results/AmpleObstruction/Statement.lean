module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Statement: A finite ample class without a representation map

Specification for `exists_ample_without_representation`, answering the question of
Chalopin, Chepoi, Moran and Warmuth, *Unlabeled sample compression schemes and
corner peelings for ample and maximum classes*, Section 1.1.3.
-/

@[expose] public section

namespace TruthMines.Results.AmpleObstruction

open Finset

/-- A bijection to the shattered sets separating each pair of rows
on the union of their codes. -/
def Represents {X : Type} [DecidableEq X] (C : Finset (Finset X)) (r : Finset X → Finset X) :
    Prop :=
  Set.BijOn r C C.shatterer ∧
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i ∈ r x ∪ r y, ¬(i ∈ x ↔ i ∈ y)

/-- Some nonempty finite class attains equality in Pajor's inequality
but no bijection with its shattered sets separates every two concepts
on the union of their codes. -/
def Claim.exists_ample_without_representation : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (C : Finset (Finset X)),
    C.Nonempty ∧ C.card = C.shatterer.card ∧ ¬∃ r, Represents C r

end TruthMines.Results.AmpleObstruction
