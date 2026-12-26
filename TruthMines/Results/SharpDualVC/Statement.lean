module

public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Statement: Sharp dual VC dimension and Radon number for extremal classes

Specification for `exists_sharp_extremal`, answering the extremal-class parts
of Open Questions 2 and 3 of Chase, Chornomaz, Hanneke, Moran and Yehudayoff
(COLT 2024).
-/

@[expose] public section

namespace TruthMines.Results.SharpDualVC

open Finset

section Parameters

variable {n : ℕ} (C : Finset (Finset (Fin n)))

/-- The dual class consists of the columns, each represented by its subset of
`C`. Extending the ambient row type has no effect on shattering, since every
shattered set is contained in some column. -/
def dual : Finset (Finset (Finset (Fin n))) :=
  univ.image fun i => C.filter fun r => i ∈ r

/-- The coordinate convex hull of a nonempty family of rows is the set of
concepts satisfying every unanimous label in that family. -/
def InHull (P : Finset (Finset (Fin n))) (z : Finset (Fin n)) : Prop :=
  z ∈ C ∧ P.Nonempty ∧ ∀ i : Fin n,
    ((∀ r ∈ P, i ∈ r) → i ∈ z) ∧ ((∀ r ∈ P, i ∉ r) → i ∉ z)

/-- Every bipartition into two nonempty parts has disjoint coordinate hulls. -/
def RadonIndependent (S : Finset (Finset (Fin n))) : Prop :=
  S ⊆ C ∧ ∀ P ⊆ S, P.Nonempty → (S \ P).Nonempty →
    ¬∃ z, InHull C P z ∧ InHull C (S \ P) z

/-- The largest size of a Radon-independent set (Definitions 10–12). -/
noncomputable def radonNumber : ℕ := by
  classical
  exact (C.powerset.filter (RadonIndependent C)).sup card

end Parameters

/-- In every dimension a single extremal class attains both upper bounds
from Theorems B and C of Chase et al. (2024). -/
def Claim.exists_sharp_extremal : Prop :=
  ∀ d : ℕ,
    ∃ C : Finset (Finset (Fin (2 ^ (2 * d + 1)))),
      C.card = C.shatterer.card ∧ C.vcDim = d ∧
        (dual C).vcDim = 2 * d + 1 ∧ radonNumber C = 2 * d + 1

end TruthMines.Results.SharpDualVC
