module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic

/-!
# Mod-two chains in the simplex of possible decisions

A chain assigns a coefficient to each face, including the empty
face. The boundary test at the empty face counts the vertices.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells

open Finset

abbrev Chain (Y : Type) := Finset Y → ZMod 2

/-- Take the augmented boundary in the full simplex of possible outputs. -/
def boundary {Y : Type} [DecidableEq Y] [Fintype Y] (z : Chain Y) (R : Finset Y) :
    ZMod 2 := ∑ i ∈ univ \ R, z (insert i R)

end TruthMines.Core.Distributed.ExecutionCells
