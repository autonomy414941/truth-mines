module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs

/-!
# Statement for the strong cube of every triangular graph

Declares the 3D box-packing model (`Region`, `Box`, `Packing`, `Fits`, `Feasible`)
and the exact optimality theorem `Claim.optimal`.
-/

@[expose] public section

namespace TruthMines.Results.TriangularPacking

abbrev Region (X : Type) := X → X → X → Prop

structure Box (X : Type) where
  x : Bool → X
  y : Bool → X
  z : Bool → X

def Packing {X I : Type} (b : I → Box X) : Prop :=
  ∀ i j a b' c d e f,
    (b i).x a = (b j).x d → (b i).y b' = (b j).y e → (b i).z c = (b j).z f →
    i = j ∧ a = d ∧ b' = e ∧ c = f

def Fits {X : Type} (R : Region X) (m : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : I → Box X),
    Fintype.card I = m ∧ Packing b ∧
    ∀ i a d c, R ((b i).x a) ((b i).y d) ((b i).z c)

/-- Feasibility in the full grid of width `n`. -/
def Feasible (n m : ℕ) := Fits (fun (_ _ _ : Fin n) => True) m

/-- All widths, including the three gaps in column three of Table 1. -/
def Claim.optimal : Prop :=
  ∀ (n : ℕ), IsGreatest {m | Feasible n m} (n * (n * (n / 2) / 2) / 2)

end TruthMines.Results.TriangularPacking
