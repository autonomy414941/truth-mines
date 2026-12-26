module

public import TruthMines.Core.InformationTheory.FiniteEntropy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-! The double covers and their exchange Hamiltonians. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

/-- Both parts of the base complete bipartite graph have cardinality r = 2|R|. -/
abbrev Part (R : Type) := Bool × R

/-- Two sides and two copies of R on each side. The alphabet size is 2r. -/
abbrev Letter (R : Type) := Bool × Part R

/-- Sheet, side, half of the part, and vertex within that half. -/
abbrev Vertex (R : Type) := Bool × Letter R

/-- A twist selects the parallel or crossed matching over each base edge. -/
abbrev Twist (R : Type) := Part R → Part R → Bool

/-- A block for each vertex and a private block for each lifted edge. -/
abbrev Site (R : Type) := Vertex R ⊕ (Bool × Part R × Part R)

abbrev Layout (R X : Type) := Site R → X

def parallel (R : Type) : Twist R := fun _ _ => false

def crossed (R : Type) : Twist R := fun i j => (!i.1) && j.1

/-- The product of a vector for each block. -/
def tensor {A X : Type} [Fintype A] (u : A → X → ℂ) (w : A → X) : ℂ :=
  ∏ a, u a (w a)

variable {R X : Type} [Fintype R] [Fintype X]

def left (s : Bool) (i : Part R) : Vertex R := (s,false,i)

def right (τ : Twist R) (s : Bool) (i j : Part R) : Vertex R :=
  (xor s (τ i j), true, j)

/-- A wavefunction is given by its amplitudes in the indicated basis. -/
def unit (w : X → ℂ) : Prop := ∑ x, ‖w x‖^2 = 1

abbrev Wave (R : Type) := (Vertex R → Letter R) → ℂ

/-- The edge accepts antisymmetry. Rejection is the squared norm
of (I + SWAP)/2 applied to the state. -/
def reject (w : Wave R) (a b : Vertex R) : ℝ :=
  (∑ x, ‖w x + w (x ∘ Equiv.swap a b)‖^2) / 4

def mass (R : Type) [Fintype R] : ℝ :=
  2 * (Fintype.card (Part R) : ℝ)^2

def logical (τ : Twist R) (w : Wave R) : ℝ :=
  (∑ s, ∑ i, ∑ j, reject w (left s i) (right τ s i j)) / mass R

end TruthMines.Results.LiftComposition
