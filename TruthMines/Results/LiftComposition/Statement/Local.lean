module

public import TruthMines.Results.LiftComposition.Statement.Graphs
public import Mathlib.Analysis.Matrix.PosDef

/-! Local qubit effects on the two vertex registers and a private register. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

open scoped ComplexOrder

abbrev Bits (m : ℕ) := Fin m → Bool

/-- A local input wire addresses a left or right endpoint through a list
of h possible locations, or the private block directly. -/
abbrev Pin (h m : ℕ) := Fin h ⊕ Fin h ⊕ Fin m

variable {R T : Type} [Fintype R] [Fintype T] {m h k : ℕ}

def resolve (l r : Fin h → Fin m) : Pin h m → Option Bool × Fin m
  | .inl a => (some false, l a)
  | .inr (.inl a) => (some true, r a)
  | .inr (.inr a) => (none, a)

/-- At each vertex, the list of h locations depends on the vertex and
the random term. An edge can select any of these locations. Taking h=m
with the identity lists allows arbitrary port-dependent k-local tests.
Private blocks may be larger than h. Registers are padded to the same
length m. Each local matrix is a positive contraction in the usual
computational basis on k qubits. -/
structure Replacement (R T : Type) [Fintype T] (m h k : ℕ) where
  law : Law T
  l : Part R → T → Fin h → Fin m
  r : Part R → T → Fin h → Fin m
  pins : Part R → Part R → T → Fin k → Pin h m
  distinct : ∀ i j t, Function.Injective (resolve (l i t) (r j t) ∘ pins i j t)
  effect : Part R → Part R → T → Matrix (Bits k) (Bits k) ℂ
  positive : ∀ i j t, (effect i j t).PosSemidef
  bounded : ∀ i j t, (1 - effect i j t).PosSemidef

def site (τ : Twist R) (s : Bool) (i j : Part R) : Option Bool → Site R
  | some false => .inl (left s i)
  | some true => .inl (right τ s i j)
  | none => .inr (s,i,j)

namespace Replacement

variable (H : Replacement R T m h k) (τ : Twist R)

def wires (s : Bool) (i j : Part R) (t : T) : Fin k → Site R × Fin m :=
  Prod.map (site τ s i j) id ∘ resolve (H.l i t) (H.r j t) ∘ H.pins i j t

/-- Matrix element of the selected effect tensored with identity on
every other qubit. Both words give the bits of all physical registers. -/
def entry (s : Bool) (i j : Part R) (t : T) (x y : Layout R (Bits m)) : ℂ :=
  let p := H.wires τ s i j t
  if ∀ z ∉ Set.range p, Function.uncurry x z = Function.uncurry y z then
    H.effect i j t (Function.uncurry x ∘ p) (Function.uncurry y ∘ p)
  else 0

/-- Normalized expectation of the replacement Hamiltonian. Each lifted
edge has total weight one before division by the edge count. -/
def energy (ψ : Layout R (Bits m) → ℂ) : ℝ :=
  (∑ s, ∑ i, ∑ j, H.law.mean fun t =>
    (∑ x, ∑ y, star (ψ x) * H.entry τ s i j t x y * ψ y).re) / mass R

end Replacement

end TruthMines.Results.LiftComposition
