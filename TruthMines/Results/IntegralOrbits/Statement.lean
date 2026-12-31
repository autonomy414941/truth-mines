module

public import TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
public import TruthMines.Results.ThreeOrbits.Statement
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Statements for Two Integral Orbits in Every Genus at Least Two

Defines the geometric-progression curve family, the two-orbit predicate, the
positive twist counting set, and the headline claim:

* `Claim.integral_orbits`
-/

@[expose] public section

open Filter Polynomial Real Finset
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

open TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes (box)
open ThreeOrbits (substitution)

def chain (n : ℕ) : ℤ[X] := ∏ j ∈ range n, (X - C (2^j : ℤ))

def curve (g : ℕ) := chain (2*g+1)

def two (F : ℤ[X]) (d : ℤ) :=
  ∃ x y z w : ℤ, y ≠ 0 ∧ w ≠ 0 ∧ d*y^2 = F.eval x ∧ d*w^2 = F.eval z ∧ x ≠ z ∧
    ¬substitution F x z ∧ ¬substitution F z x

def labels (F : ℤ[X]) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => 0 < d ∧ Squarefree d ∧ two F d)

end IntegralOrbits

namespace TruthMines.Results.IntegralOrbits

open _root_.IntegralOrbits

/-- Every genus at least two occurs. The two orbits are separated
even with projective substitutions over the algebraic closure. -/
def Claim.integral_orbits : Prop :=
  ∀ (g : ℕ) (_hg : 2 ≤ g),
    ((curve g).map (algebraMap ℤ ℚ)).Separable ∧ (curve g).natDegree = 2*g+1 ∧
    {d : ℤ | 0 < d ∧ Squarefree d ∧ two (curve g) d}.Infinite ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop,
      c * log D ≤ (#(labels (curve g) D) : ℝ)

end TruthMines.Results.IntegralOrbits
