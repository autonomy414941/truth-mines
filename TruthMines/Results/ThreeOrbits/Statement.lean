module

public import TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-!
# Statements for Counterexamples to Granville's Three-Orbit Prediction

Defines the explicit hyperelliptic family, its growth order, the projective
substitution relation over the algebraic closure, and the headline claim:

* `Claim.three_orbits`
-/

@[expose] public section

open Filter Polynomial Real Finset
open scoped Classical Topology

noncomputable section

namespace ThreeOrbits

open TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes (box)

def cubic : ℤ[X] := X^3 - 3*X + 2

def k (g : ℕ) := (2*g+1)/3

def ends (g : ℕ) : ℤ[X] := if g%3 = 1 then 2-X else 4-X^2

def curve (g : ℕ) : ℤ[X] := ends g * (cubic^k g + 1)

def order (g : ℕ) := if g%3 = 1 then 2*g+1 else 2*g

abbrev K := AlgebraicClosure ℚ

def overQ (P : ℤ[X]) := P.map (algebraMap ℤ ℚ)

def valAt (P : ℤ[X]) (x : K) := aeval x (overQ P)

structure Mobius where
  a : K
  b : K
  c : K
  d : K
  det : a*d-b*c ≠ 0

def Mobius.sends (M : Mobius) (x z : K) :=
  M.a*x+M.b = z*(M.c*x+M.d)

/-- A projective substitution. We even allow arbitrary exponents
and scalars over the algebraic closure. Granville's automorphisms
use n = 2g+2 and the square of the multiplier on y as scalar. -/
def substitution (F : ℤ[X]) (x z : ℚ) :=
  ∃ (M : Mobius) (n : ℕ) (u : K), M.sends x z ∧
    ∀ t : K, M.c*t+M.d ≠ 0 →
      (M.c*t+M.d)^n * valAt F ((M.a*t+M.b)/(M.c*t+M.d)) = u * valAt F t

def three (F : ℤ[X]) (d : ℤ) :=
  ∃ x y : Fin 3 → ℚ,
    (∀ i, y i ≠ 0 ∧ (d:ℚ)*(y i)^2 = (F.map (algebraMap ℤ ℚ)).eval (x i)) ∧
    ∀ i j, i ≠ j → x i ≠ x j ∧ ¬substitution F (x i) (x j)

def labels (F : ℤ[X]) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => 0 < d ∧ Squarefree d ∧ three F d)

end ThreeOrbits

namespace TruthMines.Results.ThreeOrbits

open _root_.ThreeOrbits

/-- The models cover every genus at least two. The separation test
even allows projective symmetries over the algebraic closure. -/
def Claim.three_orbits : Prop :=
  ∀ (g : ℕ) (_hg : 2 ≤ g),
    ((curve g).map (algebraMap ℤ ℚ)).Separable ∧
    ((curve g).natDegree = 2*g+1 ∨ (curve g).natDegree = 2*g+2) ∧
    {d : ℤ | 0 < d ∧ Squarefree d ∧ three (curve g) d}.Infinite ∧
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ D : ℝ in atTop,
      c * D^(1/(order g : ℝ)) ≤ (#(labels (curve g) D) : ℝ)

end TruthMines.Results.ThreeOrbits
