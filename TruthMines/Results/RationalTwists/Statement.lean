module

public import TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-!
# Statements for Rational Points on Quadratic Twists

Defines the signed squarefree twist counting set, the binary-form degree, and
the headline claim:

* `Claim.rational_twists`
-/

@[expose] public section

open Filter Polynomial Real Finset
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open TruthMines.Core.NumberTheory.PowerFree.IntegerBoxes (box)

/-- Signed squarefree twists with a nontrivial affine rational point.
There is no bound on either rational coordinate or its denominator. -/
def twists (F : ℤ[X]) (D : ℝ) : Finset ℤ :=
  (box D).filter (fun d => Squarefree d ∧ ∃ x y : ℚ, y ≠ 0 ∧
    (d:ℚ)*y^2 = (F.map (algebraMap ℤ ℚ)).eval x)

/-- The degree of the binary form, including the root at infinity
when the affine model has odd degree. -/
def binaryDegree (F : ℤ[X]) := F.natDegree + F.natDegree % 2

end RationalTwists

namespace TruthMines.Results.RationalTwists

open _root_.RationalTwists

/-- Distinct signed twists with a nontrivial affine rational point,
with no restriction on the height of that point. -/
def Claim.rational_twists : Prop :=
  ∀ {F : ℤ[X]}, (F.map (algebraMap ℤ ℚ)).Separable →
    5 ≤ F.natDegree →
    ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun D : ℝ => (#(twists F D) : ℝ) / D^(2/(binaryDegree F : ℝ))) atTop (𝓝 κ)

end TruthMines.Results.RationalTwists
