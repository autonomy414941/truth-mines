-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include Switch.LocalInterpolation and Transfer.JacobianInequalities.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.BoundedHeightField
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.GeneratedExpressions
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Transfer.NegligibleFieldCost
public import TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import TruthMines.Core.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import TruthMines.Core.NumberTheory.Vojta.Geometry.Ultrafield.Basic

@[expose] public section
noncomputable section
namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.Stage

open TruthMines.Core.NumberTheory.Vojta.Geometry TruthMines.Core.NumberTheory.Arith Filter
variable (s : Stage)

/-- Chosen representatives. -/
def ev (x : s.K) : ∀ i, s.F i :=
  (s.inc x).rep

variable {s} {I : Type}

/-- Admissible test sets. They eventually include the places over any
fixed prime, as well as the poles of the tuple. This is convenient for
transferring exact valuative inequalities applied outside these sets. -/
structure Admissible (x : I → s.K) (S : ∀ i, Finset (Place (s.F i))) : Prop where
  exhaust (p : Option Nat.Primes) : ∀ᶠ i in s.u, ∀ v, v.base = p → v ∈ S i
  poles : ∀ᶠ i in s.u, ∀ v : Place (s.F i), v ∉ S i → ∀ k, v.abv (s.ev (x k) i) ≤ 1
  small : ∃ C : ℝ, ∀ᶠ i in s.u, (∑ v ∈ S i, v.weight * ArithmeticJacobian.step v) ≤ C * s.H i

/-- Asymptotic version of (JT) for a finite set of expressions. Instead
of taking maximum, allow any choice of expression at each place. -/
def Good (x : I → s.K) (J : Finset s.K) : Prop :=
  ∀ (S : ∀ i, Finset (Place (s.F i))), Admissible x S →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.u, ∀ j : Place (s.F i) → s.K,
    (∀ v, j v ∈ J) →
      (∑ v ∈ S i, v.weight * (Real.log (v.abv (s.ev (j v) i)) - ArithmeticJacobian.step v)) ≤ ε * s.H i

def SeparatedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, Separated x j) → Good x J

def GeneratedJacobianBound (s : Stage) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → s.K), AlgebraicIndependent ℚ x →
    ∀ J, (∀ j ∈ J, ∃ l, Generated x j l) → Good x J

end TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.Stage

end
end

/-!
# Local interpolation principle: analytic part

This is a version of Main Lemma "Local interpolation" (`lem:switch`).
We work in the stage field (generic sequences of moderate height),
where the formal logarithmic Jacobians are just field elements. A family
need only interpolate the Jacobians in the precise sense stated below;
how they arise plays no role in this analytic argument.

At a switch, a violation of (JT) for a source list would transfer to a
violation for an interpolated target list, supplemented by finitely many
lower-level Jacobians chosen to compensate for new places where integrality
or determinant-unit conditions fail.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

open Filter

namespace Stage

variable {I : Type} {s : Stage} {J : Finset s.K}

/-- Given states `σ` at the source list, the functions `g j`
interpolate at the states and repeat state `a` at infinity. -/
def AtStates (σ : J → Bool) (a : Bool) (g : J → s.K → s.K) : Prop :=
  (∀ j, Specializes (some (state (σ j))) (g j) j) ∧
  (∀ j, σ j = a → Specializes none (g j) j)

/-- At this parameter, the pullbacks (`d` times target Jacobians) include
`g j t / (t − state)`; this corresponds to extending each chart by the
last slot `t − state`. We ask (JT) at the extended tuple `(y,t)` on the
resulting target list enlarged by any finite selection from `Z`. -/
def SwitchTo (x : I → s.K) (σ : J → Bool) (g : J → s.K → s.K) (t : s.K) : Prop :=
  ∃ (y : I → s.K) (d : s.K) (Z : Set s.K), d ≠ 0 ∧ Pays x t (extend y t) d Z ∧
    ∀ L : Finset s.K, ↑L ⊆ Z → ∃ T : Finset s.K,
      L ⊆ T ∧ (∀ j, ∃ z ∈ T, d * z = g j t / (t - state (σ j))) ∧
      Good (extend y t) T

/-- Switch principle. -/
def CanSwitch (s : Stage) : Prop :=
  ∀ {I : Type} [Fintype I] {x : I → s.K} {J : Finset s.K}, (∀ j ∈ J, j ≠ 0) →
    ∀ σ : J → Bool,
      (∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t) →
      Good x J

end Stage
end TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch

end
end

/-! # Jacobian inequality for rational function fields -/

@[expose] public section
noncomputable section
open TruthMines.Core.NumberTheory.Vojta.Geometry Filter Module TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded

def RationalJacobianBound : Prop :=
  ∀ {ι K : Type} {F : ι → Type} [Field K] [CharZero K] [Countable K]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {u : Ultrafilter ι} {H : ι → ℝ} (_hlim : Tendsto H u atTop) (_cheap : NegligibleFieldCost u H F)
    (φ : K →+* Ultrafield u F)
    (_hht : ∀ x : K, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    {I : Type} [Fintype I] [DecidableEq I] (x : I → K)
    (_ : AlgebraicIndependent ℚ x) (_ : IntermediateField.adjoin ℚ (Set.range x) = ⊤)
    (b : Basis I K Ω[K⁄ℚ]) {A : Type} [Fintype A] [Nonempty A]
    (f : A → I → K) (_hf : ∀ a j, f a j ≠ 0)
    (J : A → K) (_hJ : ∀ a, J a = b.det (fun j => dlog ℚ (f a j)))
    (_hJ0 : ∀ a, J a ≠ 0)
    {ε : ℝ} (_hε : 0 < ε),
  ∀ᶠ i in u, ∀ sel : Place (F i) → A,
    (∑ᶠ v : Place (F i), v.weight *
      (Real.log (v.abv ((φ (J (sel v))).rep i)) -
        ArithmeticJacobian.penalty v (fun j => (φ (f (sel v) j)).rep i))) ≤
      ε * H i

end TruthMines.Core.NumberTheory.Vojta.Unbounded
