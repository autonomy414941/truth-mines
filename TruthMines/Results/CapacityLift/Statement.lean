module

public import TruthMines.Results.Switching.Statement
public import TruthMines.Results.MycielskiHaemers.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements for strict Mycielski increase beyond finite attainment

Declares `Separates`, `IsCode`, `Plan`, `Local`, `M`, `Approaches`, `Wheel.Point`,
`Wheel.graph`, and the headline theorems `Claim.strict_of_local`,
`Claim.join_gain`, and `Claim.example_5_1`.
-/

@[expose] public noncomputable section

open scoped Classical
open Finset Real SimpleGraph TruthMines.Core.Combinatorics
  TruthMines.Results.MycielskiHaemers TruthMines.Results.Switching

namespace TruthMines.Results.CapacityLift

variable {A J V I : Type} {d : ℕ}

def Separates (G : SimpleGraph V) (label : V → A) : Prop :=
  ∀ x y, label x ≠ label y → G.Adj x y

def IsCode (G : SimpleGraph V) (w : I → J → V) : Prop :=
  ∀ a b, a ≠ b → ∃ j, G.Adj (w a j) (w b j)

/-- In each pattern, (part, slot) identifies a position. -/
structure Plan (A J : Type) (d : ℕ) where
  B : Type
  part : (J → A) → J → B
  slot : (J → A) → J → Fin d
  distinct : ∀ s, Function.Injective fun i => (part s i, slot s i)

/-- Within a fixed label pattern, different projections on any one
block have a distinguishing pair somewhere in that same block. -/
def Local (G : SimpleGraph V) (label : V → A) (w : I → J → V)
    (P : Plan A J d) : Prop :=
  ∀ a b, label ∘ w a = label ∘ w b → ∀ i, w a i ≠ w b i →
    ∃ j, P.part (label ∘ w a) i = P.part (label ∘ w a) j ∧ G.Adj (w a j) (w b j)

def M (G : SimpleGraph V) := mycielski G 1

def Approaches (G : SimpleGraph V) (label : V → A) (d : ℕ) (t : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < t →
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty J)
      (w : I → J → V) (P : Plan A J d),
      IsCode G w ∧ Local G label w P ∧ b ^ Fintype.card J < Fintype.card I

namespace Wheel

abbrev Point := Option (Fin 5)

def graph : SimpleGraph Point where
  Adj
    | none, none => False
    | some _, none | none, some _ => True
    | some i, some j => i + 1 = j ∨ j + 1 = i
  symm.symm x y := by
    cases x <;> cases y <;> try exact id
    exact Or.symm
  loopless.irrefl x := by
    cases x with
    | none => exact id
    | some i => exact by revert i; decide

end Wheel

/-- The gap does not depend on the blocklength needed to approach
capacity, only on the alphabet sizes, local bound and rate. -/
def Claim.strict_of_local : Prop :=
  ∀ {V A : Type} [Fintype V] {G : SimpleGraph V} {t : ℝ} {d : ℕ} {label : V → A}
    [Fintype A] [Nonempty A] [Nonempty V] [NeZero d],
    Separates G label → 0 < t → Approaches G label d t →
    t < orCapacity (M G)

/-- A finite join of OR-code alphabets always exceeds the sum of
their finite-power rates after the Mycielski construction. In
particular, strict increase holds if these rates sum to capacity. -/
def Claim.join_gain : Prop :=
  ∀ {V A : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {label : V → A}
    [Fintype A] [Nonempty A] [Nonempty V] [NeZero d]
    {U : A → Type} [∀ a, Fintype (U a)] [∀ a, Nonempty (U a)],
    Separates G label → ∀ (v : A → ℝ), (∀ a, 1 ≤ v a) →
    (∀ a, (Fintype.card (U a) : ℝ) = v a ^ d) →
    ∀ (C : ∀ a, U a → Fin d → V), (∀ a u k, label (C a u k) = a) →
    (∀ a, IsCode G (C a)) →
    (∑ a, v a) ≤ orCapacity G ∧ (∑ a, v a) < orCapacity (M G)

/-- A nonattained case of Question 2. Equality with any
finite-length independence root is ruled out at the power level. -/
def Claim.example_5_1 : Prop :=
  orCapacity Wheel.graph = 1 + √5 ∧
  (∀ n : ℕ, 0 < n →
    ((strongPower Wheel.graphᶜ n).indepNum : ℝ) ≠ orCapacity Wheel.graph ^ n) ∧
  orCapacity Wheel.graph < orCapacity (M Wheel.graph)

end TruthMines.Results.CapacityLift
