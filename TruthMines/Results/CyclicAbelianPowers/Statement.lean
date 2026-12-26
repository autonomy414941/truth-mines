module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fin.Basic

/-!
# Statements for Cyclic Avoidance of Abelian Powers

Declares the core abelian-power cyclic-avoidance vocabulary (`AbelianEquiv`, `IsAbelianPower`,
`sliceInfinite`, `OccursInInfinite`, `periodicWord`, `AvoidsAbelianPowersCyclically`,
`AllLengthsAvoidAbelianPowersCyclically`, `cyclicAbelianPowerThreshold`) and the settled
threshold bound `5 ≤ 𝒜(2) ≤ 6`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CyclicAbelianPowers

/-- Two finite words over `Fin k` are *abelian equivalent* (`u ~ v`, Peltomäki–Whiteland
Definition 2.1) if every symbol of `Fin k` occurs equally many times in `u` and in `v`. -/
def AbelianEquiv {k : Nat} (u v : List (Fin k)) : Prop :=
  ∀ a : Fin k, u.count a = v.count a

/-- An *abelian `N`-power of period `m`* (Peltomäki–Whiteland Definition 2.2) is a concatenation
`u₀ u₁ ⋯ u_{N-1}` of `N ≥ 2` pairwise abelian-equivalent words of common length `m ≥ 1`. -/
def IsAbelianPower {k : Nat} (N m : Nat) (u : List (Fin k)) : Prop :=
  2 ≤ N ∧ 1 ≤ m ∧
  ∃ blocks : List (List (Fin k)),
    blocks.length = N ∧
    u = blocks.flatten ∧
    (∀ b ∈ blocks, b.length = m) ∧
    (∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, AbelianEquiv b₁ b₂)

/-- The contiguous factor of length `len` starting at index `start` in an infinite word
`W : Nat → α`. -/
def sliceInfinite {α : Type} (W : Nat → α) (start len : Nat) : List α :=
  (List.range len).map (fun j => W (start + j))

/-- A finite word `u` *occurs* in an infinite word `W` if `u` equals some contiguous factor
`sliceInfinite W start u.length`. -/
def OccursInInfinite {k : Nat} (u : List (Fin k)) (W : Nat → Fin k) : Prop :=
  ∃ start : Nat, sliceInfinite W start u.length = u

/-- The infinite periodic repetition `w^ω : Nat → Fin k` of a nonempty word `w`. -/
def periodicWord {k : Nat} (w : List (Fin k)) (hw : 0 < w.length) (i : Nat) : Fin k :=
  w[i % w.length]'(Nat.mod_lt i hw)

/-- A finite nonempty word `w` *avoids abelian `N`-powers cyclically* (Peltomäki–Whiteland
Definition 2.3) if every abelian `N`-power of period `m` occurring in `w^ω` satisfies
`m ≥ |w|`. -/
def AvoidsAbelianPowersCyclically {k : Nat} (N : Nat) (w : List (Fin k)) : Prop :=
  ∃ hw : 0 < w.length,
    ∀ (u : List (Fin k)) (m : Nat),
      IsAbelianPower N m u →
      OccursInInfinite u (periodicWord w hw) →
      w.length ≤ m

/-- `AllLengthsAvoidAbelianPowersCyclically k N` holds when `N ≥ 2` and for every length
`n ≥ 1`, there exists a word of length `n` over `Fin k` avoiding abelian `N`-powers cyclically. -/
def AllLengthsAvoidAbelianPowersCyclically (k N : Nat) : Prop :=
  2 ≤ N ∧ ∀ n : Nat, 1 ≤ n →
    ∃ w : List (Fin k), w.length = n ∧ AvoidsAbelianPowersCyclically N w

/-- The cyclic abelian power avoidance threshold `𝒜(k)` of Peltomäki and Whiteland (2020):
the least integer `N ≥ 2` such that for every `n ≥ 1`, there exists a `k`-letter word of
length `n` avoiding abelian `N`-powers cyclically. -/
noncomputable def cyclicAbelianPowerThreshold (k : Nat) : Nat :=
  sInf { N : Nat | AllLengthsAvoidAbelianPowersCyclically k N }

/-- **Binary Cyclic Abelian Power Avoidance Threshold Bound (`5 ≤ 𝒜(2) ≤ 6`)**:
for every length `n ≥ 1`, there exists a binary word of length `n` avoiding abelian `6`-powers
cyclically, while no binary word of length `8` avoids abelian `4`-powers cyclically, lowering the
Peltomäki–Whiteland upper bound `𝒜(2) ≤ 8` to `5 ≤ 𝒜(2) ≤ 6`. -/
def BinaryCyclicAbelianPowerThresholdAtMostSix : Prop :=
  5 ≤ cyclicAbelianPowerThreshold 2 ∧ cyclicAbelianPowerThreshold 2 ≤ 6

/-- Claim asserting `BinaryCyclicAbelianPowerThresholdAtMostSix`. -/
def Claim.binaryCyclicAbelianPowerThresholdAtMostSix_proved : Prop :=
  BinaryCyclicAbelianPowerThresholdAtMostSix

end TruthMines.Results.CyclicAbelianPowers
