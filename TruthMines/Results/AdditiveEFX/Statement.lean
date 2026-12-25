/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Statements for Universal Upper-Bound Realization `n` for Minimum Complete `EFX₀` Multiplicity

Core fair-division definitions (`bundleVal`, `IsNonnegProfile`, `IsPosProfile`,
`IsBundleAllocation`, `IsCompleteAllocation`, `allocOfAssign`, `IsEFX0`, `IsEFXPos`) and closed
claims proving that for every `n ≥ 1` and `m ≥ n + 1`, there exists a strictly positive integer
additive valuation profile admitting exactly `n` complete labelled `EFX₀` (and `IsEFXPos`)
allocations.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.Results.AdditiveEFX

section CoreDefs

variable {ι G R : Type*}

/-- Additive bundle valuation `∑ g ∈ S, u g` of an item subset `S : Finset G`. -/
def bundleVal [AddCommMonoid R] (u : G → R) (S : Finset G) : R :=
  ∑ g ∈ S, u g

/-- Nonnegative valuation profile (`∀ i g, 0 ≤ v i g`). -/
def IsNonnegProfile [Zero R] [LE R] (v : ι → G → R) : Prop :=
  ∀ i g, 0 ≤ v i g

/-- Strictly positive valuation profile (`∀ i g, 0 < v i g`). -/
def IsPosProfile [Zero R] [LT R] (v : ι → G → R) : Prop :=
  ∀ i g, 0 < v i g

/-- `X : ι → Finset G` partitions the item subset `S : Finset G` into pairwise-disjoint bundles. -/
def IsBundleAllocation [Fintype ι] [DecidableEq G] (S : Finset G) (X : ι → Finset G) : Prop :=
  (∀ i j : ι, i ≠ j → Disjoint (X i) (X j)) ∧ Finset.univ.biUnion X = S

/-- A complete allocation partitions `Finset.univ : Finset G` across all agents `i : ι`. -/
def IsCompleteAllocation [Fintype ι] [Fintype G] [DecidableEq G] (X : ι → Finset G) : Prop :=
  IsBundleAllocation (Finset.univ : Finset G) X

/-- Canonical complete bundle allocation induced by an item assignment `a : G → ι`. -/
def allocOfAssign [Fintype G] [DecidableEq ι] (a : G → ι) (i : ι) : Finset G :=
  Finset.univ.filter (fun g => a g = i)

/-- **Strong Zero-Tolerant EFX (`EFX₀`, `IsEFX0`)**:
For every pair of agents `i, j` and *every* good `g ∈ X j` (including zero-valued goods
`v i g = 0`), removing `g` from `X j` eliminates `i`'s envy toward `j`. This matches Definition 2.2
(`EFX`) of Neoh and Teh (*AAAI 2025*, `arXiv:2504.03951`). -/
def IsEFX0 [DecidableEq G] [AddCommMonoid R] [LE R]
    (v : ι → G → R) (X : ι → Finset G) : Prop :=
  ∀ i j : ι, ∀ g ∈ X j, bundleVal (v i) ((X j).erase g) ≤ bundleVal (v i) (X i)

/-- **Positive-Good EFX (`IsEFXPos`)**:
Plaut and Roughgarden's relaxation requiring envy to disappear after removing any good `g ∈ X j` of
strictly positive value to observer `i` (`0 < v i g`). -/
def IsEFXPos [DecidableEq G] [AddCommMonoid R] [LT R] [LE R]
    (v : ι → G → R) (X : ι → Finset G) : Prop :=
  ∀ i j : ι, ∀ g ∈ X j, 0 < v i g → bundleVal (v i) ((X j).erase g) ≤ bundleVal (v i) (X i)

end CoreDefs

/-! ## Claims -/

/-- **Universal Upper-Bound Realization `n` for Minimum Complete `EFX₀` Multiplicity**:
For every `n ≥ 1` and every `m ≥ n + 1`, there exists a strictly positive integer additive
valuation profile `v : Fin n → Fin m → ℤ` with **exactly `n`** complete labelled `EFX₀` (and
positive-good `IsEFXPos`) allocations—counted either as item assignments `Fin m → Fin n` or as
complete bundle partitions `Fin n → Finset (Fin m)`—improving Neoh and Teh's general `n!` upper
bound (`arXiv:2504.03951`, Corollary 3.14) to `n` across all `m ≥ n + 1`. -/
def Claim.exists_pos_profile_exact_efx0_count_eq : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → n + 1 ≤ m →
    ∃ v : Fin n → Fin m → ℤ,
      IsPosProfile v ∧
        (Finset.univ.filter (fun a : Fin m → Fin n => IsEFX0 v (allocOfAssign a))).card = n ∧
        (Finset.univ.filter (fun a : Fin m → Fin n => IsEFXPos v (allocOfAssign a))).card = n ∧
        (Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
          IsCompleteAllocation X ∧ IsEFX0 v X)).card = n ∧
        (Finset.univ.filter (fun X : Fin n → Finset (Fin m) =>
          IsCompleteAllocation X ∧ IsEFXPos v X)).card = n

/-- **Matching Upper Bound `n` at Excess Two (`m = n + 2`, Neoh–Teh Theorems 3.7–3.8)**:
For every `n ≥ 1` and `m = n + 2` indivisible goods, there exists a strictly positive integer
additive profile `v : Fin n → Fin (n + 2) → ℤ` admitting **exactly `n`** complete labelled `EFX₀`
bundle allocations, tightening Neoh and Teh's Theorem 3.7 upper bound from `n²` down to `n` and
matching Theorem 3.8's lower bound `n`. -/
def Claim.exists_pos_profile_excess_two_efx0_count_eq : Prop :=
  ∀ {n : ℕ}, 1 ≤ n →
    ∃ v : Fin n → Fin (n + 2) → ℤ,
      IsPosProfile v ∧
        (Finset.univ.filter (fun a : Fin (n + 2) → Fin n => IsEFX0 v (allocOfAssign a))).card = n ∧
        (Finset.univ.filter (fun X : Fin n → Finset (Fin (n + 2)) =>
          IsCompleteAllocation X ∧ IsEFX0 v X)).card = n

end TruthMines.Results.AdditiveEFX
