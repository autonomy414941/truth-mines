/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import TruthMines.Core.GameTheory.AdditiveEFX.Basic

/-!
# Statements for Universal Upper-Bound Realization `n` for Minimum Complete `EFX₀` Multiplicity

Closed claims proving that for every `n ≥ 1` and `m ≥ n + 1`, there exists a strictly positive
integer additive valuation profile admitting exactly `n` complete labelled `EFX₀` (and `IsEFXPos`)
allocations, building on the shared fair-division definitions in
`TruthMines.Core.GameTheory.AdditiveEFX.Basic`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical
open TruthMines.Core.GameTheory.AdditiveEFX

namespace TruthMines.Results.AdditiveEFX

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
