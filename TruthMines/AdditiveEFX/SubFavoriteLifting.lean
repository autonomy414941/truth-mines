/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.GoodTypes
public import Mathlib.Tactic.Linarith

/-!
# Restricted Sub-Favorite Round Lifting and Uniform Shift Invariance for Typed `EFX₀`

While `isTypeCountEFX0_add_favRound` lifts any `IsTypeCountEFX0` allocation by one copy of each
agent's global `#1` favorite type unconditionally, once one scarce favorite type has been exhausted
one must lift allocations using favorites restricted to a subset `A` of remaining types (such as
`{1, 2}` among `Fin 3`) or uniform shifts of a single abundant numéraire type `b`.

This module proves:

1. **Restricted Sub-Favorite Round Lifting (`isTypeCountEFX0_add_subfavRound_mul`)**:
   If `f : ι → Fin t` selects each agent's favorite type within a subset `A : Set (Fin t)`
   (`∀ j, f j ∈ A` and `∀ i, ∀ k ∈ A, w i k ≤ w i (f i)`), then adding `p : ℕ` copies of `f i` to
   each agent `i`'s bundle preserves `IsTypeCountEFX0 w` whenever `1 ≤ p` implies the one-step
   catch-up bound `∀ i j, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + w i (f i)`.
2. **Automatic Support Criterion (`isTypeCountEFX0_add_subfavRound_mul_of_support`)**:
   The one-step catch-up bound holds automatically whenever every nonempty bundle `y j` already
   contains at least one item from `A`.
3. **Uniform Single-Type Shift Invariance (`isTypeCountEFX0_add_uniform_mul`)**:
   Specializing `A = {b}` shows that adding `r : ℕ` copies of a single type `b` to *every* agent's
   bundle preserves `IsTypeCountEFX0 w` whenever `1 ≤ r` implies
   `∀ i j, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + w i b` (in particular, whenever every
   nonempty bundle `y j` already contains at least one copy of `b`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section SubFavoriteLifting

/-- Single restricted sub-favorite round: adding `+1` copy of `f i ∈ A` (where `f i` maximizes
`w i` over `A`) to every agent `i`'s bundle preserves `IsTypeCountEFX0 w` provided no bundle `y j`
exceeds `y i` by more than `w i (f i)` in agent `i`'s valuation. -/
theorem isTypeCountEFX0_add_subfavRound {ι : Type*} {t : ℕ}
    {w : ι → Fin t → ℤ}
    {A : Set (Fin t)} {f : ι → Fin t}
    (hfA : ∀ j : ι, f j ∈ A)
    (hfavA : ∀ i : ι, ∀ k ∈ A, w i k ≤ w i (f i))
    {y : ι → Fin t → ℕ} (hy : IsTypeCountEFX0 w y)
    (hcatch : ∀ i j : ι, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + w i (f i)) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = f i then 1 else 0) := by
  let x : ι → Fin t → ℕ := fun i k => y i k + if k = f i then 1 else 0
  have hx_val : ∀ (i l : ι), typeVal (w i) (x l) = typeVal (w i) (y l) + w i (f l) := by
    intro i l
    change typeVal (w i) (fun k => y l k + if k = f l then 1 else 0) = _
    rw [typeVal_add]
    congr 1
    unfold typeVal
    simp
  intro i j k hxk
  change typeVal (w i) (x j) - w i k ≤ typeVal (w i) (x i)
  rw [hx_val i j, hx_val i i]
  by_cases hyjk : 1 ≤ y j k
  · have h1 := hy i j k hyjk
    have h2 := hfavA i (f j) (hfA j)
    linarith
  · have hy0 : y j k = 0 := by omega
    have hk_eq : k = f j := by
      by_contra hne
      change 1 ≤ y j k + (if k = f j then 1 else 0) at hxk
      simp [hy0, hne] at hxk
    subst hk_eq
    have hc := hcatch i j
    linarith

/-- Iterated restricted sub-favorite round lifting: adding `p : ℕ` copies of `f i ∈ A` to every
agent `i`'s bundle preserves `IsTypeCountEFX0 w` whenever `1 ≤ p` implies the initial catch-up
bound `∀ i j, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + w i (f i)`.
(After the first round, every agent holds at least one item `f j ∈ A`, so all subsequent rounds
satisfy the catch-up bound automatically.) -/
theorem isTypeCountEFX0_add_subfavRound_mul {ι : Type*} {t : ℕ}
    {w : ι → Fin t → ℤ}
    {A : Set (Fin t)} {f : ι → Fin t}
    (hfA : ∀ j : ι, f j ∈ A)
    (hfavA : ∀ i : ι, ∀ k ∈ A, w i k ≤ w i (f i))
    {y : ι → Fin t → ℕ} (hy : IsTypeCountEFX0 w y)
    (p : ℕ)
    (hcatch : 1 ≤ p → ∀ i j : ι, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + w i (f i)) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = f i then p else 0) := by
  induction p with
  | zero =>
      have heq : (fun i k => y i k + if k = f i then 0 else 0) = y := by
        funext i k
        simp
      rw [heq]
      exact hy
  | succ p ih =>
      cases p with
      | zero =>
          simpa using isTypeCountEFX0_add_subfavRound hfA hfavA hy (hcatch (by omega))
      | succ p' =>
          have hp1 : 1 ≤ p' + 1 := by omega
          have hy1 : IsTypeCountEFX0 w (fun i k => y i k + if k = f i then p' + 1 else 0) :=
            ih (fun _ => hcatch (by omega))
          let y1 : ι → Fin t → ℕ := fun i k => y i k + if k = f i then p' + 1 else 0
          have hcatch1 : ∀ i j : ι, typeVal (w i) (y1 j) ≤ typeVal (w i) (y1 i) + w i (f i) := by
            intro i j
            have hpos_fj : 1 ≤ y1 j (f j) := by
              dsimp [y1]
              simp
              omega
            have hefx := hy1 i j (f j) hpos_fj
            have hle := hfavA i (f j) (hfA j)
            linarith
          have hstep := isTypeCountEFX0_add_subfavRound hfA hfavA hy1 hcatch1
          have heq : (fun i k => y1 i k + if k = f i then 1 else 0) =
              (fun i k => y i k + if k = f i then p' + 1 + 1 else 0) := by
            funext i k
            dsimp [y1]
            by_cases hk : k = f i
            · simp [hk]; omega
            · simp [hk]
          rwa [heq] at hstep

/-- Automatic support version of `isTypeCountEFX0_add_subfavRound_mul`: if every nonempty bundle
`y j` already contains at least one item from `A`, then adding `p : ℕ` restricted sub-favorite
rounds preserves `IsTypeCountEFX0 w` unconditionally for all `p : ℕ`. -/
theorem isTypeCountEFX0_add_subfavRound_mul_of_support {ι : Type*} {t : ℕ}
    {w : ι → Fin t → ℤ} (hw : IsNonnegTypeProfile w)
    {A : Set (Fin t)} {f : ι → Fin t}
    (hfA : ∀ j : ι, f j ∈ A)
    (hfavA : ∀ i : ι, ∀ k ∈ A, w i k ≤ w i (f i))
    {y : ι → Fin t → ℕ} (hy : IsTypeCountEFX0 w y)
    (hsupp : ∀ j : ι, (∃ r ∈ A, 1 ≤ y j r) ∨ (∀ k : Fin t, y j k = 0))
    (p : ℕ) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = f i then p else 0) := by
  refine isTypeCountEFX0_add_subfavRound_mul hfA hfavA hy p (fun _ i j => ?_)
  rcases hsupp j with ⟨r, hrA, hyjr⟩ | hzero
  · have h1 := hy i j r hyjr
    have h2 := hfavA i r hrA
    linarith
  · have hyj0 : y j = fun _ => 0 := by
      funext k
      exact hzero k
    rw [hyj0, typeVal_zero]
    have h1 := typeVal_nonneg (hw i) (y i)
    have h2 := hw i (f i)
    linarith

/-- **Uniform Single-Type Shift Invariance (`isTypeCountEFX0_add_uniform_mul`)**:
Adding `r : ℕ` copies of a fixed good type `b : Fin t` to *every* agent's bundle preserves
`IsTypeCountEFX0 w` whenever `1 ≤ r` implies
`∀ i j, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + w i b`. -/
theorem isTypeCountEFX0_add_uniform_mul {ι : Type*} {t : ℕ}
    {w : ι → Fin t → ℤ} (b : Fin t)
    {y : ι → Fin t → ℕ} (hy : IsTypeCountEFX0 w y)
    (r : ℕ)
    (hcatch : 1 ≤ r → ∀ i j : ι, typeVal (w i) (y j) ≤ typeVal (w i) (y i) + w i b) :
    IsTypeCountEFX0 w (fun i k => y i k + if k = b then r else 0) := by
  exact isTypeCountEFX0_add_subfavRound_mul (A := ({b} : Set (Fin t))) (f := fun _ => b)
    (fun _ => rfl)
    (fun _ _ hk => by rw [Set.mem_singleton_iff.mp hk])
    hy r hcatch

/-- Column-sum preservation for `p` restricted sub-favorite rounds. -/
theorem isTypeCountAlloc_add_subfavRound_mul {ι : Type*} [Fintype ι] {t : ℕ}
    {m : Fin t → ℕ} {y : ι → Fin t → ℕ} (hy : IsTypeCountAlloc m y)
    (f : ι → Fin t) (p : ℕ) :
    IsTypeCountAlloc
      (fun k => m k + p * (Finset.univ.filter (fun i : ι => f i = k)).card)
      (fun i k => y i k + if k = f i then p else 0) := by
  intro k
  rw [Finset.sum_add_distrib, hy k]
  congr 1
  have hcnt : (∑ i : ι, if k = f i then p else 0) =
      p * (Finset.univ.filter (fun i : ι => f i = k)).card := by
    let Fk : Finset ι := Finset.univ.filter (fun i : ι => f i = k)
    calc (∑ i : ι, if k = f i then p else 0)
        = ∑ i ∈ Fk, (if k = f i then p else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ Fk) (fun i _ hi => ?_)
            have hne : k ≠ f i := by
              intro hEq
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hEq.symm⟩)
            simp [hne]
      _ = ∑ _i ∈ Fk, p := by
            refine Finset.sum_congr rfl (fun i hi => ?_)
            have hEq : k = f i := ((Finset.mem_filter.mp hi).2).symm
            simp [hEq]
      _ = Fk.card * p := by simp
      _ = p * Fk.card := Nat.mul_comm _ _
  exact hcnt

end SubFavoriteLifting

end TruthMines.AdditiveEFX
