module

public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Combinatorics.Matroid.Minor.Restrict
public import Mathlib.Data.Fintype.Perm

/-!
# Statement: Circulant Band, Common-Flag, and Paving Matroid Rota Basis Theorems

Public specification of the four unconditional matroid Rota basis theorems:
1. `Claim.allLengthCirculantRank3RotaDecomposition`
2. `Claim.offlineCommonFlagRankIncrementLe3Rota`
3. `Claim.allLengthMultiPavingCirculantBandRota`
4. `Claim.offlineCommonFlagPavingOrLe3Rota`
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RotasBasisConjecture

open Matroid

/-- Cyclic subtraction `(j - s) mod (n + 1)` on `Fin (n + 1)`. -/
def cycSub {n : ℕ} (j : Fin (n + 1)) (s : ℕ) : Fin (n + 1) :=
  ⟨(j.1 + (n + 1) - s % (n + 1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- **Circulant Rectangular Rota Basis Property** of width `r` and cyclic length `n + 1` for
`N : Matroid α`: any `n + 1` injective enumerations of rank-`r` bases of `N` can be permuted row by
row so that all `n + 1` circulant diagonal windows `s ↦ A (cycSub j s) (π (cycSub j s) s)` are
injective enumerations of bases of `N`. -/
def HasCirculantBandDecomposition {α : Type*} (N : Matroid α) (r n : ℕ) : Prop :=
  ∀ A : Fin (n + 1) → Fin r → α,
    (∀ i : Fin (n + 1), Function.Injective (A i) ∧ N.IsBase (Set.range (A i))) →
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        N.IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)))

/-- A contiguous additive decomposition of `Fin (n + 1)` into `k` blocks of widths `r : Fin k → ℕ`
with cumulative prefix offsets `offset : Fin k → ℕ`. -/
structure ContiguousBlockDecomp (k : ℕ) (r : Fin k → ℕ) (n : ℕ) where
  offset : Fin k → ℕ
  equiv : (Σ s : Fin k, Fin (r s)) ≃ Fin (n + 1)
  val_equiv : ∀ (s : Fin k) (u : Fin (r s)), (equiv ⟨s, u⟩).1 = offset s + u.1

/-- A matroid `M : Matroid α` is a **paving matroid** (Welsh 1976; Oxley 1992; Geelen–Humphries
2006) if every circuit of `M` has cardinality at least the rank of `M`, expressed without
finiteness assumptions as `B.encard ≤ C.encard` for every circuit `C` and every base `B` of `M`. -/
def IsPaving {α : Type*} (M : Matroid α) : Prop :=
  ∀ ⦃C : Set α⦄, M.IsCircuit C → ∀ ⦃B : Set α⦄, M.IsBase B → B.encard ≤ C.encard

namespace Claim

/-- **All-Length Circulant Rank-3 Rectangular Rota Decomposition**:
every abstract matroid `M` and every cyclic length `m = n + 1` admit a circulant `3`-band Rota
decomposition `HasCirculantBandDecomposition M 3 n`. -/
def allLengthCirculantRank3RotaDecomposition : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), HasCirculantBandDecomposition M 3 n

/-- **Offline Common-Flag Rota Basis Theorem for Quotient Rank Increments `≤ 3`**:
for every abstract matroid `M`, every contiguous block decomposition `D` into increments
`1 ≤ r_s ≤ 3`, and every `n + 1` bases of `M` adapted to a common `k`-step flag, `B` admits a full
`(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`. -/
def offlineCommonFlagRankIncrementLe3Rota : Prop :=
  ∀ (M : Matroid ℕ) {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n),
    (∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 3) →
    ∀ {F : Fin (k + 1) → Set ℕ}, F 0 = ∅ →
      (∀ s : Fin k, F s.castSucc ⊆ F s.succ) →
      ∀ (B : Fin (n + 1) → Fin (n + 1) → ℕ),
        M.IsBase (Set.range (B 0)) →
        Set.range (B 0) ⊆ F (Fin.last k) →
        (∀ (i : Fin (n + 1)) (s : Fin k),
          Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
          ((M ↾ F s.succ) ／ F s.castSucc).IsBase
            (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)))) →
        ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
          ∀ j : Fin (n + 1),
            Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
            M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j)))

/-- **Multi-Matroid All-Length Circulant Rectangular Rota Theorem for Paving Matroids**:
for every rank `r ≥ 3`, every cyclic length `m = n + 1`, every `n + 1` pairwise disjoint injective
`r`-element row enumerations `A : Fin (n + 1) → Fin r → ℕ`, and every `(n + 1)`-tuple of rank-`r`
paving matroids `M : Fin (n + 1) → Matroid ℕ` containing all rows in their ground sets with
`(M i).IsBase (Set.range (A i))`, there exist row permutations `π : Fin (n + 1) → Equiv.Perm (Fin r)`
making every circulant `r`-window an injective base of `M j`. -/
def allLengthMultiPavingCirculantBandRota : Prop :=
  ∀ {r : ℕ}, 3 ≤ r → ∀ (n : ℕ) (A : Fin (n + 1) → Fin r → ℕ) (M : Fin (n + 1) → Matroid ℕ),
    (∀ i : Fin (n + 1), Function.Injective (A i) ∧ (M i).IsBase (Set.range (A i))) →
    (∀ i : Fin (n + 1), IsPaving (M i)) →
    (∀ i l : Fin (n + 1), Set.range (A l) ⊆ (M i).E) →
    (Pairwise fun i₁ i₂ => Disjoint (Set.range (A i₁)) (Set.range (A i₂))) →
    ∃ π : Fin (n + 1) → Equiv.Perm (Fin r),
      ∀ j : Fin (n + 1),
        Function.Injective (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)) ∧
        (M j).IsBase (Set.range (fun s : Fin r => A (cycSub j s.1) (π (cycSub j s.1) s)))

/-- **Unbounded-Increment Offline Common-Flag Rota Basis Theorem for Paving and Rank-`≤ 3`
Quotients**:
for every abstract matroid `M`, every contiguous block decomposition `D` into positive rank
increments `1 ≤ r_s`, and every `n + 1` bases `B` of `M` adapted to a common `k`-step flag such
that each step `s` either has `r_s ≤ 3` or has a paving minor quotient
`IsPaving ((M ↾ F_{s+1}) ／ F_s)` with pairwise disjoint step-`s` row slices, `B` admits a full
`(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`. -/
def offlineCommonFlagPavingOrLe3Rota : Prop :=
  ∀ (M : Matroid ℕ) {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n),
    (∀ s : Fin k, 1 ≤ r s) →
    ∀ {F : Fin (k + 1) → Set ℕ}, F 0 = ∅ →
      (∀ s : Fin k, F s.castSucc ⊆ F s.succ) →
      ∀ (B : Fin (n + 1) → Fin (n + 1) → ℕ),
        M.IsBase (Set.range (B 0)) →
        Set.range (B 0) ⊆ F (Fin.last k) →
        (∀ (i : Fin (n + 1)) (s : Fin k),
          Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
          ((M ↾ F s.succ) ／ F s.castSucc).IsBase
            (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)))) →
        (∀ s : Fin k,
          r s ≤ 3 ∨
            (IsPaving ((M ↾ F s.succ) ／ F s.castSucc) ∧
              Pairwise fun i₁ i₂ : Fin (n + 1) =>
                Disjoint (Set.range (fun u : Fin (r s) => B i₁ (D.equiv ⟨s, u⟩)))
                  (Set.range (fun u : Fin (r s) => B i₂ (D.equiv ⟨s, u⟩))))) →
        ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
          ∀ j : Fin (n + 1),
            Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
            M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j)))

end Claim

end TruthMines.Results.RotasBasisConjecture
