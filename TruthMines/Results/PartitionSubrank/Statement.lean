module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Core.Algebra.PartitionRank

/-!
# Statements for Partition Rank from Subrank and Multilinear Ramsey Numbers

Defines `grid`, `Complete`, `unitTable`, `HasUnit`, `subrank`, `Words`, `OrderedComplete`,
`OrderedZero`, `choices`, and `threshold`, together with the partition-rank/subrank bounds,
extremal construction, and multilinear Ramsey claims.
-/

@[expose] public noncomputable section

open Finset Module
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank

variable {n r : ℕ} {B ι ο K : Type} [Field K]

/-- All outputs of the specified Cartesian product of input vectors. -/
def grid [Fintype ι] (T : Tensor n ι ο K) (y : Fin n → B → ι → K) (j : Fin n → B) :=
  contract T (fun i => y i (j i))

/-- The box can carry every table of output values after postcomposition. -/
def Complete [Fintype ι] (T : Tensor n ι ο K) (B : Type) : Prop :=
  ∃ y : Fin n → B → ι → K, LinearIndependent K (grid T y)

def unitTable (K : Type) [Field K] (n r : ℕ) : Tensor n (Fin r) (Fin r) K :=
  fun j k => if j = fun _ => k then 1 else 0

def HasUnit [Fintype ι] (T : Tensor n ι ο K) (r : ℕ) : Prop :=
  ∃ (y : Fin n → Fin r → ι → K) (L : (ο → K) →ₗ[K] (Fin r → K)),
    ∀ j, L (grid T y j) = unitTable K n r j

def subrank [Fintype ι] (T : Tensor n ι ο K) : ℕ := sSup {r | HasUnit T r}

abbrev Words (n r : ℕ) := {s : Finset (Fin r) // s.card = n}

/-- On one independent `r`-tuple of vectors, the values on all increasing
`n`-tuples are linearly independent. -/
def OrderedComplete [Fintype ι] (T : Tensor n ι ο K) (r : ℕ) : Prop :=
  ∃ y : Fin r → ι → K, LinearIndependent K y ∧
    LinearIndependent K (fun j : Words n r =>
      contract T (fun i => y (j.val.orderEmbOfFin j.property i)))

def OrderedZero [Fintype ι] (T : Tensor n ι ο K) (s : ℕ) : Prop :=
  ∃ v : Fin s → ι → K, LinearIndependent K v ∧
    ∀ f : Fin n → Fin s, StrictMono f → ∀ o, contract T (fun i => v (f i)) o = 0

def choices (s n : ℕ) := (s - 1).choose (min (n - 1) ((s - 1) / 2))

def threshold (n s t : ℕ) :=
  max t (((t + n).choose n - 2 ^ n) * choices s n + s)

/-! ## Claims -/

/-- Absence of a complete box of side `|B|` bounds partition rank by `(|B| + 1)^n - 2^n`. -/
def Claim.bound : Prop :=
  ∀ {n : ℕ} {B ι ο K : Type} [Field K] [Infinite K] [Fintype ι] [Fintype B],
    0 < n → ∀ (T : Tensor n ι ο K), ¬ Complete T B →
      rank T + 2 ^ n ≤ (Fintype.card B + 1) ^ n

/-- A complete box restricts to every target table of the same shape after postcomposition. -/
def Claim.universal : Prop :=
  ∀ {n : ℕ} {B ι ο K : Type} [Field K] [Fintype ι] {T : Tensor n ι ο K},
    Complete T B →
    ∃ y : Fin n → B → ι → K, ∀ (D : Type) (W : Tensor n B D K),
      ∃ L : (ο → K) →ₗ[K] (D → K), ∀ j, L (grid T y j) = W j

/-- Partition rank bound from ordinary subrank over any infinite field:
`PR(T) + 2^n ≤ (Q(T) + 2)^n`. -/
def Claim.subrank_bound : Prop :=
  ∀ {n : ℕ} {ι ο K : Type} [Field K] [Fintype ι] [Fintype ο] [Infinite K],
    0 < n → ∀ (T : Tensor n ι ο K),
      rank T + 2 ^ n ≤ (subrank T + 2) ^ n

/-- The unit diagonal tensor of size `N` has partition rank `N`. -/
def Claim.diagonal_full : Prop :=
  ∀ {n : ℕ} (K : Type) [Field K], 0 < n → ∀ (N : ℕ),
    rank (unitTable K n N) = N

/-- Sharp leading constant for box completeness: there exists a tensor of rank `r^n - 1`
with no complete box of side `r`. -/
def Claim.extremal : Prop :=
  ∀ {n : ℕ} (K : Type) [Field K], 0 < n → ∀ (r : ℕ), 0 < r →
    ∃ T : Tensor n (Fin (r ^ n - 1)) (Fin (r ^ n - 1)) K,
      rank T + 1 = r ^ n ∧ ¬ Complete T (Fin r)

/-- Ordered completeness partition-rank bound: `rank T + 2^n ≤ C(r + n, n)`. -/
def Claim.ordered_bound : Prop :=
  ∀ {n r : ℕ} {ι ο K : Type} [Field K] [Fintype ι] [Infinite K],
    0 < n → r ≤ Fintype.card ι → ∀ (T : Tensor n ι ο K), ¬ OrderedComplete T r →
      rank T + 2 ^ n ≤ (r + n).choose n

/-- Ordered multilinear Ramsey dichotomy. -/
def Claim.ordered_ramsey : Prop :=
  ∀ {n s t : ℕ} {ι ο K : Type} [Field K] [Fintype ι] [Infinite K] [Fintype ο],
    0 < n → ∀ (T : Tensor n ι ο K), threshold n s t ≤ Fintype.card ι →
      OrderedZero T s ∨ OrderedComplete T t

/-- Ordinary box multilinear Ramsey bound on coordinate spaces. -/
def Claim.box_ramsey : Prop :=
  ∀ {n s t : ℕ} {ι ο K : Type} [Field K] [Fintype ι] [Infinite K] [Fintype ο],
    0 < n → ∀ (F : MultilinearMap K (fun _ : Fin n => ι → K) (ο → K)),
      ((t + 1) ^ n - 2 ^ n) * s ^ (n - 1) + s ≤ Fintype.card ι →
      (∃ v : Fin n → Fin s → ι → K, (∀ i, LinearIndependent K (v i)) ∧
        ∀ x : Fin n → ι → K, (∀ i, x i ∈ Submodule.span K (Set.range (v i))) → F x = 0) ∨
      (∃ y : Fin n → Fin t → ι → K, (∀ i, LinearIndependent K (y i)) ∧
        LinearIndependent K (fun f : Fin n → Fin t => F (fun i => y i (f i))))

/-- Alternating multilinear Ramsey bound in every characteristic. -/
def Claim.alternating_ramsey : Prop :=
  ∀ {n s t : ℕ} {ι ο K : Type} [Field K] [Fintype ι] [Infinite K] [Fintype ο],
    0 < n → ∀ (F : (ι → K) [⋀^Fin n]→ₗ[K] (ο → K)),
      threshold n s t ≤ Fintype.card ι →
      (∃ v : Fin s → ι → K, LinearIndependent K v ∧
        ∀ x : Fin n → ι → K, (∀ i, x i ∈ Submodule.span K (Set.range v)) → F x = 0) ∨
      (∃ y : Fin t → ι → K, LinearIndependent K y ∧
        LinearIndependent K (fun j : Words n t => F (y ∘ j.val.orderEmbOfFin j.property)))

/-- Ordinary multilinear Ramsey bound for arbitrary finite-dimensional vector spaces of
unequal dimensions. -/
def Claim.rectangular_ramsey : Prop :=
  ∀ {n s t : ℕ} {K : Type} [Field K] [Infinite K]
    {V : Fin n → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] {W : Type} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W],
    0 < n → ∀ (F : MultilinearMap K V W),
      (∀ i, ((t + 1) ^ n - 2 ^ n) * s ^ (n - 1) + s ≤ finrank K (V i)) →
      (∃ v : ∀ i, Fin s → V i, (∀ i, LinearIndependent K (v i)) ∧
        ∀ x : ∀ i, V i, (∀ i, x i ∈ Submodule.span K (Set.range (v i))) → F x = 0) ∨
      (∃ y : ∀ i, Fin t → V i, (∀ i, LinearIndependent K (y i)) ∧
        LinearIndependent K (fun f : Fin n → Fin t => F (fun i => y i (f i))))

end TruthMines.Results.PartitionSubrank
