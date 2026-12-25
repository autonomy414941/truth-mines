module

public import TruthMines.Core.Algebra.PartitionRank
public import TruthMines.Core.FieldTheory.InseparableGeneration
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Statements for Partition and Schmidt Rank Over Imperfect Fields

Declares Schmidt rank decompositions (`Products`, `schmidt`), partition-rank and
Schmidt-rank stability (`Stable`, `SchmidtStable`), and the five main results
(`Claim.bounds`, `Claim.classification`, `Claim.counterexample`,
`Claim.schmidt_classification`, `Claim.akz`).
-/

@[expose] public section

open Finset MvPolynomial
open TruthMines.Core.Algebra.PartitionRank
  TruthMines.Core.FieldTheory.InseparableGeneration

namespace TruthMines.Results.PartitionStability

noncomputable section

/-- At most r products of polynomials of degree strictly below d. -/
def Products {V K : Type} [Field K] (d : ℕ) (P : MvPolynomial V K) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (L R : I → MvPolynomial V K), Fintype.card I ≤ r ∧
    (∀ i, (L i).totalDegree < d ∧ (R i).totalDegree < d) ∧ P = ∑ i, L i * R i

/-- Used for forms of degree d, including zero, with d ≥ 2. -/
def schmidt {V K : Type} [Field K] (d : ℕ) (P : MvPolynomial V K) := sInf {r | Products d P r}

/-- A single field-dependent comparison, uniform in all dimensions. -/
def Stable (n : ℕ) (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι ο : Type) [Fintype ι] [Fintype ο] (T : Tensor n ι ο K),
    rank T ≤ C * rank (change (AlgebraicClosure K) T)

def SchmidtStable (n : ℕ) (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι ο : Type) [Fintype ι] [Fintype ο] (T : Tensor n ι ο K),
    schmidt (n + 1) (multilinear T) ≤
      C * schmidt (n + 1) (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (multilinear T))

/-- Quantitative partition-rank separation over fields not finitely generated over their
p-th powers. -/
def Claim.bounds : Prop :=
  ∀ {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] [CharP K p],
    2 ≤ n → (¬ ∃ b : List K, Generates p b) → ∀ (m : ℕ),
      ∃ T : Tensor n (Fin (p ^ (3 * m))) (Fin (p ^ (3 * m))) K,
        p ^ (3 * m) ≤ rank T ∧ rank (change (AlgebraicClosure K) T) * 32 ^ m ≤
          3 * (p ^ (3 * m) * 27 ^ m)

/-- Partition-rank stability is equivalent to finite generation over the subfield of
p-th powers. -/
def Claim.classification : Prop :=
  ∀ {n p : ℕ} {K : Type} [Field K] [Infinite K] [Fact p.Prime] [CharP K p],
    2 ≤ n → (Stable n K ↔ ∃ b : List K, Generates p b)

/-- One fixed counterexample field per characteristic works simultaneously for all
tensor orders at least three. -/
def Claim.counterexample : Prop :=
  ∀ {n : ℕ} (p : ℕ) [Fact p.Prime], 2 ≤ n → ∀ (C : ℕ),
    ∃ (N : ℕ) (T : Tensor n (Fin N) (Fin N) (RationalField p)),
      C * rank (change (AlgebraicClosure (RationalField p)) T) < rank T

/-- The same criterion for the Schmidt formulation of stability, allowing arbitrary
lower-degree products in both decompositions. -/
def Claim.schmidt_classification : Prop :=
  ∀ {n p : ℕ} {K : Type} [Field K] [Infinite K] [Fact p.Prime] [CharP K p],
    2 ≤ n → (SchmidtStable n K ↔ ∃ b : List K, Generates p b)

/-- Negative answer to Adiprasito–Kazhdan–Ziegler Conjecture 1.7 in each order at least
three, with the ground field fixed. -/
def Claim.akz : Prop :=
  ∀ {n : ℕ} (p : ℕ) [Fact p.Prime], 2 ≤ n → ∀ (C : ℕ),
    ∃ (N : ℕ) (T : Tensor n (Fin N) (Fin N) (RationalField p)),
      (multilinear T).IsHomogeneous (n + 1) ∧
      C * schmidt (n + 1) (MvPolynomial.map
        (algebraMap (RationalField p) (AlgebraicClosure (RationalField p))) (multilinear T)) <
      schmidt (n + 1) (multilinear T)

end

end TruthMines.Results.PartitionStability
