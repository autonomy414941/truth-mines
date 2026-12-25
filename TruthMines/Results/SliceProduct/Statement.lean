module

public import TruthMines.Core.Algebra.SliceRank
public import TruthMines.Core.FieldTheory.InseparableGeneration

/-!
# Statements for Ordinary Slice Rank of Kronecker Squares

Declares `kron`, `mult`, `FieldTable`, `DescentBound`, `ProductBound`,
`SquareBound`, and the claims for exact scalar-restriction / Kronecker identities
(`Claim.restriction`, `Claim.kronecker`, `Claim.full`), quantitative Kronecker
square losses (`Claim.square_bounds`, `Claim.failure`, `Claim.counterexample`),
uniform descent (`Claim.descent`), and the imperfect-field classification
(`Claim.classification`).
-/

@[expose] public section

namespace TruthMines.Results.SliceProduct

open Finset Module Core.Algebra.SliceRank Core.FieldTheory.InseparableGeneration

noncomputable section

def kron {K S I J : Type} [Field K] (T : (S → I) → K) (U : (S → J) → K) (f : S → I × J) : K :=
  T (fun i => (f i).1) * U (fun i => (f i).2)

def mult {K L J : Type} [Field K] [Field L] [Algebra K L]
    (S : Type) [Fintype S] (D : L →ₗ[K] K) (b : Basis J K L) (f : S → J) : K :=
  D (∏ i, b (f i))

def FieldTable {K I : Type} [Field K] {d : ℕ} (T : (Fin d → I) → K) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
    (D : L →ₗ[K] K) (b : Basis I K L), D ≠ 0 ∧ T = mult (Fin d) D b

def DescentBound (d : ℕ) [NeZero d] (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (I L : Type) [Fintype I] [Field L] [Algebra K L]
    (T : (Fin d → I) → K), sliceRank T ≤ C * sliceRank (change L T)

def ProductBound (d : ℕ) [NeZero d] (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (I J : Type) [Fintype I] [Fintype J]
    (T : (Fin d → I) → K) (U : (Fin d → J) → K),
    FieldTable U → sliceRank T * sliceRank U ≤ C * sliceRank (kron T U)

def SquareBound (d : ℕ) [NeZero d] (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (N : ℕ) (T : (Fin d → Fin N) → K), FieldTable T →
    sliceRank T = N → sliceRank T * sliceRank T ≤ C * sliceRank (kron T T)

def Claim.restriction : Prop :=
  ∀ {K L S I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]
    [Fintype S] [DecidableEq S] [FiniteDimensional K L] [Nontrivial S]
    (D : L →ₗ[K] K), D ≠ 0 → ∀ (e : (J → K) ≃ₗ[K] (I → L))
    (B : (S → I) → L) (T : (S → J) → K),
    (∀ x, form T x = D (form B (e ∘ x))) →
    sliceRank T = finrank K L * sliceRank B

def Claim.kronecker : Prop :=
  ∀ {K L S I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]
    [Fintype S] [DecidableEq S] [FiniteDimensional K L] [Nontrivial S]
    (T : (S → I) → K) (D : L →ₗ[K] K), D ≠ 0 → ∀ (b : Basis J K L),
    sliceRank (kron T (mult S D b)) = finrank K L * sliceRank (change L T)

def Claim.full : Prop :=
  ∀ {K L J : Type} [Field K] [Field L] [Algebra K L] [Fintype J] [FiniteDimensional K L]
    (S : Type) [Fintype S] [DecidableEq S] [Nontrivial S]
    (D : L →ₗ[K] K), D ≠ 0 → ∀ (b : Basis J K L),
    sliceRank (mult S D b) = finrank K L

def Claim.square_bounds : Prop :=
  ∀ {K : Type} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p] [NeZero d],
    3 ≤ d → (¬ ∃ b : List K, Generates p b) → ∀ (m : ℕ),
    ∃ T : (Fin d → Fin (p ^ (3 * m))) → K, FieldTable T ∧ sliceRank T = p ^ (3 * m) ∧
      sliceRank (kron T T) * 32 ^ m ≤ 3 * ((p ^ (3 * m)) ^ 2 * 27 ^ m)

def Claim.failure : Prop :=
  ∀ {K : Type} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p] [NeZero d],
    3 ≤ d → (¬ ∃ b : List K, Generates p b) → ∀ (C : ℕ),
    ∃ (N : ℕ) (T : (Fin d → Fin N) → K), FieldTable T ∧ sliceRank T = N ∧
      C * sliceRank (kron T T) < sliceRank T * sliceRank T

def Claim.counterexample : Prop :=
  ∀ {d : ℕ} [NeZero d] (p : ℕ) [Fact p.Prime], 3 ≤ d → ∀ (C : ℕ),
    ∃ (N : ℕ) (T : (Fin d → Fin N) → RationalField p), FieldTable T ∧ sliceRank T = N ∧
      C * sliceRank (kron T T) < sliceRank T * sliceRank T

def Claim.descent : Prop :=
  ∀ {K I : Type} [Field K] [Fintype I] {d p : ℕ}
    [NeZero d] [Infinite K] [Fact p.Prime] [CharP K p]
    (L : Type) [Field L] [Algebra K L]
    (b : List K), Generates p b → ∀ (T : (Fin d → I) → K),
    sliceRank T ≤ d ^ (b.length + 1) * sliceRank (change L T)

def Claim.classification : Prop :=
  ∀ {K : Type} [Field K] {d p : ℕ} [NeZero d] [Fact p.Prime] [CharP K p] [Infinite K],
    3 ≤ d →
    (DescentBound d K ↔ ∃ b : List K, Generates p b) ∧
    (ProductBound d K ↔ ∃ b : List K, Generates p b) ∧
    (SquareBound d K ↔ ∃ b : List K, Generates p b)

end
end TruthMines.Results.SliceProduct
