module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Cauchy matrices with different spaces of coefficients in different columns.

A descending flag of subspaces S_i carries a common bilinear pairing B.
Row i is tested only against S_i. A weighted Cauchy matrix still admits a
single triangular change of coordinates which splits all such kernels into
their individual radicals, simultaneously for all flags and pairings.

The shifted Hilbert case occurs on a projective bundle after moving
powers of the polarization to the input classes. No hypotheses on
algebraic cycles or varieties enter the matrix statements. -/

@[expose] public section

namespace TruthMines.Results.FilteredCauchy

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {n : ℕ} {x y w : ℕ → K}


/-- Nondegenerate data on the first n slots, including column weights. -/
structure Data (n : ℕ) (x y w : ℕ → K) : Prop where
  left : Set.InjOn x (Set.Iio n)
  right : Set.InjOn y (Set.Iio n)
  weight : ∀ j < n, w j ≠ 0
  denominator : ∀ i < n, ∀ j < n, x i + y j ≠ 0

/-- Entry in row r after eliminating the first i columns. -/
def coeff (x y w : ℕ → K) (i r j : ℕ) : K :=
  w j / (x r + y j) * ∏ a ∈ range i, ((y j - y a) / (x a + y j))

/-- Upper triangular transform of the first n columns, identity on the tail. -/
def transform (n : ℕ) (x y w : ℕ → K) (v : ℕ → V) (i : ℕ) : V :=
  if i < n then ∑ j ∈ range n, coeff x y w i i j • v j else v i

/-- The finite coupled equations, without imposing flag membership. -/
def System (n : ℕ) (x y w : ℕ → K) (S : ℕ → Submodule K V)
    (B : V →ₗ[K] V →ₗ[K] K) (v : ℕ → V) : Prop :=
  ∀ i < n, ∀ z ∈ S i, ∑ j ∈ range n, w j / (x i + y j) * B (v j) z = 0

/-- The equations for membership in each individual left radical. -/
def Separate (n : ℕ) (S : ℕ → Submodule K V) (B : V →ₗ[K] V →ₗ[K] K)
    (v : ℕ → V) : Prop :=
  ∀ i < n, ∀ z ∈ S i, B (v i) z = 0

/-- One explicit linear equivalence works for all descending flags and
all pairings, including singular ones. It preserves the flag conditions in
both directions and splits the system. There is no dimension restriction. -/
def Claim.split : Prop :=
  ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (n : ℕ)
    (x y w : ℕ → K), Data n x y w →
    ∃ L : (ℕ → V) ≃ₗ[K] (ℕ → V), (∀ v, L v = transform n x y w v) ∧
      ∀ S : ℕ → Submodule K V, Antitone S → ∀ v : ℕ → V,
        ((∀ i < n, v i ∈ S i) ↔ (∀ i < n, L v i ∈ S i)) ∧
        ∀ B : V →ₗ[K] V →ₗ[K] K, System n x y w S B v ↔ Separate n S B (L v)

/-- For the scaled shifted Hilbert matrix, when all the proper tail
restrictions are nondegenerate, the first slot contains the entire radical. -/
def Claim.hilbert : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℚ V] (n s : ℕ), 0 < n →
    ∀ (q : ℚ), q ≠ 0 → ∀ (S : ℕ → Submodule ℚ V), Antitone S →
    ∀ (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ),
      (∀ i, 0 < i → i < n → ∀ v ∈ S i, (∀ z ∈ S i, B v z = 0) → v = 0) →
      ∀ (v : ℕ → V), (∀ i < n, v i ∈ S i) →
        ((∀ i < n, ∀ z ∈ S i, ∑ j ∈ range n,
          q^(s+i+j) / (↑(s+i+j) + 1) * B (v j) z = 0) ↔
          (∀ z ∈ S 0, B (v 0) z = 0) ∧ (∀ i, 0 < i → i < n → v i = 0))

end TruthMines.Results.FilteredCauchy
