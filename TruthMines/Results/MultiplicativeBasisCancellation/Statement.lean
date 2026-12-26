/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-! A nonassociative algebra here is exactly a vector space with a bilinear
multiplication, as in Kaygorodov--Khudoyberdiyev--Yusupov, Question 8.
Neither associativity nor an identity element is imposed. -/

@[expose] public section
namespace TruthMines.Results.MultiplicativeBasisCancellation

open Module

noncomputable section

abbrev BilinearProduct (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] V

/-- The ordinary (not necessarily strictly) multiplicative basis of the
paper: each basis-vector product is a scalar multiple of one basis vector. -/
def HasMultiplicativeBasis {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (μ : BilinearProduct K V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (b : Basis I K V),
    ∀ i j : I, ∃ (k : I) (c : K), μ (b i) (b j) = c • b k

/-- The genuine direct sum algebra, with componentwise multiplication. -/
def directProduct {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (μ : BilinearProduct K V) (ν : BilinearProduct K W) :
    BilinearProduct K (V × W) :=
  LinearMap.mk₂ K (fun x y => (μ x.1 y.1, ν x.2 y.2))
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)
    (by intros; ext <;> simp)

/-- The idempotent one-dimensional summand. -/
def scalarProduct (K : Type) [Field K] : BilinearProduct K K :=
  LinearMap.mk₂ K (· * ·) (by intros; ring) (by intros; simp [smul_eq_mul,mul_assoc])
    (by intros; ring) (by intros; simp [smul_eq_mul]; ring)

/-- Sharp answer to the cancellation question for a one-dimensional
summand: cancellation for a zero-product summand, and failure for an
idempotent summand in every dimension at least three (but not below). -/
def Claim.main : Prop :=
  (∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (μ : BilinearProduct K V),
    HasMultiplicativeBasis (directProduct μ (0 : BilinearProduct K W)) →
      HasMultiplicativeBasis μ) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (μ : BilinearProduct ℂ V), finrank ℂ V ≤ 2 →
      HasMultiplicativeBasis (directProduct μ (scalarProduct ℂ)) →
        HasMultiplicativeBasis μ) ∧
  (∀ m : ℕ, ∃ μ : BilinearProduct ℂ ((Fin 3 → ℂ) × (Fin m → ℂ)),
    ¬HasMultiplicativeBasis μ ∧ HasMultiplicativeBasis (directProduct μ (scalarProduct ℂ)))

end
end TruthMines.Results.MultiplicativeBasisCancellation
