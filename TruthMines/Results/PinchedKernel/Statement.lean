module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Algebra.Order.Field.Rat

/-! Complementary-degree kernel calculations on products.

The scalar matrix on pure summands is a complete graph coupled by a
projection. The matrices for adding projective lines have two diagonal
blocks −(J−I)/(2b−2) and two off-diagonal blocks J/(2b)+t(I−J/b).
We also allow cross terms through auxiliary coordinates. This is finite
dimensional linear algebra, without an assumption about geometric support. -/

@[expose] public section

namespace TruthMines.Results.PinchedKernel

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {ι : Type*} [Fintype ι]


/-- Equation of the pure copies after identifying a pairing with its dual. -/
def Pure (P : Module.End ℚ V) (x : ι → V) : Prop :=
  ∀ i, ((Fintype.card ι : ℚ) - 1) • x i = P ((∑ j, x j) - x i)

/-- Equation of a mixed block in the self-product. -/
def Mixed (n : ℕ) (T : Module.End ℚ V) (y : V) : Prop :=
  T y = ((n : ℚ) - 1) • y

/-- Entry of the perturbation at index i in the first half of the matrix. -/
def entry (t : ℚ) (x y : ι → V) (i : ι) : V :=
  let b : ℚ := Fintype.card ι
  (2*b-2)⁻¹ • (x i - ∑ j, x j) +
    (2*b)⁻¹ • (∑ j, y j) + t • (y i - b⁻¹ • (∑ j, y j))

/-- Kernel of the full two-half matrix (both constant and primitive rows). -/
def Pair (T : Module.End ℚ V) (t : ℚ) (x y : ι → V) : Prop :=
  (∀ i, (∑ j, x j) + (∑ j, y j) - x i + T (entry t x y i) = 0) ∧
  (∀ i, (∑ j, y j) + (∑ j, x j) - y i + T (entry t y x i) = 0)

/-- The two cross blocks. The sign from transposition can be absorbed into S.
The coefficients a+t b and c+t d represent a varying vector and a varying
functional with nonzero pairing of their derivatives. -/
def Cross {κ : Type*} [Fintype κ] {U : Type*} [AddCommGroup U] [Module ℚ U]
    (R : W →ₗ[ℚ] U) (S : U →ₗ[ℚ] W) (a b c d : κ → ℚ)
    (t : ℚ) (z : W) (w : κ → U) : Prop :=
  (∀ i, w i = (a i + t * b i) • R z) ∧
  z = ∑ i, (c i + t * d i) • S (w i)

/-- The self-product has only the prescribed diagonal kernel, uniformly
for every sufficiently large number of copies and arbitrary mixed block. -/
def Claim.product : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (P : Module.End ℚ V), (∀ v, P (P v) = P v) →
    ∀ T : Module.End ℚ W, ∃ n : ℕ, ∀ {ι : Type*} [Fintype ι], n ≤ Fintype.card ι →
      ∀ (x : ι → V) (y : W), Pure P x ∧ Mixed (Fintype.card ι) T y ↔
        (∃ v, P v = v ∧ ∀ i, x i = v) ∧ y = 0

/-- Adding a group of lines gives exactly the old kernel tensored with
the half-difference, for all but finitely many rational parameters. -/
def Claim.padding : Prop :=
  ∀ {V W U : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [AddCommGroup U] [Module ℚ U]
    {ι κ : Type*} [Fintype ι] [Fintype κ], 2 ≤ Fintype.card ι →
    ∀ (T : Module.End ℚ V) (R : W →ₗ[ℚ] U) (S : U →ₗ[ℚ] W) (a b c d : κ → ℚ),
      (∑ i, d i * b i) ≠ 0 →
      ∃ E : Set ℚ, E.Finite ∧ ∀ t ∉ E, ∀ (x y : ι → V) (z : W) (w : κ → U),
        Pair T t x y ∧ Cross R S a b c d t z w ↔
          (∃ v, v + T v = 0 ∧ ∀ i, x i = v ∧ y i = -v) ∧ z = 0 ∧ w = 0

/-- A well-scaled parameter exists in any sufficiently small interval.
The two inequalities control the absolute values of both off-diagonal entries. -/
def Claim.interval : Prop :=
  ∀ (b : ℚ), 1 < b → ∀ (E : Set ℚ), E.Finite → ∀ ε : ℚ, 0 < ε →
    ∃ t ∉ E, 0 < t ∧ t < ε ∧
      |(2*b)⁻¹ + t * (1 - b⁻¹)| ≤ (2*b-2)⁻¹ ∧
      |(2*b)⁻¹ - t * b⁻¹| ≤ (2*b-2)⁻¹

end TruthMines.Results.PinchedKernel
