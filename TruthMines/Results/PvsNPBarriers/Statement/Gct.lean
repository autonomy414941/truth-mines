module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

set_option autoImplicit false

/-!
# Vocabulary for GCT Orbit-Closure Blindness and Determinantal Complexity Gaps

Defines `HasFreeRankOneCokernel`, the `(2d - 1) × (2d - 1)` two-path ABP matrix and polynomial,
the `3 × 3` odd-skew border pencil and cubic form `Q_{3,0}`, the `(k + 7) × (k + 7)` padded
odd-skew matrix and form, cubic-monomial coordinate extraction, linear-form matrices, and the
universal nine-variable odd-skew cubic form.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.PvsNPBarriers

/-- Free rank-one cokernel condition `coker_{S/(f)}(M mod f) ≃_{S/(f)} S/(f)` for a square matrix
`M` over a commutative ring `S` modulo the principal ideal `(f)`. -/
abbrev HasFreeRankOneCokernel {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]
    (f : S) (M : Matrix ι ι S) : Prop :=
  let I := Ideal.span ({f} : Set S)
  Nonempty
    (((ι → (S ⧸ I)) ⧸ LinearMap.range ((Ideal.Quotient.mk I).mapMatrix M).mulVecLin) ≃ₗ[S ⧸ I]
      (S ⧸ I))

/-- Index set of size `2 * (k + 2) - 1 = 2 * k + 3` for the degree-`d = k + 2` two-path ABP
determinantal sharpness matrix (`arXiv:2611.03554v1`, §3.2 Eq. (4)). -/
abbrev TwoPathIndex (k : ℕ) : Type :=
  Unit ⊕ (Fin (k + 1) ⊕ Fin (k + 1))

/-- Upper-bidiagonal `(k + 1) × (k + 1)` path matrix `H_z` with `1`s on the diagonal and
`-z_{i + 1}` on the superdiagonal. -/
def chainUpperMatrix {S : Type*} [CommRing S] {k : ℕ}
    (z : Fin (k + 2) → S) : Matrix (Fin (k + 1)) (Fin (k + 1)) S :=
  fun i j =>
    if i = j then 1
    else if i.val + 1 = j.val then - z i.succ
    else 0

/-- Block-diagonal `(2k + 2) × (2k + 2)` matrix `H = diag(H_x, H_y)`. -/
def twoPathBlockH {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) (Fin (k + 1) ⊕ Fin (k + 1)) S :=
  Matrix.fromBlocks (chainUpperMatrix x) 0 0 (chainUpperMatrix y)

/-- Top border row `aᵀ = (x_0 e_0ᵀ, y_0 e_0ᵀ)` of the two-path ABP matrix. -/
def twoPathRowA {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    Matrix Unit (Fin (k + 1) ⊕ Fin (k + 1)) S :=
  fun _ idx =>
    match idx with
    | Sum.inl j => if j = 0 then x 0 else 0
    | Sum.inr j => if j = 0 then y 0 else 0

/-- Left border column `b = (x_{k + 1} e_k, y_{k + 1} e_k)ᵀ` of the two-path ABP matrix. -/
def twoPathColB {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) :
    Matrix (Fin (k + 1) ⊕ Fin (k + 1)) Unit S :=
  fun idx _ =>
    match idx with
    | Sum.inl i => if i = Fin.last k then x (Fin.last (k + 1)) else 0
    | Sum.inr i => if i = Fin.last k then y (Fin.last (k + 1)) else 0

/-- The `(2d - 1) × (2d - 1)` (`d = k + 2`) two-path ABP sharpness matrix `M_d`
(`arXiv:2611.03554v1`, §3.2 Eq. (4)). -/
def twoPathAbpMatrix {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) : Matrix (TwoPathIndex k) (TwoPathIndex k) S :=
  Matrix.fromBlocks (0 : Matrix Unit Unit S) (twoPathRowA x y) (- twoPathColB x y)
    (twoPathBlockH x y)

/-- The degree-`d = k + 2` two-path polynomial `g_d = ∏ x_i + ∏ y_i`. -/
def twoPathPolynomial {S : Type*} [CommRing S] {k : ℕ}
    (x y : Fin (k + 2) → S) : S :=
  (∏ i : Fin (k + 2), x i) + (∏ i : Fin (k + 2), y i)

/-- Generic `3 × 3` skew-symmetric matrix `A(x)` with Pfaffian vector `x = (x_0, x_1, x_2)`. -/
def oddSkewMatrix {R : Type*} [CommRing R] (x : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]]

/-- The nine-variable boundary cubic form `Q_{3,0}(x, S) = xᵀ S x = ∑_{i, j} x_i S_{i, j} x_j`
(`arXiv:2611.03554v1`, §2 & Theorem 1.1). -/
def oddSkewCubicForm {R : Type*} [CommRing R]
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R) : R :=
  ∑ i : Fin 3, ∑ j : Fin 3, x i * S i j * x j

/-- Index type of size `k + 7` for Sheshadri's padded odd-skew affine representation
(`arXiv:2611.03554v1`, §6.2). -/
abbrev PaddedOddSkewIndex (k : ℕ) : Type :=
  Unit ⊕ ((Fin 3 ⊕ Fin 3) ⊕ Fin k)

/-- The `(k + 7) × (k + 7)` padded odd-skew affine matrix
`[[0, xᵀ, 0, 0], [0, I_3, S, U], [x, 0, I_3, 0], [0, 0, V, Z]]`
(`arXiv:2611.03554v1`, §6.2). -/
def paddedOddSkewMatrix {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R)
    (U : Matrix (Fin 3) (Fin k) R) (V : Matrix (Fin k) (Fin 3) R)
    (Z : Matrix (Fin k) (Fin k) R) :
    Matrix (PaddedOddSkewIndex k) (PaddedOddSkewIndex k) R :=
  Matrix.fromBlocks
    (0 : Matrix Unit Unit R)
    (fun (_ : Unit) (idx : (Fin 3 ⊕ Fin 3) ⊕ Fin k) =>
      match idx with
      | Sum.inl (Sum.inl j) => x j
      | _ => 0)
    (fun (idx : (Fin 3 ⊕ Fin 3) ⊕ Fin k) (_ : Unit) =>
      match idx with
      | Sum.inl (Sum.inr i) => x i
      | _ => 0)
    (Matrix.fromBlocks
      (Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) R) S 0 1)
      (fun (ab : Fin 3 ⊕ Fin 3) (q : Fin k) =>
        match ab with
        | Sum.inl i => U i q
        | Sum.inr _ => 0)
      (fun (p : Fin k) (ab : Fin 3 ⊕ Fin 3) =>
        match ab with
        | Sum.inl _ => 0
        | Sum.inr j => V p j)
      Z)

/-- The padded odd-skew boundary form `Q_{3, k}(x, S, U, V, Z) = (det Z)(xᵀ S x) - xᵀ U adj(Z) V x`
(`arXiv:2611.03554v1`, §6.2 & §7). -/
def paddedOddSkewForm {R : Type*} [CommRing R] {k : ℕ}
    (x : Fin 3 → R) (S : Matrix (Fin 3) (Fin 3) R)
    (U : Matrix (Fin 3) (Fin k) R) (V : Matrix (Fin k) (Fin 3) R)
    (Z : Matrix (Fin k) (Fin k) R) : R :=
  Z.det * oddSkewCubicForm x S -
    ∑ a : Fin 3, ∑ p : Fin k, ∑ q : Fin k, ∑ b : Fin 3,
      x a * U a p * Z.adjugate p q * V q b * x b

/-- Exponents of degree-three monomials in variables `σ`, indexing the coordinate space
`Sym³(V*)` of homogeneous cubic forms in `MvPolynomial σ A`. -/
abbrev CubicMonomial (σ : Type*) : Type _ :=
  { μ : σ →₀ ℕ // μ.degree = 3 }

/-- Coordinate vector in `Sym³(V*)` of a polynomial `F : MvPolynomial σ A`, extracting the
coefficient of every cubic monomial `μ : CubicMonomial σ`. -/
def cubicCoeffVec {A σ : Type*} [CommSemiring A] (F : MvPolynomial σ A) :
    CubicMonomial σ → A :=
  fun μ => F.coeff μ.1

/-- A matrix over `MvPolynomial σ A` is a matrix of linear forms if every entry is homogeneous
of degree one in the variables `σ`. -/
def IsLinearFormMatrix {A σ m n : Type*} [CommSemiring A]
    (M : Matrix m n (MvPolynomial σ A)) : Prop :=
  ∀ i : m, ∀ j : n, (M i j).IsHomogeneous 1

/-- Canonical nine-variable index type for Sheshadri's universal boundary cubic `Q_{3,0}(x, S)`:
three Pfaffian variables `Sum.inl i` (`i : Fin 3`) and six upper-triangular symmetric matrix
variables `Sum.inr p` (`p : { q : Fin 3 × Fin 3 // q.1 ≤ q.2 }`). -/
abbrev OddSkewVar : Type :=
  Fin 3 ⊕ { q : Fin 3 × Fin 3 // q.1 ≤ q.2 }

/-- Universal Pfaffian linear-form vector `x = (X₀, X₁, X₂)` over `OddSkewVar`. -/
noncomputable def universalOddSkewVec (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial OddSkewVar R :=
  fun i => MvPolynomial.X (Sum.inl i)

/-- Universal symmetric `3 × 3` matrix of linear forms `S_{i, j} = S_{j, i}` over `OddSkewVar`. -/
noncomputable def universalOddSkewSymmMatrix (R : Type*) [CommRing R] :
    Matrix (Fin 3) (Fin 3) (MvPolynomial OddSkewVar R) :=
  fun i j =>
    if h : i ≤ j then
      MvPolynomial.X (Sum.inr ⟨(i, j), h⟩)
    else
      MvPolynomial.X (Sum.inr ⟨(j, i), le_of_not_ge h⟩)

/-- Universal nine-variable cubic form `Q_{3,0} = xᵀ S x ∈ MvPolynomial OddSkewVar R`. -/
noncomputable def universalOddSkewCubicForm (R : Type*) [CommRing R] :
    MvPolynomial OddSkewVar R :=
  oddSkewCubicForm (universalOddSkewVec R) (universalOddSkewSymmMatrix R)

end TruthMines.Results.PvsNPBarriers
