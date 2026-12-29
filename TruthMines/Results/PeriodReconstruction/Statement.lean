module

public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A two-period test for the square of a homogeneous parameter ideal

The algebraic obstruction in the complete intersection reconstruction
problem for Hodge classes. Work with the actual polynomial ring. The
two linear forms vanish away from degrees N and N+d, respectively.
The reduction identity is the one for consecutive pole orders, after
normalizing the second form. In the geometric application there are
v=m+2 variables and N+v=(c+1)d, so equality 2(N+v)=vd means m=2c.

No assertion identifying algebraic de Rham periods with these inputs
or realizing a cohomology class by a cycle is part of this statement.
For background see P. Griffiths, Ann. of Math. 90 (1969), 460–541,
and A. Otwinowska, arXiv:math/0401092, Proposition 1.
-/

@[expose] public section

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- A functional on the graded ring extended by zero from degree N. -/
def AtDegree (φ : MvPolynomial σ K →ₗ[K] K) (N : ℕ) : Prop :=
  ∀ (p : MvPolynomial σ K) (i : ℕ), p.IsHomogeneous i → i ≠ N → φ p = 0

/-- The full multiplication annihilator, including every degree. -/
def Apolar (I : Ideal (MvPolynomial σ K)) (φ : MvPolynomial σ K →ₗ[K] K) : Prop :=
  ∀ p : MvPolynomial σ K, p ∈ I ↔ ∀ q : MvPolynomial σ K, φ (p * q) = 0

/-- Entry (i,k) is the k-th partial of the i-th equation. -/
noncomputable def jac (g : σ → MvPolynomial σ K) : Matrix σ σ (MvPolynomial σ K) :=
  Matrix.of fun i k => pderiv k (g i)

/-- A homogeneous presentation with positive complementary degrees.
All factors together are required to generate the original ideal. -/
def Paired (F : MvPolynomial σ K) (I : Ideal (MvPolynomial σ K)) (d r : ℕ) : Prop :=
  ∃ (a : Fin r → ℕ) (u v : Fin r → MvPolynomial σ K),
    (∀ i, 0 < a i ∧ a i < d ∧ (u i).IsHomogeneous (a i) ∧
      (v i).IsHomogeneous (d-a i)) ∧
    (∑ i, u i * v i) = F ∧ I = Ideal.span (Set.range u ∪ Set.range v)

/-- A homogeneous system of parameters has nonzero Jacobian class.
The power containment is the elementwise form of origin support. -/
def Claim.jacobianClass : Prop :=
  ∀ {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (g : σ → MvPolynomial σ K) (e : σ → ℕ) (L : ℕ),
    (∀ i, 0 < e i) → (∀ i, (g i).IsHomogeneous (e i)) →
    (∀ i, X i ^ (L + 1) ∈ Ideal.span (Set.range g)) →
    (jac g).det ∉ Ideal.span (Set.range g)

/-- Square membership forced by the normalized pole reduction identity
and vanishing on the ordinary ideal cube. The only generation assumption
is a list of positive homogeneous generators indexed by the variables. -/
def Claim.periodSquare : Prop :=
  ∀ {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    (N d : ℕ) (F : MvPolynomial σ K)
    (φ ψ : MvPolynomial σ K →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (g : σ → MvPolynomial σ K) (e : σ → ℕ),
    0 < d → 2 * (N + Fintype.card σ) ≤ Fintype.card σ * d →
    F.IsHomogeneous d → AtDegree φ N → AtDegree ψ (N+d) → Apolar I φ →
    I = Ideal.span (Set.range g) →
    (∀ i, 0 < e i) → (∀ i, (g i).IsHomogeneous (e i)) →
    (∀ k, pderiv k F ∈ I) →
    (∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P)) →
    (∀ P ∈ I ^ 3, ψ P = 0) →
    2 * (N + Fintype.card σ) = Fintype.card σ * d ∧ F ∈ I ^ 2

/-- The second-order lifting equations suffice in the indicated range.
Origin support of the gradient ideal is the projective smoothness input.
The lifting condition is imposed on every first-order tangent direction. -/
def Claim.jetSquare : Prop :=
  ∀ {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    (N d : ℕ) (F : MvPolynomial σ K)
    (φ ψ : MvPolynomial σ K →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (g : σ → MvPolynomial σ K) (e : σ → ℕ),
    2 ≤ d → 2 * d ≤ N + 2 → 2 * (N + Fintype.card σ) ≤ Fintype.card σ * d →
    F.IsHomogeneous d → AtDegree φ N → AtDegree ψ (N+d) → Apolar I φ →
    I = Ideal.span (Set.range g) →
    (∀ i, 0 < e i) → (∀ i, (g i).IsHomogeneous (e i)) →
    (∀ k, pderiv k F ∈ I) →
    (∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P)) →
    (∃ L : ℕ, ∀ i, X i ^ (L+1) ∈ Ideal.span (Set.range fun k => pderiv k F)) →
    (∀ P ∈ I, P.IsHomogeneous d →
      ∃ Q : MvPolynomial σ K, Q.IsHomogeneous d ∧
        ∀ R : MvPolynomial σ K, R.IsHomogeneous (N-d) →
          ψ (P^2 * R) = 2 * φ (Q * R)) →
    2 * (N + Fintype.card σ) = Fintype.card σ * d ∧ F ∈ I ^ 2

/-- In even embedding dimension the two periods recover a complete
paired presentation. No nonsingularity assumption on F is needed here. -/
def Claim.reconstruction : Prop :=
  ∀ {σ K : Type*} [Fintype σ] [Field K] [CharZero K] [IsAlgClosed K]
    (N d r : ℕ) (F : MvPolynomial σ K)
    (φ ψ : MvPolynomial σ K →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (g : σ → MvPolynomial σ K) (e : σ → ℕ),
    Fintype.card σ = r+r → 2 ≤ d → 2 * (N + Fintype.card σ) ≤ Fintype.card σ * d →
    F.IsHomogeneous d → AtDegree φ N → AtDegree ψ (N+d) → Apolar I φ →
    I = Ideal.span (Set.range g) →
    (∀ i, 0 < e i) → (∀ i, (g i).IsHomogeneous (e i)) →
    (∀ k, pderiv k F ∈ I) →
    (∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P)) →
    (∀ P ∈ I ^ 3, ψ P = 0) →
    2 * (N + Fintype.card σ) = Fintype.card σ * d ∧ Paired F I d r

/-- Recovery from second-order lifts, with the gradient condition. -/
def Claim.jetReconstruction : Prop :=
  ∀ {σ K : Type*} [Fintype σ] [Field K] [CharZero K] [IsAlgClosed K]
    (N d r : ℕ) (F : MvPolynomial σ K)
    (φ ψ : MvPolynomial σ K →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (g : σ → MvPolynomial σ K) (e : σ → ℕ),
    Fintype.card σ = r+r → 2 ≤ d → 2 * d ≤ N + 2 → 2 * (N + Fintype.card σ) ≤ Fintype.card σ * d →
    F.IsHomogeneous d → AtDegree φ N → AtDegree ψ (N+d) → Apolar I φ →
    I = Ideal.span (Set.range g) →
    (∀ i, 0 < e i) → (∀ i, (g i).IsHomogeneous (e i)) →
    (∀ k, pderiv k F ∈ I) →
    (∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P)) →
    (∃ L : ℕ, ∀ i, X i ^ (L+1) ∈ Ideal.span (Set.range fun k => pderiv k F)) →
    (∀ P ∈ I, P.IsHomogeneous d →
      ∃ Q : MvPolynomial σ K, Q.IsHomogeneous d ∧
        ∀ R : MvPolynomial σ K, R.IsHomogeneous (N-d) →
          ψ (P^2 * R) = 2 * φ (Q * R)) →
    2 * (N + Fintype.card σ) = Fintype.card σ * d ∧ Paired F I d r

end TruthMines.Results.PeriodReconstruction
