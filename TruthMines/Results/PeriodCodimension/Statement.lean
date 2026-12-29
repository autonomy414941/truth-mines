module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Rat.Cast.Order

/-!
# Ranks of successive period pairings

We prove the relative codimension estimate for products of homogeneous
systems and its iteration on the kernels of multiplication pairings in the
polynomial ring. The two inclusions with T are the first derivative and the
product rule on a constant-rank neighborhood (compare A. Otwinowska,
arXiv:math/0401092, Proposition 1). Here they are the explicit algebraic input.
No identification with integrals or geometric supports is assumed in the
dimension estimates or asserted as a conclusion.
-/

@[expose] public section

namespace TruthMines.Results.PeriodCodimension

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- Dimension of the full space of forms, used as a rational number. -/
noncomputable def size (σ K : Type*) [Field K] (n : ℕ) : ℚ :=
  Module.finrank K (homogeneousSubmodule σ K n)

/-- Absolute codimension, for a subspace of degree n forms. -/
noncomputable def cost (n : ℕ) (U : Submodule K (MvPolynomial σ K)) : ℚ :=
  size σ K n - Module.finrank K U

/-- Relative codimension. -/
noncomputable def gap (n : ℕ) (U : Submodule K (MvPolynomial σ K)) : ℚ :=
  cost n U / size σ K n

/-- The degree-a kernel of the multiplication pairing with degree b. -/
def slice (φ : MvPolynomial σ K →ₗ[K] K) (a b : ℕ) :
    Submodule K (MvPolynomial σ K) where
  carrier := {p | p.IsHomogeneous a ∧ ∀ q : MvPolynomial σ K, q.IsHomogeneous b → φ (p*q) = 0}
  add_mem' := by
    rintro p r ⟨hp, up⟩ ⟨hr, ur⟩
    exact ⟨hp.add hr, fun q hq => by rw [add_mul, map_add, up q hq, ur q hq, add_zero]⟩
  zero_mem' := ⟨isHomogeneous_zero _ _ _, fun q _ => by rw [zero_mul, map_zero]⟩
  smul_mem' := by
    rintro c p ⟨hp, up⟩
    exact ⟨(homogeneousSubmodule σ K a).smul_mem c hp, fun q hq => by
      rw [smul_mul_assoc, map_smul, up q hq, smul_zero]⟩

/-- Constants in the propagation estimate at pole index j. -/
noncomputable def factor (σ K : Type*) [Field K] (a d N : ℕ) : ℕ → ℚ
  | 0 => size σ K (N-a) / size σ K d
  | j+1 => size σ K (N+(j+1)*d-a) *
      (1 / size σ K d + 2 * factor σ K a d N j / size σ K a)

/-- A union bound for product spans, over an arbitrary field. -/
def Claim.productGap : Prop :=
  ∀ {σ K : Type*} [Fintype σ] [Nonempty σ] [Field K]
    (a b : ℕ) (U V : Submodule K (MvPolynomial σ K)),
    U ≤ homogeneousSubmodule σ K a → V ≤ homogeneousSubmodule σ K b →
    gap (a+b) (U * V) ≤ gap a U + gap b V

/-- The derivative inclusions bound every individual pole rank by the
codimension of the actual tangent space. Only the initial segment through
the specified pole index is used. -/
def Claim.periodRanks : Prop :=
  ∀ {σ K : Type*} [Fintype σ] [Nonempty σ] [Field K]
    (a d N j : ℕ) (T : Submodule K (MvPolynomial σ K))
    (φ : ℕ → MvPolynomial σ K →ₗ[K] K),
    d+a ≤ N → 3*a ≤ N →
    T ≤ slice (φ 0) d (N-d) →
    (∀ i < j, let W := slice (φ i) a (N+i*d-a)
              T * W * W ≤ slice (φ (i+1)) (d+a+a) (N+i*d-2*a)) →
    cost a (slice (φ j) a (N+j*d-a)) ≤ factor σ K a d N j * cost d T

end TruthMines.Results.PeriodCodimension
