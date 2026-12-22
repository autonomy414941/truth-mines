import TruthMines.IdentityFreeDimension.UpperBound
import TruthMines.IdentityFreeDimension.LowerBound
import TruthMines.IdentityFreeDimension.Unital

/-!
# The smallest dimension of a commutative non-associative algebra without low-degree identities

Mukhopadhyay, Ramya and Shastri (*Efficient Polynomial Identity Testing Over Nonassociative
Algebras*, APPROX/RANDOM 2025, arXiv:2509.11349) construct a unital commutative non-associative
algebra of dimension `d (d + 1) ^ 2 + 1` satisfying no identity of degree `≤ d` beyond the
consequences of commutativity, and ask (Section 5, Question 2) for the smallest possible
dimension `k(d)` of such an algebra.

This package determines the answer for *multilinear* identities, over every field.  Write
`d = k + 2`.

* `multilinear_identity_of_W` (upper bound): the suffix-sum algebra `W (d - 1) R`, a commutative
  non-associative algebra which is free of rank `d - 1` over an arbitrary commutative ring `R`,
  satisfies no multilinear identity of degree `≤ d` except consequences of commutativity.
* `multilinear_identity_of_unitization`: its unital hull, of rank `d`, has the same property.
* `exists_multilinear_identity_of_finrank_le` (lower bound, following the remark of
  Mukhopadhyay–Ramya–Shastri that small algebras satisfy alternating identities): every algebra
  of dimension `≤ d - 2` over a field, commutative or not, satisfies a multilinear identity of
  degree `d` which is not a consequence of commutativity.
* `minimal_dimension`: both statements together.  The smallest dimension of a commutative
  non-associative algebra without non-trivial multilinear identities of degree `≤ d` is exactly
  `d - 1`; for unital algebras it is `d - 1` or `d`.

A polynomial is a *consequence of commutativity* when it vanishes on every commutative
non-associative algebra, equivalently when its image in the free commutative non-associative
algebra is zero.  The theorems below spell this out instead of introducing a definition.

Scope.  Over a field of characteristic zero every identity is equivalent to a family of
multilinear identities of no larger degree (linearisation), so the statements above transfer to
arbitrary identities; this classical reduction is not formalised here.
-/

namespace TruthMines.IdentityFreeDimension

universe u v w

/-- The alternating caterpillar is multilinear. -/
theorem isMultilinear_altCaterpillar (R : Type*) [CommRing R] (k : ℕ) :
    IsMultilinear (altCaterpillar R k) := by
  intro t ht
  by_contra hne
  have hσ : ∀ σ : Equiv.Perm (Fin (k + 1)), caterpillar σ ≠ t := fun σ h =>
    hne (h ▸ leaves_caterpillar σ)
  rw [Finsupp.mem_support_iff] at ht
  apply ht
  simp [altCaterpillar, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, hσ]

/-- **Lower bound.**  Every algebra of dimension at most `k` over a field (no commutativity or
associativity is assumed) satisfies a multilinear identity of degree `k + 2` that is not a
consequence of commutativity: it fails in the commutative algebra `W (k + 1) K`. -/
theorem exists_multilinear_identity_of_finrank_le (K : Type*) [Field K] (k : ℕ) (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k) :
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
      (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
      ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0 :=
  ⟨altCaterpillar K k, isMultilinear_altCaterpillar K k, altCaterpillar_eq_zero K k A hA,
    altCaterpillar_ne_zero K k⟩

/-- **The minimal dimension is exactly `d - 1`**, where `d = k + 2`.

The commutative non-associative algebra `W (k + 1) K` has dimension `k + 1`, and every
multilinear identity of `W (k + 1) K` of degree `n ≤ k + 2` holds in all commutative
non-associative `K`-algebras.  On the other hand, every `K`-algebra of dimension at most `k`
satisfies a multilinear identity of degree `k + 2` that fails in the commutative algebra
`W (k + 1) K`. -/
theorem minimal_dimension (K : Type u) [Field K] (k : ℕ) :
    Module.finrank K (W (k + 1) K) = k + 1 ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : Fin n → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
        (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
        ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0) :=
  ⟨W.finrank_eq, fun _ _ hn hf hW _ _ _ _ _ x =>
      multilinear_identity_of_W (Nat.succ_pos k) hn hf hW x,
    fun A _ _ _ _ _ hA => exists_multilinear_identity_of_finrank_le K k A hA⟩

/-- **Unital version of the upper bound.**  The unital commutative non-associative algebra
`Unitization K (W (k + 1) K)` has dimension `k + 2`, and each of its multilinear identities of
degree `n ≤ k + 2` holds in all commutative non-associative `K`-algebras. -/
theorem unital_dimension (K : Type u) [Field K] (k : ℕ) :
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ u v : Unitization K (W (k + 1) K), u * v = v * u) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : Fin n → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨finrank_unitization, unitization_mul_comm, fun _ _ hn hf hU _ _ _ _ _ x =>
    multilinear_identity_of_unitization (Nat.succ_pos k) hn hf hU x⟩

end TruthMines.IdentityFreeDimension
