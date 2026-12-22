import TruthMines.IdentityFreeDimension.General
import TruthMines.IdentityFreeDimension.LowerBound

/-!
# The smallest dimension of a commutative non-associative algebra without low-degree identities

Mukhopadhyay, Ramya and Shastri (*Efficient Polynomial Identity Testing Over Nonassociative
Algebras*, APPROX/RANDOM 2025, arXiv:2509.11349) construct a unital commutative non-associative
algebra of dimension `d (d + 1) ^ 2 + 1` satisfying no identity of degree `≤ d` beyond the
consequences of commutativity, and ask (Section 5, Question 2) for the smallest possible
dimension `k(d)` of such an algebra.

A polynomial is a *consequence of commutativity* when it vanishes on every commutative
non-associative algebra, equivalently when its image in the free commutative non-associative
algebra is zero.  The theorems below spell this out instead of introducing a definition.  A
polynomial is an element `f` of the free non-associative algebra on a type `X` of variables, and
its monomials `w ∈ f.coeff.support` are binary trees whose degree is the number of leaves
`Multiset.card (leaves w)`.  Write `d = k + 2`.

* `minimal_dimension_charZero`: over a field of characteristic zero the smallest dimension of a
  commutative non-associative algebra without non-trivial identities of degree `≤ d` is exactly
  `d - 1`.  It is attained by the suffix-sum algebra `W (d - 1) K` (`identity_of_W`), and every
  algebra of dimension `≤ d - 2`, commutative or not, satisfies a multilinear identity of degree
  `d` that fails in `W (d - 1) K` (`exists_multilinear_identity_of_finrank_le`: the alternating
  caterpillar, an instance of the classical fact that a multilinear polynomial which is
  alternating in more variables than the dimension vanishes).
* `unital_dimension_charZero`: the unital hull `Unitization K (W (d - 1) K)` has dimension `d`
  and the same property, so for unital algebras the answer is `d - 1` or `d`.
* `minimal_dimension`, `unital_dimension`: the same statements for *multilinear* identities over
  an arbitrary field (the upper bounds `multilinear_identity_of_W` and
  `multilinear_identity_of_unitization` hold over every commutative ring).

In positive characteristic only the multilinear statements are proved here.  The argument for
arbitrary identities divides by the number of labellings of a tree that are equivalent to its
canonical labelling, a power of two, so it does not apply in characteristic two.
-/

namespace TruthMines.IdentityFreeDimension

universe u v w x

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

/-- Every monomial of a multilinear polynomial in `n` variables has degree `n`. -/
theorem IsMultilinear.card_leaves {R : Type*} [CommRing R] {n : ℕ}
    {f : FreeNonUnitalNonAssocAlgebra R (Fin n)} (hf : IsMultilinear f)
    {t : FreeMagma (Fin n)} (ht : t ∈ f.coeff.support) : Multiset.card (leaves t) = n := by
  rw [hf t ht]
  simp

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

/-- **The minimal dimension is exactly `d - 1` in characteristic zero**, where `d = k + 2`.

Let `K` be a field of characteristic zero.  The commutative non-associative algebra `W (k + 1) K`
has dimension `k + 1`, and every polynomial identity of `W (k + 1) K` whose monomials have degree
at most `k + 2` holds in all commutative non-associative `K`-algebras.  On the other hand, every
`K`-algebra of dimension at most `k` satisfies a multilinear identity of degree `k + 2` that
fails in the commutative algebra `W (k + 1) K`. -/
theorem minimal_dimension_charZero (K : Type u) [Field K] [CharZero K] (k : ℕ) :
    Module.finrank K (W (k + 1) K) = k + 1 ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : X → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
        (∀ t ∈ f.coeff.support, Multiset.card (leaves t) = k + 2) ∧
        (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
        ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0) :=
  ⟨W.finrank_eq, fun _ _ hdeg hW _ _ _ _ _ x => identity_of_W (Nat.succ_pos k) hdeg hW x,
    fun A _ _ _ _ _ hA => by
      obtain ⟨f, hf, h0, h1⟩ := exists_multilinear_identity_of_finrank_le K k A hA
      exact ⟨f, hf, fun t ht => hf.card_leaves ht, h0, h1⟩⟩

/-- **Unital version of the upper bound in characteristic zero.**  The unital commutative
non-associative algebra `Unitization K (W (k + 1) K)` has dimension `k + 2`, and each of its
polynomial identities whose monomials have degree at most `k + 2` holds in all commutative
non-associative `K`-algebras. -/
theorem unital_dimension_charZero (K : Type u) [Field K] [CharZero K] (k : ℕ) :
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : X → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨finrank_unitization, unitization_mul_comm, fun _ _ hdeg hU _ _ _ _ _ x =>
    identity_of_unitization (Nat.succ_pos k) hdeg hU x⟩

/-- **Multilinear identities over an arbitrary field.**  With `d = k + 2`: the commutative
non-associative algebra `W (k + 1) K` has dimension `k + 1`, and every multilinear identity of
`W (k + 1) K` of degree `n ≤ k + 2` holds in all commutative non-associative `K`-algebras, while
every `K`-algebra of dimension at most `k` satisfies a multilinear identity of degree `k + 2`
that fails in the commutative algebra `W (k + 1) K`. -/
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

/-- **Unital version for multilinear identities over an arbitrary field.**  The unital
commutative non-associative algebra `Unitization K (W (k + 1) K)` has dimension `k + 2`, and each
of its multilinear identities of degree `n ≤ k + 2` holds in all commutative non-associative
`K`-algebras. -/
theorem unital_dimension (K : Type u) [Field K] (k : ℕ) :
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : Fin n → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨finrank_unitization, unitization_mul_comm, fun _ _ hn hf hU _ _ _ _ _ x =>
    multilinear_identity_of_unitization (Nat.succ_pos k) hn hf hU x⟩

end TruthMines.IdentityFreeDimension
