module

public import TruthMines.Results.IdentityFreeDimension.General
public import TruthMines.Results.IdentityFreeDimension.LowerBound
public import TruthMines.Results.IdentityFreeDimension.UnitalLowerBound

@[expose] public section

/-!
# The smallest dimension of a commutative non-associative algebra without low-degree identities

Mukhopadhyay, Ramya and Shastri (*Efficient Polynomial Identity Testing Over Nonassociative
Algebras*, APPROX/RANDOM 2025, arXiv:2509.11349) construct a unital commutative non-associative
algebra of dimension `d (d + 1) ^ 2 + 1` satisfying no identity of degree `≤ d` beyond the
consequences of commutativity, and ask (Section 5, Question 2) for the smallest possible
dimension `k(d)` of such an algebra.  The paper states its result for all sufficiently large
fields, but the product of its algebra is the anticommutator `a ⊙ b = a b + b a` of matrices
(Section 3.2), so in characteristic two every square vanishes there and `x ^ 2` is a non-trivial
identity of degree two; the comparison with the bound `d (d + 1) ^ 2 + 1` is therefore meant
in characteristic different from two.

Polynomials here have no constant term (they are elements of the free non-unital
non-associative algebra), whereas the polynomials of the paper may have one.  For identities
this makes no difference: evaluating at zero shows that the constant term of an identity
vanishes.

## Earlier results on evolution algebras

The algebra `W k R` below is an evolution algebra.  The closest earlier statements are those
announced by A. Fernández Ouaridi in the talk *Some recent results on evolution algebras*
(Categorical, homological and computational methods in Algebra, Santiago de Compostela,
24–26 June 2026), from joint work with Y. Cabrera Casado, D. Martín Barquero and C. Martín
González (*Polynomial identities in evolution algebras*, in preparation):

* for every non-zero multilinear commutative polynomial `p` of degree `d ≥ 2` there is an
  evolution algebra of dimension `d - 1` which does not satisfy `p`; the algebra is built from
  the tree of internal nodes of one chosen monomial of `p`, so it depends on `p`;
* the class of all `n`-dimensional evolution algebras satisfies no identity of degree
  `≤ n + 1`, and the smallest degree of an identity of this class is `n + 2`;
* every `n`-dimensional algebra satisfies the non-associative standard identity `st_k` for
  `k ≥ n + 2`.  Up to the names of the variables and a sign, `st_{k + 2}` is the alternating
  caterpillar `altCaterpillar` used here, so the lower bound
  `exists_multilinear_identity_of_finrank_le` is the statement of that remark.

Thus the threshold `d - 1` was known one polynomial at a time, together with the lower bound.
What is proved here in addition is that a single algebra, `W (d - 1) K`, has no non-trivial
identity of degree `≤ d` at all, which is what the minimal dimension asked for in Question 2
requires (an algebra for each polynomial does not provide one algebra for all polynomials);
that this holds for arbitrary, not only multilinear, identities over infinite fields of
characteristic different from two; and the statements for unital algebras.

A polynomial is a *consequence of commutativity* when it vanishes on every commutative
non-associative algebra, equivalently when its image in the free commutative non-associative
algebra is zero.  The theorems below spell this out instead of introducing a definition.  A
polynomial is an element `f` of the free non-associative algebra on a type `X` of variables, and
its monomials `w ∈ f.coeff.support` are binary trees whose degree is the number of leaves
`Multiset.card (leaves w)`.  Write `d = k + 2`.

* `minimal_dimension_of_char_ne_two`: over an infinite field of characteristic different from
  two the smallest dimension of a commutative non-associative algebra without non-trivial
  identities of degree `≤ d` is exactly `d - 1`.  It is attained by the suffix-sum algebra
  `W (d - 1) K` (`identity_of_W`), and every algebra of dimension `≤ d - 2`, commutative or not,
  satisfies a multilinear identity of degree `d` that fails in `W (d - 1) K`
  (`exists_multilinear_identity_of_finrank_le`: the alternating caterpillar, that is the
  non-associative standard identity of the announcement quoted above, an instance of the
  classical fact that a multilinear polynomial which is alternating in more variables than the
  dimension vanishes).
* `unital_dimension_of_char_ne_two`: the unital hull `Unitization K (W (d - 1) K)` has
  dimension `d` and the same property, so for unital algebras the answer is `d - 1` or `d`.
* `unital_minimal_dimension_odd`: for odd `d` the answer for unital algebras is exactly `d`,
  because a unital algebra of even dimension `d - 1` satisfies the alternating caterpillar of
  degree `d` (`exists_multilinear_identity_of_unital`).  For even `d ≥ 4` the unital case
  remains open between `d - 1` and `d`.
* `minimal_dimension`, `unital_dimension`: the same statements for *multilinear* identities over
  an arbitrary field (the upper bounds `multilinear_identity_of_W` and
  `multilinear_identity_of_unitization` hold over every commutative ring).

The analogous question for the free non-associative algebra without commutativity, asked in the
same place, is treated in `TruthMines.Results.IdentityFreeDimension.NonCommutativeMain`: there, over
every infinite field, the smallest dimension of a unital algebra, which is what the question
asks for, lies between `2 d - 2 log₂ d - 3` and `3 d - 2`; if no identity element is required
the upper bound is `3 (d - 1)`.  The lower bound holds over every field.

For the commutative algebras of this file, in characteristic two and over finite fields only the
multilinear statements are proved.
The argument for arbitrary identities extracts coefficients of polynomial functions (which needs
an infinite field) and divides by the number of labellings of a tree that are equivalent to its
canonical labelling, a power of two.
-/

namespace TruthMines.Results.IdentityFreeDimension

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
theorem exists_multilinear_identity_of_finrank_le_aux (K : Type*) [Field K] (k : ℕ) (A : Type*)
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k) :
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
      (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
      ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0 :=
  ⟨altCaterpillar K k, isMultilinear_altCaterpillar K k, altCaterpillar_eq_zero K k A hA,
    altCaterpillar_ne_zero K k⟩

/-- **The minimal dimension is exactly `d - 1`**, where `d = k + 2`.

Let `K` be an infinite field of characteristic different from two.  The commutative
non-associative algebra `W (k + 1) K` has dimension `k + 1`, and every polynomial identity of
`W (k + 1) K` whose monomials have degree at most `k + 2` holds in all commutative
non-associative `K`-algebras.  On the other hand, every
`K`-algebra of dimension at most `k` satisfies a multilinear identity of degree `k + 2` that
fails in the commutative algebra `W (k + 1) K`. -/
theorem minimal_dimension_of_char_ne_two_aux (K : Type u) [Field K] [Infinite K] (h2 : (2 : K) ≠ 0)
    (k : ℕ) :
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
  ⟨W.finrank_eq, fun _ _ hdeg hW _ _ _ _ _ x => identity_of_W h2 (Nat.succ_pos k) hdeg hW x,
    fun A _ _ _ _ _ hA => by
      obtain ⟨f, hf, h0, h1⟩ := exists_multilinear_identity_of_finrank_le_aux K k A hA
      exact ⟨f, hf, fun t ht => hf.card_leaves ht, h0, h1⟩⟩

/-- **Unital version of the upper bound.**  Let `K` be an infinite field of characteristic
different from two.  The unital commutative non-associative algebra
`Unitization K (W (k + 1) K)` has dimension `k + 2`, and each of its polynomial identities whose
monomials have degree at most `k + 2` holds in all commutative non-associative `K`-algebras. -/
theorem unital_dimension_of_char_ne_two_aux (K : Type u) [Field K] [Infinite K] (h2 : (2 : K) ≠ 0)
    (k : ℕ) :
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : X → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨finrank_unitization, unitization_mul_comm, fun _ _ hdeg hU _ _ _ _ _ x =>
    identity_of_unitization h2 (Nat.succ_pos k) hdeg hU x⟩

/-- **Lower bound for unital algebras of even dimension.**  Let `k` be odd.  Every unital
`K`-algebra of dimension at most `k + 1` (no commutativity or associativity is assumed)
satisfies a multilinear identity of degree `k + 2` that fails in the commutative algebra
`W (k + 1) K`. -/
theorem exists_multilinear_identity_of_unital_aux (K : Type*) [Field K] (k : ℕ) (hk : Odd k)
    (A : Type*) [NonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [FiniteDimensional K A] (hA : Module.finrank K A ≤ k + 1) :
    ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
      (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
      ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0 :=
  ⟨altCaterpillar K k, isMultilinear_altCaterpillar K k,
    altCaterpillar_eq_zero_of_unital K k hk A 1 mul_one hA, altCaterpillar_ne_zero K k⟩

/-- **Unital algebras, odd `d`.**  Let `K` be an infinite field of characteristic different from
two and let `d = k + 2` be odd.  The unital commutative non-associative algebra
`Unitization K (W (k + 1) K)` of dimension `d` satisfies no identity of degree at most `d`
beyond the consequences of
commutativity, and every unital `K`-algebra of dimension at most `d - 1` satisfies a multilinear
identity of degree `d` that fails in the commutative algebra `W (k + 1) K`.  So the smallest
dimension of a unital commutative non-associative algebra without non-trivial identities of
degree at most `d` is exactly `d`. -/
theorem unital_minimal_dimension_odd_aux (K : Type u) [Field K] [Infinite K] (h2 : (2 : K) ≠ 0)
    (k : ℕ) (hk : Odd k) :
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : X → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
    (∀ (A : Type w) [NonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A], Module.finrank K A ≤ k + 1 →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧
        (∀ t ∈ f.coeff.support, Multiset.card (leaves t) = k + 2) ∧
        (∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) ∧
        ∃ x : Fin (k + 2) → W (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f ≠ 0) :=
  ⟨finrank_unitization, unitization_mul_comm, fun _ _ hdeg hU _ _ _ _ _ x =>
      identity_of_unitization h2 (Nat.succ_pos k) hdeg hU x,
    fun A _ _ _ _ _ hA => by
      obtain ⟨f, hf, h0, h1⟩ := exists_multilinear_identity_of_unital_aux K k hk A hA
      exact ⟨f, hf, fun t ht => hf.card_leaves ht, h0, h1⟩⟩

/-- **Multilinear identities over an arbitrary field.**  With `d = k + 2`: the commutative
non-associative algebra `W (k + 1) K` has dimension `k + 1`, and every multilinear identity of
`W (k + 1) K` of degree `n ≤ k + 2` holds in all commutative non-associative `K`-algebras, while
every `K`-algebra of dimension at most `k` satisfies a multilinear identity of degree `k + 2`
that fails in the commutative algebra `W (k + 1) K`. -/
theorem minimal_dimension_aux (K : Type u) [Field K] (k : ℕ) :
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
    fun A _ _ _ _ _ hA => exists_multilinear_identity_of_finrank_le_aux K k A hA⟩

/-- **Unital version for multilinear identities over an arbitrary field.**  The unital
commutative non-associative algebra `Unitization K (W (k + 1) K)` has dimension `k + 2`, and each
of its multilinear identities of degree `n ≤ k + 2` holds in all commutative non-associative
`K`-algebras. -/
theorem unital_dimension_aux (K : Type u) [Field K] (k : ℕ) :
    Module.finrank K (Unitization K (W (k + 1) K)) = k + 2 ∧
    (∀ a b : Unitization K (W (k + 1) K), a * b = b * a) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → Unitization K (W (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      ∀ (A : Type v) [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] (x : Fin n → A), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨finrank_unitization, unitization_mul_comm, fun _ _ hn hf hU _ _ _ _ _ x =>
    multilinear_identity_of_unitization (Nat.succ_pos k) hn hf hU x⟩

end TruthMines.Results.IdentityFreeDimension
