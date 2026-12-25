module

public import TruthMines.Results.IdentityFreeDimension.NonCommutative
public import TruthMines.Results.IdentityFreeDimension.CatalanBound
public import TruthMines.Results.IdentityFreeDimension.Main

@[expose] public section

/-!
# The dimension of a non-commutative non-associative algebra without low-degree identities

Mukhopadhyay, Ramya and Shastri (*Efficient Polynomial Identity Testing Over Nonassociative
Algebras*, APPROX/RANDOM 2025, arXiv:2509.11349) also construct a unital non-associative,
non-commutative algebra of dimension `d (d + 1) ^ 2 + 1` without identities of degree `≤ d` in
the free non-associative algebra (no commutativity; Section 3.1, Lemma 10), and ask for the
smallest possible dimension of a *unital* algebra in this setting as well (Section 5,
Question 2).

Write `d = k + 2`.  The statements proved here are:

* `noncommutative_dimension_of_infinite`: over every infinite field `K` (characteristic two
  included), the unital hull of `T (d - 1) K`, of dimension `3 d - 2`, satisfies no non-zero
  polynomial identity whose monomials have degree `≤ d`, and neither does the algebra
  `T (d - 1) K` itself, of dimension `3 (d - 1)`, which has no identity element; while every
  algebra of dimension `m` with `m * choose m d < catalan (d - 1)` satisfies a non-zero
  multilinear identity of degree `d` (`exists_multilinear_identity_of_choose_lt_catalan`).
* `noncommutative_dimension`: the same statements for multilinear identities over an arbitrary
  field.

The hypothesis `m * choose m d < catalan (d - 1)` holds for `m ≤ d - 1`
(`mul_choose_lt_catalan_of_le`), and more generally as soon as
`2 * d ^ 2 * 2 ^ m < 4 ^ (d - 1)` (`exists_multilinear_identity_of_two_pow_lt`).  So an
algebra over a field without identities of degree `≤ d`, unital or not, has dimension at least
L(d), the least `m` with `m * choose m d ≥ catalan (d - 1)`, and L(d) `≥ 2 d - 2 log₂ d - 3`.
The values of L(d) are `1, 2, 3, 5, 6, 7, 9, 10, 12, 14` for `d = 1, …, 10`; the closed form
`2 d - 2 log₂ d - 3` is weaker and exceeds `d` only from `d = 10` on.

Hence the answer to the question of the source, the smallest dimension of a unital algebra
without identities of degree `≤ d`, lies between L(d) and `3 d - 2` over every infinite field;
if no identity element is required, the upper bound is `3 (d - 1)`.  Over finite fields the
upper bounds are proved for multilinear identities only.

The lower bound compares the `catalan (d - 1)` alternating polynomials of degree `d`, one for
every planar tree shape, with the space of alternating `d`-linear maps `A ^ d → A`, of dimension
`m * choose m d` (`TruthMines.Results.IdentityFreeDimension.CatalanBound`).

## Earlier lower bounds

A linear lower bound was known.  The closest earlier one is the coefficient count of Malev and
Pines (*The images of multilinear non-associative polynomials evaluated on a
rock-paper-scissors algebra with unit over an arbitrary field*, arXiv:2006.04517, Section 5,
"PI algebras"): a multilinear polynomial of degree `d` has `d ! * catalan (d - 1)`
coefficients, and its vanishing on an algebra of dimension `m` is a system of `m ^ (d + 1)`
linear equations in them, so every algebra of dimension `m` with
`m ^ (d + 1) < d ! * catalan (d - 1)` satisfies a non-zero multilinear identity of degree `d`.
The resulting lower bound, the least `m` with `m ^ (d + 1) ≥ d ! * catalan (d - 1)`, is
`1, 2, 2, 3, 4, 5, 6, 7, 8, 9` for `d = 1, …, 10`, `21` for `d = 20` and `48` for `d = 40`; it
grows like `4 d / e ≈ 1.47 d` and exceeds `d` only from `d = 18` on.  The bound L(d) proved
here is `31` for `d = 20` and `69` for `d = 40` and grows like `2 d`.  So what is new in the
lower bound is the constant `2` in place of `4 / e`, obtained by restricting the same kind of
count to the polynomials that alternate in all variables, whose values are alternating maps.
The count of Malev and Pines is quoted here, not formalised.

Two elementary bounds are in `TruthMines.Results.IdentityFreeDimension.Main`: every algebra of dimension
`≤ d - 2` satisfies the alternating caterpillar of degree `d`
(`exists_multilinear_identity_of_finrank_le`, where its source is quoted), which gives the lower
bound `d - 1`; and for odd `d` every unital algebra of dimension `≤ d - 1` satisfies it as well
(`exists_multilinear_identity_of_unital`), which gives the lower bound `d` for unital algebras
and odd `d`.  Neither of them assumes commutativity.
-/

namespace TruthMines.Results.IdentityFreeDimension

universe u v w x

/-! ### Main statements -/

/-- **Non-commutative identities over an infinite field: the minimal dimension of a unital
algebra is between `2 d - 2 log₂ d - 3` and `3 d - 2`**, with the upper bound `3 (d - 1)` if no
identity element is required, where `d = k + 2`.

Let `K` be an infinite field, of any characteristic.  The non-associative algebra `T (k + 1) K`
has dimension `3 (k + 1) = 3 (d - 1)`, its unital hull has dimension `3 (k + 1) + 1 = 3 d - 2`
(and has an identity element), and a polynomial of the free non-associative algebra (no
commutativity) whose monomials have degree at most `k + 2` and which vanishes identically on one
of them is zero.  On the other hand, every `K`-algebra of dimension `m`, unital or not, with
`m * choose m d < catalan (d - 1)` satisfies a non-zero multilinear identity of degree
`d = k + 2`; this covers `m ≤ d - 1` (`mul_choose_lt_catalan_of_le`) and every `m` with
`2 * d ^ 2 * 2 ^ m < 4 ^ (d - 1)` (`mul_choose_lt_catalan`). -/
theorem noncommutative_dimension_of_infinite_aux (K : Type u) [Field K] [Infinite K] (k : ℕ) :
    Module.finrank K (T (k + 1) K) = 3 * (k + 1) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → T (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    Module.finrank K (Unitization K (T (k + 1) K)) = 3 * (k + 1) + 1 ∧
    (∀ a : Unitization K (T (k + 1) K), 1 * a = a ∧ a * 1 = a) ∧
    (∀ (X : Type x) (f : FreeNonUnitalNonAssocAlgebra K X),
      (∀ t ∈ f.coeff.support, Multiset.card (leaves t) ≤ k + 2) →
      (∀ x : X → Unitization K (T (k + 1) K), FreeNonUnitalNonAssocAlgebra.lift K x f = 0) →
      f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A * (Module.finrank K A).choose (k + 2) < catalan (k + 1) →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧ f ≠ 0 ∧
        (∀ t ∈ f.coeff.support, Multiset.card (leaves t) = k + 2) ∧
        ∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨T.finrank_eq, fun _ _ hdeg hT => identity_of_T (Nat.succ_pos k) hdeg hT,
    finrank_unitization_T, fun a => ⟨one_mul a, mul_one a⟩,
    fun _ _ hdeg hU => identity_of_unitization_T (Nat.succ_pos k) hdeg hU,
    fun A _ _ _ _ _ hA => by
      obtain ⟨f, hf, hne, h0⟩ :=
        exists_multilinear_identity_of_choose_lt_catalan K (k + 1) A hA
      exact ⟨f, hf, hne, fun t ht => hf.card_leaves ht, h0⟩⟩

/-- **Multilinear non-commutative identities over an arbitrary field.**  With `d = k + 2`: the
algebra `T (k + 1) K` of dimension `3 (k + 1) = 3 (d - 1)` and its unital hull of dimension
`3 (k + 1) + 1 = 3 d - 2` satisfy no non-zero multilinear identity of degree `n ≤ k + 2` of the
free non-associative algebra, while every `K`-algebra of dimension `m` with
`m * choose m d < catalan (d - 1)` satisfies a non-zero multilinear identity of degree
`d = k + 2`. -/
theorem noncommutative_dimension_aux (K : Type u) [Field K] (k : ℕ) :
    Module.finrank K (T (k + 1) K) = 3 * (k + 1) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → T (k + 1) K, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    Module.finrank K (Unitization K (T (k + 1) K)) = 3 * (k + 1) + 1 ∧
    (∀ a : Unitization K (T (k + 1) K), 1 * a = a ∧ a * 1 = a) ∧
    (∀ (n : ℕ) (f : FreeNonUnitalNonAssocAlgebra K (Fin n)), n ≤ k + 2 → IsMultilinear f →
      (∀ x : Fin n → Unitization K (T (k + 1) K),
        FreeNonUnitalNonAssocAlgebra.lift K x f = 0) → f = 0) ∧
    (∀ (A : Type w) [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A]
        [SMulCommClass K A A] [FiniteDimensional K A],
      Module.finrank K A * (Module.finrank K A).choose (k + 2) < catalan (k + 1) →
      ∃ f : FreeNonUnitalNonAssocAlgebra K (Fin (k + 2)), IsMultilinear f ∧ f ≠ 0 ∧
        ∀ x : Fin (k + 2) → A, FreeNonUnitalNonAssocAlgebra.lift K x f = 0) :=
  ⟨T.finrank_eq, fun _ _ hn hf hT => multilinear_identity_of_T (Nat.succ_pos k) hn hf hT,
    finrank_unitization_T, fun a => ⟨one_mul a, mul_one a⟩,
    fun _ _ hn hf hU => multilinear_identity_of_unitization_T (Nat.succ_pos k) hn hf hU,
    fun A _ _ _ _ _ hA => exists_multilinear_identity_of_choose_lt_catalan K (k + 1) A hA⟩

end TruthMines.Results.IdentityFreeDimension
