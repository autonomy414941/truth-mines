# Minimal Dimension of Non-Associative Algebras Without Low-Degree Identities

This directory formalizes sharp and near-sharp bounds on the smallest dimension of a
non-associative algebra satisfying no non-trivial polynomial identity of degree at most `d`,
addressing Question 2 (Section 5) of Mukhopadhyay, Ramya, and Shastri,
*Efficient Polynomial Identity Testing Over Nonassociative Algebras*
(APPROX/RANDOM 2025, [`arXiv:2509.11349`](https://arxiv.org/abs/2509.11349)).

## Main Results

Write `d = k + 2`. All definitions (`leaves`, `IsMultilinear`, the suffix-sum commutative algebra
`W`, and the cyclically tagged non-commutative algebra `T`) and `Claim.*` propositions live in
[Statement.lean](Statement.lean), and the corresponding public theorems are proved in
[Solution.lean](Solution.lean):

- **Commutative case (`minimal_dimension_of_char_ne_two`, `unital_dimension_of_char_ne_two`,
  `unital_minimal_dimension_odd`, `minimal_dimension`, `unital_dimension`,
  `exists_multilinear_identity_of_finrank_le`, `exists_multilinear_identity_of_unital`)**:
  Over any infinite field of characteristic different from two, the smallest dimension of a
  commutative non-associative algebra without non-trivial identities of degree `≤ d` is exactly
  `d - 1`, attained by `W (d - 1) K`. For unital algebras, the unital hull
  `Unitization K (W (d - 1) K)` gives dimension `d`, which is exact for all odd `d`. Over an
  arbitrary field, the matching bounds hold for multilinear identities.
- **Non-commutative case (`noncommutative_dimension_of_infinite`, `noncommutative_dimension`)**:
  Over any infinite field (of any characteristic), `T (d - 1) K` (dimension `3 (d - 1)`) and its
  unital hull (dimension `3 d - 2`) satisfy no non-zero identity of degree `≤ d`, while every
  algebra of dimension `m` with `m * choose m d < catalan (d - 1)` satisfies a non-zero
  multilinear identity of degree `d` (giving a lower bound growing like `2 d - 2 log₂ d - 3`).
  Over an arbitrary field, the matching bounds hold for multilinear identities.

## Module Layout

- [Statement.lean](Statement.lean): Core definitions (`leaves`, `IsMultilinear`, `W`, `T`) and the
  nine headline `Claim.*` propositions.
- [Solution.lean](Solution.lean): Public theorems matching `Claim.*`, delegating to
  [Main.lean](Main.lean) and [NonCommutativeMain.lean](NonCommutativeMain.lean).
- [Defs.lean](Defs.lean), [Basic.lean](Basic.lean), [Algebra.lean](Algebra.lean),
  [Expansion.lean](Expansion.lean), [Labellings.lean](Labellings.lean), [Orbit.lean](Orbit.lean),
  [Relabel.lean](Relabel.lean), [Count.lean](Count.lean), [Triangular.lean](Triangular.lean),
  [UpperBound.lean](UpperBound.lean), [Unital.lean](Unital.lean), [General.lean](General.lean),
  [LowerBound.lean](LowerBound.lean), [UnitalLowerBound.lean](UnitalLowerBound.lean),
  [NonCommutative.lean](NonCommutative.lean), [CatalanBound.lean](CatalanBound.lean): Internal
  proof modules.
