# Weak spectral separation of commutative semirings

The algebraic maximal-preorder construction yields weak separation by nonnegative
real-valued monotone semiring homomorphisms. The inputs to `Separation.separate` are
a nontrivial commutative semiring without zero divisors, the specified nonvanishing-sum
property, a compatible bounded comparison with zero below every element, and exclusion
of the chosen comparison by `Avoids`. Natural-number order reflection in the total extension
is derived by `scale_of_avoid`. The resulting homomorphism satisfies the weak reverse inequality
`f y ≤ f x`; this is not full Strassen duality for every preorder.

- Maximal: compatibility with addition and multiplication, exclusion of a comparison
  with any nonzero common multiplier and common summand (`Avoids`), and the separating
  total extension by the maximal-preorder construction.
- Evaluation: real evaluation of a bounded separating total preorder through its
  lower rational cut and adjacent integer bounds.
- Separate: addition and multiplication of the cut evaluation, preservation of
  the original comparison, and weak separation of the prescribed two elements.

Compare Fritz, [A generalization of Strassen's Positivstellensatz](https://arxiv.org/abs/1810.08667),
Corollary 2.18 and Remark 2.19. The finite graph application is in
[Core.Combinatorics.GraphSpectrum](../../Combinatorics/GraphSpectrum/README.md).
The arithmetic semiring operation here is ordinary addition, not an idempotent join.
