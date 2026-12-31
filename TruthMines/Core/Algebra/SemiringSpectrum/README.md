# Weak spectral separation of commutative semirings

The algebraic maximal-preorder construction yields weak separation by nonnegative
real-valued monotone semiring homomorphisms. It is formulated for a commutative semiring,
an arbitrary compatible comparison relation, reflection of the natural-number order
in the total extension, and the hypotheses of `Separation.separate`.
In particular this is not a claim of full Strassen duality for every preorder.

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
