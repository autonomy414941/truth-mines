# Lower bounds for degree-sequence reconstruction from subgraph traces

Status: open

## Problem

[Gandikota, Grootveld and Yang, Section 6](https://arxiv.org/abs/2609.09397) ask for a nontrivial lower bound for recovering a graph's degree-count vector from independent vertex-deletion traces. They give an Ω(n²) lower bound via edge counts and an exp(Õ(n^(1/3))) upper bound. Seek a stretched-exponential lower bound for every fixed retention probability in (0,1).

## Strategy

Argument to test. Two unions of cliques can have equal size and distinct degree sequences while their clique-size offsets have many matching power sums. Each trace consists of independent binomially thinned clique sizes, observed without component labels. Expand the translated binomial laws in powers of the finite difference operator. Symmetry and power sum matching should annihilate every low-order term. The large common clique size should damp the remaining terms, giving exponentially close full distributions.

## Prior art

Initial prior-art pass completed and located the external problem. No stronger lower bound found in the initial search.

## Proof design

Lean. Moment matching through degree d implies equality of the mixed binomial weights of every ordered assignment of difference orders of total at most d, without replacement. The proof multiplies by a power sum and subtracts the choices colliding with each existing position.

Argument to test. Interpolate the expectation of any bounded function of the histogram in successive clique-size offsets. Stop at total order d. Forward differences in the size are smoothed by disjoint chunks of the common baseline. Induct on the number of components with a weighted remainder bound, so the baseline need only pay for d differences in any one component.
