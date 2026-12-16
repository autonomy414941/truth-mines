# Lower bounds for degree-sequence reconstruction from subgraph traces

Status: solved

## Result

Lean. For every fixed deletion probability in (0,1) and all sufficiently large n there are two n-vertex graphs with different degree-count vectors such that any estimator with at most exp(c (n/(log n)^5)^(1/9)) independent degree-sequence traces has failure probability greater than one third on at least one of the inputs. The estimator may use arbitrary statistics of all observed histograms and auxiliary randomness.

This answers the request for a nontrivial lower bound in [Gandikota, Grootveld and Yang, Section 6](https://arxiv.org/abs/2609.09397). Their Theorem 3.2 gives an Ω(n²) lower bound via edge counts and Theorem 4.1 an exp(Õ(n^(1/3))) upper bound. Closing the remaining gap and determining the complexity of edge counts are separate problems.

## Proof

Lean. Take disjoint unions of cliques with the same baseline B and sizes B+a indexed by a subset of [0,k). Every trace gives the degree contributions of independent binomial counts. Moment matching through degree s implies equality of the mixed binomial weights of every ordered assignment of difference orders of total at most s, without replacement. The proof multiplies by a power sum and subtracts the choices colliding with each existing position.

Lean. Interpolate the expectation of any bounded function of the histogram in successive clique-size offsets. Stop at total order s. Forward differences in the size are smoothed by disjoint chunks of the common baseline. Induct on the number of components with a weighted remainder bound, so the baseline need only pay for s differences in any one component.

Lean. With l the ceiling of log n, take k=100s²l and B proportional to s⁷l⁴. Counting gives two distinct subsets with the same power sums. They have the same size and offset total. The per-step smoothing bound is 1/(40000s³l²) and the one-trace gap is at most 2 exp(-s/6) for every bounded test. A common padding clique yields exactly n vertices. The same pair works against every estimator in the stated sample range.

## Verification

Both prior-art passes completed. No prior stretched-exponential lower bound found. All 16 modules passed the compiled audit and static checks. TruthMines.DegreeTrace.degree_sequence_lower_bound uses only propext, Classical.choice and Quot.sound. [Ready PR 699](https://github.com/tomato414941/truth-mines/pull/699).
