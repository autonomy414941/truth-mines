# Strong spatial mixing and uniqueness of the square-lattice hard-core gas

Status: open

## Target

Certify a substantially larger interval of uniqueness in the nearest-neighbor hard-core gas on the square lattice. The critical activity is believed to be about 3.796. Sinclair, Srivastava, Štefankovič and Yin give 2.538. The December 11 preprint of [Eriksson](https://airr.science/papers/ARR-2026-5JPRDT07FR81ETEV/) claims strong spatial mixing to 2.580. The latest public proposals are [2.805 for SSM](https://github.com/lefttosolve2/open-math-agents/pull/267469) and [2.864 for homogeneous uniqueness](https://github.com/lefttosolve2/open-math-agents/pull/295825). Aim to exceed the public computations on a whole interval.

## Central gap

The Weitz recursion writes the occupation ratio at a vertex as the activity times the product of successive neighbor vacancy probabilities in smaller graphs. A proof using only the number of children loses all the short-cycle information. Even bounds on the growth rate of the tree lose the dependence of a child's sensitivity on its local geometry and marginal.

## Ruled out

- Argument: an endpoint-only proof of uniqueness is insufficient for the threshold, since monotonicity of uniqueness in uniform activity is open. The recent numerical work involving Peierls contours addresses the coexistence side.

- Computation: on 1,000 adaptively sampled masks at activity 2.85, eliminating a diagonal pair of sites gave estimated contraction factor 1.032 or worse across eight order choices versus 1.017 for single-site elimination. This discourages this choice of block but does not disprove block contraction.
- Computation: a 22,081-state certificate reaches 2.75 with factor 4999/5000 but is superseded. Checked exact arithmetic, re-read the newer Left to Solve submissions directly and confirmed higher claims. No submission of this value.

## First approach

Use a table of sets of deleted sites in moving lattice coordinates. At each step eliminate a vertex and its earlier neighbors. Any subset of those sites in the new frame gives a valid child type. Adaptive selection and ordering give a candidate 22,081-state certificate for activity 11/4.

For log-vacancy message x=log(1+R), write p=R/(1+R). Each state has a positive piecewise linear sensitivity f_i(x). The desired inequality is p sum_j f_j(x_j) < f_i(x). Bound the child sum by C+t sum_j x_j for t nonnegative. At any positive reference r at most the activity ceiling A, the expression p(C+t log(A/R)) is bounded by the tangent
(r+x-log(1+r))(C+t log(A/r))/(1+r)-t(x-log(1+r)).
This follows from log z ≤ z−1 or binary relative entropy. The same test applies to all activities at most A and to missing children. Lean now proves the full finite-volume implication for arbitrary bounded site activities. All endpoint inequalities and geometry checks pass in exact arithmetic.

## Other routes ruled out

- Computation: a path coupling on the alternating sublattice dynamics gives estimated growth 2.117 at activity 2.9 using disagreement weights on 3-by-3 neighborhoods and a uniformly random discrepancy order. In this test, every exterior continuation can be chosen adversarially at each step. This is too loose.
- Computation: replacing the unknown true average of the two extremal laws by an equal mixture with two free finite boundaries makes a likelihood-ratio relaxation incorrectly suggest uniqueness even at activity 10. Only rigorous bounds on that distribution would be usable.

## Second approach

A different approach uses stochastic ordering of the even and odd extremal Gibbs laws. On a diamond patch pick a test function symmetric under the odd reflection (x,y) ↦ (1-x,-y). Its expectation is the same in both laws. Average its rotations and take the conditional expectation given occupations on an outer diamond shell. If this function of the blocked sites just inside the shell is strictly monotone under every visible exterior flip, domination forces equality of the two laws on the interior.

For a central radius-three diamond, take the boundary of the overlap with its unit translate as test support. In addition, the even reflection across x+y=1 yields antisymmetric tests on the overlap with the diagonal translate. Always average each type over all rotations before quotienting by the dihedral group. Condition on the next shell. Each occupied exterior site blocks either a single corner or two consecutive sites. Along one side of the diamond, a mask of blocked sites can have no isolated interior one. Transfer from radius k-1 to k amounts to a product of four side matrices with one bit carried between adjacent sides. Small cases agree with subset summation.

Floating-point inequalities hold at activity 2.75 with test radius three and outer radius seven, and at activity 2.7 with test radius four and outer radius six. The latter reduces 6,480 test columns to numerical rank 1,135. This method uses homogeneity and can only give a uniqueness result.

## Next

Examine larger radii. A valid bound would need exact verification over the whole interval. The tests can involve heavy cancellation, so numerical success alone would not justify a submission.

## Branch / PR

square-lattice-spatial-mixing, in progress.
