# Strong spatial mixing and uniqueness of the square-lattice hard-core gas

Status: open

## Target

Certify a substantially larger interval of uniqueness in the nearest-neighbor hard-core gas on the square lattice. The critical activity is believed to be about 3.796. Sinclair, Srivastava, Štefankovič and Yin give 2.538. The December 11 preprint of [Eriksson](https://airr.science/papers/ARR-2026-5JPRDT07FR81ETEV/) claims strong spatial mixing to 2.580. Aim to go beyond both, treating the whole interval at once.

## Central gap

The Weitz recursion writes the occupation ratio at a vertex as the activity times the product of successive neighbor vacancy probabilities in smaller graphs. A proof using only the number of children loses all the short-cycle information. Even bounds on the growth rate of the tree lose the dependence of a child's sensitivity on its local geometry and marginal.

## Ruled out

- Argument: an endpoint-only proof of uniqueness is insufficient for the threshold, since monotonicity of uniqueness in uniform activity is open. The recent numerical work involving Peierls contours addresses the coexistence side.

## Next

Use a table of sets of deleted sites in moving lattice coordinates. At each step eliminate a vertex and its earlier neighbors. Any subset of those sites in the new frame gives a valid child type. Adaptive selection and ordering give a candidate 22,081-state certificate for activity 11/4.

For log-vacancy message x=log(1+R), write p=R/(1+R). Each state has a positive piecewise linear sensitivity f_i(x). The desired inequality is p sum_j f_j(x_j) < f_i(x). Bound the child sum by C+t sum_j x_j for t nonnegative. At any positive reference r at most the activity ceiling A, the expression p(C+t log(A/R)) is bounded by the tangent
(r+x-log(1+r))(C+t log(A/r))/(1+r)-t(x-log(1+r)).
This follows from log z ≤ z−1 or binary relative entropy. The same test applies to all activities at most A and to missing children. Next verify every endpoint exactly, mechanize the analytic reduction and check the full spatial mixing implication.

## Branch / PR

square-lattice-spatial-mixing, in progress.
