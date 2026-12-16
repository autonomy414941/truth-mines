# Explicit complex forms of larger strength than border strength

Status: open

## Target

[Bik–Draisma–Lampert–Ziegler Remark 1.5](https://arxiv.org/pdf/2502.10007v2#page=2) records the absence of an explicit complex form with a strength jump. [Ballico–Bik–Oneto–Ventura Theorem 1.3 and Question 1.4](https://arxiv.org/pdf/2012.01237#page=2) give nonconstructive existence for quartics and ask for the minimal ambient dimension. Aim for an explicit family with an unbounded additive gap, giving a concrete upper bound for that minimum.

## Plan

Argument to test. Use sums of x_i² q_i(y) for diagonal quadrics with Vandermonde coefficients. Group four indices per degeneration. To prove exact strength, impose the linear factors of any hypothetical shorter decomposition, then polarize the remaining paired quadrics, viewed as a map to a hyperbolic space. On the y-space its values are isotropic. Restrict cross terms at a single generic x and use the polar identities to force a dimension obstruction on the y-space. The argument and bounds are not yet checked in Lean.

Lean. A first complete proof gives explicit char-zero quartics of exact strength 4k and border strength at most 3k in 40k−8 variables for k≥1. The proof checks Zariski closure by evaluating any polynomial in monomial coefficients along the punctured line. The key is finding two mutually orthogonal derivative images of dimension greater than m in the 2m-dimensional hyperbolic space of quadratic product pairs. Argument to test. The first image should itself be orthogonal to the image of the prior mixed constraints by polarizing the part of bidegree (1,3), which is zero. This should improve the dimension to 24k−4.
