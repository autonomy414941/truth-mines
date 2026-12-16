# Explicit complex forms of larger strength than border strength

Status: solved

[Bik–Draisma–Lampert–Ziegler Remark 1.5](https://arxiv.org/pdf/2502.10007v2#page=2) records the absence of an explicit complex form with a strength jump. [Ballico–Bik–Oneto–Ventura Theorem 1.3 and Question 1.4](https://arxiv.org/pdf/2012.01237#page=2) give nonconstructive existence for quartics and ask for the minimal ambient dimension.

## Result

Lean. [PR 663](https://github.com/tomato414941/truth-mines/pull/663) gives the promised explicit examples. For every k≥1, t=4k, the sum of x_i² j^i y_j² over 0≤i<t, 0≤j<5t−7, with 0^0=1, has exact strength 4k and border strength at most 3k in characteristic zero. In particular k=1 gives a complex quartic of strength four and border strength at most three in 17 variables. The minimum ambient dimension remains open.

Lean. Impose all s linear factors of a short decomposition, and pair the remaining m quadratic products into a hyperbolic space of dimension 2m. Mixed polarization gives two orthogonality bounds on derivative images on restrictions of the y-space. The vanishing term of bidegree (1,3) lets one count the earlier mixed constraints in the first bound. Vandermonde pivots force saturation for t=4, and in the equality case the nonsingular diagonal form at the all-ones vector would vanish on a space of dimension above half. This sharpened two earlier estimates of 40k−8 and 24k−4 variables. The shared BBOV pencil on groups of four gives the upper bound by a polynomial identity for every equation in the monomial coefficients.

Computation. Integer substitutions checked 200 instances of the pencil identity and an enumeration checked the dimension inequalities through k=20. The general Lean proof is independent of these tests. All 14 modules and 40 public declarations passed the scoped build, compiled verification and submission checks.
