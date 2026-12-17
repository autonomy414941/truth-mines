# Gaussian polynomial unlinking (U-conjecture)

Status: open

**Target.** For real polynomials f,g of a standard Gaussian vector,
does independence imply that they depend on disjoint blocks after an
orthogonal change of variables? See [Hong and Hu, §1](https://arxiv.org/abs/2012.14568).
Aim first at all homogeneous polynomials of arbitrary degree in
three dimensions, beyond the known two-dimensional case.

**Prior argument checked.** [Zinger and Linnik, Theorem 2](https://www.mathnet.ru/eng/dan33365)
give orthogonal extreme directions reducing the two homogeneous
statistics to (X,W) and (Y,W) with X,Y,W independent standard
normals. This leaves an actual shared coordinate. [Hargé](https://doi.org/10.1016/j.anihpb.2004.05.005)
uses convexity and Hong–Hu use even quasi-convexity.

**Remaining argument to check.** If the binary form f of degree d uses
both variables essentially, the negative moment of order 1/d is
finite by polar coordinates, since each root has multiplicity <d.
Conditional on W=w, change variables X=wt. This expectation is
the integral of |f(t,1)|^(−1/d) against the weight exp(−w²t²/2)
times the normalizing constant, hence strictly decreasing in |w|.
The analogous function for g is also strictly decreasing. Conditional
independence and strict positive covariance contradict independence.

**Lean, first turn.** The extreme-direction reduction now checks
from independence in three dimensions. At a unit peak v of |f|,
U(x)=|f(x)/f(v)|^(2/d) ≤ ‖x‖². The expectation of the tilt
exp((1−1/R²)U/2) is at most R³ by dilation. Weight also by
g⁴/R⁴ and translate x=Rv+y. Independence bounds the integral
by E(g⁴)/R. But at each y the tilted density stays bounded below
as R grows, by quadratic contact on the line v+ty (the polynomial
‖v+ty‖^(2d)−(f(v+ty)/f(v))² has a double zero). A varying
polynomial in R then gives a positive lower bound, contradicting
a.e. subsequential convergence to zero. Continuity extends
invariance to all y. Swapping the roles gives orthogonal peaks.
Next prove integrability with two bounded affine charts for the
binary forms, and exclude sharing by the strict covariance argument.
