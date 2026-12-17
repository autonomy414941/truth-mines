# Two Gaussian polynomial unlinking tail mechanisms

Hand-proof checkpoint; prior-art audit and machine verification are
incomplete. The general U-conjecture is not claimed.

## Orthogonally separated first polynomial

Suppose f=sum P_i(X_i), a sum of arbitrary univariate polynomials on
orthogonal Gaussian coordinates, and g is an arbitrary polynomial
independent of f. If d=max degree exceeds two, change the sign of f
if necessary so its leading form's positive spherical maximum a
is its maximum absolute coefficient. Take a minimum-norm point
x_u in f>=u, of radius R. Uniform control of the lower-order terms
and trial points on a maximal coordinate axis give u/R^d -> a.
Every limiting direction maximizes the leading form positively; for
d>2 these directions are signed coordinate axes, by strict
comparison of the d-norm and 2-norm away from axes.

Pass to a subsequence with direction a fixed signed axis i. The
constraint is active, and the i derivative of f has magnitude
asymptotic to d a R^(d-1). Lagrange multipliers therefore give
x_j=lambda P_j'(x_j) with |lambda|=O(R^(2-d)). For j not i, x_j=o(R);
using |P_j'(x_j)|<=C(1+|x_j|^(d-1)) and absorbing the second term
gives x_j=O(R^(2-d)). Moving the i coordinate outward by [1/R,2/R]
increases its term by order R^(d-2). All the other coordinates may
therefore vary in any fixed bounded box while staying in f>=u.
The Gaussian probability of this thin box is at least
c R^(-1) exp(-R^2/2), while that of f>=u is at most the norm-tail
bound O(R^(n-2) exp(-R^2/2)). If g depended on the i coordinate,
choose the fixed transverse box where the highest corresponding
coefficient is bounded away from zero. A sufficiently high even
conditional moment of g on the tail would diverge, contradicting
independence.

The discarded P_i(X_i) is independent of the remaining statistic and
g together. Its characteristic function is analytic on either real
half-line: split the x integral into two half-rays, separately
rotate by a sufficiently small angle of the sign giving leading
monomial decay, and integrate holomorphically in a complex
neighborhood of the nonzero real parameter. Gaussian decay controls
the arc; its lower polynomial terms lose at most O(angle times
radius^(degree-1)), dominated by the leading monomial. Continuity
at zero and analyticity imply a dense nonzero set, where the joint
characteristic function identity can be divided. Continue by
continuity and induct.

For degree at most two, an exponential tilt by f has mean
s(I-2sA)^(-1)b and covariance (I-2sA)^(-1) if f=X^TAX+b^TX+c.
Approaching a pole of an extreme nonzero eigenvalue makes its
eigenspace variance diverge. The highest block-degree coefficients
of g in tilted standardized coordinates would grow if that block
were essential, contradicting the fixed L2 norm under independence
and finite-dimensional equivalence of polynomial coefficient and
Gaussian L2 norms. The mean shift of the block does not affect
its highest block-degree coefficients. The other affine coordinate
maps have invertible limits. Remove this block and repeat (its
Gaussian quadratic characteristic function is nonzero, or one may
analytically continue the remaining tilt identity). The final
kernel linear direction is removed by its unbounded mean shift.

## Nonseparable homogeneous first polynomial with definite curvature

Let d>2 and let the positive maximum a of f on the sphere attain
the maximal absolute value. Assume its maximizers are just a single
unit v, or v and -v. In orthogonal coordinates (x,y) along v, suppose
f(x,y)=a x^d+x^(d-2) y^T B y+terms of transverse degree >=3,
with B strictly positive or strictly negative definite and
B < ad/2 I. (The antipodal positive maximum, if present, has the
same transverse quadratic term because d is then even.)
The peak-elimination argument of PR #739 uses an even power of g
larger than the ambient dimension to apply in this dimension;
therefore g is a polynomial of y alone.

As R->infinity, condition on f>=aR^d. Away from fixed small caps
about the positive maximizing rays, the event requires norm at
least (1+c)R and contributes negligibly relative to the one-sided
standard Gaussian tail at R. In each cap and for |y|<=epsilon R,
monotonicity in outward x gives a unique threshold
x_*(y)=R-y^T B y/(ad R)+O(|y|^3/R^2). This follows by Taylor
expansion of the fixed implicit equation in (x/R,y/R) near (1,0).
The Mills ratio shows pointwise that the conditional weighting at y,
relative to the Gaussian tail at R, is exp(y^T B y/(ad)).
It is dominated before integrating in y by C exp((lambda_max(B)/(ad)
+C epsilon)|y|^2), using the threshold expansion and x_*>R/2.
After multiplying by the standard transverse Gaussian density this
is integrable for small epsilon. Regions with |y|>epsilon R in the
chosen caps also require norm >=(1+c_epsilon)R, by compactness of
normalized directions in any fixed interval of norm/R near 1.
Consequently the conditional transverse distribution converges to
the centered Gaussian with covariance Sigma=(I-2B/(ad))^(-1).
If there are two caps their limiting transverse laws coincide.

By independence, g has unchanged distribution under that limit.
But Sigma is either strictly above or strictly below the identity
in every direction. If g is nonconstant with top homogeneous term
P of degree m, the log absolute-tail asymptotic at level u, divided
by u^(2/m), is -1/(2 max_{unit z}|P(z)|^(2/m)), by uniform
lower-order control, radial Gaussian bounds, and a small cone at
a maximizing direction. Under covariance Sigma the top polynomial
is P composed with Sigma^(1/2), whose maximum strictly changes:
the ellipsoid strictly contains, or is strictly contained in, the
unit ball. Thus g cannot be nonconstant in this case.

Mixed-sign or degenerate transverse curvature and unequal
conditional laws from several peak axes remain unresolved.
