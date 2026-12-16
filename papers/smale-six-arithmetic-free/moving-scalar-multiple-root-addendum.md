# Uniform continuation near the three scalar restricted sites

**Draft candidate.** At each of the three fixed positive primary mass
ratios identified in the scalar-Hessian classification, there is
a whole neighbourhood of positive primary triples and a common
positive smallness threshold for the total trailing mass, such
that every corresponding physical planar six-body fibre is finite
modulo direct similarity. There is no relative light mass
restriction. The earlier moving-scalar charts handled all
allocations except a tangentially colliding pair of tests at a
multiple zero of the moving leading angular torque. We close that
case here. The argument remains Draft; it supplies neither an
effective neighbourhood nor finiteness for all positive six-body
masses. The moving restricted cusp is a separate problem.

## The leading angular zero has order at most three

Use the normalized one-dominant triple notation. Let \(e\) be
the sum of the two test fractions, \(\delta\) the cube root of
the total light mass, and \(D=\|A_{\mathrm{tf}}\|+\delta\),
where \(A_{\mathrm{tf}}\) is the moving trace-free restricted
Hessian. The first nonzero angular field after division by \(D\)
has the form
\[
 f_0(\theta)=u\sin2\theta+v\cos2\theta
             -w(3A\sin3\theta+B\sin\theta).
\]
Here \(A,B\) are the mode-three and mode-one coefficients of the
primary cubic in the scalar reflection frame; the fixed positive
test-circle scale is absorbed into \(w\ge0\). The coefficients
are not all zero. At equal primaries \(A\ne0,B=0\); at the two
unequal ratios the existing certificate gives \(A<0<B\) and
\(9A+B<0\). The new rational interval replay also verifies
\(5A+B<0\) at each of the unequal ratios.

If \(w=0\), the zero is simple. Otherwise a zero of order at least
four would force both \(f_0''+4f_0\) and its derivative to vanish.
The former, apart from a nonzero factor, is
\[
 \sin\theta\,[5A(4\cos^2\theta-1)-B].
\]
At a zero of the sine the bracket equals \(15A-B\ne0\), and
the sine is simple. Away from the sine zeros a zero of the
bracket can be multiple only at \(\cos\theta=0\), which would
give \(5A+B=0\), also excluded. Thus the leading field has only
simple, double or triple zeros, for every limiting anisotropy
direction and relative scale.

## A mass-based tangential pair chart

By the preceding tangential scale estimate \(e=o(D)\),
the two angles coalesce, and \(e/(D r_{12}^3)\) is bounded,
where \(r_{12}\) is the distance of the two tests in the
\(\delta\)-scaled Cartesian coordinates. Set
\[
 \eta=e/D,\qquad N=e/(D r_{12}^3),\qquad
 \theta_\pm=u\pm d/2,\quad d>0,
\]
with the weights of the two tests relative to their sum denoted
by \(a_+,a_-\) and \(\ell=a_+-a_-\).
We regard \(N\) as independent during normal elimination, and
impose its mass relation only on the final angular equations.
Use \(A_{\rm tf}=D\widehat A\), \(\delta=D\widehat\delta\)
and \(e=D\eta\) in the preceding moving-scalar field chart.
Collect the remaining primary and normalized parameters,
including \(D,\widehat A,\widehat\delta\), as \(p\).
For fixed masses these parameters and \(\eta\) are fixed,
independently of \(d,u,N\).

After removing the heavy bodies and dominant light by their
regular normal equations, let \(P\) be the resulting common
smooth test field, including its analytic dependence on the
two test positions. Write the test radii as \(r_\pm\). In the
divided radial equations the pair forces are represented by
\[
 D N a_{\mp}\,(r_\pm-r_{\mp}\cos d).
\]
At \(D=0\) both radial blocks are \(3h\), and their normal
solutions are \(r_\pm=r_0=h^{-1/3}\), independent of all
angular variables. They therefore solve analytically even at
\(d=0\), where \(r_+=r_-\) by uniqueness of the radial solution.
Consequently \(r_+-r_-=Dd\) times an analytic function, and
the signed normalized distance has the form \(r_{12}=dL\)
with \(L\) analytic and positive near the physical germ:
\[
 L^2=((r_+-r_-)/d)^2+
                 2r_+r_-(1-\cos d)/d^2.
\]
The remaining mass relation is exactly
\(\eta=N d^3 L^3\). No division by either test fraction
has been made in the radial or angular equations.

The normal angular torques are \(J y_\pm\cdot P(y_\pm)\),
with \(J\) the right-angle rotation. Divide them by \(D\).
The quotient is analytic even before radial elimination,
since the \(D=0\) common field is radial. At
\(\eta=N=0\) each quotient on its solved radial branch
is the same analytic one-test function \(f(\theta;p)\),
with limiting value \(f_0\). For general small \(\eta,N\)
their errors relative to these one-test values are sums
of \(\eta\) times analytic functions and
\[
                 D N d(D\,E_\pm+d\,G_\pm),
\]
where \(E_\pm,G_\pm\) are analytic. To see the latter factors,
differentiate the radial IFT in the artificial parameter \(N\):
its forcing is \(D a_\mp(r_\pm-r_\mp\cos d)\).
The radial difference is divisible by \(Dd\) and
\(1-\cos d\) by \(d^2\); integration in \(N\) gives
the stated factors. Because the already-divided torques
are analytic in the radii, substitution preserves those
factors. The \(\eta\)-error in their difference has one more
factor \(d\): at coincident arguments both evaluate the same
external field at the same solved radius.

The weighted mean of the normalized torques has no mutual
term. Their difference divided by \(d\) equals
\[
        N\Theta,\qquad \Theta=r_+r_-\,\frac{\sin d}{d}>0
\]
on real points of this local chart. Thus the scalar
difference is a secant of \(f\), up to analytic errors
\(O(\eta+DN(D+d))\), equated to \(N\Theta\).
The two individual mutual torques have magnitudes bounded
by \(C N d\). These formulas apply even at \(a_\pm=0\)
and record the sign and the mass scale separately.

## Double leading root: a log-gap criterion

The following argument will also be used after rescaling a
triple zero. Recenter the angular variable at the nearby
stationary point of the one-test function: \(f'=0\)
there when \(\eta=N=d=0\). The double root in the limit
gives a nonzero coefficient \(K=\tfrac12 f_0''\).
Solve the divided torque difference for the unweighted
midpoint \(u\); its derivative there is \(2K\).
The remaining weighted mean \(F(d,N;\eta,p)\) has both
first derivatives zero at \(d=N=\eta=0\) for each fixed
nearby \(p\). For \(d=0\) the artificial pair force is zero
and the radial equation is the one-body equation; the
derivative of its torque at the solved common extremum
vanishes. For \(N=0,\eta=0\), the two tests separately
use that one-body radial graph, so the \(d\) derivative
vanishes for the same reason. There is no condition on
the value of the extremal torque.

At the central parameters the quadratic part of \(F\),
apart from its constant, is
\[
 Q= \frac{\Theta_0^2 N^2}{4K}
       +\frac{\ell\Theta_0 Nd}{2}+\frac{K d^2}{4}.
\]
Indeed the leading midpoint is \(\Theta_0N/(2K)\);
the error terms involving \(D\) vanish at the central
parameters. Along the mass relation, for fixed \(\eta>0\),
the positive \(N\) is locally an analytic function of
\(\log d\), with first and second derivatives
\(-3N+o(N)\) and \(9N+o(N)\), since \(L\) is positive and
analytic after solving the midpoint. The two log derivatives
of \(F\) have leading quadratic
\[
 \frac{9\Theta_0^2 N^2}{K}+2\ell\Theta_0 N d+K d^2.
\]
It is definite with the sign of \(K\), uniformly for
\(|\ell|\le1\). The small error terms preserve strict
definiteness: analytic terms of degree at least three remain
higher order, and first-order terms have a factor \(\eta\),
so their log derivatives are \(O(\eta(d+N))=o(d^2+N^2)\)
on \(\eta=N d^3 L^3\). Therefore the mean equation has
locally isolated fixed-mass roots, even if a root is tangent.
The proof also works with \(K<0\).

## Triple leading root: a cubic scale and its residual fold

For a triple zero, recenter the one-test function at its
nearby point of zero second derivative, which exists
analytically since \(f_0'''\ne0\). In this angular coordinate
\[
 f(x;p)=\beta+\alpha x+K(p)x^3+O(x^4),\qquad K(p)\to K_0\ne0.
\]
Use the scale, constant on the fixed-mass fibre,
\[
       t=\max\{|\beta|^{1/3},|\alpha|^{1/2},\eta^{1/5}\}.
\]
The use of a maximum is only for estimates; the normal
equations below extend analytically in the selected \(t\)
and the bounded normalized coefficients as independent
chart parameters.

Both angular coordinates are \(O(t)\). For if
\(X=\max|x_i|\gg t\), the torque difference and its error
bound give \(N=O(|\alpha|+X^2+\eta)=O(X^2)\) by absorbing
the small \(DN(D+d)\) term. If \(d=o(X)\),
the individual mutual torque \(O(Nd)\) is \(o(X^3)\).
Otherwise pass to a subsequence with \(d\asymp X\);
then \(Nd=O(\eta/d^2)=o(X^3)\) by the mass relation.
All smooth errors are also \(o(X^3)\), but \(f\) at the
extreme coordinate has its nonzero cubic leading term,
a contradiction. Now \(N=O(t^2)\) by the same difference
bound.

Set \(x_i=t Y_i,\ d=tV,\ N=t^2 n,\ \eta=t^5\lambda\);
\(\alpha_0=\alpha/t^2\) and \(\beta_0=\beta/t^3\).
The individual normalized torques divide analytically by
\(t^3\), and the divided difference by \(t^2\).
In the one-body part subtract \(\alpha,\beta\) before
division and restore them by the independent normalized
coefficients. The \(\eta\) error is divisible by \(t^5\)
and the analytic \(DN d(D+d)\) error by \(t^3\).
At the central parameters the restoring force is
\[
            F_0(Y)=\beta_0+\alpha_0Y+K_0Y^3 .
\]
The divided mutual equations and mass relation are
\(F_0(Y_+)-F_0(Y_-)=n r_0^2 V\) and
\(\lambda=n V^3 r_0^3\), with the weighted mean zero.

If \(V\) has nonzero limit, put \(\kappa=\lambda/r_0\)
and write \(v=(Y_++Y_-)/2\).
The central difference and mean equations imply
\[
\begin{aligned}
 3K_0 v^2&=\kappa/V^3-\alpha_0-K_0V^2/4,\\
 v(2\alpha_0 V^3+2K_0V^5+\kappa)
   +3\beta_0 V^3+\tfrac32\ell\kappa V&=0 .
\end{aligned}
\]
After squaring the second equation and substituting the first,
the resulting polynomial in \(V\) has degree fifteen and
leading coefficient \(-K_0^3\ne0\). Its denominators are
nonzero in the chart; once \(V\) is fixed, \(v^2\)
fixes finitely many values of \(v\). This proves complex
local isolation even at a degenerate real solution, so
the compact finite-fibre criterion applies.

If \(V\to0\), then \(\lambda\to0\) and the scaled
coordinates coincide at a root of \(F_0\). At least one of
\(\alpha_0,\beta_0\) has nonzero limit, by the choice of
\(t\). Thus this depressed cubic has no triple root.
At a simple root, \(F'_0=n r_0^2\) must be positive:
the limiting \(n\) is nonnegative, and the derivative is
nonzero. Use \(V=\lambda^{1/3}w\); the mass law and the
difference equation solve \(w,n\) regularly and the
mean has a simple root. At a double root, use the preceding
log-gap criterion on the **scaled** equations with
\((V,n,\lambda)\) in place of \((d,N,\eta)\).
Its hypotheses hold exactly: at \(\lambda=n=0\) the two
scaled torques are evaluations of the same analytic
one-body function, while at \(V=0\) the artificial
mutual radial force is zero even when \(n\) varies.
Hence its two first-order vanishing identities persist
for nearby fixed external parameters. Its limiting
quadratic is the same log-gap quadratic with the nonzero
second derivative of \(F_0\) and multiplier \(r_0^2\).
This closes the subcollision also when the two test fractions
or the physical scales approach their endpoints independently.

## Assembly and checks

This eliminates the last tangential multiple-zero case from the
moving-scalar harmonic charts. All other restricted sites at
each of these fixed limiting primary triples are regular
simple by the exact site certificates and the Euler theorem.
Suppose no neighbourhood and common positive light threshold
worked. Take primary parameters tending to the scalar ratio
and light masses tending to zero along failures, and choose
nonisolated points from their infinite semialgebraic fibres.
The usual compactness and the moving local charts, now including
the multiple-root ones, exclude such a sequence. This proves
the claimed uniform scalar neighbourhood candidate, conditional
on review of the analytic blow-ups used throughout the Draft.

Combining this with the neighbourhood result at an ordinary fold
gives a common small-light threshold on any compact subset of the
positive normalized primary mass simplex that avoids the symmetric
cusp ratio and its permutations. Indeed the all-primary addendum
classifies every other primary triple as ordinary-fold, scalar or
regular simple. At a regular-simple triple the local cluster
argument already admits analytic primary parameters: the limiting
Hessian stays simple and the nested ratio-four proof uses the
actual varying trace-free part. A finite subcover of the compact
set then gives a common threshold. This corollary still depends on
the analytic Draft and does not claim uniformity at the omitted
moving cusp or at the boundary of positive masses.

The replay checks the unequal-primary multiplicity separation,
the cubic eliminant and the log-gap quadratic. It does not
mechanize the analytic argument. The comparisons remain
[Moczurad–Zgliczyński](https://arxiv.org/html/2109.09110v1)
for the unrestricted-ratio compactness and nondegenerate
anisotropic continuation, and the classical coorbital
interaction for the separated test limit. No prior-art claim
about the latter or stand-alone novelty claim about a cubic
polynomial elimination is made.
