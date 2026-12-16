# Response-free continuation at a simple restricted fold

**Draft candidate.** Fix three positive primary masses. Suppose that
the equilateral restricted problem has exactly one singular site, that
site is an ordinary fold, and all other restricted sites have regular
simple Hessians. Then the small-light finiteness candidate applies to
**every sufficiently small positive trailing triple**, with no constraints
on its ratios. The threshold may depend on the primary masses. In
contrast to the nonsymmetric arc addendum, this criterion does not
assume a sign or nonvanishing for any first-order mass response.
The Euler branches are already handled. This note does not establish
finiteness for arbitrary positive six-body mass vectors.

Use the notation of the nonsymmetric fold arc. In Cartesian axes
\((t,s)\) the stiff eigenvalue is \(h>0\), the soft quadratic
coefficient is \(K>0\) after orientation, and the stiff critical
graph is \(t=\psi(s)=O(s^2)\). The trace of a restricted
Hessian at an equilateral site is positive, so the rank-one
nonzero eigenvalue is positive. On subtracting the graph, the
soft bound is \(F_s\ge k s^2-Cz^2\), \(z=t-\psi(s)\);
the external perturbation is \(O(M)\) in fixed observation
derivative norms. We only replace the formerly response-dependent
charts. Singleton, stiff pair, and stiff outer triple charts
are unchanged.

## A soft pair, with the third satellite at a regular site

Let the pair mass be \(S\), denote the remaining singleton mass
by \(\mu\), and write \(a_++a_-=1\) for the pair fractions,
\(\ell=a_--a_+\). Eliminate the heavy and separated singleton
equations analytically. Their solution is smooth in the two
pair positions and in \(S,\mu,a_\pm\), also when the pair
coincides, since their equations do not contain its singular
mutual force. At \(S=0\) the resulting smooth external field
is independent of both pair positions except as observation
variables, with the singleton mass \(\mu\) held fixed.

Use the unweighted soft midpoint \(u\), positive soft gap \(d\),
stiff midpoint \(T\), and stiff gap \(dL\). Define the independent
analytic parameter \(\nu\) for the inverse-cube pair coefficient;
its physical value is \(S/[d^3(1+L^2)^{3/2}]\).
Write \(E^\pm\) for the resulting external field at the two
pair positions. Solve
\[
 (E_t^++E_t^-)/2-\ell\nu dL/2=0,\qquad
 (E_t^+-E_t^-)/d-\nu L=0,\qquad
 (E_s^+-E_s^-)/d-\nu=0
\]
for \(T,L,u\). The differences are analytic at \(d=0\) by
subtraction of values of the **same** external field, also
when its source coordinates depend on the two positions.
The leading normal Jacobian is block triangular with diagonal
\(h,h,2K\): after eliminating the first two equations at
\(S=\mu=\nu=d=0\), \(T=\psi(u)\), \(L=\psi'(u)\) and the
last divided difference becomes the derivative of the reduced
soft force. The physical soft pair chart has \(\nu\to0\),
and the difference equations give \(L\to0\) in these axes.
This parametrizes every such sequence near the fold.

The remaining equation is the weighted external soft mean
\(f=a_+E_s^++a_-E_s^-=0\). At \(S=0\), \(d=\nu=0\),
for each fixed small \(\mu\), the solved midpoint is the
nearby stationary point of the one-body reduced soft force.
It is well-defined by \(2K\ne0\), whether or not that force
value is zero. Both first derivatives \(f_d,f_\nu\) vanish
there. Indeed at \(d=0\) the stiff mean equation is the
one-body stiff equation even if \(\nu\) varies, so the
\(\nu\) derivative is a multiple of the vanishing soft force
derivative. For \(\nu=0\), \(S=0\), both stiff equations
separately put the two bodies on the one-body graph. The
\(d\) derivative of their weighted soft force at coincidence
also vanishes by the same stationary-point identity.

At zero masses \(u=\nu/(2K)+O((|d|+|\nu|)^2)\), since the
soft difference is \(2Ku+O((|u|+|d|+|\nu|)^2)\) after
the stiff eliminations. Both Cartesian stiff positions are
second order. Hence the quadratic part of \(f\) is
\[
 Q(d,\nu)=\frac{\nu^2}{4K}-\frac{\ell\nu d}{2}
          +\frac{K d^2}{4}.
\]
This identity and the uniformity in both fractions follow
directly from the weighted quadratic soft force at
\(s_\pm=u\pm d/2\). Thus, after discarding a constant,
analytic Taylor expansion of \(f\) has errors of orders
\(S(|d|+|\nu|)\), \((S+\mu)(|d|+|\nu|)^2\), and
\((|d|+|\nu|)^3\). These are Taylor estimates with analytic
coefficients, so applying two logarithmic derivatives does not
lose order.

For fixed actual \(S,\mu\), let \(\tau=\log d\) and impose
\(S=\nu d^3(1+L^2)^{3/2}\), with \(L\) the solved analytic
function. This locus is locally a graph in \(\tau\):
the derivative with respect to \(\nu\) of its logarithm is
\(1/\nu+O(1)\). The exact differentiation gives
\(\nu_\tau=-3\nu+O(\nu(d+\nu))\) and
\(\nu_{\tau\tau}=9\nu+O(\nu(d+\nu))\).
Consequently along this graph
\[
 f_{\tau\tau}=\frac{9\nu^2}{K}-2\ell\nu d+K d^2
                  +o(d^2+\nu^2)>0.
\]
Here the first-order error \(S(d+\nu)\) is harmless precisely
because the physical relation gives \(S=O(\nu d^3)\).
The leading form is uniformly positive for \(|\ell|\le1\).
This gives local isolation for fixed masses, including at a
tangent zero, without any assumption on the exterior singleton
response or on the relative rates of the masses.

## A whole triple with soft outer scale

Retain the notation \(R\) for the outer diameter,
\(\lambda=M/R^3\to0\). The geometric estimates in the
nonsymmetric fold note through \(R\asymp M^{1/4}\) use only
an \(O(M)\) perturbation, not its sign. They put a unique
dominant group at scaled soft position zero and a single
outlying group on the positive side. The outer groups are a
short pair and a singleton. Set \(\epsilon=M^{1/4}\) and
\(V_0=K^{-1/4}\), the limiting outlying soft coordinate
divided by \(\epsilon\).

### The pair is the inner, dominant group

Its pair difference coefficient cannot tend to zero. Otherwise
the stiff difference equation gives
\(|\Delta t|/r=O(R+\lambda)=O(R)\) by absorption, since the
smooth stiff-soft derivative is \(O(R)\) and the distant
derivative \(O(\lambda)\). The soft difference then gives
\(\nu=O(R)\). But \(S\sim M\) for the pair, so \(r=o(R)\)
gives \(\nu=S/r^3\gg M/R^3\asymp R\). This is impossible.
Hence the pair has a stiff gap of order \(M^{1/3}\).
Its mean soft force is negative of order \(m_{\rm out}/R^2\).
The bound \(k\sum a_i s_i^2-CZ^2-CM\), with
\(Z=O(M^{1/3})\), gives a soft inner mean \(O(M^{1/3})\)
and \(m_{\rm out}/M=O(M^{1/6})\) regardless of response sign.
The inner-pair chart from the nonsymmetric fold note now applies
unchanged.

### The pair is the outlying group

Let its total mass be \(S=o(M)\) and gap \(r=o(R)\).
The stiff group-mean estimate \(O(M+\lambda R^2+r^2)\)
from the nonsymmetric fold note gives the inner singleton
\(z_{\rm in}^2=o(M)\). Its mutual soft force is negative
with magnitude comparable to \(S/R^2\). Comparing with
\(k s_{\rm in}^2-C z_{\rm in}^2-CM\) proves
\[
 S/R^2=O(M),\qquad s_{\rm in}=O(\epsilon^2),\qquad
 S=\epsilon^6\beta,\quad \beta\ \text{bounded}.
\]
Its individual stiff equation then gives \(z_{\rm in}=O(M)\),
since its total distant mutual force is \(O(S/R^2)=O(M)\).

If the pair difference coefficient has positive limit, it is
\(h\); its relative scale is \(L_0=S^{1/3}=\epsilon^2\beta^{1/3}\).
If \(\nu\to0\), its gap is soft and
\(|\Delta t|/r=O(\epsilon)\) by the stiff difference. The
smooth soft derivative along the gap after subtracting the
dominant singleton attraction is
\[
 \epsilon(2K V_0+2/V_0^3)+o(\epsilon)
 =\epsilon\,4K V_0+o(\epsilon).
\]
The mixed derivative term is \(o(\epsilon)\): the smooth
mixed derivative is \(O(\epsilon)\) and the Cartesian
stiff gap slope is \(O(\epsilon)\). The raw stiff positions
are \(o(\epsilon)\) by the outer estimate. Hence
\(\nu/\epsilon\to4K V_0\), so the soft relative scale is
\(L_0=(S/\epsilon)^{1/3}=\epsilon^{5/3}\beta^{1/3}\).
Both scales give \(r^2=o(\epsilon^3)\); the flattened weighted
pair centre is now \(O(\epsilon^3)\).

Take independent parameters
\(\rho=M^{1/12}\), \(\theta=\beta^{1/3}\);
\(\epsilon=\rho^3,\ S=\rho^{18}\theta^3\).
Use:
* inner singleton \(s_{\rm in}=\epsilon^2 U\),
  \(t_{\rm in}=\psi(s_{\rm in})+\epsilon^4 W\);
* pair mean \(s_P=\epsilon V,\ t_P=\psi(s_P)+\epsilon^3 X\);
* Cartesian pair gap \(L_0(x,y)\) in the stiff regime,
  with \(L_0=\rho^6\theta\); and \(L_0(\epsilon x,y)\)
  in the soft regime with \(L_0=\rho^5\theta\).

The pair positions are obtained from the mean and gap using
the two analytic fraction parameters, so every possible
vanishing fraction is included. The outer distances divided
by \(\epsilon\) and the inner distance divided by \(L_0\)
have nonzero limiting norms. Divide the inner stiff force by
\(\epsilon^4\), pair stiff mean by \(\epsilon^3\), and
pair soft mean by \(\epsilon^2\). These divisions are analytic:
the outer stiff separation is \(O(\epsilon^2)\) with an
analytic factor, and the mean replacement error of the
unperturbed pair field is \(O(L_0^2)\), divisible by
\(\epsilon^3\) even in the soft regime. The pair relative
equations are divided by \(L_0\) in the stiff regime, or by
\(\epsilon L_0\) in both components in the soft regime.
In the latter regime the stiff relative equation has this
factor by the imposed stiff gap factor \(\epsilon\), the
mixed derivative \(O(\epsilon)\), and Taylor subtraction
of the outer interaction. The soft relative equation has
it by the vanishing soft linearization and the same distant
force subtraction; its mutual term has size \(\epsilon L_0\)
because \(S=\epsilon L_0^3\).
All these divisibility statements are analytic in \(\rho,\theta\).

The resulting pair mean soft equation is \(K V^2-1/V^2=0\)
at the centre and has a simple positive root. The pair mean
stiff and inner stiff derivatives are \(h\). In the stiff
regime the relative block has eigenvalues \(3h,-h\).
In the soft regime its stiff derivative is \(h\) and the soft
relative equation is \(4K V_0 y-y/|y|^3=0\), with nonzero
limiting gap and derivative \(12K V_0\). The leading mixed
stiff relative terms may depend on \(y\), but not conversely.
These blocks eliminate the normal variables by the implicit
function theorem. Finally the inner soft force divided by
\(\epsilon^4\) leaves
\[
 K U^2+G_{\rm self}+\beta/V_0^2=0 .
\]
No sign or nonvanishing of \(G_{\rm self}\) is required;
this is a nonzero quadratic even at a double root. The usual
local analytic finite-fibre criterion applies.

## Scope

These charts, together with the previously covered regular
and stiff clusters, give the criterion at the start. The
accompanying exact replay checks the normal form algebra,
the strict log-gap quadratic and the new scale divisibility.
It does not verify the analytic compactness or all implicit
function arguments in a proof kernel.

[Barros–Leandro](https://doi.org/10.1137/130911342) study
the bifurcation mass set of the restricted problem;
[Figueras–Tucker–Zgliczyński](https://doi.org/10.1007/s10884-022-10230-6)
treat its equilibrium count and bifurcations. This argument
concerns physical configurations with three positive light
masses at a simple fold, outside a nondegenerate restricted
limit hypothesis. No new restricted classification, cusp
theorem, or priority claim is made here.
