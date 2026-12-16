# A nonsymmetric arc of singular primary triples

**Draft candidate.** Fix the exact equilateral primary fold near
\((1,1,c_F)\), \(c_F=1.468895553994\ldots\). It lies on a
nontrivial real-analytic arc of positive primary mass triples
\((1-d,1+d,c(d))\), \(c(0)=c_F\), which retains an actual
singular restricted equilibrium. For each fixed sufficiently small
\(d\) of either sign, the candidate gives finiteness modulo direct
similarity for all sufficiently small positive trailing triples,
without relative mass-ratio conditions. The smallness threshold is
pointwise. This does not cover the entire singular locus.

The following extends the earlier fold charts to a curved stiff
critical graph. The hypotheses at a primary vector are: a unique
singular restricted site at the equilateral primary shape, a simple
fold there with positive stiff Hessian eigenvalue, regular-simple
Hessians at all other sites, positive coalesced heavy response in
the positive-quadratic soft orientation, and nonzero exterior-singleton
soft response at every other equilateral restricted site. The Euler
branches are treated by the separate all-mass Euler addendum.

## Existence of a genuine arc

Use the reflection-axis certificate for the fold and the complete
restricted-site and response certificates in the preceding fold
notes. Write \(F_t,F_s\) for stiff and soft components in the
coordinate axes at the symmetric point. The derivative of
\((F_t,F_s,\det DF)\) with respect to \((t,c,s)\) there has
diagonal \(h,\partial_c F_s,2hK\) and determinant their product:
\(F_{s,t}=F_{s,s}=F_{t,s}=0\) at the site. Here \(h>0\),
\(K>0\), and the certified transverse force derivative is
nonzero. Using masses of sum one merely multiplies that derivative
by a positive factor at force zero. The implicit function theorem
gives analytic \(t(d),s(d),c(d)\). Nonzero small \(d\) makes
all three masses distinct, since \(c_F\ne1\).
The nonzero eigenvalue, fold derivative, and strict response
conditions persist. To see that no additional bad site appears,
use compactness away from primary collisions for masses bounded
below and the restricted-site isolations at \(d=0\). In the fold
chart the reduced soft force remains strictly convex, with a
critical zero at the continued fold, and thus no second zero
there. The remaining sites continue regularly. Consequently the
strict response inequalities hold at all the continued sites.
This argument gives an arc germ, not an effective interval in \(d\).

## Local estimates without reflection

Fix a primary triple on this arc and translate and rotate the
singular site to stiff/soft coordinates \((t,s)\). The stiff
critical graph is \(t=\psi(s)\), where
\(\psi(0)=\psi'(0)=0\). Set \(z=t-\psi(s)\).
The unperturbed field has
\[
 F_t=h(s,z)z,\qquad
 F_s=K s^2+O(|s|^3+|s z|+z^2),\qquad h(0,0)=h>0.
\]
For the soft expansion one can use
\(F_s+\psi'(s)F_t=g'(s)+O(z^2)\): the derivative of
this expression in \(z\) at \(z=0\) vanishes by differentiating
the stiff graph equation. This follows equally from the
gradient potential in the flattened coordinates. The perturbed
smooth external field differs by \(O(M)\) in fixed spatial
derivative norms, with \(M\) the total trailing mass, as in
the earlier notes. Mutual forces are evaluated in the actual
Cartesian \((t,s)\) coordinates. In particular mean soft
forces still cancel exactly before any coordinate projection.

The normal eliminations for a singleton, a pair with stiff gap,
or a whole triple with stiff outer scale do not require the
graph to be straight. They use \(h>0\), the leading
one-body soft force \(K s^2+O(s^3)\), and the limiting
normal blocks in the preceding singular-site note. The expansion
above supplies these hypotheses; the relative scale divisibility
there uses Taylor subtraction in the actual coordinates.

### A pair with soft gap

Put \(r=|\Delta(t,s)|\), \(S=m_1+m_2\), \(\nu=S/r^3\to0\),
\(a_i=m_i/S\), \(X=\max_i |s_i|\), \(Z=\max_i|z_i|\).
The stiff equations imply
\[
 |z_i|\le C(M+a_j\nu|\Delta t|),\qquad
 |\Delta z|\le C(Mr+Zr+\nu|\Delta t|).
\]
Using \(|\Delta t|\le CXr+|\Delta z|\) and absorption gives
\(|\Delta t|\le C(X+M)r\) and
\(|\Delta z|/r\le C(M+\nu X)\).
The weight-specific estimate above gives
\[
 \sum_i a_i z_i^2
 \le C(M^2+a_1a_2\nu^2(X+M)^2r^2).
\]
Since the soft gap has \(|\Delta s|\asymp r\),
\(a_1a_2r^2\le C\sum_i a_i s_i^2\).
The weighted mean soft equation, the lower bound
\(F_s\ge k s^2-Cz^2\), and absorption therefore give
\(\sum_i a_i s_i^2=O(M)\). In particular the dominant
member has \(s_{\mathrm d}=O(\sqrt M)\), even if the
other fraction vanishes.

For \(r=O(\sqrt M)\) both soft coordinates are
\(O(\sqrt M)\). The soft difference equation gives
\(\nu=O(\sqrt M)\), using the displayed stiff slope
estimate and the soft Taylor expansion; hence
\(|\Delta z|=O(Mr)\). In this regime \(\kappa=S/M^2\)
is bounded and \(S/M\to0\), so the exterior singleton
exists at a regular site. With \(t_0=\sqrt M\) and
\(s=t_0 U\), the central soft field is
\(f(U)=K U^2+G\), where the exterior singleton response
\(G\ne0\). At a nonzero scaled gap the degree-eight
elimination from the earlier tiny-pair chart is unchanged:
take the stiff coordinates of order \(M\) and divide
the soft equations by \(M\). The limiting stiff derivatives
are \(h\); the curved graph merely shifts their limiting
solutions. In the vanishing scaled-gap chart use
\(\eta=\kappa^{1/3}\), soft gap \(t_0\eta v\), and flattened
stiff mean and gap of scales \(M,M\eta\).
The actual stiff gap is \(O(M\eta)\) since the graph slope
is \(O(t_0)\). The mutual force scale is \(M\eta\) and
its stiff component has another factor \(t_0\); the smooth
differences are divisible by \(\eta\).
At the vanishing scaled gap, dividing the smooth soft difference
by the gap and by \(t_0\) gives \(\nu/t_0\to f'(U)\): the remainders
have difference quotient \(O(M)\) by \(|\Delta z|=O(Mr)\).
The normal derivatives remain \(h\), and the limiting
soft equations are \(f(U)=0,\ f'(U)v=v/|v|^3\).
Every admissible root is simple. The zero-\(\kappa\)
chart with distinct scaled sites likewise uses simple roots
of \(f\). This addresses all \(r=O(\sqrt M)\).

If \(r\gg\sqrt M\), then the dominant member is \(O(\sqrt M)\)
and the test member satisfies \(|s_{\mathrm t}|\sim r\).
The bounds above give \(z_{\mathrm t}=O(M+\nu r^2)=o(r^2)\).
Its soft equation therefore implies a positive outlier and
\(r^4\sim S/K\); in particular \(\nu=O(r)\).
The test fraction satisfies \(a_{\mathrm t}=O(M/r^2)\),
and the stiff bound improves to \(z_{\mathrm d}=O(M)\)
and \(z_{\mathrm t}=O(M+r^3)\). With \(\Delta=S^{1/4}\),
the extended stiff scalings are as follows.

* If \(S/M\) is bounded below, use \(s_{\mathrm d}=\Delta^2 U\),
  \(s_{\mathrm t}=\Delta V\), \(a_{\mathrm t}=\Delta^2\beta\),
  \(z_{\mathrm d}=\Delta^4 W,\ z_{\mathrm t}=\Delta^3 Z_*\),
  and parameterize the exterior singleton mass by \(\Delta^4 b\).
  The Cartesian stiff gap is divisible by \(\Delta^2\).
  Hence the stiff mutual forces are divisible by \(\Delta^3\)
  at the test and by \(\Delta^5\) at the dominant member.
* If \(S/M\to0\), use \(\eta=\sqrt M/\Delta\to0\) and
  \(\zeta=\Delta/\eta\to0\). Then
  \(\Delta=\eta\zeta,\ M=\eta^4\zeta^2,\ S=\eta^4\zeta^4\).
  Take \(s_{\mathrm d}=\sqrt M U,\ s_{\mathrm t}=\Delta V\),
  \(a_{\mathrm t}=\eta^2\beta\),
  \(z_{\mathrm d}=M W,\ z_{\mathrm t}=\eta^3\zeta^2 Z_*\).
  The test scale divides both \(M\) and \(\Delta^3\)
  as analytic monomials. Since the Cartesian stiff gap is
  divisible by \(\Delta^2\), the test and dominant stiff
  mutual terms are divisible by \(\Delta^3,\eta^2\Delta^3\)
  respectively, as needed.

In both charts the bounded variables represent every such
subsequence, and the divided equations are analytic since the
Cartesian separation divided by \(\Delta\) has nonzero soft
limit. The divided stiff equations have invertible leading
derivatives \(h\), and the divided test soft force is
\(K V^2-1/V^2\) to leading order with a simple positive root.
After eliminating these normal variables and the heavy and
off-site equations, the dominant soft equation divided by
\(M\) is a nonzero quadratic in \(U\): up to the positive
choice of soft-mean units it is the same
\(K U^2+G+\beta/V^2\) equation as in the straight-graph
chart. The \(G\) term includes the coalesced pair response
when \(S/M\) has a positive limit. Its sign is immaterial
in these far-gap charts. The limit quadratic gives finite
local fibres.

### Whole triple with soft outer scale

Write \(R\) for the outer diameter and
\(\lambda=M/R^3\to0\). At outer scale the groups consist of
three singletons, or a short pair and a singleton. The inner
pair coefficient \(\nu=S/r^3\) is bounded by its difference
equation since the distant derivatives are \(O(\lambda)\).
For \(X=\max |s_i|,Z=\max|z_i|\), the stiff equations give
\[
 Z\le C(M+\lambda X R+\nu r)=o(R),
\]
with the pair term omitted if absent, since
\(\nu r\le C S^{1/3}=o(R)\). Indeed the Cartesian stiff
difference on the outer scale is \(O(Z+XR)\) and \(\lambda Z\)
is absorbed. Thus \(\sum w_i s_i^2=o(R^2)\) by the full
mean soft equation. This yields \(X=O(R)\), the heavy-weight
group at scaled soft position zero, and the same positive
outlying-group equations as in the straight-graph proof:
\(M/R^4\) stays bounded above and below, and only one outlying
group can occur. Now \(R\asymp M^{1/4}\).

If the outlier is the short pair, its weighted mean stiff
equation and that of the dominant singleton give the bound
\(O(M+\lambda R^2+r^2)\) for both flattened group
centres. Taylor replacement by the pair mean costs \(O(r^2)\)
in the smooth field and \(O(Mr^2/R^4)=O(r^2)\) in the
distant field. The remaining graph difference is \(O(R^2)\)
and the unknown stiff centre differences have coefficient
\(O(\lambda)\) and are absorbed. In particular the dominant
singleton's squared flattened displacement is \(o(M)\)
since \(r=o(R)\). This contradicts the negative mutual soft
force required on it: its smooth force is bounded below by
\(k s^2-Cz^2+cM\), with \(c>0\) from the coalesced response.
So the inner group is the short pair.

If its \(\nu\to0\), absorb its stiff force using
\(|\Delta t|\le 2Z+CXr\), giving
\(Z=O(M+\lambda R^2+\nu Xr)=o(\sqrt M)\).
Here \(X=O(R)\) and \(\nu r\le C M^{1/3}\).
The positive coalesced response now contradicts the mean soft
equation. Thus the inner pair has a stiff gap of order \(M^{1/3}\).
The mean soft comparison and the leading positive-side location
of the outlier bound the inner soft mean by \(O(M^{1/3})\)
and the outlier's fraction by \(O(M^{1/6})\), as before:
the negative force of order \(m_{\rm out}/R^2\) is bounded
in magnitude by the negative part of the smooth mean force,
which is \(O(M^{2/3})\). The same lower bound controls the
mean soft square.

Use the straight-graph \(\rho=M^{1/12}\) chart here in the
original Cartesian axes. Stiff coordinates are \(O(\rho^4)\);
the curved graph contributes at orders at least \(\rho^6\)
at the outlier and \(\rho^8\) at the inner pair, so the
normal leading blocks and analytic divisibility are unchanged.
The inner soft force can now have a mixed quadratic term
\(C_1 ts\). It contributes zero at the central fibre:
the leading pair soft gap vanishes and the leading weighted
stiff mean is zero, hence the leading weighted mean of \(ts\)
is zero. Thus the final residual is still a quadratic with
leading coefficient \(K\) in the inner soft mean. The central
fibre is locally finite, even at its double root, by the same
analytic small-neighbourhood argument as in the parent manuscript.

## Scope and verification

These local exclusions replace the uses of reflection in the fold
charts; all other cluster limits are covered by the earlier regular
and stiff charts. They extend the Draft small-light candidate to
the exhibited nonsymmetric arc. The accompanying exact replay
checks the new monomial divisibility, weight estimate identity
and mixed-term cancellation. It is not a machine proof of the
analytic estimates or of the entire continuation argument.

[Leandro](https://doi.org/10.1137/100789701) proves the restricted
degeneracy locus is a simple closed analytic curve, and
[Figueras–Tucker–Zgliczyński](https://doi.org/10.1007/s10884-022-10230-6)
analyze its restricted bifurcations. Those are statements
about the massless problem. This addendum concerns physical
three-light configurations along an arc of that locus, outside
the nondegenerate hypotheses in
[Moczurad–Zgliczyński, Theorem 11](https://arxiv.org/abs/2109.09110).
No priority claim is made.
