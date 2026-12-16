# Moving regular primaries: a comparable soft triple near a fold

**Draft local exclusion.** The primary masses may now vary, converging
to a fixed positive primary triple with a restricted ordinary fold.
Suppose all three light bodies tend to that fold and their three
distances are comparable; let \(R\) be their diameter and \(M\)
their total mass. Suppose \(M/R^3\to0\). Near the simple fold let
\(g\) be the value of the reduced soft force at its nearby extremum
for the varying primary configuration alone. Assume
\[
|g|=O(M^{1/2}).
\]
Then no such sequence consists of nonisolated physical points in
their own fixed-mass configuration fibres. This includes arbitrarily
vanishing normalized light mass fractions. Unlike the fixed-primary
fold result, the unfolding can enter the leading resolved equations.
This is one chart toward uniformity over a varying primary mass region;
it does not cover nested distances or arbitrary unfolding rates.

## Moving coordinates and scale

Use the regular heavy rotation slice at the limiting primary
shape. Its unperturbed restricted field at the fold has one
positive stiff eigenvalue \(h\) and a soft force with leading
term \(Ks^2\) in the soft orientation \(K>0\).
For nearby primary parameters \(\sigma\), the stiff graph and
the extremum of its reduced soft force persist analytically:
first solve the stiff equation and then use the nonzero soft
second derivative. Translate each graph so the extremum has
coordinates \((0,0)\); the original Cartesian axes may be
kept fixed. The translated stiff graph is \(t=\psi_\sigma(s)\),
with \(\psi_\sigma(0)=0\), and
\(\kappa=|\psi_\sigma'(0)|\to0\).
Its reduced soft force is \(f_\sigma(s)=g+K_\sigma s^2+O(s^3)\),
with \(K_\sigma\to K\).

Set \(z=t-\psi_\sigma(s)\). The primary field has
\[
 F_t=h_\sigma(s,z)z,\qquad
 F_s=f_\sigma(s)+A_\sigma(s,z)z,\qquad
 |A_\sigma(s,z)|\le C(\kappa+|s|+|z|).
\]
The last estimate follows by differentiating the stiff graph
equation and using \(\partial_tF_s=\partial_sF_t\).
All field coefficients have uniformly bounded derivatives on
the shrinking neighbourhood. Heavy motion in the full normalized
configuration contributes a common smooth perturbation \(O(M)\)
with observation derivatives \(O(M)\), by the regular heavy slice
equations. No light-heavy distances tend to zero.

Write \(\lambda=M/R^3\), \(X=\max |s_i|\), \(Z=\max|z_i|\).
Since every light gap is comparable to \(R\), the stiff
mutual terms are bounded by
\(C\lambda((\kappa+X)R+Z)\). Absorb the term \(C\lambda Z\):
\[
 Z\le C(M+\lambda(\kappa+X)R)=o(R).
\]
Thus the Cartesian stiff gaps are \(o(R)\), and every soft gap
has size comparable to \(R\). The mutual soft forces at the
two extreme soft positions have outward signs, with difference
at least \(cM/R^2\): each body contributes with one sign to
at least one of the extreme rows, and the two opposite-source
mass sums together are at least \(M\). This argument does not
discard zero limiting fractions.

The smooth soft force difference between those rows is bounded
by \(C[XR+(\kappa+X+Z)Z+ZR+MR]\). The term
\((\kappa+X+Z)Z/R\) is \(o(\lambda)\) by the stiff bound
and \(M/R=\lambda R^2\). It follows, after absorbing also
the \(Z\) term via the stiff bound, that
\(\lambda\le C(X+M)\). The exact weighted mean soft equation
uses the original Cartesian soft force so that internal forces
cancel. It implies
\[
 \sum_i w_i s_i^2
 \le C\bigl(|g|+M+(\kappa+X)Z+Z^2\bigr),
 \quad w_i=\mu_i/M .
\]
Here \(Z=o(R)\) and
\(Z\le C(M+(X+M)(\kappa+X)R)\), so the right side is at
most \(C(|g|+M)+o(X^2+R^2)\) by \(2XR\le X^2+R^2\).
All soft positions are within \(R\) of one another; hence
\(X\le R+\sqrt{\sum_i w_i s_i^2}\).
Putting \(\epsilon=M^{1/4}\), we obtain
\(X=O(\epsilon+R)\) and \(\lambda=O(\epsilon+R)\).
If \(R\le\epsilon\), the latter gives \(R\ge c\epsilon\).
If \(R/\epsilon\) were unbounded, then \(\lambda=o(R)\),
\(g=o(R^2)\), and the stiff estimate would give \(Z=o(R^2)\).
Divide each individual soft equation by \(R^2\).
Its mutual force is \(O(M/R^4)=o(1)\) while the smooth part
has the limit \(K(s_i/R)^2\). Some scaled soft coordinate
is bounded away from zero by the diameter, a contradiction.
This proves
\[
 R\asymp\epsilon,\qquad X=O(\epsilon),\qquad Z=O(\epsilon^2).
\]

## Mass-based analytic chart and its central fibre

Use \(s_i=\epsilon Y_i,\ z_i=\epsilon^2 Z_i\), and keep
\(w_i=\mu_i/M\) and \(\gamma=g/\epsilon^2\) as independent
chart parameters. This scale depends on the masses, not on
the diameter of a chosen solution. Boundedness was just
proved, and the limiting \(Y_i\) are distinct.
Eliminate the heavy slice first analytically: its perturbation
has the factor \(M=\epsilon^4\).
All pair distances divided by \(\epsilon\) have positive
limiting norms and analytic square-root branches. The stiff
and soft equations divided by \(\epsilon^2\) extend
analytically, for the soft force by writing
\[
 \frac{f_\sigma(\epsilon Y_i)}{\epsilon^2}
   =\gamma+\frac{f_\sigma(\epsilon Y_i)-g}{\epsilon^2}
\]
on the physical parameters. This is an analytic extension in
independent \(\gamma,\sigma,\epsilon\) without dividing any
primary parameter by a shape-dependent scale.

At \(\sigma=\epsilon=0\), where \(\psi'_0(0)=0\),
the stiff equations are \(hZ_i=0\).
The soft equations are the ordered collinear system
\(K Y_i^2+\gamma=\sum_{j\ne i}w_j(Y_i-Y_j)/|Y_i-Y_j|^3\).
No division by any \(w_i\) has been used and boundary weights
are permitted in the central fibre. The system is
complex-isolated at each real distinct ordered solution, as follows.

Write \(Y_2-Y_1=u>0,\ Y_3-Y_2=ut>0\) and
\((w_1,w_2,w_3)=(a,b,c)\). The mutual forces are \(u^{-2}F_i(t)\),
where
\[
 F_1=-b-c/(1+t)^2,\quad F_2=a-c/t^2,\quad
 F_3=a/(1+t)^2+b/t^2.
\]
Set
\[
 A=\frac{(F_3-F_2)/t-(F_2-F_1)}{1+t},\qquad
 B=\frac{F_2-F_1}{2A}-\frac12 .
\]
Subtract the three soft equations to get \(K u^4=A(t)\)
and \(Y_1=uB(t)\). The first equation gives
\(\gamma u^2=F_1-A B^2\).
Hence every solution obeys the rational eliminant
\[
 \gamma^2 A/K-(F_1-A B^2)^2=0.
\]
If \(b+c>0\), then \(t^3 A(t)\to b+c,\ B(t)\to-1/2\)
as \(t\to0\). The squared term has a pole of order six
while \(\gamma^2 A/K\) has order at most three, so the
eliminant is not identically zero. If \(b+c=0\), then
\(a=1,\ F_2=1,\ F_3=(1+t)^{-2}<1\) on the physical
interval, making \(A<0\); there is no real solution in
that order. With \(A\ne0\) and nonzero gap denominators,
a locally finite set of roots \(t\) gives only finitely many
complex choices of \(u,Y_1\). The signs in these rational
equations use the positive physical distance branches, so
the conclusion is germwise and does not rely on
nondegeneracy of the limiting real root.

The compact complex-ball finite-fibre argument now gives local
isolation at the actual positive parameters along every such
sequence. The exact replay verifies the two rational elimination
identities and the pole coefficients; it does not verify the
analytic scale proof in a kernel.

## The resolved regime is nonempty

For the three equal light fractions and \(t=1/4\), the exact
values are \(A=4664/125>0\) and
\(F_1-A B^2=-64192921/5247000<0\). Thus these formulas
give a real, distinct solution, at a negative value of
\(\gamma=\sqrt K(F_1-AB^2)/\sqrt A\).
The exact numerator \(2A V'-V A'\), \(V=F_1-A B^2\),
is nonzero there. The two force differences solve first for
the positive \(u\) and \(Y_1\); the remaining equation has
nonzero derivative in \(t\) by this numerator. The soft
central Jacobian is therefore invertible at that solution.
At the certified symmetric restricted fold, the derivative
of the reduced extremal force \(g\) with respect to the third
primary mass ratio is nonzero. Choose a nearby analytic
primary path with \(g=\epsilon^2\gamma\) by the implicit
function theorem, and physical light masses
\(\mu_i=\epsilon^4/3\). The regular normalized chart then
lifts this model to actual planar central configurations
for all sufficiently small positive \(\epsilon\).
This only asserts existence of this branch, not a count
for all nearby configurations.

## Scope and comparison

[Moczurad–Zgliczyński, Theorems 6 and 8 and Lemmas 9–10](https://arxiv.org/html/2109.09110v1)
justify normalization, compactness and the absence of light-heavy
collisions at arbitrary light ratios; their nondegenerate branch
continuation does not settle this moving fold chart.
[Figueras–Tucker–Zgliczyński](https://doi.org/10.1007/s10884-022-10230-6)
treat bifurcation of the massless equilibrium, not this quadratic
three-light scale. The earlier response-free fold result fixes
the primaries; this addendum only treats the comparable soft-outer
triple window for varying primary masses. It does not claim a
uniform small-light threshold across any full neighbourhood of
the bifurcation curve.
