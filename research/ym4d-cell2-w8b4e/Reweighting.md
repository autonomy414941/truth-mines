# What a direct change of a Wilson seam costs

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Use an even periodic \(L^4\) Wilson lattice, \(L\ge4\),
\(b\ge0\), probability Haar and
\(S_\eta=\sum_p\eta_p\operatorname{Re}U_p\). Write \(p,q\) for
**normalized full-configuration** densities proportional to
\(e^{b S_+}, e^{b S_-}\), with ordinary and singly twisted
signs. Put \(n=L^2\), \(V=L^4\), and
\(\mathcal A(p,q)=\int\sqrt{p q}\).
This affinity is different from the two-slice marginal formula
for \(Z^-/Z\) in the shared untwisted Hellinger criterion.
Here the two measures include the individual links at the seam.

## 1. Ordinary versus a canonical seam

For one coordinate stack of flipped plaquettes,
\[
          \mathcal A(p,q)
          \le \exp\left[-\frac{n b^2}{4(4+27b^2)}\right].          \tag{1}
\]
Choose one of the two directions of the affected plaquettes.
Take the links in that direction starting at their base sites,
on the even transverse checkerboard only. There are \(n/2\).
No plaquette contains two selected links, and exactly one of
the six staples of each link changes sign. Conditional on the
remaining links, both densities are products over the selected
links. Each one-link pair has tilt vectors \(a,c\in\mathbb R^4\)
of norm at most \(6b\), with \(|a-c|=2b\).

The Hessian of \(\log M(|a|)\), for \(M\) in
[Attenuation.md](Attenuation.md), has radial eigenvalue
\(v(|a|)\) and three transverse eigenvalues \(p_1(|a|)/|a|\),
where \(p_1=M'/M\). Equation (3) there gives the lower bound
\(1/(4+27b^2)\) in every direction on this ball, by integrating
\(p_1'=v\) for the transverse bound. Thus the log of the
conditional one-link affinity
\[
       M(|a+c|/2)/\sqrt{M(|a|)M(|c|)}
\]
is at most \(-|a-c|^2/(8(4+27b^2))\). Multiply the bounds
and integrate against the geometric mean of the remaining
marginal densities, whose integral is at most one. This proves
(1) without a claim of independence of those marginals.

For direct likelihood reweighting the normalized second moment
is \(\int q^2/p\ge\mathcal A(p,q)^{-2}\). Indeed apply Hölder to
\(q=(\sqrt{pq})^{2/3}(q^2/p)^{1/3}\). Consequently the independent
sample average of \(e^{b(S_--S_+)}\) needs at least
\[
              \exp\{n b^2/[2(4+27b^2)]\}-1
\]
draws for unit relative RMS accuracy for \(Z^-/Z\).
At \(b=2.18,L=28\) this exceeds one million.
The lower bound applies even if the ratio to be estimated is
close to one.

## 2. A sign sheet can be moved

Suppose two sign assignments differ on \(D\) plaquettes.
For their normalized densities,
\[
           \mathcal A\le
      \left(1+\frac{2b^2}{(4+5b)^2}\right)^{-D/228}.               \tag{2}
\]
In particular every change by link signs of the flatly twisted
representative has \(D\ge n\) relative to ordinary signs. Each
parallel two-plane has an odd number of changes since link
signs cancel in the plane product. This is an estimate on
equivalent descriptions of the homogeneous problem, without
assuming a deformation through arbitrary coupling strengths.

For each differing plaquette take the two positive links from
its base vertex. Only that plaquette contains both. Retain at
least \(D/114\) such pairs so no plaquette meets two retained
pairs. Indeed each pair rules out at most
\(2(1+6\cdot3)3=114\) candidates including itself, by counting
links on incident faces and at most three base-corner pairs
using any link. Greedy selection suffices.

In the two-link conditional distributions absorb fixed
quaternions and signs in orthogonal Haar-preserving coordinates
\(u,v\in S^3\). The differing plaquette contributes \(b u\cdot v\)
in one exponent and its negative in the other. Every other
term is constant or linear in just one link. The midpoint
exponent thus gives a product probability law \(\nu\) with
tilts of norm at most \(5b\). Half the exponent difference,
up to constants, is
\[
                  f=b(u\cdot v+d\cdot u+e\cdot v).
\]
The conditional affinity is
\((\mathbb E_\nu e^f\,\mathbb E_\nu e^{-f})^{-1/2}\).
The product is at least \(1+\operatorname{Var}_\nu f\) by
\(\cosh s\ge1+s^2/2\) on two independent copies.
The mixed centered term
\((u-\mathbb E u)\cdot(v-\mathbb E v)\) is orthogonal to
all separate linear terms. Thus
\[
 \operatorname{Var}_\nu f
    \ge b^2\operatorname{tr}(\Sigma_u\Sigma_v)
    \ge 2 b^2/(4+5b)^2 .
\]
For the last inequality both covariance matrices dominate
\(1/(4+5b)\) times the projection orthogonal to their tilt by
\(p_1(t)\ge t/(4+t)\). The two three-dimensional transverse
spaces in four dimensions intersect in dimension at least two.
Take any three-dimensional space for a zero tilt. Integrate
over the complement as before. This proves (2).
A single-link argument based on the vector difference would
fail if two changed opposite staples canceled exactly.

For \(J\) normalized representative densities \(q_j\),
\[
    \mathcal A\!\left(p,\sum_j w_j q_j\right)
       \le\sum_j\sqrt{w_j}\mathcal A(p,q_j)
       \le\sqrt J\max_j\mathcal A(p,q_j).                          \tag{3}
\]
Thus even arbitrary mixtures of \(\exp(o(n))\) representatives
still have exponentially small overlap at fixed positive \(b\).
This includes averaging all coordinate placements of the seam.
The dependence on the number of components matters. The uniform
law on \(J\) labels has affinity \(1/\sqrt J\) with each point
mass but unit affinity with their uniform mixture.

## 3. A paired complex ratio

For complex height \(y\) define
\[
 f=p e^{iy S_+},\quad h=q e^{iy S_-},\qquad X=\int f,\quad Y=\int h .
\]
Assume \(X,Y\ne0\). Even granting the real normalizers, the
following obstruction remains for ordinary joint importance
sampling of \(Y/X\). For any positive proposal \(g\) with both
importance variables of finite second moment,
\[
  \int\frac{|h/Y-f/X|^2}{g}
       \ge (1-\mathcal A(p,q))^2
                         \left(\frac1{|X|}+\frac1{|Y|}\right)^2 . \tag{4}
\]
Indeed Cauchy–Schwarz bounds the left side below by the squared
\(L^1\) norm. The integrand in that norm is at least
\(|q/|Y|-p/|X||\). Bound the pointwise minimum by the
geometric mean and use the arithmetic-geometric mean inequality.
Equations (1) and (1) of Attenuation.md give an explicit
exponential lower bound at any fixed \(b>0,0<|y|\le h_*\).

For independent draws the left side of (4) is the limiting
variance in the real two-dimensional central limit theorem for
the relative ratio error times \(\sqrt N\), where variance means
the sum over the two components. Expand the ratio of the two
sample means at \(Y,X\). Its relative first variation is the
difference of the two relative variations, of mean zero and
second moment (4) on the proposal. The lower bound also applies
to the lower limit of \(N\) times mean squared relative error
by truncation in the convergence in distribution. This wording
does not presume that the finite-sample ratio even has finite
second moment.

Neither (2) nor (4) is a lower bound for algorithms that first
integrate seam variables, use a chain of overlapping ensembles,
or change fields in a correlated way. They do show why a
real-axis partition comparison or the analytic twist ratio can
be poorly conditioned in full-field samples. For the stronger
obstruction to independent per-link maps see
[ProductTransport.md](ProductTransport.md).

**Checks.** Run `python3 -E -B -O -W error check_overlap.py`
with NumPy and mpmath. The script enumerates incidence conflicts,
tests nonplanar representatives, uses 280 covariance pairs
including optimal linear compensators and 500 finite importance
examples, and checks the two failure modes above.
