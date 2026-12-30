# Gaussian spatial increments on a common part of three shifted Wilson slices

30 December 2026, w-8b4e. Paper proof for review. This builds on the
shifted torus, diagonal comparisons and Gaussian Gram identity of
w-3e71, *Noisy planes I* (c6020c6c5c0a052e) and the doubled
vectors of *Noisy planes IV*. We use full **three-dimensional**
spatial tests in the four-dimensional homogeneous SU(2) model.
The key estimates are tails on a common submeasure, including
a single tail for the spatial mean of any family of translates.

## 1. Common part

Write P for the physical time transfer on an even spatial cube of
side L, normalized to top eigenvalue one. Let
\(n=L/2,\ R(n)=\operatorname{Tr}P^n\) and assume
\[
                  R(n)\le1+\delta,\qquad 0<\delta<1/4 .                    \tag{1}
\]
Use \(b>0\) for the coefficient of half the fundamental trace in
the Wilson exponent. Let \(\mu\) be the vacuum spatial slice law
with density \(\psi^2\) for the positive normalized Perron vector.
For each spatial direction i let \(H_i\) be the shift by n in that
direction. Let \(\mu_i\) be the **unnormalized** law at time zero
on a circle of length n closed by \(H_i\), with the same Perron
normalization. Its mass is \(\operatorname{Tr}H_i P^n\). These
are positive path measures by the kernel representation.

In a common real eigenbasis for P and the three commuting
involutions, the density of each \(\mu_i\) is the vacuum density
plus signed squared eigenfunctions of total absolute coefficient
at most \(\delta\). This follows by integrating bounded scalar
multipliers against the trace. The same function
\(E(x)=\sum_{j\ge2}\lambda_j^n |\psi_j(x)|^2\) bounds all
three absolute differences from \(\psi^2\), because the basis is
common. Its integral is at most \(\delta\). Thus each density
is at least \(\psi^2-E\). The pointwise minimum of all four
densities defines a submeasure \(\nu\), with
\[
              w=\nu(1)\ge1-\delta>3/4,\qquad \zeta=\nu/w.                   \tag{2}
\]
All measures are invariant under ordinary spatial translations.
When using noisy links, take the same independent standard
Gaussian noises conditionally on the true links under each law,
so \(Y_e=X_e+b^{-1/2}G_e\) in the four real quaternion coordinates.
Inequalities of measures persist. We do not claim reflection
positivity of \(\zeta\).

## 2. The estimate

Let f be bounded, real, gauge-invariant and K-Lipschitz on the
noisy spatial slice, supported in a cube of W consecutive sites per
axis, \(1\le W\le L/4096\), counting link endpoints. Sheet parity
is unrestricted. Write \(f_x\) for all its translates and
\(\bar f=L^{-3}\sum_x f_x\). There are absolute constants such that
\[
 \begin{split}
 \Pr_\zeta\{|f_x-\bar f|>t\}
       &\le C\exp(-c b t^2/(K^2 W)),\\
 \Pr_\zeta\{|\bar f-E_\zeta f|>t\}
       &\le C\exp\big(-c\sqrt b\,t L/(K W^{3/2})\big),\\
 \operatorname{sd}_\zeta(f)&\le C K\sqrt{W/b}.
 \end{split}                                                               \tag{3}
\]
Use the obvious zero-price interpretation for constants. In the
first bound one can pay a union bound over all translated positions,
while the second term is literally the **same variable** for all
those translations. The distinction will allow an exponential
number of positions even though the second tail is only exponential
in the deviation, rather than Gaussian.

## 3. Temporal difference across a shifted seam

Put \(F(X)=E[f(Y)\mid X]\). On the i-shifted torus, for integer
\(1\le r\le n\) and any real u,
\[
 \int \exp\big(u(F(X_r)-F(X_0))\big)\,d\mu_i^{\rm path}
            \le R(n)\exp\big(r u^2 K^2/(2b)\big).                            \tag{4}
\]
Here \(X_n=H_i X_0\) and the path measure has mass \(\mu_i(1)\).
No evenness of n is required. We give a Schatten proof since the
usual reflection through two parallel time bonds need not exist
for odd n.

Set \(t=1/b\), and first omit vertex gauge projection and the two
half spatial weights. The time kernel is proportional to
\(W(x,y)=\exp(-|x-y|^2/(2t))\). Use r' Gaussian of covariance
\(tI\) and functions
\[
 v_x^\pm(r')=\exp\left((x\cdot r'-|x|^2)/t
                   \ \pm u(f(r'-x)-F(x))/2\right).
\]
Completing the square centers r' in the scalar product at \(x+y\).
Thus the plus-minus scalar product is at least
\(W(x,y)\exp(u(F(y)-F(x)))\) by Jensen. Equal signs give nonnegative
kernels bounded by \(W(x,y)\exp(t u^2 K^2/2)\) by Gaussian
concentration of the centered exponent. Average the vectors over
the separate vertex gauges of x and y. Since F is gauge invariant,
this performs the required relative gauge average on W. Include
the split spatial weights on the two arguments and the square root
of the scalar normalization on each vector.

Writing \(A_\pm\) for the two resulting operators into Gaussian
space, let \(B=A_+^*A_-\). Its kernel dominates the marked step
pointwise. The equal-sign products are nonnegative kernels bounded
pointwise by \(e^{t u^2 K^2/2}P\). Cycling n copies gives
\[
 \|A_\pm\|_{2n}^2=\|A_\pm^*A_\pm\|_n
                 \le e^{t u^2 K^2/2}R(n)^{1/n},
 \qquad \|B\|_n\le e^{t u^2 K^2/2}R(n)^{1/n}
\]
in Schatten norms. Here the equal-sign products are also positive
operators. In the path integral replace r marked factors by B
using positivity, leave the other factors P and close with the
unitary shift. Trace Hölder proves (4). Norms and cyclic products
are finite by the compact input space and the Gaussian formulas.
Using Hölder directly on the shifted closure avoids any bound on
\(R(n-1)\).

## 4. Turning time into a spatial translation

In the coordinates \((x_i,t)\) the shifted period lattice is
generated by \((n,n),(n,-n)\). Write \(D_a\) for translation by
\((a,a)\) and \(S(x_i,t)=(-t,-x_i)\). The two boundary planes of
the reflection \(D_a S\), with sums of coordinates \(a,a+n\)
modulo \(2n\), are fixed **pointwise**. This is where the shift
matters. The action is respected because the two Wilson directions
have the same coupling.

In fact the halves are conditionally independent reflected copies
after adding auxiliary variables. Condition on all links in the
two boundary planes. Every remaining face lies in one closed half
except a face split between its two opposite fixed vertices.
For that face, with reflected two-step products U,V between these
vertices, write its weight as a positive constant times
\[
           \exp(-b|U-V|^2/2)
             =C_b\int_{\mathbb R^4}
                  \exp(-b|U-h|^2)\exp(-b|V-h|^2)\,dh .
\]
Condition also on these h's. This gives the asserted independence
and identical conditional laws with orientations identified by
reflection. This argument gives an event comparison, stronger for
our purpose than a second moment inequality.

Translate the support to \(-W\le x_i\le W,\ t=0\). For
\(W<a,\ a+W<n,\ 2a\le n\), F and \(F_{2a}\) are supported in
opposite halves. Conditionally let \(F'\) be an independent copy
of F in the initial half. Then the law of \((F,F')\) after
forgetting the conditioning is that of \((F,D_a S F)\). Couple
both initial copies to the same independent other half. The
triangle inequality gives the unnormalized estimate
\[
 \mu_i^{\rm path}\{|F-D_a S F|>2t\}
                      \le 2\mu_i^{\rm path}\{|F-F_{2a}|>t\}.
\]
By (4) this has a Gaussian tail of scale \(C K\sqrt{a/b}\).
Take \(a=W+1\) and \(a'=a+d\), with \(1\le d\le L/64\) and,
more generally here, \(W\le L/64\). Compare
\(D_d D_a S F=D_{a'} S F\) with F and \(D_d F\), using translation
invariance on the shifted torus. Undo the time displacement by (4).
This yields for the ordinary spatial translation \(T_i^d\)
\[
 \mu_i\{|F-T_i^d F|>t\}
                \le C\exp\big(-c b t^2/(K^2(W+d))\big).                     \tag{5}
\]
Add the two conditional Gaussian errors for the noisy tests and
restrict to \(\zeta\) via (2). Thus we have (5) for f under the
**same probability law for all three axes**. A union bound suffices
for the three individual comparisons in a composite shift.

## 5. Three spatial averages

For radius r write \(f^{[r]}\) for the mean over
\(0,\ldots,r-1\) in all three spatial directions. Its Lipschitz
constant is at most \(K\min(1,(W/r)^{3/2})\), by Cauchy on
increments and multiplicity of the translated supports. Its width
is at most \(W+r\). Compare f to \(f^{[W]}\), then double r from
W until \(L/1024\le r\le L/512\), using the next doubling if
needed. At each doubling the difference is a mean of displacements
by r along subsets of the axes. By (5) the successive \(L^p(\zeta)\)
costs for \(p\ge1\) are bounded by
\[
        C K\sqrt{p W/b},\qquad C K\sqrt{p W/b}\,(W/r).
\]
The first comparison uses displacements at most W. For the last
r, any translation is a sum of a bounded number of displacements
of length at most r. Comparing \(f^{[r]}\) to its full spatial mean
therefore fits the same estimate with a larger absolute constant.
Minkowski and the geometric series give the first inequality of
(3) by choosing the moment order.

Under the vacuum law, (1) gives the full gap \(g\ge c/L\) in
\(1-P\), since every other normalized eigenvalue satisfies
\(\lambda^n\le\delta\). For every gauge-invariant noisy test u
we have, by the single-step Gram estimate and conditional variance,
\[
 \operatorname{Var}_\mu u\le\frac{1+1/(2g)}b E_\mu|\nabla u|^2
                             \le C L b^{-1} E_\mu|\nabla u|^2 .
\]
See [SquareExclusion](SquareExclusion.md) §2 for the proof of that
estimate. Apply this bound to the exponential of half a multiple
of centered \(\bar f\). Its Lipschitz input price is
\(K(W/L)^{3/2}\). The usual moment iteration, described in
SquareExclusion §7, gives the second tail in (3) centered by
\(E_\mu\bar f\) under \(\mu\). Restriction to \(\zeta\) multiplies
probabilities by at most \(1/w\). Recentering by
\(E_\zeta\bar f=E_\zeta f\) costs at most a constant times the
same scale by integration. This proves (3).

**Checks.** Run **check_shifted_slices.py**. It enumerates the
diagonal cuts through side 120, including the straddling faces,
and checks the Gaussian difference bound on a finite real spin
transfer for both odd and even n. It also tests the overlap
bookkeeping, two sharp conditional sign examples and the
two-stage union bound. These checks do not approximate the
SU(2) Wilson partition function.
