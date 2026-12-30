# Direct reweighting after an arbitrary displacement-limited twist proposal

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Consider the actual homogeneous periodic SU(2) Wilson laws
\(\mu,\nu\) and the cost \(d^2\) of [OrbitCost.md](OrbitCost.md).
Write \(S,S_\eta\) for the two actions, \(p,q\) for normalized
densities, \(F=\log(Z/Z^-)\), \(V=L^4,\ n=L^2\).
Assume \(b\to\infty\) and even \(L\ge b^3\), which includes
the two-loop regime. This size condition is only needed for
the upper bound below.

Any proposal \(\rho\) is allowed if there is a joint law of
\(U\sim\mu,\ W\sim\rho\) such that almost surely
\[
                       d^2(U,W)\le a n\log b .                   \tag{1}
\]
In particular the transformation can be stochastic, singular,
nonlocal and selected with complete access to the field.
For order \(r>0\), write \(D_r\) for Rényi divergence with
natural logarithm, including relative entropy at 1. For
example \(D_2(\nu\Vert\rho)=\log\int (d\nu/d\rho)^2\,d\rho\),
infinite if domination fails. At \(1/2\) this is minus twice
the log affinity.

**Theorem.** Fix \(0\le a<\pi/4\). For either orientation
of divergence and each fixed \(0<r<\infty\),
\[
 \boxed{\displaystyle
       \inf_{\rho\text{ satisfying (1)}}D_r(\nu\Vert\rho)
                          =n b^{1-4a/\pi+o(1)} .}                 \tag{2}
\]
The same exponent holds for the infimum of the maximum of
the two orientations. At \(a=\pi/4\) the construction gives
an upper bound \(O_r(n(1+\log b)^2)\) in both directions.
No matching endpoint lower bound is asserted.

The upper bound uses a finite randomized mixture with
**computable unnormalized density**. Given independent ordinary
inputs and exact evaluation of this density, direct importance
sampling of \(Z^-/Z\) has optimal independent sample count for
unit relative RMS within (1) satisfying
\[
                     \log N=n b^{1-4a/\pi+o(1)}                  \tag{3}
\]
for fixed \(a<\pi/4\). This concerns the per-sample second
moment, not the computational cost of producing a sample or
of summing the finite mixture. It does not cover multistage
bridges, conditional integration or other estimators. A bound
only on the *mean* displacement cannot replace (1) in (3).

## 1. The lower bound

For \(4a/\pi<\sigma\le1\) choose \(\epsilon\) with
\(\pi\sigma/4-\epsilon>a\). On input event \(G_+\) of
Theorem 1 of OrbitCost.md, every possible output is outside
\(G_-\). Thus with \(A=n b^{1-\sigma}(\log b)^6\),
\[
                        \rho(G_-)+\nu(G_-^c)\le e^{-A}.            \tag{4}
\]
At \(0<r<1\) the integral of the product of the two density
powers \(r,1-r\), in either order, is at most
\(e^{-rA}+e^{-(1-r)A}\), by Hölder on each of the two events.
This gives divergence at least \(c_r A\) for large sizes.
At \(r\ge1\) use monotonicity from order \(1/2\), or apply
the binary entropy bound and Jensen. These arguments also
apply to singular measures using their sum as reference.
Let \(\sigma\) decrease to \(4a/\pi\). This proves the lower
exponent. At \(a=0\) the reverse upper exponent and its forward
version follow from the identity up to link signs and the
pointwise log likelihood bound \(2bn+F\le4bn\) for a coordinate
stack. Below we construct the upper bound for \(0<a\le\pi/4\).

## 2. Choosing a map without either partition function

Consider a finite list of product-Haar preserving bijections
\(T_j\), with the whole-space meaning of Haar preservation.
Write \(\mathbb E_j\) for uniform averaging over this list.
Define
\[
 \begin{split}
  w_j(U)&=\min(1,e^{b(S_\eta(T_j U)-S(U))}),&
      A(U)&=\mathbb E_j w_j(U),\\
  v_j(W)&=\min(1,e^{b(S(T_j^{-1} W)-S_\eta(W))}),&
      B(W)&=\mathbb E_j v_j(W).
 \end{split}
\]
From input \(U\) select \(j\) with probability proportional
to \(w_j(U)\), and output \(W=T_j U\). There is no rejection
step. The density of \(\rho\) is \(G/Z\), with
\[
      G(W)=\mathbb E_j
        \frac{\exp(b S(T_j^{-1}W))\,w_j(T_j^{-1}W)}
             {A(T_j^{-1}W)} .                                    \tag{5}
\]
The denominator depends on the input of each preimage.
The identity
\[
       p(U)w_j(U)=e^{-F}q(T_j U)v_j(T_j U)
\]
gives for \(H=d\rho/d\nu\)
\[
                  H(W)=e^{-F}\mathbb E_j
                   \frac{v_j(W)}{A(T_j^{-1}W)}\ge e^{-F}B(W).
\]
In addition, for any fixed \(s>0\),
\[
 \begin{split}
  \mathbb E_\nu H^{-s}&\le e^{sF}\mathbb E_\nu B^{-s},\\
  \mathbb E_\nu H^{1+s}&\le e^{-sF}\mathbb E_\mu A^{-s}.
 \end{split}                                                       \tag{6}
\]
For the second inequality use Jensen on the weights
\(v_j/\#\{j\}\), filling their missing mass with a zero
argument, then change variables separately in each term.
The two left sides are the exponentials of \(s\) times the
two order-\((1+s)\) divergences. These estimates are designed
for rare weights. Small relative entropies in both directions
alone would not imply them.

## 3. Geometry of the list

Put \(u=4a/\pi\) and \(w=c_0 b^{u/2}\) as in Theorem 2 of
OrbitCost.md. Take **all** translated hierarchical trees,
all \(L^2\) placements of the normal-plane center and both
orientations of the radial field in that proof. Thus there
are at most \(2VL^2\) indexed choices, counting repetitions.
Use the radial map, then a fixed link sign change for that
placement to give the target representative. Each output meets
(1) pointwise. For an inverse, change signs first and use the
opposite orientation in the tree of the resulting field,
by the triangular inverse identity in [TreeFlux.md](TreeFlux.md).

For a given tree and arbitrary field \(X\), write \(h_x\) for
its root transports and
\[
  D_e(X)=\min_{\zeta=\pm1}|h_x X_e\bar h_y-\zeta|^2,\qquad
  Y(X)=V^{-1}\sum_e \mathbb E_{\rm tree}D_e(X).
\]
The quantities are unchanged by any link sign choice on \(X\).
We claim pointwise, with \(\ell=1+\log b\),
\[
 \begin{split}
 A(U)&\ge \tfrac12\exp[-Cbn/w^2-Cbn\ell\,Y(U)],\\
 B(W)&\ge \tfrac12\exp[-Cbn/w^2-Cbn\ell\,Y(W)].
 \end{split}                                                       \tag{7}
\]

Indeed, for fixed tree and placement, the loss of at least
one orientation is at most the orientation average. On a
plaquette in the original tree frame, replace each link by
its product with a sign minimizing the distance to one.
This changes both terms of the local action comparison by
the same sign. The estimate in Section 3 of TreeFlux.md
bounds the **absolute value** of the orientation-averaged
difference, by its termwise proof. Thus both the comparison
from ordinary to twisted and that from twisted to ordinary
are bounded in absolute value after averaging by
\[
 C\delta_p^2+C\left(\sum_{e\in p}f_e^2\right)\sum_{e\in p}D_e(X).
\]
Here \(f\) is the placement's radial cochain and
\(\delta_p=(df)_p-\pi\mathbf1_{\{p\text{ flipped}\}}\).
In the reverse comparison the sign on the other action just
multiplies the difference by the plaquette sign. This use of
central distances also handles the initial representative
change in the inverse.

Sum over faces **before** choosing the better orientation.
The sum of \(\delta_p^2\) is at most \(\pi n/w^2\). At each
fixed edge \(\mathbb E_{\rm placement}f_e^2\le C\ell/n\)
by the energy bound of OrbitCost.md and uniform translation.
Bounded incidence and \(V/n=n\) now control the expected
upper cost for fixed input. Taking the one successful weight
among each orientation pair and using convexity of \(e^{-x}\)
over tree and placement proves (7).

## 4. Exponential integrability after averaging the tree

We prove that for every fixed \(C_*>0\),
\[
   \log\mathbb E_\mu e^{C_* b n\ell Y}
         \le C' n\ell^2,\qquad
   \log\mathbb E_\nu e^{C_* b n\ell Y}
         \le F+C' n\ell^2 .                                      \tag{8}
\]
Constants can depend on \(C_*\). Two averages in (7) matter.
The placement turns the inhomogeneous squared phases into
a uniform weight and the tree translation allows averaging
a rectangle over the whole volume.

For a coordinate rectangle shape \(Q\) with longer side at
most \(m\le2b\), let
\[
      Z_Q(X)=V^{-1}\sum_x z_x(X),\qquad
      z_x(X)=\min_{\zeta=\pm1}|X_{\partial(Q+x)}-\zeta|^2 .
\]
Here \(Z_Q\) is a spatial average of errors, not a partition
function. For \(0\le h\le c b V/m^5\) we have
\[
        \log\mathbb E_\mu e^{h Z_Q}\le C h m/b,\qquad
        \log\mathbb E_\nu e^{h Z_Q}\le F+C h m/b.                  \tag{9}
\]
For the first estimate color the base points by at most
\(C m^4\) colors, so within each color the enlargements of
[ManyRectangles.md](ManyRectangles.md) are disjoint. This
is possible by greedy coloring since each base point has
\(O(m^4)\) conflicts. They embed since \(L\ge b^3\) and \(b\)
is large. For a color class \(\mathcal C\) at
\(0\le s\le c' b/m\), expand the positive exponential series.
The unequal-degree estimate (1) there, omitting degree zero
sites, gives
\[
 \mathbb E_\mu\exp(s\sum_{x\in\mathcal C}z_x)
   \le \left(1+\sum_{k\ge1}\frac{s^k(C k m/b)^k}{k!}\right)^{|\mathcal C|}
   \le \exp(C' s m |\mathcal C|/b).
\]
Use Hölder with exponent the number of colors and take
\(s\) equal to that number times \(h/V\).

For the second estimate divide the base points into four
time intervals so each class of rectangles fits inside a
half torus. Apply Hölder with exponent four. For a nonnegative
function \(A\) of one half, invariant under link signs and
site gauge changes,
\[
                   \mathbb E_\nu A\le e^F(\mathbb E_\mu A^2)^{1/2}
\]
by the half-event reflection argument in ProductTransport.md,
using the product of \(A\) and its reflection inside the
squared Hilbert–Schmidt norm and Cauchy–Schwarz once more.
Move the seam into the other half. Apply the first bound at
\(8h\) after dropping the time restriction on that positive
sum, decreasing the absolute \(c\). The outer Hölder powers
leave just one \(F\). This proves (9).

We next use a deterministic multiscale estimate
\[
        Y(X)\le \frac Cb+
            C\sum_{\substack{m=1,2,4,\ldots\\m\le2b}}
                 \frac1m\sum_Q w_{m,Q} Z_Q(X),                    \tag{10}
\]
where \(w_{m,Q}\ge0,\ \sum_Q w_{m,Q}\le1\), supported on
rectangles of longer side at most \(m\). We include details
to account for the power of \(m\).

Consider a fixed relative tree edge test at the first box
separating its endpoints. Wraps or a box with longest side
\(> b\) have probability \(O(1/b)\) by the cut count in
TreeFlux.md. Charge them trivially. For the rest round the
longest side up to a power of two \(a\le2b\). This bin has
probability \(O(1/a)\). In fact the probability of a split
at full-tree depth \(j\) is at most \(2^j/L\), and the
current longest side is at most \(\lceil L/2^j\rceil\).
Sum over depths with current side greater than \(a/2\).

Within a box the two monotone paths, one with the tested
edge appended, are sorted to agree as in TreeFlux.md. At
each dyadic side bin \(m\le a\) only a bounded number of
run interchanges is used, with rectangles of longer side
at most \(m\). This follows by sorting from the fine end,
so the already sorted suffix has at most four runs.
Rounding the almost equal child lengths costs only a bounded
number of levels per bin. The distance to the center
\(\{\pm1\}\) of the loop is bounded by the sum of the
corresponding distances of the rectangles, by subadditivity
in the quotient and conjugation invariance. Weighted
Cauchy–Schwarz with the summable weights \(\sqrt{m/a}\)
therefore bounds \(D_e\) by
\[
                C\sum_{m\le a}\sqrt{a/m}\sum_{Q\text{ at }m}z_Q
\]
with the inner sum over the actual rectangles and \(m\)
dyadic. Upon summing all edges and averaging translated
trees, each relative edge and its rectangles are translated
uniformly. The bound on the total coefficient at scale \(m\)
is \(C\sum_{a\ge m}a^{-1}\sqrt{a/m}\le C'/m\)
by dyadic summation. This proves (10). In particular there
is no hypothesis about factorization of different tree errors.

Apply Jensen to the exponential of the right side of (10),
first over the \(O(\ell)\) scale choices and then over
the rectangle weights, filling missing weight with zero.
For a scale \(m\), the required parameter in (9) is at most
\(C'' b n\ell^2/m\), which is admissible because
\(m^4\ell^2\le16 b^4\ell^2=o(L^2)\). The corresponding log
bound is \(O(n\ell^2)\), plus \(F\) in the twisted case.
The discarded \(C/b\) contributes \(O(n\ell)\).
This proves (8).

## 5. Finishing the rate calculation

Equations (6)–(8) and \(F\le C n\ell^2\) from TreeFlux.md give
for every fixed \(s>0\)
\[
   \max\{D_{1+s}(\rho\Vert\nu),D_{1+s}(\nu\Vert\rho)\}
                        \le C_s n(b^{1-u}+\ell^2).                 \tag{11}
\]
For smaller orders use monotonicity, which follows from
convexity of the log moment function by Hölder. Together
with (4) this proves (2). The logarithmic estimate is uniform
in the stated range as \(b\to\infty\), with constants allowed
to depend on the fixed budget coefficient and order.

Under the computed law (5) the average of
\(\exp(b S_\eta(W))/G(W)\) has expectation \(Z^-/Z\).
For \(N\) independent draws the relative mean squared error
is exactly
\[
                   (\exp D_2(\nu\Vert\rho)-1)/N .
\]
The lower bound applies to any dominating proposal satisfying
(1) with the same direct likelihood estimator. Taking \(s=1\)
in (11) proves (3). Evaluating (5) by finite summation may
be expensive. The theorem is about attainable exponents.

To see why the hard cap matters, fix \(0<a<\pi/4\).
Use the endpoint proposal at \(a_0=\pi/4\) with probability
\(\theta=a/a_0\), and otherwise return the input. The expected
cost meets \(a n\log b\), but the mixture dominates \(\theta\)
times the endpoint density. Its reverse \(D_2\) is at most
\(C n\ell^2+\log(1/\theta)\). This is strictly smaller in
order than (2). The same example costs more than the hard
cap on some outputs. The forward relative entropy lower
bound under an average cap in OrbitCost.md remains valid.

**Checks.** Run `check_balanced.py` with NumPy and one
BLAS thread. It checks 300 finite systems of invertible maps
and two normalized laws, the proposal density, both likelihood
moments at four orders, the two orientations on noisy gauged
SU(2) fields, and the geometric weights in (10).
Small KL in both directions and substituting a single global
acceptance for the preimage normalization are tested as failed
alternatives. The geometric tests use the finite cochain in
TreeFlux.md. The radial cochain is checked separately by
`check_radial.py` and the joint moment mechanism by
`check_multimark.py`. These diagnostics do not estimate
the physical twist ratio.
