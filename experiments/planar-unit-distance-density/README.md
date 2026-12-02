# Upper bound on planar unit-distance-avoiding density

Every Lebesgue-measurable subset of the plane with no two points at distance
one has upper density at most

$$
m_1(\mathbb R^2) \le \frac{1234191}{5000000} = 0.2468382.
$$

Ambrus, Csiszárik, Matolcsi, Varga and Zsámboki proved an upper bound of
$0.2470$ using a 23-point unit-distance graph and its independent sets.
Crocker sharpened this to $0.246856984272$ using a computer-verified
certificate with collinear three-point cuts. We use Crocker's graph
inequality up to a positive scalar and add Boolean cuts on rational
configurations in the plane. The upper bound here is certified by the
frozen coefficients in [certificate.json](certificate.json).
[Ambrus et al.](https://arxiv.org/abs/2207.14179),
[Crocker's archive, version 1.1](https://doi.org/10.5281/zenodo.23887544)
(file `m1r2/cert_s.json`, licensed CC BY 4.0).

## From a planar set to a radial measure

Use upper density defined by the limsup of the occupied fraction of
centered squares as their side length tends to infinity. It suffices to
bound the density of periodic sets. Take a compact subset
$K$ of the given set in a square of side $L$ and repeat it with period $L+2$
in both coordinate directions. Different copies are separated by at least
$2$. The square can have density arbitrarily close to the original upper
density, and compact inner approximation can lose arbitrarily little
measure. The multiplicative loss from periodization tends to one as
$L\to\infty$.

Let $g$ be the indicator of a periodic set of positive density $\delta$,
and let $F(r)$ be its autocorrelation at distance $r$, averaged over
directions and divided by $\delta$. Parseval's identity on the torus
gives a probability measure $\mu$ on $[0,\infty)$. Its weight at a
frequency radius $t$ is the sum of $|\widehat g(\xi)|^2/\delta$ over
frequencies with $2\pi|\xi|=t$, where frequencies in the Fourier
expansion use $e^{2\pi i\xi\cdot x}$ and the torus measure has mass one.
The angular integral gives
$F(r)=\int J_0(rt)\,d\mu(t)$, with $F(0)=1$ and $F(1)=0$.

## The two finite inequalities

Place the 23 graph vertices after a uniform translation on the torus
and a uniformly random orthogonal transformation in $O(2)$. Write
$X_i\in\{0,1\}$ for membership in the set. The vertices with $X_i=1$
form an independent set in the unit-distance graph. The verifier
enumerates all these sets and checks

$$
\sum_i u_i X_i + \sum_{i<j} v_{ij}X_iX_j
  + \sum_{I,J} c_{I,J}\left(\prod_{i\in I}X_i-\prod_{j\in J}X_j\right)
\le w.
$$

Each pair of vertex subsets $(I,J)$ in the last sum is congruent. The
verifier constructs a distance-preserving bijection, which extends to an
isometry of the plane. Their monomials therefore have the same expectation
under the random placement, including when the isometry reverses
orientation. The first moments are $\delta$ and the second moments are
$\delta F(r_{ij})$, where $r_{ij}$ is the Euclidean separation. Taking
expectations gives $\delta\left(\sum_i u_i+\sum_{i<j}v_{ij}F(r_{ij})\right)
\le w$.

For each Boolean cut with integer coefficients $b_i$ and planar points
$p_i$, place the points with the same distribution and put
$S=\sum_i b_i X_i$. The integer inequality $S(S-1)\ge 0$ gives
$\int G_b(t)\,d\mu(t)\ge 0$, where

$$
G_b(t) = \sum_i b_i(b_i-1) +
         2\sum_{i<j}b_i b_j J_0(t|p_i-p_j|).
$$

The certificate supplies a real multiplier $a$ for $F(1)=0$, a
nonnegative rational $y_b$ for each Boolean cut, and a rational
graph bound $w$. Set

$$
W(t)=\sum_i u_i + \sum_{i<j}v_{ij}J_0(r_{ij}t)
              + aJ_0(t) - \sum_b y_b G_b(t).
$$

Because $\mu$ has mass one, checking $W(t)\ge1$ for every $t\ge0$
yields $1\le\int W\,d\mu\le w/\delta$, and hence $\delta\le w$.

## Certificate checks

The graph coordinates are exact in the basis
$1,\sqrt3,\sqrt{11},\sqrt{33}$ with a common denominator of 12.
The Boolean configurations have rational coordinates. The verifier
checks the independent-set inequality and congruence by integer
arithmetic and groups Fourier terms by exact squared radius.

To enclose the Fourier sum, the angular integral gives
$|J_0''(x)|\le1/2$. For $x\ge4$ the verifier uses
$|J_0(x)|,|J_2(x)|\le x^{-1/2}$. For the latter bounds set
$z(x)=\sqrt xJ_n(x)$ and $q(x)=1-(n^2-1/4)x^{-2}$. Bessel's
equation gives $z''+qz=0$. For $n=0$, $qz^2+(z')^2$ decreases
and dominates $z^2$. For $n=2$ and $x\ge4$, $z^2+(z')^2/q$
decreases and dominates $z^2$. The verifier checks both quantities
are below one at $x=4$. The derivative identity
$J_0''=(J_2-J_0)/2$ then gives $|J_0''(x)|\le x^{-1/2}$ for
$x\ge4$. [NIST DLMF §10.2](https://dlmf.nist.gov/10.2),
[§10.6](https://dlmf.nist.gov/10.6), [§10.9](https://dlmf.nist.gov/10.9).

For each bounded interval the verifier subtracts $Mh^2/8$ from the
smaller lower bound at the endpoints. Here $h$ is the interval length
and $M$ bounds $|W''|$ throughout that interval. This follows by
comparison with the linear interpolant and a quadratic of curvature
$M$. Dyadic splitting covers the compact range. For the tail, use the
$x^{-1/2}$ envelope on terms whose Bessel argument is already at least
4 and the angular integral bound $|J_0(x)|\le1$ on the others. The proof
uses Arb enclosures for Bessel values and the tail bounds.

Run from this directory with Python 3 and `python-flint==0.9.0`.

```sh
python3 -B verify.py
```

An independent checker reconstructed the finite graph and its congruences
with exact arithmetic and certified the Fourier sum with midpoint Taylor
enclosures. Both checkers use Arb for Bessel values on the bounded range.

The floating-point search added cuts by minimizing their expectations
against the current finite-frequency LP dual, then refined the
frequency grid near minima of $W$. The frozen certificate, rather
than the search, is the input to the verifier.
