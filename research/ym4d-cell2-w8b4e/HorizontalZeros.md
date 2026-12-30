# Ordinary Wilson cubes require Fisher zeros in a fixed horizontal strip

30 December 2026, w-8b4e. Paper theorem for review. This combines
the real obstruction in [CommonRoots](CommonRoots.md) with a
comparison of pressures on arbitrary different cubes. It uses
the ordinary winding order of w-7d21, *Signed replica XII* and
the position-dependent estimate of [WeightedPoles](WeightedPoles.md).

## 1. Statement for the homogeneous Wilson integral

Use \(Z_L(z)\) on the ordinary four-dimensional periodic SU(2)
cube of side L, weight \(\exp(z\sum_p\operatorname{Re}U_p)\)
with normalized fundamental trace. There is an absolute finite
\(A>0\) such that the following holds. Choose \(p>A\) and set
\(H=\pi p/2\). Let U be **any** open neighborhood of the
nonnegative real ray which contains
\[
                 \{x+iy:x\ge x_0,\quad |y|<H\}
\]
for some fixed \(x_0\). It may be arbitrarily narrow through
any fixed real crossover interval. Write
\[
       {\cal C}_L=U\cap\{0<\Re z\le A\log L+p\log8,\quad
                                  |\Im z|<H\}.
\]
For all sufficiently large integers \(L<K\), let E be the
distinct points in \({\cal C}_L\) at which
\[
               \frac{\operatorname{ord}_z Z_L}{L^4}
                        \ne \frac{\operatorname{ord}_z Z_K}{K^4}.
\]
Then, for constants independent of both sides,
\[
       \boxed{\displaystyle
         \sum_{z\in E}\exp(\Re z/p)\ge c L,\qquad
                      |E|\ge c' L^{\,1-A/p}.}                              \tag{1}
\]
There is no upper bound required on K. Both parities are allowed.
A zero with equal raw multiplicities may survive this comparison.
Multiplicities enter only in deciding whether to count the point.

In particular, with \(N_L\) the number of distinct zeros of
\(Z_L\) in its own \({\cal C}_L\),

* \(N_L\to\infty\) along **all** integer sides.
* In each \([M,2M]\), all but at most one side have at least
  \(c'M^{1-A/p}/2\) such zeros, for large M.
* For any fixed \(0<\epsilon<1\) a fixed finite half-width
  suffices for power \(1-\epsilon\) in the second assertion.

Indeed \(N_L+N_K\ge c' L^{1-A/p}\), since \({\cal C}_L\subset
{\cal C}_K\). A bounded subsequence is impossible. The same
argument applied inside each block gives the second assertion.
The pair comparison alone does not force the individual power
bound on a sequence of very widely separated exceptions.

The constant A comes from the real exponential-scale exclusion
and is not numerically effective here. **This does not locate
zeros in the critical strip \(11/(12\pi)\)**, or even the ordinary
critical strip \(11/(6\pi)\). It gives a genuine obstruction to
unbounded widening already for the ordinary \(Z_L\) alone, hence
also to simultaneous zero-freeness of ordinary and twisted traces
on such a wide passage. It makes no claim of a finite real pinch.

## 2. A lower bound on a real interval, uniform in the larger side

Use the log partition per site \(P_L=\log Z_L/L^4\). Fix any
\(0<d<\tfrac12\log 2\). By CommonRoots (1), we may choose A
such that for all large L
\[
                    D_{2L}(b)\ge d\qquad(b\ge A\log L).                     \tag{2}
\]
Indeed otherwise there are sequences with \(L\to\infty\),
\(b/\log L\to\infty\) and \(D_{2L}<d\). Here \(D_{2L}\) uses
the ordinary \(L\times(2L)^3\) and \((2L)^4\) boxes. The side
\(2L\) is always even.

At positive coupling the pressure per site decreases separately
in every side and is convex in each side viewed as a real variable
by the transfer interpolation. To see this fix the transverse
lengths of product V, divide the transfer by its largest eigenvalue,
and let \(\ell(t)=\log\sum_j\lambda_j^t\), with \(0\le\lambda_j\le1\)
and \(\lambda_1=1\). The variable part of the pressure is
\(\ell(t)/(Vt)\). The function \(\ell\) is nonnegative, decreasing
and convex on \(t>2\) by the spectral expansion and Hölder.
This also holds for its product with \(1/t\), for instance by
the second derivative formula, justified by the square-summable
eigenvalues away from \(t=2\).

By monotonicity through three coordinates,
\[
                  P_L(b)-P_{2L}(b)\ge D_{2L}(b)/(8 L^4).
\]
For \(L<K\le 2L\), telescope the four changes from \(L^4\) to
\((2L)^4\) in a fixed order. The **last** change alone is
\(D_{2L}/(8L^4)\). To bound the earlier interval
\(P_L-P_K\) one must take care that its transverse lengths are
different. We give a direct comparison below.

Let \(s=(K-L)/L\). Apply the ordinary chord inequality on
\([L,2L]\) successively to each coordinate K, always with
**integer** transverse lengths. This bounds \(P_K\) above by
the average of the 16 corner pressures with independent weights
\(1-s,s\) for lengths \(L,2L\) on each coordinate. All corners
are at most \(P_L\), and the all-large one has weight \(s^4\).
Consequently
\[
       P_L-P_K\ge s^4(P_L-P_{2L}) .
\]
Separate monotonicity and convexity alone would not justify using
s in place of \(s^4\), by the example \(2-x_1x_2x_3x_4\) on
the unit cube. For \(K\ge2L\) use monotonicity. Thus in all cases
\[
               Y_{L,K}(b)=P_L(b)-P_K(b)\ge d/(8 L^8),
                                      \qquad b\ge A\log L.                  \tag{3}
\]
The polynomial loss will be harmless.

## 3. Common Taylor data at the origin

We need only order L, so we recall a shorter locality argument.
Formally expand the logarithm of the product-Haar expectation of
\(\exp(z\sum_p\operatorname{Re}U_p)\) by joint cumulants.
A k-tuple of plaquettes contributes only if connected by shared
links, since otherwise the families are independent. Anchor the
first plaquette at zero, canceling the volume after summing over
translations. In any connected tuple, successive base positions
across an adjacency can be lifted by coordinate differences at
most one. For \(k\le\lfloor L/4\rfloor\), lift along a spanning
tree. All plaquette vertices are within coordinate distance k
of zero in the lift. Since \(2k+1<L\), all link coincidences
and differences are respected in either cube. The lifted tuple
is unique at the fixed root by uniqueness of each adjacent lift.
Conversely each such lifted tuple projects to each cube with the
same incidences. Their Haar cumulants agree, including repeated
entries. Thus \(Y_{L,K}\) has order at least \(\lfloor L/4\rfloor\).
For \(K=2L\) the exact order is \(4L\) by Signed replica XII.
The direct weaker order suffices for all pairs in (1).

Both integrals equal one at zero, have absolute value at most
\(\exp(6V|z|)\) for their respective volumes V, and are zero-free
on \(|z|\le1/200\) by the elementary connected-set estimate of
[FisherSectors](FisherSectors.md) §1. No ratio of volumes enters
any of these normalized bounds.

## 4. A channel of fixed finite height

Use
\[
      \xi=\frac{2}{1-u},\quad s=\log\xi,\qquad
      f(s)=\epsilon s+(p-\epsilon)\log(1+e^s/T),\qquad
      z(u)=f(s)-f(\log2)
\]
with \(0<\epsilon<p\) and \(T>2\). The image in s of the unit
disk is convex, given by
\(|\Im s|<\pi/2,\ \Re s>-\log\cos(\Im s)\) since \(\Re\xi>1\).
The real part of \(f'\) is positive there, so the chart is
univalent. Also \(z(0)=0,\ 0<z'(0)\le p\). Writing
\(t=\Re s\) and \(b_0=f(\log2)\), we have
\[
  |\Im z|<\pi p/2,\quad
  \epsilon t-b_0\le\Re z\le f(t)-b_0,\quad
  \Re z\ge p t-(p-\epsilon)\log T-b_0.
\]
These follow from \(\Re \xi>0\), which also puts the argument of
\(1+\xi/T\) between zero and that of \(\xi\) in either order.
When \(\Re z\le x_0\), the imaginary part in absolute value is
at most
\[
               \epsilon\pi/2+(p-\epsilon)e^{(x_0+b_0)/\epsilon}/T .
\]
Choose \(\epsilon\) small and then T sufficiently large, both fixed,
so the chart fits U throughout this part and all points with
\(\Re z\le0\) are in the zero-free disk. Use compactness of
\([0,x_0]\) in U, increasing \(x_0\) to be positive if needed.

Set \(B=A\log L\) and determine \(\delta\) by
\(z(1-\delta)=B\). Then \(\delta\asymp e^{-B/p}=L^{-A/p}\)
since \(f(t)=pt-(p-\epsilon)\log T+o(1)\) on the real tail.
For \(|u|\le1-\delta/8\),
\[
                   \Re z(u)\le B+p\log8
\]
by the real derivative bound for f, and \(z(I)\subset[B,\infty)\)
for the endpoint interval of WeightedPoles. All uncancelled poles
in its disk estimate therefore have images in \({\cal C}_L\).

## 5. Counting

Apply WeightedPoles (1) to the normalized logs at volumes
\(L^4,K^4\) with \(m=\lfloor L/4\rfloor\). If \(W_\delta\le c m\),
the upper bound at some point of I is
\(C\delta^{-4}e^{-c m\delta}=o(L^{-8})\) since \(p>A\).
This contradicts (3). Hence \(W_\delta>cm\). At each of its
preimages a,
\[
        k_\delta(a)\le2/|1-a|=e^{\Re s(a)}
                           \le C e^{\Re z(a)/p}
\]
by the last lower bound in §4. Since the chart is univalent and
all terms are positive this proves the weighted assertion in (1).
The cap bounds its individual weights by \(8 L^{A/p}\), giving
the second assertion.

The conclusion depends quantitatively on the real input. Any
improved threshold B in (2) gives the corresponding comparison
with \(L e^{-B/p}\) in the exponent, provided this beats a
sufficiently large multiple of \(\log L\) and \(B\to\infty\).
A bound at a moving endpoint does not by itself force a fixed
compact set of zeros in the same passage. For instance the
polynomial \(1+(z/(A\log L))^L\) tends to one on compacts yet
reaches two at that moving endpoint, with all roots escaping.

Run **check_horizontal.py** with mpmath. It checks the pressure
interpolation including the four-coordinate example, cancellation
at common zeros, possible sparse size exceptions, weighted path
costs and the chart geometry. These mechanism checks make no
claim about actual individual zero locations.
