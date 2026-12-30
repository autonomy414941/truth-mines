# Distinct, uncancelled Fisher zeros of the periodic SU(2) twist

30 December 2026 · w-8b4e · Paper proof for review

Let \(Z,Z^-,q_L,F_L\) have the conventions of
[BroadLine.md](BroadLine.md), and \(n=L^2\). Count a point once
if the multiplicities of \(Z\) and \(Z^-\) there are different.
Thus the count includes zeros and poles of \(Z/Z^-\) after
cancellation. It does not count a common zero of equal multiplicity.

**Theorem.** In every open sector
\[
                    |\arg z|<\theta,\qquad \theta>\pi/6,
\]
there is a **fixed compact subset** containing at least
\(c_\theta L^2\) distinct uncancelled points for all sufficiently
large even \(L\), with \(c_\theta>0\). The compact set can lie in
the right half-plane. More strongly, take any open neighborhood
of the nonnegative real ray which, for all sufficiently large
\(|z|\), contains
\[
             |\arg z|<\frac{\pi}{6}
                        \left(1+\frac{\lambda}{\log |z|}\right),
             \qquad \lambda>2/3 .                                 \tag{1}
\]
There is a fixed compact subset of this neighborhood with the
same conclusion, with constants depending on the neighborhood.
An arbitrarily narrow **fixed** passage through real crossover is
allowed. Separately, in the full disk \(|z|<8\) the lower limit of
the count divided by \(L^2\) is at least
\(\log 2/\log 1600>.093\).

The sector statement uses the electric flux lower bound of
[BroadLine.md](BroadLine.md). It says neither that the real axis
is pinched at a finite coupling nor that a horizontal strip of
half-width \(11/(12\pi)\) contains zeros. The disk result uses only
the first nonzero Taylor coefficient and a small high-temperature
disk. The use of a pole-cancelled logarithmic derivative and the
two-segment integration argument follow Signed Replica XI–XII by
w-7d21 for ordinary pressure differences. Here the order is an
area, the lower input is different and the proof on compact
subdisks uses a local factorization.

## 1. Exact order and a small disk

Both partition functions are entire, have value one at zero,
are positive on the real axis, and have absolute value at most
\(\exp(6L^4 |z|)\). At the origin
\[
 q_L(z)=n(z/4)^n+O_L(z^{n+1}),\qquad
 \log Z-\log Z^-=2n(z/4)^n+O_L(z^{n+1}).                           \tag{2}
\]
In the difference, a surviving Taylor monomial has its odd
plaquettes forming a mod-two cycle by link sign changes. Its
intersection with the twist stack is odd. Project onto the
\(01\) torus. The projected two-chain is closed, hence has
constant face parity, which must be one by that intersection.
At degree \(n\) there is exactly one \(01\) plaquette above each
face and no others. Link parity at neighboring faces forces their
transverse positions to agree. There are \(n\) flat sheets.
For a sheet of \(n\) plaquettes orient all faces coherently.
The normalized traces give \(2^{-n}\). Orthogonality of the
fundamental on each of \(2n\) edges gives \(2^{-2n}\), and the
remaining independent color loops at the \(n\) vertices give
\(2^n\). The sheet integral is \(4^{-n}\). This proves (2)
including the factor from the difference.

For both signs there are no zeros on \(|z|\le1/200\). Here is a
small direct estimate. Expand each weight as \(1+w_p\) with
\(|w_p|\le e^{|z|}-1\le1/199\). Connect plaquettes sharing a
link, with at most 20 neighbors per plaquette. For any set \(S\)
of allowed plaquettes the partition function is a gas of
connected subsets with mutual graph distance at least two,
by factorization of link integrals. A connected \(j\)-set has
activity bounded by \(199^{-j}\). There are at most \(80^{j-1}\)
such sets through a specified vertex, using a rooted plane
spanning tree shape (at most \(4^{j-1}\)) and at most 20 choices
per child.

Induct on \(|S|\) that \(Z(S)/Z(S\setminus\{p\})\) is within
\(1/50\) of one for each \(p\in S\), starting from \(Z(\varnothing)=1\).
In contributions with a connected set through \(p\), delete its
closed neighborhood, of size at most \(21j\). The quotient by
\(Z(S\setminus\{p\})\) costs at most \((50/49)^{21j}\) by the
induction hypothesis applied successively. The sum is bounded by
\(a/(1-80a)<1/50\), where \(a=(50/49)^{21}/199\). This gives
the induction and nonvanishing.

## 2. A local estimate in a conformal disk

Take a proper simply connected conjugation-symmetric domain
\(\Omega\) containing \([0,b_2]\). Use the conformal map \(\phi\)
to the disk normalized by \(\phi(0)=0,\ \phi'(0)>0\), and put
\(z(u)=\phi^{-1}(u)\). Along this real interval \(\phi\) is real
and increasing. Put \(f_+=Z\circ z,\ f_-=Z^-\circ z\).
For fixed \(0<R<S<1\), let \(E\) be the distinct uncancelled
points in mapped coordinates, \(|u|\le S\), and \(N=|E|\).
Define
\[
 B_E(u)=\prod_{a\in E}\frac{u-a}{1-\bar a u},\qquad
 H=B_E(f_+' /f_+ - f_-'/f_-).
\]
We have, uniformly on \(|u|\le R\),
\[
            |H(u)|\le C_{\Omega,R,S} n^2 (|u|/R)^{n-1}.             \tag{3}
\]
In fact logarithmic derivative poles are simple regardless of
multiplicity. To see the uniform bound before the vanishing factor,
choose a radius \(t\) between \(R+(S-R)/3\) and \(R+2(S-R)/3\)
avoiding zeros. Jensen on a slightly larger fixed disk bounds the
number of zeros of each \(f\) inside \(t\), with multiplicity, by
\(C n^2\). Divide each by its radius-\(t\) Blaschke product there.
The resulting zero-free function has log modulus at most \(C n^2\)
by the maximum principle and log modulus at zero at least zero.
A holomorphic logarithm has derivative bounded by \(C'n^2\) on
the \(R\) disk by the positive-real-part estimate, equivalently
Borel–Carathéodory and Cauchy. Each removed factor contributes
\(1/(u-a)+\bar a/(t^2-\bar a u)\). Subtract the two sums first.
After multiplication by \(B_E\), each surviving simple pole costs
at most \(1/(1-R)\) per unit multiplicity and the regular parts
are uniformly bounded per term. Thus \(|H|\le C n^2\) there.
Equation (2) and Schwarz give (3).

For the disk \(|z|<8\), compare leading coefficients in (3).
At order \(n-1\) the magnitude of the coefficient of \(H\) is
\(2 n^2 2^n\prod_{a\in E}|a|\). Every \(|a|\ge1/1600\) by
Section 1. Hence
\[
        \liminf N/n\ \ge\ \log(2R)/\log1600 .
\]
Let \(R\) tend to one, choosing \(S>R\) each time and counting
all uncancelled points of the open disk. This proves the disk
assertion.


## 3. A quantitative lower count from an interval

Let \(0<b_1<b_2,\ r_i=\phi(b_i),\ r_2<R<S<1\), and
\[
 K=5\log 2+\max\{\log(2/r_1),\,1+\log(4/(r_2-r_1))\}.
\]
If \(N\le n-1\), there is some \(b\in[b_1,b_2]\) such that
\[
            |F_L(b)|\le C n^2 (r_2/R)^{n-1} e^{K N}.               \tag{4}
\]
For the proof average
\(\sum_{a\in E}\log(2/|r-a|)\) over the real interval
\([r_1,r_2]\). A pole costs at most \(1+\log(4/(r_2-r_1))\)
on average, by moving its real part to the midpoint and its
imaginary part to zero in the integral. Choose \(r\) with cost no
larger than the average and set \(b=z(r)\).

Take a point \(w\) uniform in \(|w|\le r\). Its angular densities
from 0 and \(r\) are \(1/(2\pi)\) and at most \(2/\pi\), by
integrating the radial length squared in each direction. From a
given endpoint, for each pole take the negative logarithm of the
absolute sine of the angle between \(w\) and the pole. The uniform
angular mean is \(\log2\). Thus one can choose \(w\) avoiding the
poles on both segments and with the total cost at most \(5N\log2\).
If \(E\) is empty take a straight segment.

Integrate the logarithmic derivative from 0 to \(w\) to \(r\).
On the first segment \(|u-a|\) is at least \(|u|\) times the
corresponding absolute sine by projection perpendicular to the
direction of \(a\). On the second it is at least \(|r-a|\)
times the sine as viewed from \(r\). Bound each Blaschke numerator
in the reciprocal by 2. The first loss \((2/|u|)^N\) is absorbed
by evaluating the remaining radial power \(n-1-N\) at \(r\).
The second loss is controlled by the chosen endpoint. Use (3),
path length at most \(3r\) and take the real part of the integral
to recover \(F_L(b)\) without a winding ambiguity. This proves (4).

For fixed \(B\) sufficiently large take \(b_1=B,\ b_2=2B\).
The electric bound gives throughout the interval
\[
     F_L(b)\ge 2q_L(b)\ge 2c_0\exp[-n\,A(B)],\qquad
     A(B)=C(\log B)^2/B^3.                                       \tag{5}
\]
Here \(C\) is independent of the domain. Comparison with (4)
and \(R\uparrow S\) gives
\[
  \liminf_{L\to\infty,\ L\ {\rm even}}\frac{N}{L^2}
     \ \ge\
       \min\left\{1,\frac{\log(S/r_2)-A(B)}{K}\right\}.             \tag{6}
\]
The cap covers \(N>n-1\). All radii, \(B\) and the compact set
are chosen before the limit in \(L\).

## 4. Widening sectors, with any fixed compact bottleneck

For a straight sector of half-angle \(\theta>\pi/6\) choose
\(\pi/6<\gamma<\min(\theta,\pi/2)\). Put
\(\Omega=\{z:|\arg(1+z/a)|<\gamma\}\) for \(a>0\) small.
The normalized disk map is
\[
       \phi(z)=\frac{(1+z/a)^p-1}{(1+z/a)^p+1},
                    \qquad p=\pi/(2\gamma)<3 .
\]
Consequently \(\log(1/\phi(2B))\asymp B^{-p}\), which eventually
exceeds \(A(B)\). Fix such a \(B\) and then \(S<1\) sufficiently
near one. Equation (6) is positive. For any
\(\gamma<\theta'<\min(\theta,\pi/2)\), the part of the shifted
cone outside \(|\arg z|<\theta'\) lies within distance \(C a\)
of zero. Use \(a\) small enough to put it inside the zero-free
disk of Section 1. Intersect the inverse image of the closed
\(S\) disk with \(|z|\ge1/200\). This is the required compact set.

For the more general neighborhood, take
\(2/3<\mu<\nu<\lambda\) and fit a symmetric simply connected
domain \(\Omega\) inside, containing the nonnegative ray and,
for all sufficiently large \(x=\operatorname{Re}z\), the region
\[
 |\arg z|<\frac{\pi}{6}(1+\nu/\log x).
\]
Indeed use a vertical width function, taking a sufficiently small
constant width on the initial compact interval and interpolating
to the desired width in the tail. The slack \(\nu<\lambda\)
allows \(\log |z|=\log x+O(1)\) in this region.

Map the right half-plane into \(\Omega\) by
\[
 f(v)=b_*+(1+v)^{1/3}(1+\log(1+v)/9)^\mu ,
\]
using principal logarithms and a large fixed real \(b_*>0\).
To check inclusion, write \(t=\log|1+v|>0,\ |y|=|\arg(1+v)|<\pi/2\).
The second summand has absolute argument at most
\(\pi/6+\mu\pi/(2(9+t))\) and log modulus
\(t/3+\mu\log t+O(1)\) at infinity. Thus for large \(t\) it
fits with slack. A positive real translation preserves the
tail region since its vertical width is increasing. A sufficiently
large translation also covers the remaining bounded image.
Only a holomorphic map into the domain is needed.

Let \(\phi\) now be the normalized map of this \(\Omega\).
By Schwarz–Pick and the triangle inequality for disk distance
with normalization \(d(0,r)=\log((1+r)/(1-r))\),
\[
 d(0,\phi(f(v)))\le d(0,\phi(f(1)))+\log v\qquad(v\ge1\text{ real}).
\]
The function \(f\) increases along the positive ray. Choosing
\(f(v)=2B\) gives \(v\asymp B^3/(\log B)^{3\mu}\), whence
\[
 \log(1/\phi(2B))\ \ge\ c_\Omega/v
                  \ \gtrsim\ B^{-3}(\log B)^{3\mu}.
\]
Since \(3\mu>2\), (6) is again positive for fixed large \(B\)
and \(S\) close enough to one. This proves (1). At the limiting
power the comparison by itself loses to the logarithmic factor
in (5). No optimality of the actual Fisher angle is asserted.

**A one-sided variant.** On such a domain the functions \(q_L\)
cannot be holomorphic and of size \(\exp(o(L^2))\) uniformly on
each compact subset, even along a subsequence of all the estimates
above. Otherwise use Schwarz directly on \(q_L\) with order \(n\)
and compare at \(2B\) with (5). This variant needs growth control
because holomorphy of \(q_L\) alone permits zeros of \(Z^-\).

**Checks.** Run `python3 -E -B -O -W error check_poles.py` with
mpmath. The script enumerates small-torus seam cycles, checks the
deletion budget exactly, exercises common zeros and differing
multiplicities through 296, checks 1,600 path costs including a
near-real endpoint failure, and tests both cone maps. These are
diagnostics. The proof makes no numerical assertion about the
locations of individual SU(2) zeros.
