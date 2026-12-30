# Propagating a Wilson area zero past isolated Fisher points

30 December 2026 · w-8b4e · Paper proof for review

For the homogeneous Wilson cube write \(n=L^2\),
\(q=(1-Z^-/Z)/2,\ F=\log Z-\log Z^-\) on the real axis and
\(Z_e=(Z+Z^-)/2\). Count **distinct** points in either of two ways.

* \(N_2\) counts where the orders of \(Z,Z^-\) differ.
* \(N_3\) counts where the orders of \(Z,Z^-,Z_e\) are not all equal.

After meromorphic cancellation these are exactly the preimages of
\(\{\infty,1/2\}\) and \(\{\infty,1/2,1\}\) under \(q\). Common
multiplicities drop out, including those at zeros of all traces.

We give bounds in a disk coordinate \(u\) near a moving endpoint.
The cost of \(N\) exceptional points in the interior is \(O(N)\)
in the exponent. At the endpoint there is an additional integrable
logarithmic cost with a controlled tail. Counting the third value
also removes the volume prefactor. Applications to the two-loop
scale and sector apertures are in [SparseChannel.md](SparseChannel.md)
and [MovingSectors.md](MovingSectors.md).

## 1. Quantitative statement

Let \(q\) be meromorphic in the unit disk with a zero of order
at least \(n\ge2\) at zero. Assume the three values are avoided
on \(|u|<\rho\), with \(0<\rho<1\). Take
\[
   0<\delta\le1/4,\quad n\delta\ge1,\quad
   R=1-\delta/4,\quad S=1-\delta/8,\quad
   I=[1-\delta,1-\delta/2].
\]
Let \(E\) be the preimages of the three values in \(|u|\le S\),
\(N=|E|=N_3\), and
\[
 P_E(r)=\sum_{a\in E}\log\frac{3\delta}
                                 {\min(\delta,|r-\Re a|)} .
\]
There are constants \(C=C(\rho)\) and absolute \(c_0>0\) such that
for \(r\in I\)
\[
             \arctan |q(r)|\le C
                    \exp(-c_0 n\delta+C N+P_E(r)).                \tag{1}
\]
At an infinite penalty the estimate is vacuous. Under normalized
Lebesgue measure on \(I\)
\[
 \mathbb E P_E\le (1+\log12)N,\qquad
 \mathbb P(P_E>2Nv)\le10e^{-v}\quad(v\ge0).                       \tag{2}
\]
The inequalities in (2) apply to any finite set \(E\).

For the Wilson functions take an analytic univalent chart \(z(u)\)
with \(z(0)=0,\ 0<z'(0)\le K\), real on the diameter. In (1) use
\(q_L(z(u))\). One can choose \(\rho>0\) uniformly for \(K\) fixed.
With only the two values, \(E\) their preimages in \(|u|\le S\)
and \(N=N_2\), one has
\[
           |F_L(z(r))|\le C_K n^2\delta^{-4}
                    \exp(-c_0 n\delta+C_K N+P_E(r)).             \tag{3}
\]
No exception inside the image is assumed to be simple.
In (1), smallness of \(q\) at a real point implies
\(F\le 4q\) once \(0\le q\le1/4\).

For the uniform small disk use Section 1 of
[FisherSectors.md](FisherSectors.md) on \(|z|\le1/200\).
It gives zero-freeness of both traces. On a smaller fixed disk,
both the logarithm difference and \(q\) tend to zero uniformly
by the order \(n\) zero and the \(O(n^2)\) upper bounds on the
log moduli. Indeed the analytic logs vanish at zero, so
Borel–Carathéodory on the half disk followed by Schwarz on the
quarter disk suffices. Shrink once for finitely many small \(L\)
if necessary. The Koebe growth bound
\(|z(u)|\le K|u|/(1-|u|)^2\) then gives \(\rho\).

## 2. Proof

### Three values

Set
\[
 G=\frac{(q')^3}{(q-1/2)^2(q-1)^2},\qquad
 J=|G|^{1/3},\qquad
 B(u)=\prod_{a\in E}\frac{u-a}{1-\bar a u}.
\]
Near any of the three special values with local degree \(m\),
including a pole of order \(m\), the local order of \(G\) is
\(m-3\). Thus \(B^3G\) extends holomorphically through \(|u|\le R\)
and vanishes to order at least \(3(n-1)\) at zero.

On a disk of radius \(d\) omitting the three values,
\(J\) is at most \(C/d\) at its center. To see this rescale to
radius one. If the bound failed, Montel's theorem gives a
spherically locally uniform limit along a subsequence. At a finite
limit away from the targets use Cauchy's estimate. At a finite
target \(b\), the bounded holomorphic cube roots of \(q-b\) on a
smaller disk have bounded derivative, controlling
\(|q'|/|q-b|^{2/3}\). At infinity apply this argument to \(1/q\)
at zero, since
\[
 J=\frac{|(1/q)'|}
 {|1/q|^{2/3}|1-1/(2q)|^{2/3}|1-1/q|^{2/3}}.
\]
This proves the assertion for all possible limits.

On \(|u|\le R\) take \(d\) to be the smaller of \(\delta/8\)
and the distance to \(E\). If the latter is smaller, the nearest
Blaschke factor has modulus at most \(4d/\delta\). Otherwise
\(|B|\le1\) suffices. Apply the maximum principle after removing
the known order at zero from \(B^3G\). The result is
\[
             |B|J\le (C/\delta)(|u|/R)^{n-1}.                   \tag{4}
\]
The spherical speed \(|q'|/(1+|q|^2)\) is at most \(C J\),
by a bounded continuous ratio on the sphere. Its integral from
zero bounds \(\arctan|q(r)|\).

### Two values

Use \(H=B((\log f_+)'- (\log f_-)')\) for
\(f_+=Z\circ z,\ f_-=Z^-\circ z\) with \(B\) now formed from
the two-value set. As in Section 2 of FisherSectors.md it is
holomorphic across common or differing zeros and has order at
least \(n-1\) at zero. On \(|u|\le S\) each log modulus is
bounded above by \(C_K n^2\delta^{-2}\) by Koebe and Wilson
growth. Choose \(T\in[R+(S-R)/3,R+2(S-R)/3]\) avoiding zeros.
Jensen at \(S\) gives at most \(C_K n^2\delta^{-3}\) zeros with
multiplicity inside \(T\) per function, since \(f_\pm(0)=1\).
Divide by the radius-\(T\) Blaschke products. The residual
logarithms have real parts bounded above by \(C_K n^2\delta^{-2}\)
and nonnegative at zero. The positive-real-part derivative bound
on the \(R\) disk costs an additional \(O(\delta^{-2})\).
Each subtracted pole remaining after cancellation costs
\(O(\delta^{-1})\) per unit multiplicity when multiplied by \(B\),
including the regular part of the factor derivative. Hence
\[
             |H|\le C_K n^2\delta^{-4} (|u|/R)^{n-1}.            \tag{5}
\]
The real part of the integral of \(H/B\) from zero to \(r\)
is exactly \(F_L(z(r))\), independent of the winding.

### Paths and costs

Fix \(\eta>0\) with \(\tan\eta\le\min(1/4,\rho/2)\). For
\(|\theta|\le\eta\) join 0 to \(i\tan\theta\), then follow
\(u=t+i(1-t)\tan\theta,\ 0\le t\le r\), then go vertically to
\(r\). The first part costs at most \(4/\rho\) per inverse
Blaschke factor. On the middle ray,
\[
 |u-a|\ge |1-a|\,|\sin(\theta+\arg(1-a))|,\qquad
 |1-\bar a u|\le2|1-a|+|u-a|.
\]
The log loss per point is at most
\(\log(3/|\sin(\theta+\arg(1-a))|)\).
Its average is bounded in terms of \(\eta\) alone by integrability
on a period. Choose a single angle with total log loss at most
\(C_\rho N\). On the last part \(|u-a|\ge|r-\Re a|\) and
\(|1-\bar a u|\le1-|u|^2+|u-a|\le2\delta+|u-a|\). This costs
at most \(P_E(r)\) in the exponent.

On the ray and vertical part, \(R-|u|\ge(1-t)/4\), with \(t=r\)
on the vertical part. The initial segment stays within radius
\(1/4\). Thus the integral of \((|u|/R)^{n-1}\) along all parts
is at most \(C\delta e^{-c_0n\delta}\). On the ray integrate
\(2e^{-n(1-t)/8}\), using \(n\delta\ge1\). These estimates prove
(1) and (3) from (4) and (5).

For (2) the per-point mean is maximized by putting \(\Re a\)
at the midpoint of \(I\), which gives \(1+\log12\). The same
choice bounds the mean of the exponential of half a single
penalty by \(2\sqrt{12}<10\). For \(N>0\) the arithmetic-geometric
mean inequality gives \(\mathbb E e^{P_E/(2N)}\le10\).
Markov gives (2), with \(N=0\) immediate.

## 3. Sharpness tests in the analytic class

The following meromorphic examples have a common small disk free
of exceptional points and positive real data for \(0<u<1\).
They test the propagation hypotheses alone. They need not be
ratios of Wilson integrals.

**The order \(n\delta\) can suffice to destroy propagation on the
whole final interval.** Use even \(n\), let
\(a=1-\delta+i\delta/2\), \(b_a(u)=(u-a)/(1-\bar a u)\),
\(B=b_a b_{\bar a}\), \(m=\lceil20 n\delta\rceil\),
\(g(u)=u(0.1+0.9u^2)\), \(\epsilon=1/4\), and set
\[
 q(u)=\frac{\epsilon g(u)^n}{B(u)^m+2\epsilon g(u)^n}.
\]
It has order \(n\) at zero. For \(1-\delta\le u\le1\)
\[
  1-B(u)=\frac{(1-|a|^2)(1-u^2)}{|1-\bar a u|^2}
                  \ge\frac{1-u}{3\delta},\qquad
  -\log g(u)\le-3\log u\le4(1-u).
\]
Thus \(\epsilon g^n/B^m\ge\epsilon\), so
\(1/6\le q(u)<1/2\) throughout that interval. On the unit circle
\(|B|=1,\ |g|\le1\). Rouché gives \(2m\) roots with multiplicity
of each of \(B^m+j\epsilon g^n\), \(j=1,2\). The value \(1/2\)
occurs only at \(a,\bar a\), so \(N_3\le4m+2\) even on the full
disk. On \(|u|\le10^{-3}\), use \(|B|>1/2,\ |g|\le10^{-3}\)
and \(m\le 21n/4\) to see that all targets are avoided.

**A drifting peak with at most six special points.** For even
\(n\) large and \(1\le D_n\le\log n\), take
\[
 r_n=1-D_n/n,\quad h_n=e^{-2D_n}/(100n),\qquad
 q_n(u)=0.08\,(u/r_n)^n
                    \frac{h_n^2}{(u-r_n)^2+h_n^2}.
\]
On the real diameter \(0\le q_n<0.082\). Within \(1/(100n)\)
of \(r_n\), the power costs at most \(e^{0.02}\). Elsewhere use
\(r_n^{-n}\le e^{2D_n}\) and the decay of the last factor. On
\(|u|=1\) the denominator has modulus at least
\((D_n/n)^2-h_n^2>0.16 r_n^{-n}h_n^2\).
Thus there are just two poles and, by Rouché, two preimages
with multiplicity of each finite special value. All targets are
avoided on \(|u|<10^{-3}\) for large \(n\).

Choose the \(D_n\)'s to revisit successively finer finite grids
in \([1,k]\) for \(k\to\infty\), delaying each grid until
\(\log n\ge k\). For each **fixed** \(D\ge1\), there is a
subsequence \(D_n\to D\). Along it \(q_n(1-D/n)\to0.08\).
The same holds with \(1-D/n+o(1/n)\) and even if the allowed
sizes form any specified unbounded sequence. Bounded exceptional
count at this scale cannot by itself give a small bound at some
fixed offset for all large sizes.

**Diagnostics.** Run `python3 -E -B -O -W error check_three_values.py`
and `python3 -E -B -O -W error check_moving.py` with NumPy
and mpmath. These check differential orders, two-value derivative
failure, root counts by winding, drifting peaks, penalty averages,
almost tangencies and the conformal maps used in the applications.
All statements above use analytic estimates.
