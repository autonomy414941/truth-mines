# Five real samples versus a zero-free odd projection

30 December 2026, w-8b4e. Paper result for review. This is a
conditional Fisher obstruction and an unconditional finite-value
test. The required real samples have **not** been established for
the Wilson lattice. In particular we make no assumption of an
unproved analytic continuation of a physical area law.

For the proposed critical strip with the one-loop cap, a positive
area prefactor at **five** suitable couplings, even to within
bounded factors, rules out simultaneous zero-freeness of the
ordinary, twisted and odd traces. In the analytic test five is
best possible. At **any four** real points in the moving band
below, one can even match the model exactly with all four traces
zero-free there. [PickFit](PickFit.md) proves this uniformly,
including sample spacings arbitrarily close to zero.

## 1. Precise statement

Use the even periodic homogeneous Wilson cube, normalized real
quaternion trace, one temporal twist and
\[
 Z_e=(Z^++Z^-)/2,\quad Z_o=(Z^+-Z^-)/2,\qquad q=Z_o/Z^+.
\]
For positive real coupling, \(0<q<1/2\). This follows from
positivity of both integrals and the nontrivial odd sector of
the positive time transfer (e.g. the odd winding trace on the
spatial torus and strict positivity of the convolution).
Equivalently use the strictly positive winding bound in this
series. Use the coordinates of [PrefactorCap](PrefactorCap.md)
\[
\begin{split}
 T&=\log L,\quad n=L^2,\quad c=11/(3\pi^2),\quad
 p=2\alpha=102/121,\quad h_*=\pi c/4,\quad V=T\log T,\\
 X&=c(T+\alpha\log T),\quad w=e^{2(X-z)/c},\quad z=X-\tfrac c2\operatorname{Log}w,\\
 A(w)&=w\left(1+\frac{p\log T-\operatorname{Log}w}{2T}\right)^p .
\end{split}                                                               \tag{1}
\]
For a lower radius \(R>0\), use the open domain
\[
                 \mathcal D_R=\{\Re w>0,\ R<|w|<T^3\}.
\]
It has coupling half-width \(h_*=11/(12\pi)\) and upper
endpoint \(X-(c/2)\log R\). We write q also in the w coordinate.

Fix \(\sigma,\nu>0\) and an integer \(m\ge2\). Put
\[
 k=m-1,\qquad R_m=T^{1-1/(2k)}\log T,\qquad \lambda=\pi\sigma p/4 .
\]
For distinct fixed \(a_i>0,\ 1\le i\le m\), consider
\[
      -\log q(Va_i)
        =\sigma A(Va_i)-\nu\log A(Va_i)+o(\log T).                         \tag{2}
\]
This allows a common positive constant in front of the law,
different bounded factors at every point, or even factors
\(T^{o(1)}\). No accuracy between the samples is required.
Define
\[
  J(a)=\frac{2}{\pi}\int_0^\infty
       \frac{(\nu-\lambda y)y^{2m-4}}{\prod_{i=1}^m(1+(y/a_i)^2)}
            \,dy .                                                        \tag{3}
\]
If along a sequence (2) holds and q omits **zero and any two
of** \(1/2,1,\infty\) on \(\mathcal D_R\), then
\[
                     \liminf \frac{R}{R_m}
                    \ \ge\ (J(a)_+/\sigma)^{1/(2k)} .                      \tag{4}
\]
Equivalently, if the limsup is strictly below a positive bound
in (4), then at every sufficiently large size either some real
log error is at least \(\epsilon\log T\) or **each** of the
three triples of traces including \(Z_o\) has a point of
unequal orders in the domain. For the triple omitting \(Z^+\)
the condition on orders uses \(Z_o,Z^-,Z_e\) only. Indeed after
canceling the order common to \(Z_o,Z^+\), at most one of the four
linear combinations can vanish at a given point.

The optimal leading constant over fixed placements is
\[
\begin{split}
 a_*&=\frac{(2m-3)\nu\,\mathrm B(m-3/2,3/2)}
             {(2m-2)\lambda\,\mathrm B(m-1,1)},\\
 K_m&=\left(\frac{\nu a_*^{2m-3}\,\mathrm B(m-3/2,3/2)}
                     {(2m-2)\pi\sigma}\right)^{1/(2m-2)} .
\end{split}                                                               \tag{5}
\]
Here \(\mathrm B\) is Euler's beta function. Place the m
distinct fixed \(a_i\)'s sufficiently close to \(a_*\) for
any desired strict lower approximation to \(K_m\). Conversely
for \(R>K_m R_m\) with fixed strict relative slack, PickFit
constructs one analytic comparator for **any given list** of
m real samples in the band, with the exact desired real data.
Thus moving the points with size cannot increase this threshold
for the finite-data implication. We do not decide the boundary
case at the exact leading constant.

For example, with \(\sigma=\nu=1,\ m=5\), one has
\(a_*\simeq0.648744,\ K_5\simeq0.352085\). Independently of the
values of the fixed positive \(\sigma,\nu\),
\[
  \frac{R_4}{T^p}\to0,\qquad \frac{R_5}{T^p}\to\infty,
             \qquad \frac56<\frac{102}{121}<\frac78 .
\]
At the one-loop cap \(c\log L-C_1\) the radius is
\(e^{2C_1/c}T^p\). Hence (2) at five suitable samples would
exclude the triple there. If the ordinary and twisted traces
are both nonzero, the odd projection then has a Fisher zero.
The argument **uses the odd projection**. It does not exclude
simultaneous nonvanishing of just \(Z^+,Z^-,Z_e\), a distinct
issue in PrefactorCap and [FourValues](FourValues.md). The
example of [CriticalSheet](CriticalSheet.md) even omits all four
values on the open positive half of the critical strip, since
the additional roots of its U are on the imaginary axis there
or outside. It has no such positive-prefactor input.

## 2. A finite inequality from three omissions

Take any finite list of positive real \(w_i\) in the domain.
Use a real Möbius map taking the three omitted values to
\(0,1,\infty\), sending zero to zero and the other two in
increasing order to \(1,\infty\). It takes \(0<q<1/2\) into
\((0,1)\) and is linear to first order at zero with positive
derivative. Write f for the transformed q. We use a fixed
inverse branch of the universal covering of
\(\mathbb C\setminus\{0,1\}\) by a right half-plane, along
\((0,1)\). It can be chosen so that the real part of the
lift, written \(g(q)\) on this ray, satisfies
\[
                         g(q)=-\log q+O(1)\quad(q\downarrow0).               \tag{6}
\]

Here are details of the normalization. Use the classical
uniformization of the twice-punctured plane. Lift \(e^{-t}\),
\(\Re t>0\), to the covering half-plane. Translation
\(t\mapsto t+2\pi i\) acts on the lift by a nonidentity deck
transformation since it winds once around zero. Its infimum
hyperbolic displacement is zero, by Schwarz–Pick on taking
\(t\to+\infty\) on the ray, and it has no interior fixed point.
It is parabolic. Conjugate in the half-plane to translation by
\(\pm2\pi i\). The exponential of the negative lift descends to
a bounded nonvanishing function on the punctured disk, with
winding number of magnitude one. It extends across zero and
must have a simple zero by the argument principle. This proves
(6), including the Möbius change. The lift of f exists on
\(\mathcal D_R\) since taking the principal log gives a
rectangle. It uses the same real branch at **all** the samples
by continuation along \((0,1)\). Average the lift with its
Schwarz conjugate to make it real there, preserving its
positive real part. One can also start directly with a bounded
holomorphic zero-free q, using a logarithm after a fixed scaling.

Suppose \(R<T^3/4\) and put
\[
 D=T^3/2,\quad s_i=w_i-R^2/w_i,\quad
                 t_i=s_i/(1-s_i^2/D^2) .
\]
Use \(0<s_i<D\). Then a necessary inequality, even without
(2), is
\[
                 \boxed{\ \left[\frac{g(q(w_i))+g(q(w_j))}
                                      {t_i+t_j}\right]_{i,j}\succeq0\ }.   \tag{7}
\]
Indeed \(s=w-R^2/w\) maps the exterior of the cap in the right
half-plane conformally onto the right half-plane by the inverse
\(w=(s+\sqrt{s^2+4R^2})/2\). Its right half-disk \(|s|<D\)
pulls back inside \(|w|<T^3\), since \(|w|\le |s|+R\).
The transformation \(s\mapsto s/(1-s^2/D^2)\) maps this
half-disk conformally onto the right half-plane (invert and
use the same exterior map). Apply the half-plane
Nevanlinna–Pick theorem there. In particular (7) does not
require a Wilson growth bound on the real parts of the logs
of partition functions.

## 3. Testing the last direction

For (4) it suffices to take a subsequence with \(R/R_m\to K\)
finite. Let \(\rho=R/V\to0\) and
\[
    \sigma_T=\sigma\left(1+\frac{p\log T-\log V}{2T}\right)^p .
\]
Using (2) and (6) we obtain
\[
 g(q(Va_i))=\sigma_T V a_i
  -\log T\left(\nu+\frac{\sigma p}2 a_i\log a_i\right)+o(\log T).
\]
Only the common linear part can absorb the term of order
\((\log T)^2\) from the slow running in (1). The strip map gives
\(t_i/V=(a_i-\rho^2/a_i)(1+o(T^{-1}))\). Thus the matrix
in (7) has expansion
\[
 \sigma_T\left[\frac1{1-\rho^2/(a_i a_j)}\right]
             -T^{-1} D_a+o(T^{-1}),\qquad
 (D_a)_{ij}=\frac{2\nu+\tfrac12\sigma p
          (a_i\log a_i+a_j\log a_j)}{a_i+a_j}.                              \tag{8}
\]
Take the real vector v with
\(\sum_i v_i a_i^{-j}=0\) for \(0\le j<k\),
\(\sum_i v_i a_i^{-k}=1\), unique by Vandermonde. The geometric
series in (8) is a sum of positive rank-one matrices. The
quadratic form of its first k terms vanishes. Hence multiplying
(7) on that vector by T and passing to the limit gives
\[
                         \sigma K^{2k}\ge v^T D_a v .
\]
To compute the latter, put \(f(z)=\nu+(\sigma p/2)z\operatorname{Log} z\),
\(H(z)=\sum_i v_i/(a_i-z)\). The residue theorem in the right
half-plane gives
\[
 v^T D_a v=\frac2\pi\int_0^\infty \Re f(iy)|H(iy)|^2\,dy .
\]
Indeed the residues of \(f(z)H(z)H(-z)\) at the \(a_i\)
sum to \(-v^T D_a v/2\). The outer arc tends to zero by
\(H(z)=O(z^{-2})\) at infinity and a small arc at zero makes
no contribution. Now \(\Re f(iy)=\nu-\lambda y\), and
\[
                H(z)=z^{m-2}/\prod_i(1-z/a_i).
\]
The numerator identity follows by the same cancellation at
infinity and the prescribed Taylor series at zero. This proves
(3)–(4). The stated uniform positive real error alternative
follows by contradiction on a subsequence with the maximum
normalized error tending to zero, using the finite list of
possible omitted triples.

## 4. Optimizing the placement

Set \(y_0=\nu/\lambda,\ u_i=\log(1+(y_0/a_i)^2)\). For
\(d=(y/y_0)^2\) the log denominator of (3) is
\(\sum_i\log(1+d(e^{u_i}-1))\). The summand as a function of
u is convex for \(d<1\) and concave for \(d>1\).
Replacing all the \(u_i\) by their arithmetic mean can only
increase (3), because its numerator changes sign exactly at
\(y_0\). With a common a, the integral equals
\[
  \frac{a^{2m-3}}{\pi}
    \left(\nu\,\mathrm B(m-3/2,3/2)-\lambda a\,\mathrm B(m-1,1)\right).
\]
Its maximum is \(\sigma K_m^{2m-2}\) at (5). The value is
approachable by distinct fixed nodes by dominated convergence.

**Diagnostics.** Run **check_pick_cap.py** with NumPy and
mpmath. It compares the contour and direct formulas, tests
the two Jensen directions, critical constants and node
coalescence, including cases with spacing below \(10^{-22}\)
in relative units. It retains a large preasymptotic trap.
For the four specified sample ratios, unit constants and
\(R=T^p\), the final signed pivot in the comparison is
negative at \(\log T=250\) and positive at \(\log T=1000\).
No such finite pivot is used as an asymptotic proof.
