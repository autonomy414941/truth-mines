# Fisher points in sectors shrinking to the one-eighth angle

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Take the homogeneous periodic SU(2) Wilson cube, \(L\) large
and even. Count **distinct** points where the multiplicities
of \(Z^+,Z^-\) differ (\(N_2\)) or where the three orders for
\(Z^+,Z^-,(Z^++Z^-)/2\) are not all equal (\(N_3\)).
Here \(Z^-\) is the one-bit flat temporal twist.

**Theorem.** In every exact sector \(|\arg z|<\pi/(2p)\),
\(1<p<4\), and within
\[
                 |z|\le C\sqrt L\log L ,
\]
one has
\[
                 N_2\ge c L^{2-p/2}(\log L)^{-p} .              \tag{1}
\]
The same is true in any open neighborhood of the nonnegative
real ray containing this sector beyond some fixed radius.
If instead such a neighborhood contains the tail
\[
            |\arg z|<\frac{\pi}{8}
                          \left(1+\frac{\mu}{\log |z|}\right),
\]
then in the same radius range
\[
 \begin{array}{ll}
 N_2\ge c(\log L)^{4(\mu-1)} & \text{for }\mu>5/4,\\
 N_3\ge c(\log L)^{4(\mu-1)} & \text{for }\mu>1 .
 \end{array}                                                     \tag{2}
\]
The positive constants may depend on the neighborhood and on the
fixed parameters. Thus a fixed narrow passage through crossover
does not obstruct these lower counts. For angles above \(\pi/6\),
[FisherSectors.md](FisherSectors.md) gives the stronger order
\(L^2\) in a **fixed compact set**. Here the lower angle costs a
growing radius. No horizontal strip assertion follows.

## 1. An exact-angle chart through a bottleneck

Use \(p>1,\ \mu\ge0\), with \(\mu=0\) for (1) and \(p=4\)
for (2). We construct a fixed disk chart \(z(u)\), injective
and real on the diameter with \(z(0)=0,\ z'(0)>0\), fitting
any given open neighborhood as above. As \(u\to1\) inside the disk,
uniformly in direction it will satisfy
\[
 |z(u)|\asymp |1-u|^{-1/p}(\log(2/|1-u|))^\mu .                  \tag{3}
\]
All logarithms and powers use principal branches. Write
\[
 \xi=2/(1-u),\quad s=\log\xi=t+iy,\quad
 V=A+s+p\mu\log(1+s/A).
\]
The disk maps to \(\Re\xi>1\), hence to the convex domain
\(|y|<\pi/2,\ t>-\log\cos y\). Put
\[
 W(u)=\xi^\eta(1+\xi/S)^{1/p-\eta}(V/A)^\mu,\quad
 K=W(0)(W(0)+1),\qquad
 z(u)=a(W(u)+1-K/W(u)),
\]
where \(0<\eta<1/p,\ A,S\) are large and \(0<a\le1\) is small.
The constants \(K\) are bounded above uniformly for \(A,S\ge2\)
at fixed \(p,\mu\), and \(|W|\ge \exp(\eta t)\).

The derivative of the chosen logarithm of \(W\) with respect to
\(s\) is
\[
           \eta+(1/p-\eta)\frac{\xi}{S+\xi}
              +\mu\frac{1+p\mu/(A+s)}{V}.
\]
Its real part is positive. Indeed the second quotient has positive
real part, and in the last quotient the numerator has real part
at least 1 and absolute imaginary part at most
\(p\mu |y|/(A+t)^2\). The denominator satisfies
\[
 \Re V\ge A+t+p\mu\log(1+t/A),\qquad
 |\Im V|\le |y|(1+p\mu/(A+t)).
\]
These inequalities prove positivity for \(A\) sufficiently large.
Also
\[
 |\Im\log W|\le\frac{\pi}{2p}
       +\frac{\mu\pi}{2}\frac{1+p\mu/(A+t)}
                                 {A+t+p\mu\log(1+t/A)}
         <\frac{\pi}{2}.                                        \tag{4}
\]
Therefore \(\log W\) is injective by integration on segments,
and exponentiation is injective on its image. The last rational
map is one-to-one on the right half-plane since a collision of
different points would require their product to be \(-K\).
Its real derivative is positive on the positive ray.

For \(|W|\ge2K\) one has \(|\arg z|\le|\arg W|\).
Indeed for \(W=r e^{i\theta}\) the imaginary part of
\(e^{-i\theta}(W+1-K/W)\) is
\(-\sin\theta(1-2K\cos\theta/r)\), and the original imaginary
part has the sign of \(\theta\). For \(|W|<2K\) we have
\(|z|\le a(3K+1)\). This adjustment avoids the overshoot of a
sector obtained by a negative constant translation alone.

Fix a threshold \(R_0>1\) large enough that the stated angle
is allowed above \(R_0\). Choose \(a\) small enough that
\(|z|\le a(3K+1)\) lies in the given neighborhood of zero for all
the parameters. For \(|z|>R_0\) we have
\[
 p\log|z|\le t+C+p\mu\log(1+t/A).
\]
Indeed \(|1+\xi/S|\le2e^t\), \(|V|\le C_{p,\mu}(A+t)\) and
\(|z|\le C_{p,\mu}|W|\). The additive constant is independent
of \(\eta,A,S\). By increasing \(A\),
\[
 t+C+p\mu\log(1+t/A)
    \le\frac{A+t+p\mu\log(1+t/A)}{1+p\mu/(A+t)}
\]
for all \(t\ge0\). For instance
\(p\mu\log(1+t/A)/(A+t)\le p\mu/A\), so the correction in the
quotient is at most \(2p\mu\) when \(A\ge p\mu\).
Together with (4) this gives the required tail angle with strict
inequality. The nested logarithm in \(V\) compensates for the
\(\log t\) in the radius bound.

For the remaining image with \(|W|\ge2K\) and \(|z|\le R_0\),
we have \(|W|\le R_0/a+1+K\) and therefore \(t\le C(a,R_0)/\eta\).
Choose \(\eta\) small, then \(A,S\) sufficiently large.
On this bounded \(t\) range, \(\eta|y|\) is as small as desired and
the other two contributions to \(|\arg W|\) tend uniformly to
zero with \(A,S\) large. Thus the image fits any prescribed open
passage along \([0,R_0]\) by compactness. With parameters now
fixed, the defining formula for \(W\) gives (3) directly.
For a pure sector adjoin a disk of radius less than \(1/200\)
at the origin to construct the chart. The added part has no
two-value points by Section 1 of FisherSectors.md.

## 2. Counting in the image

By [PlanarInfrared.md](PlanarInfrared.md), a necessary condition
for \(F_L(b)\le0.040426\) at large \(b\) is
\(L\ge c_1 b^2/(\log b)^2\) with \(c_1>0\). Hence for
\[
                     B_L=C_1\sqrt L\log L
\]
with \(C_1\) fixed sufficiently large, \(F_L(b)>0.040426\) and
\(q_L(b)=(1-e^{-F_L(b)})/2\) is bounded below by a positive
constant for **all** \(b\ge B_L\). Here we used monotonicity of
\(b^2/(\log b)^2\) at large \(b\), without any monotonicity
assumption on \(F_L\).

Choose \(\delta\) by \(z(1-\delta)=B_L\). Equation (3) implies
\[
 \delta\asymp B_L^{-p}(\log B_L)^{p\mu},\qquad
 \max_{|u|\le1-\delta/8}|z(u)|\le C' B_L.
\]
Use (1)–(3) of [ThreeValues.md](ThreeValues.md) in this chart.
Each \(r\) in the final interval has \(z(r)\ge B_L\), so the
corresponding real quantity is bounded below. Take a point of
at most average penalty. With counts in the image of the closed
disk of radius \(1-\delta/8\) we obtain
\[
 c_0 n\delta\le C(1+N_3),\qquad
 c_0 n\delta\le C(1+N_2)+6\log n,\qquad n=L^2,
\]
as soon as \(n\delta\ge1\). In (1), \(n\delta\asymp
L^{2-p/2}(\log L)^{-p}\) dominates \(\log n\).
In (2), \(n\delta\asymp(\log L)^{4(\mu-1)}\) tends to infinity
for \(\mu>1\) and dominates \(\log n\) for \(\mu>5/4\).
This proves the claims by injectivity.

**Diagnostics.** `check_moving.py` tests both chart regimes,
including a narrow initial passage, nearly tangent endpoints and
the failures of a negative translation and of the single-log
correction at the exact prescribed aperture. The arithmetic checks
of threshold powers concern this proof, without a claim that the
true zero distribution has a transition at those powers.
