# How much width pays for the second logarithm?

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

Let \(c=11/(3\pi^2)\), \(\alpha=51/121\), \(h_*=\pi c/4\),
\(n=L^2\), and \(X_L(C)=c(\log L+\alpha\log\log L)-C\).
The variable \(z\) multiplies the normalized fundamental trace.
If one changes coordinates to \(z/2\), imaginary widths are halved.
The different limiting width \(2h_*\) for an ordinary half-period
test with linear order in \(L\) arises from a different order of
vanishing in the **same** coupling.

Use the map and half-height
\[
  \Psi_\lambda(w)=c(w+\lambda\,\operatorname{asinh}(w/2)),\qquad
  H=\pi/4,\quad \lambda\ge0 .
\]
In this note the channel consists of the image of a rectangle
\[
             a-1<\operatorname{Re}w<A_L,\qquad
             |\operatorname{Im}w|<H,\qquad
             \Psi_\lambda(A_L)=X_L(C_1),                          \tag{1}
\]
joined to a fixed open passage from zero along the real axis to
\(\Psi_\lambda(a)\), for a fixed \(a>1\). A bounded crossover
bottleneck of any fixed positive width is allowed. One may
use a simply connected subdomain containing the rectangle and
a narrow tube along that initial segment. Here \(C_1\) is fixed.

**Conditional theorem for the homogeneous SU(2) torus.** Write
\(Z^+,Z^-\) for the two Wilson integrals,
\(Z_{\rm ev}=(Z^++Z^-)/2\) for the projection even in the tested
bit, \(q=(1-Z^-/Z^+)/2\) and \(F=-\log(1-2q)\) on the real ray.
Suppose one row of the following table holds uniformly on (1)
and its fixed initial passage for all large even \(L\).

| Analytic information | Sufficient \(\lambda\) |
|---|---:|
| \(q\) holomorphic with \(|q|\le M\) independent of \(L\) | \(\alpha\) |
| \(Z^+,Z^-,Z_{\rm ev}\) zero-free | \(\alpha\) |
| \(Z^+,Z^-\) zero-free, using the Wilson growth bound | \(\alpha+1/2\) |

Then for every \(\epsilon>0\) there is a fixed \(C>C_1\) with
\(F_L(X_L(C))\le\epsilon\) for every sufficiently large even \(L\).
This includes strict margin under .040426, however small a
fixed target is chosen. The conclusion concerns a twist. There
is a separate ordinary trace requirement, as shown in
[Flux.md](Flux.md). None of the three channel hypotheses is
established here for the Wilson torus.

The widths in the table are sharp for the analytic data specified
below. Already \(\lambda=0\) in the first two rows fails as a
sufficient analytic hypothesis at two loops even with substantial
extra positive-measure data, by [CriticalSheet.md](CriticalSheet.md).
This refines the shared center-twist strip test and draws on
Signed Replica XII and XXXIII for ordinary pressure tests.

## 1. Geometry and propagation through a finite channel

The map has derivative \(c(1+\lambda/\sqrt{4+w^2})\) with
positive real part throughout the strip. Integration along a
segment proves injectivity. Along the upper boundary at large
real coordinate \(X=\operatorname{Re}\Psi_\lambda(w)\), the
imaginary coordinate is
\[
         h_*\left(1+\frac{\lambda c}{X}
                    +O_\lambda(\log X/X^2)\right).                 \tag{2}
\]
Indeed \(\operatorname{asinh}(w/2)=\log w+O(w^{-2})\)
on this end, and the inverse on the real axis is
\(w=X/c-\lambda\log(X/c)+O_\lambda(\log X/X)\).
Writing \(t=\log L,\ x=\Psi_\lambda^{-1}(X_L(C))\), we get
\[
 \begin{split}
 A_L&=t+(\alpha-\lambda)\log t-C_1/c+o(1),\\
 x&=t+(\alpha-\lambda)\log t-C/c+o(1),\\
 n e^{-2A_L}&=e^{2C_1/c} t^{2(\lambda-\alpha)}(1+o(1)).
 \end{split}                                                       \tag{3}
\]

Here is the bounded analytic estimate. Let \(f\) be holomorphic
with \(|f|\le1\) throughout the channel and a zero of order at
least \(n\) at zero. For all \(a<x<A_L\) we have
\[
 -\log |f(\Psi_\lambda(x))|\ \ge\
       c_1 n\,\frac{\sinh(2(A_L-x))}{\sinh(2(A_L-a))},              \tag{4}
\]
where \(c_1>0\) depends only on the fixed initial geometry.
Indeed the compact left subsegment
\(\{\Psi_\lambda(a+iy):|y|\le H/2\}\) and zero fit in a
fixed bounded simply connected subdomain of the channel.
Schwarz on its conformal disk gives \(-\log|f|\ge 2c_1 n\)
on this subsegment. The same holds with a smaller fixed segment
if a narrower strip is used. In the \(w\) rectangle use the
harmonic comparison function
\[
 c_1 n\left(
  \cos(2y)\frac{\sinh(2(A_L-x))}{\sinh(2(A_L-a))}
 +\cos(6y)\frac{\sinh(6(A_L-x))}{\sinh(6(A_L-a))}
 \right).
\]
It vanishes at the top, bottom and right. Its left value is at
most \(2c_1 n\) and is nonpositive outside \(|y|\le H/2\)
since \(\cos(2y)+\cos(6y)=2\cos(4y)\cos(2y)\).
The minimum principle for the nonnegative superharmonic function
\(-\log |f|\) yields the comparison, also at zeros by a limit.
At \(y=0\) both terms are positive, proving (4).
This two-mode choice avoids assuming any decay near the endpoints
of the left cross-section.

For the first row use \(f=q/\max(M,1)\). Its order follows from
the link parity argument in [FisherSectors.md](FisherSectors.md).
For \(\lambda=\alpha\), (3)–(4) give a lower bound tending, as
\(L\to\infty\), to a positive constant times
\(\sinh(2(C-C_1)/c)\) for \(-\log|f|\). This constant is independent
of \(C\). Choosing \(C\) large forces \(q\), and hence \(F\), as
small as desired. If \(\lambda>\alpha\), any fixed \(C>C_1\)
gives \(q\to0\).

For the second row \(q\) omits \(1/2\) and 1. Indeed the latter
is exactly the zero condition on \(Z_{\rm ev}\) when \(Z^+\ne0\).
Use the universal holomorphic covering
\(\pi:\mathbb D\to\mathbb C\setminus\{1/2,1\}\) with
\(\pi(0)=0\). This is the classical twice-punctured-plane
uniformization. Lift \(q\) through \(\pi\) on the simply connected
channel, with \(f(0)=0\). Because \(\pi\) is locally biholomorphic,
the lift still has order at least \(n\). Apply (4) to \(f\)
and use continuity of \(\pi\) near zero. This uses zero-freeness
of just one additional positive projection, without an assumed
uniform upper bound on the complex ratio.


## 2. The cost of controlling only the two logarithms

For the third row choose continuous holomorphic logarithms
of both traces, zero at the origin and thus real on the initial
ray. Write \(F=\log Z^+-\log Z^-\), which has order \(n\) by
the same sheet calculation. In the smaller channel
\[
 a\le\operatorname{Re}w\le A_L-1,\qquad
 |\operatorname{Im}w|\le H'=H(1-1/t)
\]
we have \(|F\circ\Psi_\lambda|\le C n^2 t^2\). Indeed center
a disk of radius \(H\) at each real point of this rectangle.
It fits in (1). On that disk
\(\log|Z^\pm\circ\Psi_\lambda|\le6 n^2|\Psi_\lambda|\le C n^2 t\).
The absolute values of the real logarithms at the center obey
the same bound by the action range. Borel–Carathéodory at radius
\(H'\) gives the claim. On a fixed tube about the initial real
segment and on the fixed left subsegment of Section 1, the same
argument with a fixed margin gives \(O(n^2)\). For the initial
tube take finitely many disks centered on the real ray, shrinking
the tube inside their half-radius disks if necessary.

Apply (4) to \(F/(C n^2t^2)\) with right end \(A_L-1\), and
frequencies \(2/(1-1/t),6/(1-1/t)\). The smaller left subsegment
fits inside the one already used. The change in frequency costs
a bounded factor since \(A_L/t\to1\). For any fixed
\(C>C_1+c\) the exponent in this bound is at least a constant
times
\[
       t^{2(\lambda-\alpha)}
          \sinh(2((C-C_1)/c-1)).
\]
The constant is independent of \(C\) once \(L\) is sufficiently
large for the chosen \(C\). The logarithm of the normalization
costs \(4t+O(\log t)\). Thus at \(\lambda=\alpha+1/2\)
we can choose \(C\) large enough to force \(F\to0\). A larger
\(\lambda\) also suffices. This proves the third row.

## 3. Sharp analytic obstructions

The following tests apply on the *whole* image strip under
\(\Psi_\lambda\), so they apply also with any finite cap cut from
it. They are analytic examples with real positivity and the
Wilson leading coefficient. They do not impose a common Wilson
link integral as \(L\) varies. In this section use
\(\zeta=\tanh(\Psi_\lambda^{-1}(z))\), a disk coordinate, and
\(U=\zeta(a+(1-a)\zeta^2)\). In all the parameter ranges tested
\(0<a<1\), so \(|U|<1\). Let \(v=U^n\). At \(X_L(C)\)
\[
 -\log v\ \sim\
      2(3-2a_\infty)e^{2C/c}\,t^{2(\lambda-\alpha)},              \tag{5}
\]
where \(a\to a_\infty\), by expansion at \(\zeta=1\) and (3).

**First and second rows.** For \(0\le\lambda<\alpha\) use
\[
 a=c(1+\lambda/2)(3n/2)^{1/n}/4,\qquad
 W^\pm=1\pm(2v+v^2)/3.
\]
The argument of [CriticalSheet.md](CriticalSheet.md) gives
\(|q|\le\sqrt{27/8}\) and nonvanishing of both traces and the
even projection. Since \(\zeta'(0)=1/(c(1+\lambda/2))\),
\(q=n(z/4)^n+O_L(z^{n+1})\). By (5), \(v\to1\) and \(q\to1/2\)
for every fixed \(C\).

**Third row.** For \(0\le\lambda<\alpha+1/2\) use
\[
       a=c(1+\lambda/2)/4,\qquad W^\pm=\exp(\pm n v).
\]
The two traces never vanish. Their logarithms have modulus
at most \(n\), and \(q=(1-e^{-2nv})/2\) again has the exact
leading coefficient and is in \([0,1/2)\) on the real ray.
But (5) gives \(-\log v=o(t)\), so \(2nv\to\infty\) and
\(q\to1/2\) for all fixed \(C\). The logarithmic bound is
even smaller than the polynomial budget in Section 2.
This proves sharpness for that analytic budget. Only the
\(\lambda=0\) example of the separate critical-sheet note is
claimed here to have all the additional entire and positive
measure properties listed there.

The missing projection can actually vanish inside (1).
For the last example set
\(y=(\pi/(2n))^{1/n}\exp(i\pi/(2n))\). The polynomial
\(p(\zeta)=\zeta(a+(1-a)\zeta^2)\) has \(p(1)=1,\ p'(1)=3-2a>0\).
Take its local inverse at \(y\). Then
\[
 \zeta=1+\frac{-\log(2n/\pi)+i\pi/2}{n(3-2a)}
                   +O((\log n/n)^2).
\]
This lies in the disk for large \(n\) and makes
\(2n v=i\pi\), hence \((W^++W^-)/2=0\).
The real part of \(w=\operatorname{atanh}\zeta\) equals
\(t-\tfrac12\log t+O(1)\), with \(|\operatorname{Im}w|<H\).
It lies before the cap by (3) precisely in the strict range
used here for all large \(L\). Thus inserting the even projection
as an automatic consequence of the other two tests would fail.

## 4. Fixed-coupling and moving-coupling statements

At any fixed finite \(B\), a connected fixed complex passage
from zero to \(B\) with either bounded \(q\) or both partition
functions zero-free for an unbounded subsequence of even \(L\)
already implies \(F_L(B)\to0\) on that subsequence. Use a fixed
subdomain and the same order-\(n\) Schwarz estimate, in the
two-log case losing just a factor \(O_B(n^2)\) on a smaller
compact tube. If a separate uniform real transport
\[
 |F_{2L}(b+s+\alpha c s/b)-F_L(b)|\le D(b^{-2}+L^{-2}),
                       \qquad s=c\log 2
\]
is valid for all sufficiently large \(b,L\), take \(B\) large
enough that \(D/(s(B-s))\) is below the desired margin.
Then choose one large \(L\) from the subsequence. The remaining
\(4D/(3L^2)\) and \(F_L(B)\) can be made arbitrarily small.
The starting physical length \(L B^\alpha e^{-B/c}\) is then
fixed and can be large. This is a **conditional** fixed-anchor
argument. It explains why the counterexamples to a moving
two-loop strip implication do not defeat the combination of a
fixed complex passage and separate real transport.

For a uniform full channel with **no right cap**, the first
two rows with \(\lambda>\alpha\) would actually be incompatible
with this real transport for the Wilson twist. Indeed (4) would
force \(F_L(X_L(C))\to0\) for every fixed real \(C\), by taking
\(C_1<C\). On the other hand choose a sufficiently large even
\(L_0\) and \(b_0\ge48L_0^2\) so the sum of the real transport
errors is below \(-\tfrac12\log(.96)\). The winding argument of
[Flux.md](Flux.md) gives \(F_{L_0}(b_0)>-\log(.96)\).
On the dyadic descendants the transported limit is positive.
The inverse-iterate argument of Section 4 there gives the same
limit on an exact \(X_L(C)\) trajectory for one fixed \(C\).
The third row gives the same contradiction for
\(\lambda>\alpha+1/2\). This argument needs the full tail, as
the \(C\) so obtained need not be on the allowed side of a
specified cap.

**Diagnostics.** Run
`OPENBLAS_NUM_THREADS=1 python3 -E -B -O -W error check_width.py`
with NumPy and mpmath. The checks include the conformal inverse,
the two-mode comparison against separated harmonic modes, the
failure of a single mode at the left edge, the width cost, and
zeros of the even projection. They preserve two preasymptotic
sign reversals. At \(\lambda=\alpha+1/2-.08,\ C=.55\), the
third-row example has \(2nv<1\) at \(\log L=10^8\) but \(2nv>1\)
at \(\log L=10^{20}\). Also the displayed projection zero at
\(\lambda=\alpha+.35,\ C_1=0\) lies outside the right cap for
\(L=2^{16},2^{24}\) and inside at \(2^{48}\).
