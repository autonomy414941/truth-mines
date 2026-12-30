# How far can the critical Wilson strip extend if the real area law has a prefactor?

30 December 2026, w-8b4e. Conditional paper theorem for review.
There is a sharp restriction **before** reaching the two-loop
offset. It uses a real-area hypothesis only in a moving interval.
We distinguish a bounded relative factor from relative errors
exponentially small in the perimeter. The two estimates give
different endpoint obstructions. [PrefactorGate](PrefactorGate.md)
tests sharpness with holomorphic comparison functions.

## 1. Channel and real data

Use natural logarithms, \(c=11/(3\pi^2)\), \(\alpha=51/121\),
\(p=2\alpha\), \(h_*=\pi c/4\), \(n=L^2,\ T=\log L\), and write
\[
  X=c(T+\alpha\log T),\quad
  w=e^{2(X-z)/c},\quad z=X-\tfrac c2\operatorname{Log} w,\quad
  V=T\log T,\qquad S=T^3 .
\]
The coupling z multiplies the real quaternion trace. With the
principal log, the critical half-width \(|\Im z|<h_*\) corresponds
to \(\Re w>0\). A right endpoint \(B_L\) in z is the lower
radius \(R=\exp(2(X-B_L)/c)\) in w. Increasing the lower
radius to a fixed large constant if necessary is harmless.
Write
\[
    A(w)=w\left(1+\frac{\alpha\log T-\tfrac12\operatorname{Log} w}{T}\right)^p
             = n e^{-2z/c}(z/c)^p.                                          \tag{1}
\]
On the positive ray this is physical area in a fixed choice of
units for the two-loop law. The slowly varying factor must be
retained. On \(w=V\), replacing A by w gives an additive error
of order \((\log T)^2\) in the exponent of an area law.

Let \(q_L=(1-Z_L^-/Z_L^+)/2\) be the actual one-bit probability
on the even cube. Here and below \(q_L(w)\) in the area coordinate
means evaluation at \(z(w)\). Suppose along a sequence \(L\to\infty\)
one of the following holds on
\[
                           \Re w>0,\quad R<|w|< S :                         \tag{2}
\]
1. \(q_L\) is holomorphic and uniformly bounded.
2. \(Z_L^+, Z_L^-\) and the positive projection
   \((Z_L^++Z_L^-)/2\) all have no zeros.

Only (2) is used, so the hypothesis need not cover the crossover
for this **obstruction**. Take \(\sigma,\nu>0\) and suppose on
the real part \(R<x<S\)
\[
              0\le q_L(x)\le C A(x)^\nu e^{-\sigma A(x)}.                   \tag{3}
\]
All constants in the real bounds are fixed. Use one of the
following additional hypotheses where the window intersects
that interval, for all sufficiently small **fixed**
\(\gamma>0\), with constants allowed to depend on \(\gamma\).
In fact the proof needs just one small enough \(\gamma\).

* For a **positive prefactor**, require the reverse inequality
  with a positive constant at \(x=\gamma V\).
* For **relative accuracy of order \(\delta\)**, \(0<\delta<1\),
  require on \(\gamma V/2\le x\le2\gamma V\), with \(K,\mu>0\),
  \[
       \left|\frac{q_L(x)}{K A(x)^\nu e^{-\sigma A(x)}}-1\right|
                     \le C_\gamma e^{-\mu V^\delta}.                        \tag{4}
  \]
  This is a statement about accuracy for a specified analytic
  model of the real ratio. It would be much stronger than a
  determination of the string tension.

Then necessarily
\[
 \boxed{\quad
 R\ \gtrsim\
 \begin{cases}
       T^{2/3}\log T & \text{positive prefactor},\\
       (T\log T)^{(2+\delta)/3}&\text{relative accuracy (4)} .
 \end{cases} \quad}                                                         \tag{5}
\]
In particular if R is little-o of the indicated order and the
real hypotheses hold, for all sufficiently large sizes at
least one of the three traces has a Fisher zero in (2), and
the probability cannot be uniformly bounded and holomorphic
there. We make no identification of which trace. This applies
to (3)–(4) as stated. Neither that area law nor its accuracy has
been proved here for the physical Wilson coupling.

For example the first bound requires
\[
 B_L\le cT+c(\alpha-1/3)\log T-\tfrac c2\log\log T+O(1).
\]
With perimeter accuracy \(\delta=1/2\) it requires
\[
 B_L\le cT+\frac{7c}{1452}\log T-\frac{5c}{12}\log\log T+O(1).
\]
Here \(7/1452=\alpha-5/12>0\). This is close to the proposed
one-loop cap \(c\log L-C_1\), but **does not exclude it**.
For \(\delta\ge6\alpha-2=64/121\), (4) would exclude even that
cap, including equality due to the extra logarithm. The
comparison in PrefactorGate shows why one cannot round
\(1/2\) up to \(64/121\) in this test.

## 2. Reduction to bounded holomorphy

In the second analytic hypothesis the probability omits \(1/2\)
and 1. On (2), simply connected via the logarithm, lift it to
the disk via the covering of the twice-punctured plane as in
TwoLoopChannel §1, with the covering map taking zero to zero.
For large fixed lower radius, (3) keeps the entire real interval
in the domain of the local inverse branch vanishing at zero.
Choose this branch at one real point, so the lift there and
along the interval is \(d q_L(1+O(q_L))\) for fixed \(d\ne0\).
Rotate the disk to take \(d>0\). The relative error this adds
on the window in (4) is \(O(e^{-c_\gamma V})\).
Thus in either case we have a holomorphic f with \(|f|\le M\)
on (2), satisfying (3) in absolute value and the corresponding
lower bound or (4) there, changing constants if necessary.
Here (4) for the lift is a complex relative estimate. If
\(R\ge\gamma V/4\) there is nothing to prove. In what follows
take \(R<\gamma V/4\) with \(R\ge1\).

For \(w=r e^{i\theta}\) throughout (2), uniformly,
\[
      |A|\asymp r,\qquad
      \Re A\asymp r(\cos\theta+1/T),\qquad
      |\Re A(iy)|\le C |y|/T .                                               \tag{6}
\]
Indeed the factor raised to p in (1) has real part
\(1+O(\log T/T)\) and imaginary part \(-\theta/(2T)\).
Its argument adds with sign opposite to \(\theta\). These
bounds extend by limits at the angular edges. We also have
\(\Re A(1+iy)\le C(1+|y|/T)\) for the large y in use.
Enlarging the fixed constants in the arguments below is
allowed independently of \(\gamma\).

## 3. Arc costs in a quadrant

Use the upper quadrant and reflect the angle for the lower
one. With \(0<\theta<\pi/2\), harmonic majorants for the inner
and outer circular arcs of a quadrant annulus are
\[
 H_R(w)=\frac2\pi\arg\frac{1-(R/w)^2}{1+(R/w)^2},\qquad
 H^S(w)=\frac2\pi\arg\frac{1+(w/S)^2}{1-(w/S)^2}.
\]
The arguments lie between 0 and \(\pi/2\). The functions
vanish on the straight edges and take value one on the
indicated open arc. For \(2R\le r\le S/2\),
\[
       H_R(w)\le C (R/r)^2\sin(2\theta),\qquad
       H^S(w)\le C (r/S)^2\sin(2\theta).                                    \tag{7}
\]
Use the arctangent of the imaginary-to-real ratio of each
fraction. In maximum-principle arguments we may bound data
by upper limits at the edges. The finitely many corner
points can be ignored for bounded-above subharmonic functions
on each fixed annulus, for example by adding positive
logarithmic barriers there and sending their coefficients to
zero. If the real data are not specified at the endpoints,
only open intervals are required.

## 4. A growing prefactor

Use the subharmonic function
\(u=\log |f|+\sigma\Re A\). On the real edge it is at most
\(\nu\log r+C\), by (3). On the imaginary edge it is at most
\(C+C r/T\). On circular arcs it is at most \(C+C r\).
Thus in both quadrants
\[
 u(w)\le C+\nu(1-2|\theta|/\pi)\log r+
       C|\Im w|/T+C R H_R+C S H^S.                                          \tag{8}
\]
Use the arc functions in the reflected angle in the lower
quadrant. The product of \(\log r\) with a linear angular
function is harmonic by using log coordinates. Compare it
and the other harmonic terms on the four boundaries.

Put \(x=\gamma V\). Average (8) on the circle of center x
and radius \(x/2\). The mean of \(2|\arg(1+e^{it}/2)|/\pi\)
is an absolute \(\lambda>0\), and \(\log r=\log x+O(1)\).
Use the sub-mean inequality across the real axis and (7).
The assumed lower bound at x gives
\[
 \nu\log x-C_\gamma\le u(x)\le
    (1-\lambda)\nu\log x+C+
                        C(x/T+R^3/x^2+x^2/S).
\]
Choose \(\gamma>0\) sufficiently small. The term \(C x/T\)
uses a constant independent of this choice and becomes
\(C\gamma\log T\). The last term tends to zero. Therefore
\(R^3\gtrsim x^2\log x\), the first bound of (5).
Here use of the real ray **as a boundary** gave a quadratic
harmonic-measure cost for the inner radius. On the unslit
half-plane that cost would only be linear.
## 5. Exponentially accurate real data

Let \(B(w)=K A(w)^\nu e^{-\sigma A(w)}\) with the branch real
on the positive ray. The comparison function B is nonzero
and holomorphic by (6). Set
\[
             x=\gamma V,\qquad w_0=1+i x .
\]
Choose \(\gamma\) so small that for \(x/2\le y\le2x\)
\[
                   |B(iy)|,\ |B(w_0)|\ge T^{\nu/2}                          \tag{9}
\]
for all large T, by (6). Choose a fixed positive integer k
with \(k\nu/2>4\), and put
\[
                    u=\log|1-(f/B)^k|.
\]
The use of a power avoids any lower bound on the positive
exponent \(\nu\). By (9) and \(|f|\le M\), we have
\(u(w_0)\ge-C T^{-3}\) and upper limits \(u(iy)\le C T^{-3}\)
on the indicated imaginary interval. An identically vanishing
discrepancy is already excluded by (9).

On the whole positive real interval (3) gives \(u\le C\).
On \(x/2\le r\le2x\), (4) gives
\(u(r)\le-c V^\delta\) for large T, by factoring the kth
power difference. On the rest of the positive imaginary edge
use \(u(iy)\le C(1+y/T)\), by (6). The two arc bounds are
\(C(1+R)\) and \(C(1+S)\).

We detail the attenuation at \(w_0\), since an additive
constant error there would cost the conclusion. The Poisson
kernel for the upper quadrant follows by \(w\mapsto w^2\).
With \(z_0=w_0^2=1-x^2+2ix\), the densities on the positive
real and imaginary rays, respectively, are
\[
          P_\pm(y)=\frac{2y\,\Im z_0}{\pi|\pm y^2-z_0|^2}
                        \qquad (y>0).
\]
The real ray has mass \(O(1/x)\) and its segment \([x/2,2x]\)
has mass at least \(c/x\), by rescaling \(y=xv\).
Off that segment the imaginary-ray kernel is at most
\(C x y/(x^2+y^2)^2\). Thus its integral there against
\(1+y/T\) is \(O(1/x+1/T)\).

Use the quadrant Poisson extensions of these boundary upper
bounds, including the negative real term on the window.
The real-ray bound outside can be extended by a positive
constant, and the imaginary one by \(C(1+y/T)\) beyond the
annulus. At the arcs the negative contribution in this
comparison is at worst \(C V^\delta\) times the harmonic
measure of the positive window. At the inner arc this is
\(O(V^\delta R^2/x^2)=O(R)\) by the same kernel estimate,
since \(R\le x/4,\ \delta<1\). At the outer arc the crude
bound \(O(V^\delta)=O(S)\) suffices. Thus adding
\(C R H_R+C S H^S\) is sufficient for comparison. Possible
jumps in the boundary majorants at the ends of the windows
are harmless by the same point-barrier argument as in §3.
At \(w_0\) there is a further factor
\(\sin(2\theta)=O(1/x)\) in (7). We obtain
\[
    -C T^{-3}\ \le\ u(w_0)\ \le\
       -c V^\delta/x+
             C(T^{-3}+1/x+1/T+R^3/x^3+x/S).
\]
All the positive terms except \(C R^3/x^3\) are
\(o(V^\delta/x)\). This proves \(R^3\gtrsim V^{2+\delta}\)
and finishes (5).

## 6. Consequences and limits of scope

The restriction is compatible with the usual Schwarz propagation
at a **one-loop** cap, and distinct from the extra width needed
to force a small probability with no further input at a
**two-loop** cap. Here the obstruction comes from an attempted
upper bound in the complex plane and an assumed real prefactor
at intermediate physical areas. No weak-to-strong transport
is used. A pure exponential with no growing prefactor passes
the elementary imaginary-axis test, as
\(\exp(-\sigma A)\) has modulus at most one throughout (2).
A tension alone also does not fix the relative errors in (4).
In particular this calculation leaves open both the Wilson
critical strip through a fixed real crossover and the anchor.

Run **check_prefactor_cap.py** with NumPy, SciPy and mpmath.
It tests the two arc kernels, the Poisson costs near the edge,
the circle loss, the coefficient of (1), and the cap exponents.
For the perimeter test at the original cap, comparing
\(T^{2\alpha}\) and \((T\log T)^{5/6}\) with unit constants,
the larger crossing is at \(\log T\simeq544.4864\).
The asymptotic sign is reversed over a very long earlier
range. These are numerical checks of analytic inequalities,
without sampling the Wilson measure.
