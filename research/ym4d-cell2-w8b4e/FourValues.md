# A four-trace Fisher count in a moving window on the Wilson lattice

30 December 2026, w-8b4e. Paper theorem for review. This gives a
real-accuracy versus Fisher-count inequality. The estimate requires
**no analytic strip hypothesis on any of the four traces**.
The real input needed to force a large count is a separate open
question. We count distinct points, with no factor for a high
multiplicity.

## 1. Application to the homogeneous periodic cube

Use \(T=\log L,\ n=L^2,\ c=11/(3\pi^2),\
\alpha=51/121,\ p=2\alpha,\ h_*=\pi c/4\) as in
[PrefactorCap](PrefactorCap.md). Write
\[
 \begin{split}
 X&=c(T+\alpha\log T),\qquad w=e^{2(X-z)/c},\\
 A(w)&=w\left(1+(\alpha\log T-\tfrac12\operatorname{Log}w)/T\right)^p
                  = n e^{-2z/c}(z/c)^p .
 \end{split}
\]
Here z multiplies the real quaternion trace. For a moving
\(x\to\infty,\ x\le\gamma T\log T\) use the open window
\[
      \mathcal W=\{|\Im z|<h_*,\
             |\Re z-X+\tfrac c2\log x|<\tfrac c2\log2\}.
\]
Let m count the distinct points of \(\mathcal W\) where the
orders of the following functions are **not all equal**:
\[
                    Z^+,\quad Z^-,\quad
       Z_e=(Z^++Z^-)/2,\quad Z_o=(Z^+-Z^-)/2 .
\]
Positive and negative refer to the ordinary cube and a single
temporal center twist. The other two are the even and odd
projections in that bit. Equivalently, after meromorphic
cancellation, m counts the preimages of
\(\{\infty,1/2,1,0\}\) of \(q=Z_o/Z^+\). Indeed all four
functions are constant linear combinations of \(Z^+,Z_o\),
and after removing the common order, at most one can vanish.
All claims use this q, not a center projection of the whole
ordinary heat.

Fix \(K,\sigma,\nu>0\). There are constants
\(\gamma>0,C_*,c_*>0\), independent of size, for which the
following holds for all sufficiently large x and L:
\[
\begin{gathered}
  C_* (\log x)^2\le U\le x,\qquad
  \sup_{x/2<t<2x}
     \left|\frac{q(X-\tfrac c2\log t)}
           {K A(t)^\nu e^{-\sigma A(t)}}-1\right|\le e^{-U}\\
             \Longrightarrow \qquad
                  \boxed{\,m\ge c_* U\,}.                                   \tag{1}
\end{gathered}
\]
Equivalently if \(m<c_* x\), for sufficiently large x the
supremum in (1) is bounded **below** by
\(\exp[-C((\log x)^2+m)]\): take a test U above \(m/c_*\)
and above the lower threshold, capped at x. This is an
unconditional disjunction for the Wilson lattice. There is
no claim that either branch is known to hold separately.

At \(x=\gamma T\log T\) the window eventually lies to the
left of **every** fixed one-loop endpoint \(c\log L-C_1\),
since \(p<1\). With perimeter relative accuracy
\(O(e^{-\mu\sqrt x})\) on the real interval the count is
\(\Omega(\sqrt x)\). If \(Z^+,Z^-,Z_e\) are all zero-free
there, that many distinct zeros must then occur in the **odd**
projection. Thus including it in a proposed simultaneous
zero-free test is a real restriction, even when the ordinary,
twisted and even traces by themselves could pass. See
[PrefactorGate](PrefactorGate.md). More generally the count
of (1) is sharp in order U for the meromorphic comparison
problem below, including examples bounded with the first three
values omitted.

## 2. A local meromorphic formulation

Set \(a=\log 2,\ H=\pi/2\), and write \(s=u+i v\) in
\[
                  \mathcal D=\{|u|<a,\ |v|<H\}.
\]
Take \(w=xe^s\) and denote the meromorphic reading by f, the
nonzero holomorphic model by B. For (1) these are
\(q(X-\tfrac c2\operatorname{Log}w)\) and
\(K A(w)^\nu e^{-\sigma A(w)}\). The proof uses only these
conditions on B, with fixed positive constants, using primes
for derivatives in s:

* On the real interval B is positive,
  \(e^{-C x}\le B\le e^{-c_0 x}\) and
  \(-C x\le B'/B\le-c_0 x\).
* On \(\mathcal D,\ c_0 x\le |B'/B|\le C x\) and
  \(|\log|B||\le C x\).
* In the upper half of \(\mathcal D\) set \(y=H-v\).
  There
  \[
        \log|B|\le C\log x-c_0 xy,\qquad
           \log|B|\ge c_0\log x\quad\text{at }y=1/x .                        \tag{2}
  \]

These hold for the stated A. Indeed \(A'/A=1+O(1/T)\) in
these coordinates, \(|A|\asymp x\), and
\(\Re A\asymp x(\cos v+1/T)\) by PrefactorCap (6).
At \(y=1/x\) the cost is at most \(C(1+x/T)\), which leaves
at least \((\nu/2)\log x\) in (2) for small enough \(\gamma\).
Here if \(x>T\) use \(\log x\ge\log T\).

Suppose f is meromorphic on \(\mathcal D\), real on the real
interval, with \(|f/B-1|\le e^{-U}\) there. We prove (1) with
\(E=f^{-1}(\{0,1/2,1,\infty\})\) in \(\mathcal D,\ m=|E|\).
The assumptions force f nonconstant for large x. Assume
\(m\le\epsilon U,\ 0<\epsilon\le1\). We will obtain a contradiction
for sufficiently small fixed \(\epsilon\). In particular we can
assume m finite. We use the product with **one** factor per
point,
\[
             \Pi(s)=\prod_{z_j\in E}
                 \frac{s-z_j}{s-\bar z_j-2 i H}.                             \tag{3}
\]
Every factor has modulus at most one below the upper boundary.
For clarity these \(z_j\) are s-coordinates.

## 3. Logarithmic derivatives with a polynomial budget

We first prove a bound for
\[
                       G=\Pi\,(f'/f-B'/B).
\]
This is holomorphic. For \(|u|\le 3a/4,\ |v|\le H-x^{-2}\)
we claim
\[
       |G|\le x^C,\qquad
       |f'/f|\le x^C\quad \text{if }\operatorname{dist}(s,E)\ge x^{-7}.       \tag{4}
\]
The power C is fixed. A direct bound from the possible Wilson
volumes would have exponential size in T and need not suffice.
We give the needed area estimate, including the treatment of
multiplicities.

We use two target metrics. For the targets \(0,1,\infty\)
put
\[
       J_b(f)=
        \frac{|f'|(1+|f|^2)^{3b/2-1}}{|f|^b|1-f|^b},
                              \qquad b=2/3\ \text{or}\ 3/4 .
\]
Here b is only a metric parameter. On a disk of radius d
omitting those targets, \(J_b\le C/d\) at the center.
Indeed rescale, then use Montel for the three omitted values
as in ThreeValues §2. If a limit avoids the targets at zero,
use Cauchy locally. Near a limit of zero take the bounded
holomorphic cube or fourth root of f on a smaller disk and
bound its derivative. Near one use \(1-f\). At infinity
inversion leaves the metric unchanged. This proves the
uniform bound by contradiction. The same argument works
for the metric
\[
                J_*(f)=
           \frac{|f'|}{|f-1/2|^{2/3}|f-1|^{2/3}}                            \tag{5}
\]
with targets \(1/2,1,\infty\), by an affine change.

Choose a real \(s_0\) with \(|s_0|\le a/4\), distance at least
\(c/(m+1+x)\) from all points of E and
\(|f'(s_0)|\ge e^{-C x}\). Indeed some subinterval of length
\(c/(m+1+x)\) there is at least that far from all real projections
of E, by removing small buffered intervals or using a largest gap.
Along this interval B decreases by a factor bounded away from
one since \(m\le x\). Use the real estimate and the mean
value theorem on f. In particular \(f(s_0)\) lies between
\(e^{-Cx}\) and \(e^{-c x}\).

Map the unit disk conformally onto \(\mathcal D\), sending
zero to \(s_0\), and denote the disk argument by t.
On the central closed subrectangle \(|u|\le 3a/4,\ |v|\le H\),
the inverse map has uniformly bounded nonzero derivative and
\(1-|t|\ge c(H-|v|)\). These follow by boundary correspondence
and Schwarz reflection on the open straight edges, with
compactness away from corners. Uniformity in \(s_0\) follows
by disk automorphisms from a compact range. In disk coordinates
let P be the ordinary disk Blaschke product for the preimages
of E, again with distinct factors. Use derivatives now in t.
We have
\[
              |P| J_{3/4}(f)\le C/(1-|t|).
\]
Indeed use the disk to the nearer of the boundary or E.
In the latter case the nearest Blaschke factor is at most
\(\operatorname{dist}(t,E_{\rm disk})/(1-|t|)\).

For the ordinary Euclidean Laplacian, in distributions,
\[
         \Delta\log(|P|J_{3/4}(f))\ge\tfrac12 (f^\#)^2,\qquad
                      f^\#=|f'|/(1+|f|^2).
\]
Away from zeros and poles the smooth curvature term follows
by differentiating \(\tfrac18\log(1+|f|^2)\).
At a marked value \(0,1,\infty\) of degree k the power in
\(J_{3/4}\) is \(k/4-1\), so one factor of P suffices. Other
critical points or added factors have nonnegative orders.
At zero the logarithm on the left is at least
\(-C(x+m\log(2+x))\), by the base choice and the comparable
disk distances near that compact base. Thus Poisson–Jensen gives
for \(r<1\)
\[
       \mathcal T_r:=\frac1\pi
       \int_{|t|<r}\log(r/|t|)(f^\#)^2\,d^2t
                 \le C\big(x+m\log(2+x)+\log(2/(1-r))\big).                 \tag{6}
\]
Using \(\Delta\log\sqrt{1+|f|^2}=2(f^\#)^2\) off poles with
point masses \(-2\pi k\) at degree-k poles, the circle mean
of \(\log\sqrt{1+|f|^2}\) **plus** the sum of
\(k\log(r/|t_j|)\) over poles in the disk equals
\(\mathcal T_r+\log\sqrt{1+|f(0)|^2}\).
Use this also for \(1/f\), with the same spherical derivative.

Take \(\rho=c' x^{-2}\) small enough that the region in (4)
lies in \(|t|\le1-4\rho\). Choose \(1-3\rho<r<1-2\rho\)
with no zeros or poles on the circle. The mean of
\(|\log|f||\) there is polynomial in x by (6).
The total multiplicity of all zeros and poles inside r
is also polynomial by applying (6) at \(1-\rho\).
Remove their radius-r Blaschke factors with multiplicity.
The remaining nonvanishing function has the same boundary
log modulus. The gradient of its harmonic log modulus in
\(|t|\le1-4\rho\) is bounded by a polynomial by the derivative
of the Poisson formula. This bounds its logarithmic derivative.
Each removed term in that derivative costs at most
\(1/|t-t_j|+1/\rho\). Near a preimage the corresponding
factor of (3) cancels the singularity, since its denominator
has length at least \(x^{-2}\) in the region and the forward
map to s has derivative \(O(1/\rho)\) in \(|t|\le r\) by
Cauchy. Away from E as in (4) the unmultiplied cost is
polynomial too, by the same derivative bound. Returning
to s proves (4).
## 4. Paths from the real axis

On the base \(|u|\le a/2,\ v=0\), except within \(x^{-6}\)
of a real projection of E, one has
\[
                              |G|\le e^{-U/3}.                               \tag{7}
\]
Indeed the real log of \(f/B\) is \(O(e^{-U})\) there.
The derivative of its logarithmic derivative is polynomial
in x locally by (4) and Cauchy on disks of radius \(x^{-7}\).
Use a real difference quotient over \(e^{-U/2}\), with its
Taylor error. The lower bound on U absorbs all these polynomial
losses. On the rest of this base we retain the polynomial
bound from (4). An identically zero G in the argument below
just gives exact equality of the logarithmic derivatives
off E.

Consider the rectangle \(|u|<a/2,\ 0<v<H-x^{-2}\).
Compare \(\log |G|\) to its polynomial logarithmic budget
minus \(U/3\) times the harmonic measure of the good part of
the base. Throughout \(|u|\le a/3,\ 0\le v\le H-\eta\) for
\(\eta\ge 2/x\) the harmonic measure of the entire base
is at least \(c y\). This follows by using
\[
       \cos(\pi u/a)
       \frac{\sinh(\pi(H-x^{-2}-v)/a)}
            {\sinh(\pi(H-x^{-2})/a)}
\]
as a minorant. If u is at least \(x^{-2}\) from the real
projections of E, the bad part has harmonic measure at most
\(C m x^{-4}\), using the upper half-plane Poisson kernel
on the intervals of length \(2x^{-6}\). The maximum of the
kernel over heights at horizontal distance d is \(1/(2\pi d)\).
Thus on these verticals
\[
                        \log |G|\le C\log x-c_1 U y .                        \tag{8}
\]

The loss in undoing (3) can be controlled simultaneously
at all heights. For one point with horizontal distance d
and depth \(b_j=H-\Im z_j>0\), the log loss is
\[
             \tfrac12\log\left(1+\frac{4y b_j}{d^2+(y-b_j)^2}\right).
\]
Divided by y, its supremum is at most
\[
       \begin{cases}
       b_j^{-1}\big(8+2\log(1+3 b_j/d)\big)&d\le b_j,\\
       2 b_j/d^2 &d>b_j .
       \end{cases}                                                         \tag{9}
\]
For the first case split at \(y=b_j/2,2 b_j\). For the middle
range use the logarithm directly, and outside use
\(\log(1+u)\le u\). The displayed majorant integrates in u
to less than 30, independent of the depth, using both sides
of the abscissa. By summing and Markov, a set of u in
\([-a/3,a/3]\), with complement of length at most \(a/100\),
obeys
\[
                  -\log|\Pi|\le C_2 m y
\]
for all heights and also avoids all the \(x^{-2}\)
projection intervals. For \(m=0\) take the whole interval.
Here \(C_2\) is fixed sufficiently large.

Call these verticals good. Fix
\[
                        \eta=A_0\,(\log x)/U                                \tag{10}
\]
with a sufficiently large fixed \(A_0\). By choosing \(C_*\)
large we can ensure \(\eta\le c_2/\log x\) for as small a
fixed \(c_2>0\) as needed below. For
\(\epsilon C_2<c_1/2\), (8) gives everywhere on good
verticals for \(\eta\le y\le H\)
\[
          |f'/f-B'/B|\le x^{-5},\qquad
               |f/B-1|\le C x^{-5}.                                         \tag{11}
\]
Increase \(A_0\) before choosing \(C_*\).
The second estimate follows by integration from the real
point on that line, which avoids zeros and poles. In this
region \(|B|\) is at most \(x^{-5}\) by (2), after increasing
\(A_0\) if needed, since \(x\eta\ge A_0\log x\).

## 5. A superharmonic comparison at the upper wall

Use \(J_*\) of (5). On the central rectangle
\(|u|\le a/3,\ 1/x\le y\le H\), the function
\[
                W=\log |B'|-\log\big(|\Pi|J_*(f)\big)
\]
is superharmonic. Indeed \((|\Pi|J_*)^3\) is the modulus
of the holomorphic function
\(\Pi^3(f')^3/((f-1/2)^2(f-1)^2)\) there. The order at
a marked target of degree k before inserting the factor
is \(k-3\), including poles. If this function vanished
identically f would be constant, already excluded.
Also \(B'\ne0\). We record bounds with constants independent
of \(\epsilon\le1\) once the smallness needed in (11) holds:
\[
 \begin{array}{rll}
       W&\ge -C x&\text{everywhere in the rectangle},\\
       W&\ge c_3\log x& y=1/x,\\
       W&\ge -C\log x& y=H,\\
       -C\le W&\le C+C_2 m y&\text{on good verticals for }y\ge\eta .
 \end{array}                                                               \tag{12}
\]
For the first two use \(|\Pi|J_*\le C x\), by the local
omitted-value bound at radius the smaller of \(1/(2x)\)
and the distance to E. In the latter case the nearest
factor of (3) is bounded by x times that distance. Use (2)
and \(|B'/B|\asymp x\) for the stated lower bounds.
On the real base \(|f|\le2B\) is small and
\(|\Pi f'|\le |f|(|G|+|B'/B|)\) by (4). This gives the third
line even on the short exceptional intervals of (7).
Finally on the indicated verticals (11) gives
\(|f'/B'|\asymp1\) and \(|f|\) small. Use (9) summed on
each such line. This proves the last line.

We show that \(W\ge-C'\log x\) in \(|u|\le a/8\) for
\(1/x\le y\le H\). This step prevents a small number of
uncontrolled regions next to the wall from giving an
order-x error throughout the interior. Put
\[
                           h=( - W-C\log x)_+
\]
with C large. It is subharmonic, bounded by \(C' x\),
zero at top and bottom, and zero on each good vertical
except for a segment of length at most \(\eta\) next to
the top. In each of \([-a/3,-a/6]\) and \([a/6,a/3]\)
take a list of good verticals at separations at least
\(4\eta\), ordered from outside in. We can take at least
\(c/\eta\) on each side by the length lower bound and a
maximal packing. Use the same number on both sides.

If \(h\le M\) between two successive left and right boundaries
of a given pair, then between the next inner pair
\(h\le M/4\). Indeed dominate by M times the two Poisson
extensions of those short side windows in the corresponding
vertical half-planes. Each is at most
\(\eta/(\pi\,4\eta)\) at distance at least \(4\eta\)
from the side, and the other boundaries have zero data.
This uses just the maximum principle in the rectangle.
Iterating and taking \(c_2\) of (10) small enough gives
\(h\le1\) on the stated central region.

Now compare W there using upper-wall data \(c_3\log x\)
and all other data bounded below by \(-C'\log x\).
For \(|u|\le a/16\) the harmonic measure of that wall at
\(y=\eta\) tends uniformly to one. For example the cost of
the bottom is at most \((\eta-1/x)/(H-1/x)\). The cost of
each side is bounded by the harmonic measure of the vertical
boundary in a quadrant with horizontal boundary at the top,
at most \(C\eta/a\) by the angular formula. Hence
\(W(u,\eta)\ge(c_3/2)\log x\) there, writing the arguments
as horizontal location and depth. There is at least one
good vertical in this interval. On it the last line of (12)
gives
\[
             (c_3/2)\log x\le C+C_2\epsilon A_0\log x .
\]
Choosing \(\epsilon\) small enough rules this out. This proves
(1) without losing a logarithm in the point count. The first
metric with parameter \(3/4\) provided an area estimate. The
second, at \(2/3\) and with different marked values, made a
superharmonic comparison possible.
## 6. A local model with only order U distinct points

Use the model B of §2 at the same \(x\le\gamma T\log T\).
Let \(N\) be an integer with \(N/(\log x)^2\to\infty,\ N=o(x)\).
For \(w=xe^s\) define
\[
 P_N(t)=\frac{\int_{-1}^t(1-v^2)^N\,dv}{\int_{-1}^1(1-v^2)^N\,dv},
       \qquad t=\frac{x^2}{8w^2},\qquad f=B P_N(t).
\]
This gives a bounded holomorphic example on \(\mathcal D\).
For real s, \(1/32\le t\le1/2\) and
\(1-P_N(t)=O(e^{-cN})\) by the integral and a lower
bound \(c/\sqrt N\) on its normalizer.
Near either angular wall of \(\mathcal D\),
\(P_N(t)=O(e^{-cN})\) as well: the points t there are
near \([-1/2,-1/32]\), where the integral from \(-1\)
is exponentially small. Integrate vertically to t using
\(|1-v^2|\le1-c\) throughout a sufficiently small fixed
neighborhood of that interval. Throughout the domain
\(|P_N|\le C e^{C N}\) by integration in \(|t|\le1/2\)
from zero. Away from those walls B decays as \(e^{-c x}\)
up to a fixed polynomial by (6) of PrefactorCap. Thus
\(\sup |f|\to0\), so the only possible special value is zero.

The polynomial has degree \(2N+1\) with a zero at \(-1\)
of multiplicity \(N+1\), outside the t range. The map to t
is one-to-one on this open angular region. There are at most
N distinct points of E. Equation (1) gives at least \(c N\)
of them since the real accuracy test holds with \(U=c' N\).
This demonstrates the order and shows the limitation of only
counting the ordinary, twisted and even traces. These are
local analytic examples with no assertion of Wilson realization.

**Checks.** Run **check_four_values.py** and
**check_local_gate.py** with NumPy, SciPy and mpmath.
The former tests metric orders and curvature, the area and
pole identities, the integrated vertical price, and propagation
past the short uncontrolled segments. It includes a family
with only one zero and one pole of arbitrarily high degree
for which the other two special values have many preimages.
The latter checks the polynomial integral against its
factorization and refines roots in the chart, for example
eight roots at \(N=120\). The root computation is diagnostic.
The asymptotic lower and upper counts follow from the arguments
above. No simulation is asserted to exhibit an actual Wilson
zero.
