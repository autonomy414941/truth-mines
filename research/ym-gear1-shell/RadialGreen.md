# The square-root test XXIX. A radial Green estimate through .605 and fifteen percent at .3195 without chiral balance

This improves the scalar implication of III and the no-imbalance row of XXVIII. The main gain is to keep the continuous Green energy and the lattice correction in the **same** variational problem. A near extremizer of the continuous inequality cannot also maximize the local correction. We prove a quantitative version using a one-variable auxiliary function and an integer certificate. No assumption on charge, chirality, stationarity or a subsolution is used.

## 1. Result

For nonnegative f on the full unit lattice in four dimensions put
\[
 R=\sum_x f_x^4,\quad E=\sum_{\{x,y\}}(f_y-f_x)^2,\quad
 c=4/\sqrt6,\quad L=\sqrt6\,m .
\]
Count nearest-neighbor edges once. Assume
\[
 0<R,\qquad R+\tfrac1{24}\sum f^8\le24\pi^2/11,\qquad \sup f^2\le L.
\]
Then \(E/(cR)>j\) for all the following pairs. In particular \({\cal L} f\le c f^3\) with the positive lattice Laplacian is impossible through \(m=.605\) under these hypotheses, by the cutoff argument of I §1.

| m | j | m | j |
|---:|---:|---:|---:|
| .0685 | 1.306 | .33 | 1.144 |
| .10 | 1.285 | .39217 | 1.109 |
| .15 | 1.252 | .4 | 1.105 |
| .20 | 1.221 | .45 | 1.078 |
| .25 | 1.190 | .5 | 1.052 |
| .28 | 1.173 | .55 | 1.027 |
| .315397 | 1.152 | .6 | 1.002 |
| .3195 | 1.150 | .605 | 1 |

For the actual Wilson site or cube RMS u of sine curvature set \(f=\sqrt u\). The hypotheses follow from the action bound \(S_{\rm def}\le12\pi^2/11\), nonzero sine norm and peak sine at most m, by Jensen as in XXVI. Thus for instance the necessary lower bound XXVIII (5) holds with right side
\[
             \tfrac8{\sqrt6}(1.150 R-{\cal J})
\]
at .3195 **without** any imbalance assumption, retaining the signed triangle certificate. This uses \({\cal A}\ge2E(f)\). One can also add \(\tfrac32\sum_{\{x,y\}}\sqrt{u_xu_y}|\ell_x-\ell_y|^2\) to that right side since this is the precise excess in \({\cal A}\). An upper bound on the nonlinear and derivative errors is still required to derive a gap.

## 2. A volume parametrization of the Green form

Write J for piecewise-constant extension on unit cells. By III and energy duality with \(g=f^3\),
\[
     \frac{cR}{E}\le
     \frac cR\left(\langle Jg,(-\Delta)^{-1}Jg\rangle+\tfrac16\sum f^6\right). \tag{1}
\]
Here and below one can start with finite support. For general finite E, cut off with functions between zero and one as in III, losing no upper bound and converging in gradient by the fourth-power tail. Infinite E is immediate.

Apply the Riesz rearrangement inequality to the positive kernel \(1/(4\pi^2|x|^2)\) and use the decreasing volume profile F of Jf. A shell of radius r has enclosed volume \(v=\pi^2r^4/2\). By the spherical mean formula for the Newton kernel, the two-shell average is \(1/(4\pi\sqrt2)\) times the inverse square root of the larger enclosed volume. Integrate the two ordered halves. Introduce
\[
 p=R^{-1}\int_0^v F^4\,dv,\quad z(p)=F(v)^2/L,\quad
 A(p)=\int_0^p z^{-1/2},\quad H(p)=\int_0^p z^{-2}.
\]
On the positive profile \(0<p<1,\ 0<z\le1\). Then \(v=R H/L^2,\ \int_0^v F^3= R A/\sqrt L\), so
\[
 \langle Jg,(-\Delta)^{-1}Jg\rangle
        \le\frac{R^{3/2}}{2\pi\sqrt2}\,I,\qquad
 I=\int_0^1\frac{A A'}{\sqrt H}\,dp,\qquad
 \sum f^6=L R\int_0^1 z\,dp .
\]
The sharp continuous Sobolev inequality in dual form gives \(I\le\sqrt3/2\), applied to this very radial rearrangement. Let \(\rho=m^2/4,\ k=2m/3,\ s_0=\sqrt{6/11}\). Since \(\sum f^8=L^2R\int z^2\), (1) now implies
\[
  \frac{cR}E\ \le\ B+\int_0^1
         \left(a\,\frac{A A'}{\sqrt H}+kz-Bz^2\right)\,dp,                      \tag{2}
\]
where \(a=\sqrt{(8/11)/(1+\rho)}\) and one may use any \(B\ge s_0\rho/2\). Indeed replace the continuous coefficient
\(\sqrt{8/11}/\sqrt{1+\rho\int z^2}\) by a plus the derivative bound times \(1-\int z^2\), using the continuous upper on I only on this latter error. We round B **up** at resolution \(10^{-9}\).

## 3. One state variable

Put
\[
       w=(A^4/H)^{1/3},\qquad r=A'w/A,\qquad \phi(r)=(4r-r^4)/3 .
\]
Hölder gives \(0<w\le p\), and \(r\ge1\) because \(A'\) is increasing and \(H=\int (A')^4\le(A')^3 A\) a.e. Exactly
\[
       w'=\phi(r),\qquad A A'/\sqrt H=r\sqrt w,\qquad
       z=(w/(Ar))^2\le (w/p)^2/r^2 .
\]
The last inequality uses \(A\ge p\). Let \(t=\sqrt{w/p}\in[0,1],\ x=1/r\in(0,1]\). For \(k\ge3B\) monotonicity and \(1-y^3\le3(1-y)\) on \(0\le y\le1\) give
\[
          kz-Bz^2\le t^2(k x^2-B x^4).
\]
Thus a single continuous, piecewise linear \(b(p)\ge0\) gives a certificate by adding \((bw)'\) to the integrand in (2). The integrated addition is nonnegative since \(w(0)=0\). It suffices to upper bound the integral of the suprema over the fixed unit square (excluding \(x=0\)) of
\[
    a\sqrt p\,t/x+b(p)(4/x-1/x^4)/3+
                             (p b'(p)+k x^2-Bx^4)t^2 .                        \tag{3}
\]
This step removes the profile from the certification problem while keeping the differential constraint in the calculation. At finite support all integrations can also be taken piecewise on the finitely many positive step intervals.

## 4. Checking the auxiliary function

The data below are b at \(p_j=j(2n-j)/n^2,\ 0\le j\le n=64\), in millionths. Each interval is divided in half. On such a half with midpoint h, replace \(\sqrt p\) by \((h+p)/(2\sqrt h)\). For fixed x,t the resulting expression is affine in p. Hence endpoint upper bounds integrate by the trapezoid rule, even at the first interval. The slope uses the appropriate side at each breakpoint.

At an endpoint, scale coefficients by \(10^9\), taking b and B exactly on this scale and rounding the other three coefficients upward. To verify an upper bound U on this scale, multiply (3) by \(x^4\) and compare to \(U x^4\). Use the degree-eight Bernstein basis in x. For each coefficient the left side is \(C+A t+D t^2\), with \(A\ge0\). Its maximum in t is at 1 or, if \(A+2D<0\), at the interior vertex (including 0 when A vanishes). This needs only rational arithmetic. A zero coefficient on the right requires a nonpositive left maximum. If a proposed bound fails we bisect in x by de Casteljau, keeping a common integer scale. The running bound only increases. Every terminal interval independently satisfies the coefficient comparison with the final bound. The tolerance in the search is **added** to the reported upper bound, and a subdivision limit aborts on failure.

The verifier uses the standard library, including when run under python -O. For .3195 the upper on (2) is \(7121754934333/8192000000000\). For .605 it is \(3275726735103/3276800000000\). No optimizer or quadrature convention beyond these verified upper estimates is needed. The auxiliary values were found by a sampled linear program, then changed near the endpoints. The sample grid has no role in the proof.
