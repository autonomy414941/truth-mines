# The square-root test XXXIX. Angular Fourier loss pays the sharp cube profile through .3195

This connects the sharp force and reflected price of XXXVII and XXXVIII to the scalar Green argument. We keep a nonconstant correction to the sharp \(1/6\) comparison. A function whose Fourier mass is concentrated very close to the coordinate axes cannot incur the full peak penalty. The arithmetic uses integers and rationals. We give an exact criterion for the remaining integrated estimate, also allowing unequal facets.

## 1. Scalar statement

Use \(c_*=4/\sqrt6,\ m=.3195,\ L=\sqrt6 m\), and put
\[
 p(t)=\sqrt{(1-\sqrt{1-t^2})/2},\qquad
 \gamma(t)=p(t)/(1-p(t)),\qquad
 A(t)=2\gamma(t)/t,\quad A(0)=1 .
\]
On the unit lattice in four dimensions take a nonnegative scalar u with
\[
     0<R=\sum u^2,\qquad R+\sum u^4/24\le24\pi^2/11,\qquad \sup u\le L.
\]
Use \(f=\sqrt u\), the usual nearest-neighbor energy E counting edges once, and the probability \(\mu=u^2/R\). Then
\[
 \boxed{\quad
 \frac{E(f)}{c_*R}
   >1+.01645+.15975\,\mathbf E_\mu z+.049354\,\mathbf E_\mu z^2
   \ \ge\ .01645+\mathbf E_\mu A(u/\sqrt6),\qquad z=u/L .
 \quad}                                                                       \tag{1}
\]
Indeed \(p(t)\) has nonnegative power series coefficients, by iteration of \(p=(t/2)/\sqrt{1-p^2}\) from zero on this interval. The iterates increase to the smaller root and their coefficients increase, so the series statement at the endpoint follows by monotone convergence. The same argument gives nonnegative coefficients for A with first two terms \(1+t/2\). Bound all higher powers of z by \(z^2\) and use \(A(m)<1.209104\).

## 2. A directional gain in the Green comparison

Write J for extension by constants on unit cells, \(G=(-\Delta_{\mathbb R^4})^{-1}\), and \({\cal G}\) for the lattice inverse. Use normalized torus measure. At frequency \(\theta\) put
\[
 l_i=2-2\cos\theta_i,\quad l=\sum l_i,\quad Z=\sum_{i<j}l_i l_j,\quad
 a_i=1-l_i/6,\quad b_i=1-l_i/4+l_i^2/120,\quad
 H=\sum_i l_i a_i\prod_{j\ne i} b_j .
\]
For \(g\in\ell^{4/3}\) we have
\[
 \langle g,{\cal G} g\rangle
 \le\langle Jg,G Jg\rangle+\tfrac16\int(1-W)|\widehat g|^2,\qquad
                  W=(1+l/30) Z/l^2 .                                         \tag{2}
\]
The tensor quadratic spline trial of III §1 with optimized Fourier multiplier gives a lower bound on the continuous form with symbol \((\prod a_i)^2/H\). First cut off the origin, then take the limit. Thus it suffices to prove
\[
        [30(l^2-6l-Z)-lZ]H+180l^2\prod a_i^2\ge0 .
\]
After \(l_i=4x_i\) this has degree at most four in each variable. The verifier uses the unnormalized tensor Bernstein basis on the unit cube. Of 625 coefficients 63 vanish and all others are strictly positive. The inequality does not remove the axial sharpness in III.

The following norm estimate accounts for concentration on the axes,
\[
 T=4/25,\qquad \|(T-W)_+\|_2<.010126 .
\]
Indeed let \(l_1\) be largest and \(y=\sum_{j>1}l_j/l_1\). Since \(Z/l^2=(1-\sum(l_i/l)^2)/2\), on \(W<T\) the largest fraction exceeds \(1-2T\). Hence \(y<1\) and \(y/(1+y)^2\le Z/l^2<T\) implies \(y<1/4\). Put \(z_i=|\sin(\theta_i/2)|\), with density \(2/(\pi\sqrt{1-z_i^2})\), and \(z_1=r\). For the other three variables the Jacobian correction \(\prod_{i>1}(1-z_i^2)^{-1/2}\) is at most \((1-y)^{-1/2}\). Use the positive octant, radius \(r\sqrt y\), and four choices of largest index. On this cone
\[
 T-W\le\frac{X-r^2 Y}{(1+y)^2},
 \qquad X=T(1+y)^2-y,\quad Y=2y(1+y)/15 .
\]
Replace the squared positive part by the full square on the right. The \(r^3,r^5,r^7\) moments are respectively \(4/(3\pi),16/(15\pi),32/(35\pi)\). Thus the squared norm is at most
\[
   \frac8{\pi^3}\int_0^{1/4}
       \frac{\sqrt y}{\sqrt{1-y}(1+y)^4}
       \left(\tfrac43X^2-\tfrac{32}{15}XY+\tfrac{32}{35}Y^2\right)\,dy .
\]
The code bounds \(1/\sqrt{1-y}\) by \(1+5y/8\) using convexity and both endpoints, and \((1+y)^{-4}\) by its Taylor polynomial through degree 14 using the sign of the remainder. The parenthesis is nonnegative by the moment formula. Only elementary bounds \(3.14159<\pi<3.14160\) are needed.

Hausdorff–Young gives \(\|\widehat g\|_4\le\|g\|_{4/3}\). With \(g=f^3\), \(\|g\|_{4/3}^2=R^{3/2}\). Therefore (2) and the energy duality of III yield
\[
 \frac{c_*R}{E(f)}
   \le \frac{c_*}{R}\langle Jg,G Jg\rangle+
           \frac{2m}{3}(1-T)\mathbf E_\mu z+.01280 .                         \tag{3}
\]
The last number bounds \(c_*\sqrt R\|(T-W)_+\|_2/6\). The estimates apply first to finite supports and then by approximation in \(\ell^{4/3}\). For the energy pairing use the cutoffs of III if f is not in \(\ell^2\). Infinite E is immediate.

## 3. Repricing the radial inequality

Use the common-profile bound of XXIX §§2–4. Here are all changes for reproduction. Set
\[
 j=59/50,\quad a=.15975,\quad b=.049354,\quad \rho=m^2/4,\quad B=.009423908 .
\]
Take (3) and add \(\mathbf E_\mu(az+bz^2)/j^2\). The radial integrand after allowing \(B(1-z^2)\) as in XXIX is now priced by
\[
     k z+q z^2,\quad
     k=\tfrac{2m}{3}(1-T)+a/j^2,\qquad q=b/j^2-B .
\]
Both coefficients are positive. Thus in XXIX's variables \(x=1/r,\ t=\sqrt{w/p}\) use \(z\le t^4x^2\) to bound this by \(t^2(k x^2+q x^4)\). The volume parameter p in that argument is distinct from the half-chord function. The same piecewise linear auxiliary function as in XXIX's .45 row works. The exact upper bounds on k and q in billionths are 293649963 and 26021367. Use two subintervals at each step and Bernstein tolerance 12000 in billionths. The proof compares every Bernstein coefficient, including those over the interval ending at \(x=0\). The resulting estimate is
\[
    \frac{c_* R}{E(f)}+\frac{\mathbf E_\mu(az+bz^2)}{j^2}
             \le D=\frac{15809113184577}{16384000000000}.
\]
By the reciprocal tangent \(1/y\ge 2j-j^2 y\) and
\(2j-1-j^2 D=674077004487463/40960000000000000>.01645\) this proves (1).

## 4. Application to the actual facets

Use four-cube \(u_C\) as in IV, with finite action \(S_{\rm def}\le12\pi^2/11\), nonnegative real parts, sine peak at most m and \(R>0\). These imply the scalar hypotheses by XXVI. If every facet in C is at the uniform value \(v_\Gamma=u_C^2/2,\ d_\Gamma=0\), one can use \(p(u_C/\sqrt6)\) in XXXVIII there. The upper price from its (5) at C before weighting is then exactly \(16\gamma(u_C/\sqrt6)u_C^2\). After reciprocal weighting this is \(2c_* A(u_C/\sqrt6)u_C^2\).

Here is a version requiring **no** equalities between the facets. At each three-cube choose
\[
 t_\Gamma=s_\Gamma(1+d_\Gamma/(2v_\Gamma)),\qquad
 p_\Gamma=p(t_\Gamma)
\]
with zero at \(v_\Gamma=0\). This uses XXXVII (7). Write \(\mathscr B_C=\frac12\sum_{\Gamma\subset C}8\gamma(t_\Gamma)v_\Gamma\). On nonzero C set
\[
 \omega_C=\min\left\{1,\frac{16\gamma(u_C/\sqrt6)u_C^2}{\mathscr B_C}\right\}
\]
and set it to one at zero. Then \(.40<\omega_C\le1\). Indeed \(v_\Gamma\le 2u_C^2,\ \sum_\Gamma v_\Gamma=4u_C^2\) and \(d_\Gamma/(2v_\Gamma)<.027\) at nonzero v by XXXVII. Consequently \(t_\Gamma\le2(1.027)u_C/\sqrt6\), and use \(1\le A\le1.209104\) and \(2(1.027)(1.209104)<2.5\).

Take \(\eta_C=\omega_C/(u_C+\epsilon)\), \(\epsilon>0\). Applying (1) gives
\[
    2E(\sqrt u)-\sum_C\eta_C\mathscr B_C>2c_*(.01645)R .
\]
Thus a stationary field on the full lattice in this range would have to satisfy, for every \(\epsilon>0\),
\[
 \begin{split}
 2E(\sqrt u)-{\cal L}_\eta
 &-\int\eta|P_0(J+3 A_{\rm jet}/(2\eta))|^2
 -\tfrac13\int\eta|WJ|^2-3\int P_0 A_{\rm jet}\cdot Z\\
 &-\sum_C\eta_C(\lambda^2{\cal N}(e))_C > 2c_*(.01645)R ,                      \tag{4}
 \end{split}
\]
in the notation of XXXVIII (5), using \(A_{\rm jet}\) for its weight jet to distinguish it from the scalar function here. The left side is a **combined** quantity. A conflicting upper bound in the limit still needs a proof. Changing the weights affects the derivative terms. We have not passed unmodified reciprocal-weight estimates to the displayed choice. Equivalently, to keep the original \(1/(u_C+\epsilon)\) add
\(\sum_C(\mathscr B_C-16\gamma(u_C/\sqrt6)u_C^2)_+/(u_C+\epsilon)\) to the left side of (4), with the original weights in all its other terms.

Run sphericalcost.py with radialgreen.py from XXIX, standard Python.
