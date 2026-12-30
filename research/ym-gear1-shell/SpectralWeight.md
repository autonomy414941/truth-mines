# The square-root test XLI. A form bound for every test function and a smooth positive weight on the full lattice

We prove a spectral version of XXXIX. The inverse of the amplitude is singular and has no useful ratio bound. Here the amplitude gives a scalar potential, and we construct a regular positive weight from the global equation. This choice avoids forcing the unknown solution to be the particular test function in the scalar estimate. The separate comparison to the Wilson kinetic term is still needed.

## 1. Form bound

Use the positive nearest-neighbor Laplacian \({\cal L}\) in four lattice dimensions, \(E(f)=\langle f,{\cal L}f\rangle\) counting edges once. Write
\[
 m=.3195,\quad L=\sqrt6 m,\quad c=4/\sqrt6,\quad
 p(t)=\sqrt{(1-\sqrt{1-t^2})/2},\qquad \gamma(t)=p(t)/(1-p(t)).
\]
Take any nonnegative scalar u on the full lattice satisfying
\[
   u\le L,\qquad \sum u^2(1+u^2/24)\le24\pi^2/11.
\]
These hypotheses hold for the site or four-cube RMS sine norms at sine cap m and Wilson defect at most \(12\pi^2/11\), by XXVI. For \(V=8\gamma(u/\sqrt6)\) we have
\[
 \boxed{\qquad \sum V |f|^2\le .998\, E(f)
                    \qquad(f\in\dot H^1(\mathbb Z^4)).\qquad}                   \tag{1}
\]
Here the space is the energy completion of compactly supported functions. In particular, f is independent of u. With \(u=u_C\), the isotropic four-cube target \(T_C\) in XL is \(2 V_C u_C^2\). There is no small chiral imbalance assumption. XXXIX gives a bigger margin at its specific test \(f=\sqrt u\).

## 2. Passing to a continuous potential

Put \(a=.998,\ d=.14,\ \epsilon=.01555,\ z=u/L,\ \rho=m^2/4\). Take finite support first. For g supported where V is positive, the Fourier comparison of XXXIX §§2–3, with unit-cell extension J, gives
\[
 \langle g,{\cal L}^{-1}g\rangle
 \le \langle Jg,(-\Delta)^{-1}Jg\rangle+d\sum |g|^2
                   +\frac{.010126}6\|g\|_{4/3}^2.
\]
Indeed \(d=(1-.16)/6\). Since \(\|g\|_{4/3}^2\le\|V\|_2\sum|g|^2/V\), the last term is bounded by \(\epsilon\sum |g|^2/V\), using \(V\le1.209104\,c u\) from XXXIX. Thus to prove the dual bound \(a\sum |g|^2/V\) it suffices by continuous energy duality to prove
\[
             \int \frac{JV}{a-\epsilon-d\,JV} |F|^2
                      \le \int |\nabla F|^2 \quad(F\in C_c^\infty(\mathbb R^4)).
                                                                                \tag{2}
\]
All denominators are positive below. Conversely the lattice dual bound gives (1) by testing against \(g=V f\) and energy Cauchy. Truncating u and taking limits gives (1) in general.

Use
\[
  g_0=a-\epsilon,\quad g_1=g_0 m/2+4md,\quad g_2=.01320\,g_0,\qquad
  P(z)=g_0-g_1 z-g_2 z^2,\quad k=c/P(1),\quad j(z)=P(1)/P(z).
\]
On each unit cell the potential in (2) is bounded above by \(k L z j(z)\). In fact
\[
 \frac{V}{cu}=\frac1{\sqrt{1-p(mz)^2}-mz/2},\qquad
       \sqrt{1-p(mz)^2}\ge1-.01320\,z^2 .
\]
For the last inequality the function is concave in \(z^2\) by composition of increasing concave square roots, and one checks both endpoints. The expression \(P(1)=.6336152725\) is positive.

Apply symmetric decreasing rearrangement to Jz. By Hardy–Littlewood and Pólya–Szegő it suffices to use this radial coefficient and radial functions in (2), since \(zj(z)\) is increasing. For clarity use z also for the rearranged function of radius r. It is a step function, constant near zero, with
\[
    \int_0^\infty (L r^2 z)^2(1+\rho z^2)\,\frac{dr}{r}
           \le 12/11 .                                                         \tag{3}
\]
The surface area \(2\pi^2\) has been divided out.

## 3. A restriction along the radial equation

Unless z vanishes, solve
\[
  -H''-3H'/r=kLz j(z)H,\qquad H(0)=1,\quad H'(0)=0.
\]
Use the regular solution, matching H and its derivative at the finitely many jumps. A positive solution on all radii suffices, by integrating the square \(H^2|\nabla(F/H)|^2\). Up to the first zero set \(t=\log r,\ X=k L r^2,\ q=-r H'/H\). With a dot denoting t derivative,
\[
   \dot q=X z j(z)-g,\quad g=q(2-q),\quad \dot X=2X .
\]
The radial flux gives \(q>0\) at every positive radius before that zero. A first zero would require that q first reach 2. Work until q reaches 2.

Define
\[
 h=4q-\tfrac23 q^2+\tfrac1{18}q^3,\qquad y=h/X .
\]
Crucially \(0<y\le1\). Indeed h is increasing and
\[
                      h'(h-g)-2h=q^4(q-2)/108\le0.
\]
Near the origin \(y\to z(0) j(z(0))\le1\) by the radial equation. Compare h with \((1+\delta)X\), using \(z j(z)\le1\). At a contact from below its derivative minus that of \((1+\delta)X\) is strictly negative, also with either one-sided derivative at a jump. Let \(\delta\downarrow0\). This restriction rules out arbitrarily fast accumulation of q and is used in the next estimate.

## 4. Certifying the integral cost

Define
\[
 D(q)=\tfrac9{20}(1+q)q^2(2-q)^3,\qquad
 {\cal A}(q)=\int_0^q A(l)\,dl .
\]
Use the seven pieces A from ricspec.py. Each row \((l,r,c_0,\ldots,c_4)\) means \(\sum c_i s^i/10^5\) on \([l/100,r/100]\), where \(s=(100q-l)/(r-l)\). Multiply by s on the first interval. On the last interval \([1.68,2]\) use \(A=D'+9.6g\). Jumps of A cause no term in the derivative of its continuous primitive. We claim that
\[
              \frac{d}{dt}\big[{\cal A}(q)-D(q)(1-y)\big]
                       \le X^2 z^2(1+\rho z^2).                                 \tag{4}
\]
In particular no monotonicity of q along the path is imposed. At a breakpoint occupied on a set of positive measure its derivative vanishes almost everywhere on that set.

For the verification put \(v=z/y\) and
\[
       B=h(A-D')+y(hD'+Dh').
\]
Then \(\dot q=h v j(z)-g,\ \dot y=y(h'\dot q/h-2)\). The left of (4) is \(B\dot q/h-2Dy\). After multiplying by \(hP(z)\), (4) is exactly nonnegativity of
\[
     \left[h^3v^2(1+\rho z^2)+gB+2h yD\right]P(z)-h B v P(1) .                    \tag{5}
\]
The script checks \(B\ge0\) via the two endpoints in y. For the first six pieces, check (5) on the unit cube of s, v, y with \(z=vy\), then on the unit cube of s, \(1/v\), z with \(y=z/v\) after division by \(v^2\). This covers all admissible v. For the last piece the script also checks \(hD'+Dh'\le0,\ 4h\ge9.6q\). Thus \(B\le9.6hg\) and for \(v\ge4(2-q)\) we have \(h^2 v\ge B\), so the first term suffices. For smaller v check \(v=4(2-q)s_1,\ z=vy\) on the whole cube of s, \(s_1\), y. Checking extra points with \(z>1\) in this polynomial test is harmless.

Every test is by exact tensor Bernstein coefficients. First remove common nonnegative monomials, then normalize the coefficients in each axis by a common positive multiple. Bisect by de Casteljau with integer scaling until each leaf has only nonnegative coefficients. A depth or count failure aborts the verification. The seven counts including parent boxes and auxiliary tests are \(4,4,24,48,90,260,367\). The integral is rational,
\[
 {\cal A}(2)=6821183499757/937500000000,\qquad
          {\cal A}(2)/k^2>1.09539>12/11 .
\]
As \(q\to0\) at the initial end and D vanishes both at 0 and 2, (4) contradicts (3) if q ever reaches 2. This proves (2) and hence (1).

## 5. A weight at stationary finite action

If \(u\in\ell^{4/3}\) as well, set \(W=V/a\) temporarily with **any** \(.998<a\le1\). There is a unique solution
\[
      \Phi=1+w,\qquad w\in\dot H^1,\qquad {\cal L}\Phi=W\Phi,\qquad \Phi\ge1 .
\]
Indeed the lattice Sobolev inequality \(\dot H^1\subset\ell^4\) follows e.g. from III by duality. The form of \({\cal L}-W\) is coercive by (1), and \(w\mapsto\sum W w\) is bounded. Testing the equation for w against its negative part gives \(w\ge0\) by the edge inequality and coercivity. In particular \(\Phi\) is bounded, tends to one at infinity and \(1/\Phi^2\) is an admissible weight even where u vanishes. The additional integrability holds for a globally stationary field by XX since the sine curvature there is \(O(|x|^{-4})\).

With \(u=u_C\) the exact scalar target is now
\[
   \sum_C \frac{T_C}{\Phi_C^2}
                =2a\sum_C\frac{u_C^2}{\Phi_C^3}{\cal L}\Phi_C .
\]
The gap between a and one is available when comparing with the kinetic squares of XXXVIII. The potential is isotropic. Unequal facets, any excess of the actual price over \(T_C\), and the difference between a discrete weighted completion and the last sum still have to be accounted for. In particular using \(\Phi\) does not assert a bound on the directed terms by the scalar terms alone.

Run ricspec.py with standard Python. The only nonrational number printed by it is a display of the final rational bound. For the Fourier and angular constants used from XXXIX run sphericalcost.py with radialgreen.py.
