# The square-root test XCIV. Edge mass and the odd transverse term give exclusion through chord .09

Let U be a Wilson stationary SU(2) field on the whole unit lattice in four dimensions, with half trace denoted by Re. Then
\[
 \sum_p(1-\Re P_p)\le12\pi^2/11,\qquad
           \sup_p|1-P_p|\le .09
       \quad\Longrightarrow\quad P_p=1\quad\text{for all }p .                     \tag{1}
\]
This extends LXIX. There is no topology or chirality hypothesis.

## 1. The shared mass

Retain the unscaled notation of LXV. Thus \(H_x\) and \(E_x\) are one fourth the sums of squared chords and squared sines of the 24 incident faces. In particular \(0\le E_x\le H_x,\ \sum H_x=2S\). In the site frame,
\[
 \sigma_i\sigma_j\Im P_{ij}
     = c_{ij}+\sigma_i u_{ij}-\sigma_j u_{ji}+\sigma_i\sigma_j f_{ij}.
\]
Use the same 17 modes per color, with c and f skew and the column sums of u and f zero by the link equations. For \(y=x+s e_i\) put
\[
 F_{is}=\sum_{j\ne i}|c_{ij}+s u_{ij}|^2,\qquad
 W_{is}=\sum_{j\ne i}|-u_{ji}+s f_{ij}|^2,\qquad
 h=\frac{H_y-H_x}{H_y+H_x},\quad q=3/4,\quad v=h/q=b_i+s d_i
\]
using zero over zero equal to zero. Both F and W are unchanged at the other endpoint after reversing s and transporting the six faces. The scalar v reverses sign. The additional identity is
\[
                     (1+h)H_x=(1-h)H_y .                                       \tag{2}
\]
In particular our correction
\[
 Z_x(H)=\sum_i{\bf E}_s
    \left[v^3(a_0 F_{is}+a_1 W_{is})+\nu v W_{is}
                         +\alpha H_x v^3(1+qv)\right]                           \tag{3}
\]
has **exactly zero total**. This works including zero sites, and all terms are absolutely summable. We use
\[
 (a_0,a_1,\alpha,\nu)=10^{-10}
             (108634199,-2127292119,655746137,16777731189).
\]
Here the term linear in v only uses W, which vanishes on the constant modes. The cubic term in (2) concerns H, while a polynomial in the site modes directly sees E.

## 2. Transfer without a new error

Let \(m=.09,\ e=.0765\). The exact polynomial certificate in edge090.py gives
\[
                P_e+ Z_x(E) \ \ge\ R_m ,                                      \tag{4}
\]
where \(P_e\) is the site polynomial in LXV §3, \(Z_x(E)\) replaces just H in (3) by E, and \(R_m\) is the ordered quadratic majorant of that section. Thus \(R_m\) dominates the right side of LXV (5). In (4) one may take **arbitrary** \(b_i,d_i\), with \(h=qv\). The only inequality multipliers here are the 26-entry color comparison and the parity-block sums of squares. In particular no lower bound on the ratio E/H is needed in (4).

For the proof, homogenize in \((1,b,d)\) to degree four, writing t for the first variable. The last two terms in the brackets are \(\nu t^3vW_{is}\) and \(\alpha E v^3(t+qv)\). The two cubic terms in F and W each have one t. The checker takes the integer scalar monomials of \(t^2P_e(t)+Z_x(E;t)-t^2R_m(t)\), reconstructs the 16 symmetric blocks, inserts the exact coefficient residual and checks the identity again. Integer Schur bounds certify positivity of these blocks and of the real representation of the Hermitian color matrix. The independent skew coefficient comparison is as in LXV, accounting for the two orders, the eight signs and the factor two in the cross-product estimate.

The current inequality of LXV §4 now has inside the \(2/3\) factor the terms \(e E\sum_i{\bf E}_s v^2+Z_x(E)\). Replacing E by H in **both** terms increases their sum, since the increment per sign is
\[
           (H-E)v^2 [e+\alpha v(1+qv)]\ \ge\
           (H-E)v^2 [e-\alpha/(4q)]\ \ge0 .
\]
Thus (3) cancels without spending any additional real-part correction. For
\[
 a=\tfrac23(1+e+7m^2/8),\qquad \delta=m^2/(2-m^2),
 \qquad K=\left(\frac{q}{\sqrt{2q-a+\delta^2}-\delta}\right)^2<.73008,
\]
we obtain \(I\le K D\) exactly as in LXV. Here D is the total Jacobi and in-plane energy and \(I=\sum_{\{x,y\}}(H_x-H_y)^2/[2(H_x+H_y)]\). In particular the extra terms concern **both** endpoints of a stationary edge. They give no independent single-cube absorption.

## 3. Closing the comparison

Take \(M=\sqrt6 m,\ C=8/\sqrt6,\ c=.2575,\ t=.00172,\ z=.34,\ A=1+tz^2,\ V=(3/8)/.19718\). Write \(J=\sum H^{3/2}, Q=\sum H^2,R=\sum H^{5/2}\) and
\(I_U=\sum_{\{x,y\}}(H_x-H_y)^2/[2(\sqrt{H_x}+\sqrt{H_y})]\).
The .09 row of LXVII is inclusive. Use it with LXVIII as in LXIX (2), retaining the unused part of the fifth-order term. This gives
\[
 I/.73008+2.244 c I_U
 \le C J+\big[\tfrac23+c C(1+.604m)\big]Q-(3.3-2c)R/24 .
\]
One has
\[
 (3.3-2c)M^2\ge 24Ct,\qquad
 .73008 C A M V<1,\qquad 2.244 c\ge CA V\cdot.093,\qquad
 m/2+c M(1+.604m)-2zt<.10370 A .
\]
Thus using \(R\ge 2zM Q-z^2 M^2 J\) and \(I>0\) for a nonzero summable H, any nonflat solution requires
\[
            J+.10370 Q/M > M V (I+.093 I_U/M).
\]

Replace H by \(H/M^2\), reusing the functional names. The opposite inequality is
\[
              J+.10370 Q\le V (I+.093 I_U).
\]
Here \(0\le H\le1\) with edge differences at most \(3/4\) by the six shared faces, and \(\sum H\le24\pi^2/(11M^2)\). Apply the binomial refinement with eight signs in LXIX §§2–3. The only changes are the constants and rows in cascade090.py. In the first four directions the weighted energy contribution is .093. At subsequent levels it is zero. The three successive bounds for an edge difference remain \(3/4,35/128,35/256\). The initial coefficient is .10370. Each row uses \(l=.19718/4^k\), for \(k=0,1,2\) respectively. As before \(\mu=3/8\), the increment at each direction is \(\mu l(B_0+W_0)\) for the first eight rows and the sum of all subsequent increments is \(16\mu l B_0/3\) for the last row. The script checks the comparison with o at **every** row, the edge and site polynomials by integer Bernstein subdivision, and both endpoint tests of the last site row. The nine resulting coefficients are strictly less than
\[
 (.13520138,.17137042,.21347915,.26337806,.27928996,
        .29587044,.31315904,.33120878,.35607419).
\]
There are 96 charts and 6,345 accepted boxes. The upper bound .358 at the end therefore suffices.

For the limiting spline with density \(u^2\) apply LXII at 358 90330. The certificate has 8,889 nodes at depth at most 28 and gives
\[
      \int(u^3+.358u^4)
      \le .090330\,\|u\|_2\int|\nabla u|^2,\qquad
       .090330\sqrt{24\pi^2/11}< MV.
\]
This proves the asserted reverse inequality by the same directional telescoping, lower semicontinuity and finite-support approximation as in LXIX. The contradiction gives (1).

Together with XCIII, the remaining window for a nonflat full-lattice stationary field below the action ceiling is
\[
                         .09<\max_p|1-P_p|<1/\sqrt2 .
\]
The bound is independent of the thermal replica problem.

## 4. Replay

Run beside bernscore.py and capode.cpp in `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `EdgeMass.md` using the earlier inputs of LXVII–LXIX.

    python3 -E -B -O -W error edge090.py
    python3 -E -B -O -W error cascade090.py
    g++ -std=c++17 -O3 capode.cpp -o capode
    ./capode 358 90330
