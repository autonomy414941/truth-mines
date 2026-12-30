# The signed replica estimate XXI. Outside the two-loop strip, a thin cap and complete arithmetic clearing

We combine the count of XX (MatchStrip.md), the disk of XIX (OddCut.md, including the two free-grid hypotheses), and XV with the conformal rate of XII. For the ordinary isotropic Wilson measure this removes **all** near-real pole hypotheses on the crossover itself from a sufficient two-loop test. One still needs a sparsity estimate along two external horizontal bands and one short return beyond the desired interval. The estimate has **not** been proved for SU(2). A second version avoids any prior absolute moment inputs.

## 1. Result

Let \(Z_n\) be the Haar probability partition on the ordinary 4D SU(2) n cube with exponent \(z\sum_p\operatorname{Re}U_p\), normalized fundamental trace. Set \(P_n=n^{-4}\log Z_n\) on the real axis. For \(m=n+1\) write \(F=P'_n-P'_m\), meromorphic everywhere. For \(X\ge1\), let \(Q_n(X)\) count the **distinct poles of F** in the following union at \(z=u+iv\),
\[
 \begin{array}{rl}
       .73\le u\le X+1,& .620\le |v|\le.644,\\
       X\le u\le X+1,& |v|\le.644 .
 \end{array}                                                                  \tag{1}
\]
A zero with proportionally cancelling multiplicities costs nothing. A high-order zero with a noncancelling residue costs one. Put
\[
 \begin{split}
   D_0&=4(X+3),\qquad
   c_X=.0003\exp\left(-\pi\left[\frac{X-.61}{.022}+\frac{.632}{.11}\right]\right),\\
   \alpha&=\frac{11}{3\pi^2},\quad k=\frac{51}{121},\quad
   \Xi(z)=z/\alpha-k\log(1+z/2),\\
   \phi_a(z)&=\frac{\sinh(a+\Xi(z))-\sinh a}{\sinh(a+\Xi(z))+\sinh a}.
 \end{split}
\]
Here \(\gamma(b)\) is the thermodynamic log transfer gap in lattice units in any periodic vacuum limit at fixed b. We prove
\[
  \boxed{\quad
     \liminf_{n\to\infty}Q_n(X)/n
      <\frac{c_X}{1+\log(400D_0)}
       \quad\Longrightarrow\quad
    \gamma(b)\ge4\log\frac{\phi_1(X)}{\phi_1(b)}
                       \quad (0<b<X).
       \quad}                                                                  \tag{2}
\]
In particular \(o(n)\) on a subsequence suffices. The displayed constants are conservative. For \(X=2.48,8,18.5,19,57.5\) the sufficient fractions can respectively be taken to be \(2^{-j}\) for \(j=428,1565,3728,3831,11763\). At \(X=19\) this would cover the whole requested finite interval through 18.5.

If the hypothesis holds along **any unbounded sequence** of X, different n subsequences allowed, then for every b positive,
\[
  \gamma(b)\ge 4\log(1/\phi_1(b))
               \ge 8(1-e^{-2})e^{-b/\alpha}(1+b/2)^k .                        \tag{3}
\]
Although \(c_X\) deteriorates quickly, it **does not enter** (3). That is the effect of arithmetic clearing and restarting at zero. In fact the proof of (2) gives a sequence of pairs with both partitions free of zeros around the entire closed conformal disk through X. This is a strong test and could fail even if a physical gap exists.

## 2. The external continuation

In every fixed bounded part of the plane, after multiplication of F by
\[
                    \Pi(z)=\prod_{\zeta\ {\rm counted\ in}\ (1)}
                                       (z-\zeta)/D_0
\]
we have \(|\Pi F|\le M_X(n)=C_X(1+\log n)\) on closed subsets inside the union (1), at a fixed positive distance from uncounted poles and with all factors of modulus at most one. For the sets used below all these conditions hold. Indeed each zero with uncancelled residue contributes only a simple pole. Jensen's formula and \(|Z_j(z)|\le e^{6j^4|z|}\) give \(\sum_{|\zeta|\le t}|\operatorname{Res}_\zeta F|\le12et\). Also \(|\zeta|\ge\pi/(12m^4)\) by positivity of the real part after a small imaginary tilt. Order-one Hadamard factorization with \(F(0)=0\) gives the sum over poles of
\(\operatorname{Res}_\zeta F\,[(z-\zeta)^{-1}+\zeta^{-1}]\).
On a fixed larger disk bound the first term after cancellation or by separation. The subtracted terms cost \(O_X(1+\log n)\) by partial summation. Outside that disk sum the inverse squares. This is the argument of XV §3.

Consider the upper rectangle
\[
         .73\le u\le X+.99,\qquad .621\le v\le.643 .
\]
Its left edge and a fixed neighborhood are in \(|z|<.980546\). Here by XIX §§1,5 the uniform pressure difference is \(O(e^{-.0024 n})\) for \(n\ge 2^{21}\). Use the analytic logs normalized at zero and cancel the common single-face part. Thus by Cauchy the same estimate holds for F on the left edge. All points of the rectangle outside this disk have a fixed buffer inside (1). All points in the rectangle have distance bounded below from uncounted poles by using the open disk and the interior of (1) as an open cover. Increase the constant in M so that the bound on the left edge is \(M e^{-.0024 n}\).

Apply the maximum principle to \(\log(|\Pi F|/M)\). With \(w=.022\) the upper bound on the rectangle is
\[
 -.0024 n\,\sin\frac{\pi(v-.621)}{w}\,
    \frac{\sinh(\pi(X+.99-u)/w)}{\sinh(\pi(X+.99-.73)/w)} .                   \tag{4}
\]
It is harmonic, zero on the other three sides and at least \(-.0024n\) on the left. For \(.626\le v\le .632,\ u\le X+.12\) the sine is at least \(1/2\), and the quotient at least \(\tfrac12\exp(-\pi(X-.61)/w)\). The same result holds below by reflection.

Next use the rectangle
\[
          X+.01\le u\le X+.12,\qquad |v|\le.632 .
\]
Its entire closure has a buffer inside (1). Use (4) on both horizontal edges, with sine one, and the trivial bound on its vertical edges. The harmonic multiplier for the new propagation is
\[
 \sin\frac{\pi(u-X-.01)}{.11}
                \frac{\cosh(\pi v/.11)}{\cosh(\pi\cdot.632/.11)} .
\]
For \(X+.04\le u\le X+.09\) it is at least \(\tfrac12 e^{-\pi\cdot.632/.11}\). Hence \(|\Pi F|\le M e^{-c_X n}\) on all the possible upper, lower and right edges of rectangles
\[
       .73\le u\le s,\quad |v|\le t,\qquad
          X+.04\le s\le X+.09,\quad .626\le t\le.631 .
\]
The left edge already has the better bound on F itself.

To remove the factors choose s by averaging the sum of \(\log(D_0/|s-\Re\zeta|)\) over its interval, and t by the same procedure with \(|\Im\zeta|\). For either one, each pole costs at most \(1+\log(2D_0/.005)\) on average. These choices are independent. Avoid all zeros on the boundary by arbitrarily small slack. Under the strict inequality in (2), on a subsequence the supremum of \(|F|\) on the resulting full rectangle boundary is \(O_X(e^{-c n})\) for some \(c>0\).

## 3. Clearing the interior

By the argument principle the numbers of zeros in the rectangle satisfy
\[
              |N_n/n^4-N_m/m^4|=O_X(e^{-c n}).
\]
They are even by conjugation and strict real positivity. The spacing of the left difference is at least \(2/(nm)^4\). Thus for all large pairs in this subsequence the normalized counts agree. By coprimality their common value is an **even integer**. One member is even in side, for which XX gives a normalized count strictly less than two in the open right half of the whole strip. Hence both counts vanish. No argument comparing individual zero locations in the interior is needed.

For \(0<a\le1\), the map \(\phi_a\) is the normalized disk coordinate for
\[
     \Omega_a=\{\Re z>-1,\quad \Re\Xi(z)>-a,\quad |\Im\Xi(z)|<\pi/2\}.
\]
Indeed solve \(z=\alpha(w+k\log(1+z/2))\) on the closed half-plane \(\Re z\ge-1\) for \(w=\Xi(z)\) by contraction, with derivative norm at most \(\alpha k<.157\). The map takes that half-plane into its interior for \(\Re w\ge-1\). Use the principal log and the conformal map sinh of the translated half-strip onto the right half-plane, then the real Möbius map.

On \(\Omega_1\),
\[
        u>-.481,\qquad |v|\le\frac{\pi\alpha/2}{1-\alpha k/(2+u)} .
\]
The latter is below .652 everywhere, below .634 at \(u\ge0\) and below .620 at \(u\ge.73\). Thus \(u\le.73\) lies inside the XIX disk and all points with \(.73\le u\le X+.04\) are covered by the disk and the cleared rectangle. For \(u\ge X+.04\),
\[
 \Re\Xi(z)=\Xi(u)-\tfrac k2\log(1+v^2/(2+u)^2)>\Xi(X).
\]
Indeed the gain from .04 with slope \(1/\alpha-k/2\) exceeds the logarithmic loss. In particular \(|\sinh(1+\Xi(z))|>\sinh(1+\Xi(X))\), so \(|\phi_1(z)|>\phi_1(X)\). We have proved absence of zeros for both members on the closed conformal disk of radius \(\phi_1(X)\). The entire monitored horizontal band in (1) lies outside \(\Omega_1\).

## 4. Recovering the full rate

On every smaller concentric closed disk, F is uniformly bounded independently of n. For example each normalized analytic pressure has real part at most \(6|z|\) and value zero at zero. Use Borel–Carathéodory and the Cauchy derivative estimate in disk coordinates. Also \(P_n-P_m\) vanishes at zero to order at least \(4n\) by the connected-support and four-crossing argument in XV §3. Hence Schwarz on any radius \(R<\phi_1(X)\) gives, for fixed b with \(r=\phi_1(b)<R\),
\[
          0\le P_n(b)-P_m(b)\le C_R (r/R)^{4n}.
\]
For clarity, this difference for consecutive sides supplies the genuine periodic seed. With \(D_{2n}=\log Z(n,2n,2n,2n)-\tfrac12\log Z_{2n}\), one has
\[
       D_{2n}\le8n^4(P_n-P_{2n})
           \le 8n^4(m/2)^4(P_n-P_m).
\]
The pressure density is nondecreasing and convex in the reciprocal length of each axis at fixed other sides, by the perspective of a positive transfer log power sum. The first inequality follows by shortening the spatial sides. On each axis the deficit from the equal n pressure grows by at most \(m/(2(m-n))=m/2\) on lengthening m to \(2n\), comparing with n on that axis as in XV §4.

Now apply III. The ordinary trigger \(D_{2n}\le.01981\) gives a thermodynamic lower bound \(n^{-1}\log(1/(26D_{2n}))\), including all intermediate spatial sizes. Send n to infinity on the obtained subsequence and \(R\uparrow\phi_1(X)\). This proves (2). Sending \(X\to\infty\) and using \(\log((1+t)/(1-t))\ge2t\) proves (3). In particular the width and the logarithmic correction are both retained. This conclusion is conditional on (1)'s pole estimate. It would still require nontrivial separated observables and reconstruction to give a continuum field theory.

## 5. Version without any open-pin or absolute polymer inputs, and controls

Take \(a=10^{-8}\). In (1) replace the horizontal lower limit .73 on u by zero, and include also \(0\le u\le 2a,\ |v|\le.644\). Use the hypothesis \(\liminf Q_n(X)/n=0\) for this new count. Then (2) holds with \(\phi_a\), and the conclusion for unbounded X is (3) with \(1-e^{-2a}\) replacing \(1-e^{-2}\). This version uses XX, not XIX.

Indeed use a vertical left return at \(a/2\le u\le a\), joining the horizontal edges. There is a fixed positive buffer in the new monitored region on all four sides. The rectangle choices can be made in compact connected subsets of its interior, joined to an initial disk about a positive real point below a. The elementary zero-free disk of XV §5 has radius \(1/246\) here. In particular the high-order zero of F gives exponential smallness on the initial disk by Schwarz, using bounded normalized derivatives on smaller disks. Multiply by all the monitored factors as before. Smallness propagates with some positive exponent uniform on these compact sets by finitely many overlapping disks, applying three circles at radii \(\rho,2\rho,4\rho\) at each step with center displacement at most \(\rho\). A common small radius works by compactness. Now also average the left edge choice. The cost per pole is finite, which suffices for this liminf. The rectangle remains strictly on the positive side, so the same arithmetic applies.

To see coverage near zero, if \(z\in\Omega_a,\ u\le2a\), then \(u>-a\) by monotonicity of \(\Xi(u)\) with derivative greater than one. Also \(|v|<.0024\). Otherwise, since \(\Re\Xi\) increases in u,
\[
    \Re\Xi(z)\le 2a/\alpha-\tfrac k2\log(1+.0024^2/4)<-a .
\]
Thus \(|z|<.0025\). In this version for \(2a\le u\le .73\) the height bound is .634, so use \(t\in[.636,.640]\) **on the entire rectangle**, with a correspondingly enlarged upper part of the right return, still inside the monitored set. The finite-disk argument permits any of these compact choices. This proves the claim.

For 4D U(1) replace the horizontal heights in this last test by .50 and .549 and the vertical cap by .549. For 5D SU(2) use .25 and .314, and the cap .314. In both cases a liminf zero would give an exponentially small ordinary defect through X. This uses the rectangle and maximum principle directly after clearing, plus the dimension-D version of the polynomial comparison above. In the circle case use XX. In five dimensions the even member has normalized right-half count at most \(2\cdot10\cdot.314/\pi<2\) by XV (3) and center symmetry. The initial elementary disk has radius \(1/342\) there. Thus the known 4D circle lower \(D_{2n}(8)>.105\) forces a **strictly positive liminf** of the new pole fraction at \(X\ge8\) in that control. The corresponding statement for 5D SU(2) is conditional on the failure of the periodic trigger. Neither a simulated root nor a five-dimensional masslessness theorem is used.

Run outerloop.py with ordinary Python for the scalar arithmetic. The essential missing estimate is an **upper** bound on the actual SU(2) pole count in a suitable exterior set.
