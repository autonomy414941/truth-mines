# The signed replica estimate XXXIII. Three negative values, quadratic cost at the edge of the strip and entry at a fixed physical side

We give a finite sufficient test for ordinary Wilson propagation including the critical two-loop scale. It counts **only three values** of a meromorphic ratio. The numerator and denominator can both have Fisher zeros in the test region. No growth bound is needed, even on a contour. This is a complement to the Herglotz argument of §86 and to the real-axis test of XXX.

The new input for a physical seed would be a **bounded** sum (2) along a subsequence. The bound may be arbitrarily large. Its boundedness for 4D SU(2) is open.

## 1. Finite test

Use periodic volumes with integer \(N\ge28\), a multiple of four, and \(d=4\). For the Taylor and complex arguments one may also use 4D U(1) and 5D SU(2). No four-dimensional propagation constant is assumed in dimension five. Use normalized real fundamental trace and action exponent \(b\sum_p\Re P_p\). Let
\[
 \begin{split}
 R_N(b)&=Z_b(N/2,N,\ldots,N)^2/Z_b(N,\ldots,N),\quad D_N(b)=\tfrac12\log R_N(b)
                    \quad (b\ge0),\\
 \alpha&=11/(3\pi^2),\qquad \kappa=51/121,\qquad
 b(z)=\alpha[z+\kappa\,\operatorname{arsinh}(z/2)],\qquad
 f(z)=R_N(b(z)).
 \end{split}
\]
The branch is real at the origin and analytic on \(|\Im z|<2\). Use the meromorphic ratio with common factors cancelled. For \(W>1\) take the following **finite** set in the open rectangle \(|\Re z|<W,\ |\Im z|<\pi/2\):
\[
 E=\{z: f(z)=-1,-2\ \text{or}\ -3,\quad
                \operatorname{ord}_z(f-f(z))\in\{1,2,3\}\}.                   \tag{1}
\]
In (1), order means the order in a running variable at z. Count each such point just once. At a pole of f there is no charge. Finiteness follows from analyticity of the input map on a neighborhood of the closed rectangle, entire partition functions and \(f(0)=1\).

For \(\zeta=t+iy\) in E put \(a_\zeta=\operatorname{arctanh}(\cos y)=\log\cot(|y|/2)\). This is finite because the real partition functions are positive. Group by \(j\le t<j+1\) for integer j, with \(E_j\) the corresponding set. Use zero for empty maxima. Put
\[
 \boxed{\quad a_*=\max_E a_\zeta,\qquad
 A=\sum_j\min\big\{\max_{E_j}a_\zeta,\ \sum_{E_j}a_\zeta^2\big\}.\quad}             \tag{2}
\]
Thus a point at distance h from a horizontal side costs \(O(h^2)\), and even an arbitrarily dense group near that edge costs \(O(h)\) per unit horizontal interval. There is a single logarithmic price for the closest approach to the real line per interval.

For \(0\le X\le W-1\) we prove
\[
 \boxed{\qquad
 X+1+(\pi+1)e^{a_*} A\le \log N-\log 4
       \quad\Longrightarrow\quad
    \sup_{0\le b\le b(X)}D_N(b)<.01981 .
 \qquad}                                                                    \tag{3}
\]
In particular for any **fixed** W it suffices that \(\liminf e^{a_*}A/\log N<1/(\pi+1)\) for entry throughout \(0\le b\le b(W-1)\) on some common N. In the opposite direction a failure forces the reverse strict inequality in the antecedent at every such N.

For a physical side take \(W=\log N\), \(N=2^k\). If \(A\le C<\infty\) on an infinite subsequence then \(a_*\le\max(C,\sqrt C)\). We can take \(X=\log N-T\) with **one fixed T** exceeding \(1+\log 4+(\pi+1)e^{\max(C,\sqrt C)}C\). For all large N on this subsequence,
\[
 b(X)=\alpha(X+\kappa\log X+O(X^{-2})),\qquad
 N e^{-b(X)/\alpha}b(X)^\kappa\longrightarrow \alpha^\kappa e^T=r_*.
\]
The spacing \(r_*/N\) thus agrees asymptotically with the two-loop prescription. The coefficient of \(1/b\) in the bare increment per \(\log 2\) is \(\alpha^2\kappa=17/(3\pi^4)\). The horizontal strip edge maps at large positive x to imaginary part \(\pm(\pi\alpha/2)(1+\kappa/x+O(x^{-3}))\). The widening at order \(1/x\) matters.

III now gives a log gap \(>1.32/N\) in 4D at every larger integer spatial side and the gap estimate in the periodic vacuum limit at that cutoff. No nontrivial separated continuum observable is deduced here.

## 2. A source of multiplicity \(2N\)

With \((g,c)=(1,4)\) for SU(2) and \((2,2)\) for U(1),
\[
 R_N(b)=1+2g\binom{d-1}2 N^{d-1}(b/c)^{2N}+O_N(b^{2N+1}).                   \tag{4}
\]
This adapts XII to two **time** periods. Here are details to specify the power and normalization. Divide each exponential by its single-face Haar mean and subtract one for the expansion variable. In the formal log expansion the support is connected by shared links by factorization, and each nonzero moment uses distinct faces within that moment. Every used link in that moment occurs at least twice since each single factor has zero mean in any link. On one time cut these plaquettes give a graph on the transverse vertices of minimum nonisolated degree two, thus either empty or with at least four edges, with equality only for an elementary square. A connected support missing any time cut modulo \(N/2\) lifts to two disjoint copies on the long lattice. Conversely a term upstairs missing the cut lies on one copy. Their log contributions cancel exactly in the difference, including multiplicities and repeated moments. Hence the first possible total order is \(4(N/2)\). At equality each occupied layer has four faces in one moment, with just one physical layer occupied per residue and no transverse faces. Each transverse link then forces the same square in the next and previous layer in the same moment. This works only at the shorter period. The single-moment coefficient in the log is one. Each of the \(\binom{d-1}2N^{d-1}\) tori has \(2N\) vertices, \(4N\) links and \(2N\) faces. For SU(2), consistent orientations and Schur orthogonality give \(2^{-2N}2^{2N-4N}=4^{-2N}\). The circle has two coherent orientations of weight \(2^{-2N}\). Doubling the short log proves (4), and \(b'(0)>0\) preserves the order.

## 3. An explicit metric at the three values

Use \(w=T(f)=-(f+1)/(f+3)\). The three negative values go to \(0,1,\infty\), while a pole of f is regular in the new metric. For \(r=|w|,s=|1-w|\) put
\[
 \rho(w)=\frac{\sqrt{(1+r^{1/4})(1+s^{1/4})}}{64(rs)^{3/4}} .
\]
Off the three points \(\Delta\log\rho\ge\rho^2\). Indeed take \(r\le s\) by symmetry. The first numerator term in the Laplacian gives \(r^{-7/4}/(32(1+r^{1/4})^2)\). Dividing by \((64\rho)^2\) gives at least
\[
       \frac{s^{5/4}}{32\cdot16\max(1,s)}\ge\frac{2^{-5/4}}{512}>64^{-2}.
\]
Here \(s\ge1/2\). At all three points the density has exponent \(-3/4\) in a local coordinate, including \(1/w\) at infinity. A hit of order h thus gives order \(h/4-1\) for the pullback. For \(h\ge4\) it extends boundedly, and the log Laplacian inequality persists weakly with a nonnegative point mass where the order is positive. For example in a local parameter v the log is \((h/4-1)\log|v|\) plus a continuous remainder with no log mass, by the explicit formula.

Set \(\Omega=\{|\Re z|<W,|\Im z|<\pi/2\}\setminus E\). Lift the real segment from zero to the disk universal cover of \(\Omega\), starting at zero. If its hyperbolic length (curvature \(-1\)) is at most d then the endpoint has modulus at most \(\tanh(d/2)\). On this disk the metric pulled back from w by the covering and the map in §1 is bounded above by
\[
            2m|v|^{m-1}/(1-|v|^{2m}),\qquad m=2N .
\]
Indeed first use the same metric rescaled from any radius \(R<1\). It blows up at that boundary and has the same log singularity at zero by (4). The log ratio cannot have a positive maximum by the subharmonic maximum principle on its positive set, including at zero by cancellation of the equal orders. Let R increase to one.

If \(d\le\log N-\log4\), writing \(u=\tanh(d/2)\) gives \(u^m\le e^{-2me^{-d}}\le e^{-16}<1/200000\). The radial segment in the disk to the endpoint gives a target path of length at most \(2\operatorname{arctanh}(u^m)<1/(256\cdot202)\). But \(T(1)=-1/2\) and \(T(26/25)-T(1)=-1/202\). On the closed disk of radius \(1/202\) at \(T(1)\) one has \(\rho>1/256\). Thus the endpoint cannot correspond to any real \(f\ge26/25\). Since \(\exp(2\cdot .01981)>26/25\), the desired bound follows once we control d.

## 4. Cost of the punctures

The map \(z\mapsto\tanh((z-x)/2)\) identifies the entire horizontal strip with the unit disk taking x to zero, giving density one on the real line. For \(\zeta=t+iy\in E\) its disk modulus is \(r_\zeta=e^{-\ell_\zeta}\) with
\[
 \ell_\zeta=\operatorname{arctanh}(\cos y/\cosh(t-x))\le a_\zeta/\cosh(t-x)
\]
by convexity. Restriction to the concentric disk of radius \(r_0=\tanh((W-x)/2)\) suffices for the two ends, since \(|\tanh((z-x)/2)|\ge\tanh(|\Re(z-x)|/2)\). We estimate the increase of log density at zero by restricting further to a simply connected domain omitting E.

One may remove a single radial slit from \(r_\zeta\) through 1 in its direction. The log increase for this slit alone is
\[
 \log\frac{(1+r_\zeta)^2}{4r_\zeta}
     =2\log\cosh(\ell_\zeta/2)\le\ell_\zeta^2/4 .
\]
Indeed \(z/(1+z)^2\) maps the disk onto the plane slit from \(1/4\), and on removing \([r,1)\) the slit starts at \(r/(1+r)^2\). For a whole group one may instead restrict to the nearest concentric disk for that group with log cost \(\max\ell_\zeta\).

The separate log costs add as upper bounds. For each restriction take the unit disk Green function \(-\log|z|\) minus the restricted Green function, both with pole at zero. The difference extends harmonically at zero with value the log increase of density. On the common restricted domain their sum majorizes the joint difference on the boundary, since every boundary point belongs to some individual boundary and all differences are nonnegative. Apply the maximum principle. The intersection is a disk with finitely many radial slits and is simply connected. Hyperbolic monotonicity gives the same upper bound for \(\Omega\).

Consequently the density \(\lambda(x)\) there satisfies
\[
 \begin{split}
 \log(\lambda r_0)&\le B(x)=\sum_j\min\{\max_{E_j}\ell_\zeta,\ \tfrac14\sum_{E_j}\ell_\zeta^2\},\\
 \lambda(x)&\le\max(r_0^{-1},e^{a_*}),\qquad
 \lambda(x)\le r_0^{-1}+e^{a_*} B(x).
 \end{split}
\]
The second line uses just the nearest concentric disk for all restrictions, then the mean value theorem when \(\lambda>r_0^{-1}\). Integrating over \(0\le x\le X\), each maximum term has integral at most \((1+\pi)\max_{E_j}a_\zeta\) by integrating sech of distance to \([j,j+1]\). Each sum term has integral at most \(\tfrac12\sum_{E_j}a_\zeta^2\). Finally \(\int_0^X (1/r_0-1)\,dx\le-2\log(1-e^{-1})<1\). This proves the asserted length estimate and (3).

## 5. Checks and limitations

The calculation in `threefibers.py` uses `firsttube.py` from XII. Run with standard Python. The integer and rational checks include the two controls first, the source normalization on four sizes including one below 28, and the numerical constants in the proof. The remaining 10,370 geometric checks and the following stress example use floating point and play no part in the inequalities.

Consider the **non-Wilson** family \(f_q=1+2\tanh(qz/2)^{2N}\). At \(q=1\) the open strip has no hits. At any fixed \(1<q<2\), the hits of \(-1\) alone include
\[
   t=q^{-1}\log|\cot(\theta/2)|,\qquad y=\pm\pi/(2q),\qquad
   \theta=(2j+1)\pi/(2N)
\]
with the sign selected by the argument. In particular the cost grows at least proportionally to \(\log N\), since the mesh resolves all cells \(0\le t\le (\log N)/(2q)\). At \(\log N-T\) for fixed T the real value tends to 3 for \(q>1\). Thus the multiplicity at the origin and positivity on the real axis cannot by themselves give (3) at a physical side.

This is an entry criterion. A proof of the required geometry for interacting SU(2), a nonzero separated fat-observable continuum covariance and the rest of reconstruction are separate issues.
