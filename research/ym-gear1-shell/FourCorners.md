# The square-root test LXXXIII. A four-corner Schur comparison and a bounded weight at coefficient three halves

Assume Wilson stationarity on the full \(\mathbb Z^4\) for SU(2), \(S=\sum_p s_p\le12\pi^2/11,\ s_p=1-\Re P_p\) with half trace. Use either the vertex lattice or the four-cube lattice of LXXX,
\[
       H_x=U_x^2=\tfrac12\sum_{p\sim x}s_p,\qquad
       L=8-\mathrm{Adj}_4,\quad G=L^{-1},\quad E(f)=\langle f,L f\rangle .
\]
We give a quadratic potential bound on each lattice. For scalar or metric covariant tests (use the corresponding energy), and simple nearest-neighbor random walk X on the chosen lattice,
\[
 \boxed{\quad \sum H|f|^2\le\lambda E(f),\qquad
   \Phi_x=\mathbf E_x\prod_{j=0}^\infty(1-3H_{X_j}/16)^{-1}<M .\quad}          \tag{1}
\]
Use \((\lambda,M)=(5/8,25)\) at vertices and \((.649,60)\) at four-cubes. Thus \(L-\frac32 H\) retains respectively \(1/16\) and .0265 of the energy. The function \(\Phi\) tends to one at infinity, \(L\Phi=\tfrac32 H\Phi\), and \(\eta=\Phi^{-2}\) stays uniformly positive, including at points of zero curvature. In contrast, the two direct Green row bounds below are both above \(2/3\).

## 1. The action seen by four adjacent centers

Each p belongs to the stars of four centers forming a square on the chosen lattice. Write this square \(A(p)\). Put
\[
        r=G H,\qquad
        R_0=.063103\,(10.76685/2),\qquad R_1=.164418 .
\]
We will use
\[
 H_x\le P,\qquad \sum_{z\in A(p)} H_z\le T,\qquad
             r_x\le\min(K,R_0+R_1 H_x).                                     \tag{2}
\]

| lattice | P | T | K | diagonal subtraction a |
|---|---:|---:|---:|---:|
| vertex | 2.073371 | 5.183342 | .669114 | .066 |
| four-cube | 2.12952 | 5.739326 | .70 | .070 |

P comes from LXXX. For T mark an arbitrary plaquette, explicitly using **no** maximum inequality. Use LXXVIII's unconditioned comparisons with this face as seed. More explicitly, take four shells, diagonal and six-step depth three, weighted depth two, the mixed central columns including both straight scalar families, \(s\le.50,\ D_e\le1.50\), central mask \(C_p\le5.24\), action cap 10.76685. Include the scalar moment block on the faces of the central link stars. Maximize twice the four-center sum in (2) using this linear objective with multiplicities. The two integer checks give the respective upper bounds on **twice** that sum
\[
   1295835322282539/125000000000000,\qquad
   22957302547097487/2000000000000000.
\]
In particular \(\sum H^2\le (T/4)\sum H\) by exchanging the order of the two sums.

Use the integer Green table of fourpoints.py, in millionths, verified by LXXXII §4. Write \(g_k\) for \(G(0,k)\) using absolute coordinates up to permutation, omitting leading zeroes. A table entry is an upper bound and subtracting 35 gives a lower bound in the same units. On distance spheres \(0,\ldots,7\) in the lattice one-norm the upper bounds are
\[
             154935,\ 29935,\ 12716,\ 7736,\ 5592,\ 3449,\ 2445,\ 1886 .
\]
The last applies outside by harmonicity and decay. Relative to x the four corners of any square have distances \(k,k+1,k+1,k+2\). Their kernel sum is at most .227521 for squares containing x and .063103 otherwise. It is at least .227 for a square containing x. This proves
\[
                  .227 H_x\le r_x\le R_0+R_1 H_x .
\]
The upper bound already gives the cube K. At a vertex we use one more dual certificate. On the five-shell patch starting at its 24 faces take \(c_p\) to be the ceiling of the sum of the four table entries divided by 100. All faces meeting a center at distance at most five are included and all table queries are at distance at most seven. For omitted p use \(2445+3\cdot1886<8200\). With exactly the inequalities of LXXX at the marked vertex, but this new objective, the witness gives
\[
 \begin{aligned}
        \sum_{p\in P_5}(82-c_p)s_p&\ge -6249696814755141851/500000000000000,\\
      20000 r_x&\le82\cdot10.76685-\sum_{p\in P_5}(82-c_p)s_p .
 \end{aligned}
\]
This gives (2). No smooth kernel approximation enters the inequalities.

## 2. Reduction to the square and its nearest neighbors

Assume \(H\ne0\). Define
\[
       J=G-a I,\qquad w=\frac{J H}{\lambda-aH}
                         =\frac{r-aH}{\lambda-aH}.
\]
Here \(J H\) denotes applying J to the function H. All kernel entries of J and all values of w are strictly positive. We claim
\[
    \sum_y G(x-y)H_y w_y\le\lambda w_x .
\]
Moving the diagonal term to the other side reduces this exactly to \(J[H(w-1)]\le0\). Since \(H=\frac12\sum_p s_p 1_{A(p)}\), it suffices on each square A to show
\[
                          \sum_{y\in A}J(x-y)(w_y-1)\le0                     \tag{3}
\]
for all x. This left side is harmonic in x outside A and its immediate neighbors and tends to zero. Thus it suffices to check the three types of rows up to symmetry
\[
   (g_0-a,g_1,g_1,g_{11}),\quad(g_1,g_2,g_{11},g_{21}),\quad
   (g_1,g_{11},g_{11},g_{111}) .
\]
They correspond to a corner, an outward in-plane neighbor and a transverse neighbor.

For each entry use
\[
             w_y-1\le d(H_y)=
           \frac{\min(K,R_0+R_1 H_y)-aH_y}{\lambda-aH_y}-1 .
\]
Both branches are increasing and convex on \([0,P]\), by \(K>\lambda,\ R_1>a\). Thus the worst sum may use \(\sum H_y=T\). Split each of the four intervals at \(\min(P,(K-R_0)/R_1)\). On each resulting polytope a maximum occurs at a vertex with at least three coordinates at endpoints. The fourth is determined by the sum. Use all permutations. In each term use the upper Green entry for positive d and the lower for negative d. This certifies (3) in 864 rational comparisons per lattice including repetitions. Consequently the claimed bound holds. Schur's test on the positive set with vector \(\sqrt H\,w\) gives \(\|\sqrt H\, G\sqrt H\|\le\lambda\), first on finite submatrices. Energy duality, then the reverse triangle inequality for covariant tests, proves the first part of (1).

## 3. A positive solution with a uniform ceiling

Write \(Tf=G(Hf)\) in this section only. By (2),
\[
 T1=r\le Cw,\qquad C=\lambda\cdot .227/(.227-a),\qquad
 w\le Z=(K-aP)/(\lambda-aP).
\]
Indeed \(r-aH\ge(1-a/.227)r\), and the upper estimate for w uses \(K>\lambda\). Thus \(T^n1\le C\lambda^{n-1} w\) for \(n\ge1\). At \(t=3/2\),
\[
                \sum_{n\ge0}t^n T^n1
                        \le 1+\frac{t C Z}{1-t\lambda}<M.
\]
The sum equals the product expectation in (1). Expand every factor geometrically. Order the marked walk times nondecreasingly, allowing equality, and use \(G=\frac18\sum_{k\ge0}(\mathrm{Adj}_4/8)^k\) including \(k=0\) between successive marks. All terms are nonnegative. The resolvent identity gives the equation for \(\Phi\). Also \(\Phi-1\le t M G H\to0\). Uniqueness among bounded solutions tending to one follows by subtracting the two Green equations (the harmonic difference at infinity vanishes) and iterating T. For \(H=0\) take \(\Phi=1\).

This uniform choice of weight treats the squared amplitude potential. It does not pay the leading term linear in U in the Wilson comparison. In particular (1) cannot be added at full strength to the linear estimate of LXXX using the same energy twice.

## 4. Reproduction

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `FourCorners.md` run

    python3 -E -B -O -W error greenpatch.py

Use the argument `tail` to start from LXXX. The three signed dual files are quadV.xz, quadC.xz and vertexG.xz. The remaining Green and endpoint tests in fourpoints.py can also be run separately. The new part only needs LXXX and the elementary walk recurrence of LXXXII.
