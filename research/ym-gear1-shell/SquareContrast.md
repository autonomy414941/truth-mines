# The square-root test LXXXIX. A four-corner contrast and the resolvent at five thirds

On the full \(\mathbb Z^4\) assume Wilson stationarity, SU(2), \(s_p=1-\Re P_p\) with half trace, \(S=\sum s_p\le12\pi^2/11\). As in LXXXIII let \(A(p)\) be the four vertices or the four incident four-cube centers of p, in either case forming a square. Put \(H=\tfrac12\sum s_p1_{A(p)}, L=8-\mathrm{Adj}, G=L^{-1}, r=GH\), writing r for a function. For simple random walk X,
\[
 \boxed{\quad H\le \lambda L\quad\text{as quadratic forms},\qquad
 \Phi_x=\mathbf E_x\prod_{n\ge0}(1-5H_{X_n}/24)^{-1}<M .\quad}             \tag{1}
\]
Use \((\lambda,M)=(4/7,33)\) on vertices and \((119/200,188)\) on four-cubes. Thus \(L\Phi=(5/3)H\Phi,\ \Phi\to1\) and the positive weight \(\Phi^{-2}\) stays above \(M^{-2}\). The energy estimate also holds with metric covariant differences. This comparison concerns H. It still needs a kinetic inequality to rule out a stationary solution.

## 1. Simultaneous constraints on the Green potential

Use the following ceilings
\[
 H_i\le P,\qquad r_i-.084H_i\le B,\qquad
             \textstyle\sum_{i\in A(p)}r_i\le4R\quad\text{for every p}.
\]

| lattice | P | B | R | subtraction a below |
|---|---:|---:|---:|---:|
| vertex | 1.86456 | .464741 | .485773 | .066 |
| four-cube | 2.10152 | .479902 | .493717 | .063 |

For P and B use the two five-shell geometries of LXXX with \(s_p\le.35,\ D_e\le1.34,\ C_p\le4.36\), where D sums faces at a link and C sums D over a square's edges. The inputs are LXXXVII and the first comparison of LXXXVIII. No maximization constraints are imposed on the marked vertex or four-cube. Use the objective \(-2H_i\) first. For B use LXXXIII §1 with 84000 subtracted in millionths whenever a corner is i, before division by 100 and rounding upward. Omitted faces cannot meet i, so the tail coefficient stays 82. Use \(S<10.76685\).

For R take the four-shell face system of LXXXIII for an arbitrary square with \(s_p\le .40,\ D_e\le1.50,\ C_p\le4.75\). Use the 16-entry coefficients of LXXXV §1, including the same exterior comparison, divisor 250 and tail 236. Here all variables are from an **unweighted** group average with fixed marked face. In particular the code calls Weave, with its ordinary scalar and stationarity comparisons. The charged sum bounds \(\sum_{i\in A}r_i/4\) directly. A bound only after weighting the mark by the action would not imply this assertion for each p.

## 2. One small corner forces a smaller total

For every such square A and corner i, with opposite k, we have
\[
   \sum_{y\in A}r_y-6r_i\le .04 S/2+.191H_k\le C,\qquad
         C=.04(10.76685)/2+.191P.                                          \tag{2}
\]
Indeed for any unit source square F let \(v_y=\sum_{z\in F}G(y-z)\). With F ranging over squares touching A or a nearest neighbor of A, the upper bounds on \(\sum_{y\in A}v_y-6v_i\), in millionths, are 39774 when k is outside F and 230454 when it belongs to F. The rational check uses LXXXII for the Green kernel and subtracts 140 in the lower estimate for \(v_i\). For each fixed orientation the difference with \(.191\,1_{k\in F}\) is harmonic in the translation of F outside the checked set, and tends to zero at infinity. The maximum principle gives the bound .04 everywhere. Sum with weights \(s_p/2\) to prove (2).

We have also
\[
    .227H_i\le r_i\le F_0+D H_i,\qquad
     F_0=.339711,\quad D=.164418,\quad r_i\le K=B+.084P.
\]
These use \(.063103(10.76685)/2<F_0\) and the incident and nonincident estimates of LXXXIII.

## 3. Proof of the form inequality

For nonzero H set \(J=G-aI,\ w=(r-aH)/(\lambda-aH)\). The three types of rows of J on A at a corner, an exterior in-plane neighbor and a transverse neighbor are strictly positive. All other rows follow by harmonicity and decay. As in LXXXIII it suffices to show
\[
                       \sum_{y\in A}J(x-y)(w_y-1)\le0 .                      \tag{3}
\]
Indeed after summing with weights \(s_p/2\), (3) gives \(G(Hw)\le\lambda w\). The vector \(\sqrt H w\) on the positive set then gives (1) by Schur comparison and energy duality.

For \(z=r_y\), bound \(w_y-1\) above by
\[
 d(z)=\frac{z-\lambda}{\lambda-a h(z)},\quad
 h(z)=\begin{cases}
       \max(0,(z-F_0)/D,(z-B)/.084)&z<\lambda,\\
       P&z\ge\lambda .
       \end{cases}
\]
This is continuous increasing and convex on each piece. Below \(\lambda\) each branch follows by differentiation since \(a<D,\ a<.084\), and both intercepts are positive. Above \(\lambda\) the function is affine.

In the numerical maximization we may raise the four z's to total \(4R\) while respecting \(z\le K\) and imposing the floor \(z\ge(4R-C)/6\). In fact (2) implies that if the original total was T, each coordinate falls short of that floor by at most \((4R-T)/6\). Filling all four costs at most two thirds of the deficit. Finish by \(K>R\). Split the intervals at \(F_0,\lambda\) and the crossing of the two affine lower bounds, keeping the endpoints. At a maximizing vertex of one of the resulting polytopes three coordinates are endpoints. For each admissible fourth coordinate use the rearrangement inequality to pair the largest d's with the largest row entries. Use the Green upper bounds on nonnegative scores and subtract 35 units on negative scores. In units of \(10^{-6}\) both maxima are below \(-40\). This proves (3).

Finally \(r\le \lambda .227w/(.227-a),\ w\le Z=(K-aP)/(\lambda-aP)\). For \(t=5/3\), \(t\lambda<1\), and
\[
                 1+\frac{t\lambda .227 Z}{(.227-a)(1-t\lambda)}<M .
\]
The positive series for the product, including coincident walk times, is bounded by this number as in LXXXIII §3. This proves the remaining claims.

## 4. Verification

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `SquareContrast.md` run

    python3 -E -B -O -W error squareform.py tail

Omit tail to replay the preceding bounds as well. Use algebra for the Green table, the contrast, the row comparisons and the final product estimate alone.
