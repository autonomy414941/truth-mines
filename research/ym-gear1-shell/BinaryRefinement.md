# The square-root test LIX. Binary refinement with a nonlinear flux and a full-lattice exclusion through chord .05

The one-shell site current of LVII controls the edge cost of the actual squared curvature. Here we improve the scalar implication in LVIII. The key is to pay most of the cubic interpolation loss by the decrease of the edge cost under a specific subdivision. A first-order transfer of the edge test alone gives the wrong sign. We use a quadratic and a cubic correction and certify both local inequalities by integer arithmetic.

## 1. Statement

For nonnegative data \(H\in\ell^1(\mathbb Z^4)\), write
\[
 J=\sum H^{3/2},\quad U=\sqrt H,\qquad
 I=\sum_{\{i,j\}}\frac{(H_j-H_i)^2}{2(H_i+H_j)}
\]
with unordered nearest-neighbor edges and value zero at \(0/0\). If \(g>0,\ g\ge .074184\|U\|_2\) and \(3\|U\|_\infty/(8g)\le .134\), then
\[
                  \boxed{J\le g I+\frac{3}{8g}\sum H^2.}                      \tag{1}
\]
In particular for \(\sum H\le 24\pi^2/11\), \(\sup H\le 6(.05)^2\), \(H\ne0\), use \(g=.344247\) and \(\sum H^2\le\sqrt6(.05)J\) to obtain \(J/I<.39726\).

Consequently a stationary SU(2) Wilson field on the unit infinite lattice with
\[
      \sum_{p}(1-\Re P_p)\le12\pi^2/11,\qquad \sup_p|1-P_p|\le .05
\]
is flat. Use one copy of each plaquette and the normalized real trace. Indeed take \(H_x\) equal to the sum of squared plaquette chords on the site star divided by four. Its sum and cap obey the bounds just used. For a nonflat solution LVII (1)–(2) with \(m=.05\) would give
\[
 J/I\ \ge\ \frac{\sqrt6}
 {8(1+m/2)(\sqrt{(2/3)(1+.09843924+m/2+m^2/8)}+m^2/(2-m^2))^2}
 >.39758 .
\]
No comparison of neighboring curvature ratios or splitting by chirality is needed. This improves the direct site-current result, not the larger threshold from a separate chiral analysis.

## 2. The one-dimensional assertion

In one dimension use the same sums I and J. Set \(n=8,\ \mu=3n/64=3/8\), \(p_k(j)=2^{-k}\binom{k}{j}\), zero outside the support, and
\[
              Y_j=(SH)_j=2\sum_i p_n(j-2i)H_i .
\]
The row weights sum to one and the column weights to two. We prove, whenever \(\lambda\ge0,\ \lambda\|U\|_\infty\le l=.134\),
\[
 \frac{\lambda}{\mu}(J(H)-J(Y)/2)
       \le I(H)-2I(Y)+B\lambda^2\sum H_i^2,\qquad B=1/2.                        \tag{2}
\]

For \(\phi(a,b)=(a^{3/2}+b^{3/2})/2-((a+b)/2)^{3/2}\) define
\[
 A(a,b)=\frac{\phi(a,b)+(n-2)(\phi(a,m)+\phi(m,b))}{2\mu},
                     \qquad m=(a+b)/2.
\]
Then \(J(H)-J(Y)/2\le\mu\sum_i A(H_i,H_{i+1})\). The two-bit subdivision inserts arithmetic midpoints. Each of the next six bits averages adjacent entries. The loss on one such averaging with the refined half weights is half the sum of \(\phi\) on its edges. This sum cannot increase on subsequent averaging. Indeed \(\phi\) is jointly convex since the inverse second derivative of \(a^{3/2}\) is concave, by weighted Cauchy in the Hessian and continuity to the boundary. The midpoint insertion itself costs exactly half the original sum of \(\phi\).

## 3. Transfer of a fine-edge test

Choose real \(R_j\) with \(|R_j|\le2\). The supremum of
\[
         \sum_j R_j(Y_{j+1}-Y_j)-R_j^2(Y_j+Y_{j+1})/4
\]
(where the sum includes both terms) is \(2I(Y)\). It is attained by \(R_j=2(Y_{j+1}-Y_j)/(Y_{j+1}+Y_j)\). The expression equals
\[
 \sum_i H_i (G_{i-1}-G_i-Q_i),\qquad
 G_i=\sum_j p_{n-1}(j-2i-1)R_j,\quad
 Q_i=\sum_j p_{n+1}(j-2i+1)R_j^2 .                                             \tag{3}
\]
This follows by taking the first difference of the mask. We use the maximizing R.

At site i put \(N=n+1=9\). Let \(X,y,z,w\) be the first four coefficients of the following expansion of the local fine test. Evaluate \(R_{2i-1+K}\) at the number K of plus signs of N independent fair signs. Take its expectation times the product of the first \(j\) signs, for \(j=0,1,2,3\). Orthogonality, counting subsets of each size, gives
\[
 Q_i\ge X^2+9y^2+36z^2+84w^2.
\]
With \(d=X+z\),
\[
 a=G_i=d+2y,\qquad b=G_{i-1}=d-2y .
\]
These are the conditional means given two plus or two minus signs. Fix \(c=.1\) and form
\[
 f=(y+w)/2+z+ca^2,\quad j=(y+w)/2-z+cb^2,\qquad F_i=af,\quad F_{i-1}=bj .
\]
The letter j in this display denotes a scalar. These definitions agree across each shared edge. In fact \(2(f-ca^2)\) is the conditional expectation of the fine test times a third sign given two plus signs, and the analogous formula for \(2(j-cb^2)\) uses two minus signs. Their fine indices coincide on the shared edge. Write \(r_i=G_i-F_i,\ \tau_i=f\), so \(r_i=G_i(1-\tau_i)\), including when \(G_i=0\).

For each coarse edge set \(s_i=(H_{i+1}-H_i)/(H_{i+1}+H_i)\). Completing the square in the original edge expression gives the exact identity
\[
 I(H)-2I(Y)
 =\sum_i H_i[Q_i+F_i-F_{i-1}-(r_i^2+r_{i-1}^2)/2]
  +\tfrac12\sum_i(H_i+H_{i+1})(s_i-r_i)^2 .                                    \tag{4}
\]
The first bracket is bounded below by
\[
 D=7y^2+37z^2+84w^2+2yw+c(a^3-b^3)
          +a^2 f+b^2 j-(a^2 f^2+b^2 j^2)/2 .
\]
This follows by substituting the orthogonality estimate. The sign of \(F_i-F_{i-1}\) matters.

## 4. Two local polynomial checks

Use constants
\[
 (\alpha,\beta,k,h,p,q)=(.9226,.2035,.3441,.1709,-1.0533,6),\qquad \rho=1/(2l),
\]
and
\[
 L(G,t)=-\alpha G-\beta G^3-kG^2+hG^4+pG^2t+qG^2t^2 .
\]
All terminating decimals are exact. We use the following inequalities.

* On an edge \(A_0,A_1\ge0,\ s=(A_1-A_0)/(A_1+A_0),\ |G|\le2,\ t\in\mathbb R\),
\[
 A(A_0,A_1)\le
 A_0^{3/2}L(G,t)+A_1^{3/2}L(-G,t)
       +\rho(A_0^{3/2}+A_1^{3/2})(s-G(1-t))^2.                                 \tag{5}
\]
* At a site, for \(|d|+2|y|\le2,\ z,w\in\mathbb R,\ 0\le x\le l\),
\[
                     D-x[L(a,f)+L(-b,j)]+Bx^2\ge0.                              \tag{6}
\]

Indeed normalize \(A_0+A_1=2\) in (5), the all-zero case being trivial. Set
\[
 u=1-2t_0-t_0^2,\quad v=1+2t_0-t_0^2,\quad S=1+t_0^2,\quad
 (\sqrt{A_0},\sqrt{A_1})=(u,v)/S ,
\]
using \(|t_0|\le\sqrt2-1\). Thus \(s=4t_0(1-t_0^2)/S^2\). In \(2\mu A\) the term \(-(n-2)[(1+s/2)^{3/2}+(1-s/2)^{3/2}]\) can be bounded above by truncating at degree eight, since every higher even coefficient inside the brackets is positive. The rest of \(2\mu A\) is \((n-1)(A_0^{3/2}+A_1^{3/2})/2+n-3\). Complete the square in the free variable \(Gt\), multiplying by \(\rho+q\) and clearing the positive denominator by \(S^{16}\). The checker verifies the resulting polynomial on \(|t_0|\le .414214,\ 0\le G\le2\). The opposite G follows by exchanging endpoints. Enlarging the interval refers only to the polynomial.

For (6) write the left side as \(F+r z+s' w+A' z^2+2Czw+D'w^2\). The positive diagonal \(37,84\) in the quadratic part is reduced by
\[
 (1/2+xq)[a^2(z+w/2)^2+b^2(-z+w/2)^2]
    \le (1/2+lq)\,8(5/4)(z^2+w^2).
\]
The quadratic part therefore stays positive definite. Check
\(4(A'D'-C^2)F-D'r^2-A'(s')^2+2Crs'\ge0\).
It is even in d. Substitute \(y=\pm v,\ d^2=4(1-v)^2u,\ x=l w_0\) on the unit cube.

Both sign tests use the same finite procedure. Scale variables to unit intervals, separating signs first. Divide the box into charts by the largest coordinate r, keeping ties in both charts. Write the other coordinates as r times unit variables, then divide the polynomial by \(r^2\), checking that there are no lower terms and using continuity at zero. In each coordinate of degree n convert power coefficients to Bernstein coefficients with entries \(\binom{i}{j}/\binom{n}{j}\) for \(j\le i\). Nonnegative coefficients suffice. Bisect cyclically by the midpoint de Casteljau recursion when necessary. The two scripts clear common denominators and check every leaf using integers. There are 24 leaves for (5) and 136 for (6).

Now sum (5) with \(G=G_i,\ t=\tau_i\) and multiply by \(\lambda\). The last term is paid by the second sum in (4) since \(\lambda\rho\sqrt{H_i}\le1/2\). At site i the other two contributions combine as \(\lambda H_i^{3/2}[L(a,f)+L(-b,j)]\). Use (6) at \(x=\lambda\sqrt{H_i}\) and the first sum in (4). This proves (2).

## 5. Passing to four dimensions and to the limit

Start with unit edges. At a mesh of side \(h_0\) refine one coordinate at a time, with cell volume equal to the product of the four current spacings. Use sums with this volume weight and with an additional inverse squared spacing on each direction of I. Take \(\lambda=\mu h_0^2/g\) in the direction being refined. The other three directional costs cannot increase by convexity of \((a-b)^2/(a+b)\) and the column sums. The supremum and the weighted sum of \(H^2\) also cannot increase. Thus each direction costs at most \(B\mu^2 h_0^2\sum H^2/g\) in the increase of \(gI-J\), where the sum on the right is the original one. The four directions and all dyadic levels cost at most \(3\sum H^2/(8g)\).

For finite support, the refined step densities, translated to center the masks, converge uniformly to H synthesized with the product of centered cardinal splines of order eight. In one direction the normalized refinement of a point mass after r levels is the law of the sum of eight independent uniform binary fractions of r bits. Adding a uniform mesh cell to one fraction makes it continuous uniform. Convolving with the next discrete fraction gives the triangular spline up to \(O(2^{-r})\) uniformly by interval counting. Couple the remaining fractions to continuous uniforms within \(2^{-r}\) and use the Lipschitz bound on the triangle. Tensorize and sum the finitely many translates.

If the limiting density is F then
\[
            \int|\nabla\sqrt F|^2\le\liminf I_{\rm refined}.
\]
For example, add a positive constant \(\epsilon\) to each density on a fixed box. This lowers I. Its summands now differ from the squared differences of square roots by a relative factor tending uniformly to zero by uniform convergence and continuity. Apply weak lower semicontinuity to the difference quotients, testing with compactly supported smooth functions, and let \(\epsilon\) decrease to zero. The same argument applied to \(\sqrt{F+\epsilon}-\sqrt\epsilon\) avoids any constant at infinity. The energy sequence is bounded by (2) and the bounded weighted cubics. The cubic integrals converge and the mass is preserved. Apply the continuum inequality \(\int |f|^3\le .074184\|f\|_2\int|\nabla f|^2\) from the discrete Lane–Emden floor III to \(f=\sqrt F\). Hence \(\liminf(gI_{\rm refined}-J_{\rm refined})\ge0\), proving (1). General data follow by truncation since each initial edge summand is bounded by half its endpoint sum.

Run coarseflux.py and refineflux.py with bernscore.py in the same directory, standard Python. The first is the sign certificate. The second checks the binomial moments, the orientation and coefficients in (3)–(4) on rational periodic data and the final comparison. The separate continuum and site inputs can be reproduced with gnball.py and siteflowcert.py respectively. No probability of a large-field event or infinite-volume transfer contraction follows from the chord cutoff alone.
