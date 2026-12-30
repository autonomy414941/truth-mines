# The square-root test LXVIII. A shifted triangle estimate for powers of the amplitude and a second scalar inequality

On the full unit lattice with finite action, or a periodic box, assume Wilson SU(2) stationarity and a chord cap \(0<m\le .10\). Let
\[
 H_x=U_x^2=\tfrac14\sum_{p\ni x}|1-P_p|^2,\quad J=\sum H_x^{3/2},\quad Q=\sum H_x^2,\qquad
 I_U=\sum_{\{x,y\}}\frac{(H_y-H_x)^2}{2(U_y+U_x)},\qquad C=8/\sqrt6 .
\]
Count unoriented edges once and use zero over zero equal to zero. Write \(D=\sum D_x\) for the nonnegative Jacobi and in-plane energy of LVI. Then
\[
 \boxed{\quad D+2.244\,c\, I_U\ \le\
       CJ+\left[\tfrac23+c C (1+.604m)\right]Q\qquad (0\le c\le1.65).\quad}        \tag{1}
\]
For example one can substitute \(D\ge I(H)/.738651\) at cap .082 from LXV. Both gradient terms are jointly convex in the pair of densities by the convexity and denominator monotonicity of a quadratic divided by a positive variable. The weighted term in (1) requires no nonzero lower bound on either density and no edge-ratio cap. This estimate concerns a positive power of U. It does not assert a comparable result for inverse powers or a stationary exclusion at .10.

## 1. A Hölder estimate that keeps the shifts

Use the corner notation of LI, §1. Denote by \(\mathcal C_x\) the signed-corner mean of the shifted price in LI (1), distinct from the unshifted \(C_0(x)\). The shifted price has a triangle term and a nonnegative term in products of squared chords. Write \(Y_{ij}=\ell_{ij}^2=|1-P_{ij}|^2=2y_{ij}\). For distinct axes i,j,k the argument of \(S_k\tau\) is shifted across the k-edge, with the k sign reversed. The two planes ik and jk are shared.

For any \(0\le r\le3/2\) one has
\[
  \boxed{\quad\sum_x H_x^r |\mathcal C^{\rm tri}_x|
                 \le C \sum_x H_x^{3/2+r} .\quad}                              \tag{2}
\]
In fact the proof works with the sum of the absolute values of all individual triangles in this term. At \(r=0\) take the weight one. No stationarity is needed for (2).

Fix x, the axis k and its sign s, and put \(y=x+s e_k\). Define
\[
 p_i=\mathbf E_{\sigma_i}Y_{ik}(x;\sigma_i,s),\quad
 P_{ks}=\sum_{i\ne k}p_i,\quad
 P_k=\mathbf E_s P_{ks},\qquad Q_k=H_x-P_k .
\]
In particular \(P_{ks}(x)=P_{k,-s}(y)\), and \(\sum_k P_k=2H_x\). After transferring the shifts onto the weights by the edge involution and bounding a triangle by the product of the three chords, the left side of (2) is bounded by
\[
 4\sum_{x,k}\mathbf E_s H_y^r
       \sum_{i<j,\ i,j\ne k}\sqrt{p_i p_j\,\mathbf E Y_{ij}}
       \ \le\ \frac4{\sqrt3}\sum_{x,k}\mathbf E_s P_{ks} H_y^r\sqrt{Q_k}.
\]
Here the coefficient four comes from two orders and the factor \(1+F_i\) in LI. Use Cauchy in the independent i,j signs, then over the three pairs with \(\sum_{i<j}p_i p_j\le P_{ks}^2/3\).

Apply Hölder in the measure with weights \(P_{ks}\), with exponent \(1+2r\) on \(\sqrt{Q_k}\) and the conjugate exponent on \(H_y^r\). For the latter integral, when \(r>0\), the edge involution gives precisely \(2\sum_x H_x^{3/2+r}\). For the former put \(a=1/2+r\). One has at each site
\[
       \sum_k P_k (H_x-P_k)^a \le 2^{1-a} H_x^{1+a}.
\]
Indeed the tangent at \(1/2\) to \(z(1-z)^a\) majorizes it throughout \([0,1]\). For \(a\le1\) use concavity. For \(1<a\le2\) the graph is concave up to \(2/(1+a)\) and then convex, and the tangent value at 1 is nonnegative. These two integrals give (2), including the case \(r=0\) without using the second factor of Hölder.

At \(r=1/2\) there is an exact expression for two losses in this estimate. The right side of (2) minus the final upper estimate before Hölder equals
\[
   \frac4{\sqrt6}\sum_x\left[
       \sum_k (P_k-H_x/2)^2+
       \sum_k\mathbf E_s P_{ks}\,(\sqrt{Q_k}-U_y/\sqrt2)^2\right].               \tag{3}
\]
Expand the square and use the same involution.

## 2. The products of squared chords

For the remaining term write the shared edge as j with sign s. Let \(R_{k|j}(x,t)=\sum_{i\ne j,k}\mathbf E_{\sigma_i}Y_{ik}(x;\sigma_i,t)\). Define the sum \(\mathscr E\) over sites, ordered axes \(j\ne k\), and the mean over their signs \(s,t\), with density \(Y_{jk}(x;s,t)\). As before \(y=x+s e_j\). Then
\[
        \sum_x U_x \mathcal C^{(4)}_x
                       =\tfrac12\mathscr E[(U_x+U_y)R_{k|j}] .
\]
This follows from the six orders in the product \(y_i(y_j+S_j y_j)\) of LI by the j-edge involution. At a site the unweighted full product \(\mathscr E_x R_{k|j}\) is at most \(\min(4H_x^2/3,Cm H_x^{3/2}/2)\) by the graph estimate XLVII (2), using the site incidence in XLIX. Use the second price on \(U_x\). For \(U_y\) use Cauchy with \(\mathscr E U_y^2=2Q\) and \(\mathscr E R_{k|j}^2\le2m^2\mathscr E R_{k|j}\le8m^2 Q/3\). Hence
\[
             \sum U_x\mathcal C_x\le C(1+(1+\sqrt2)m/4)Q .                     \tag{4}
\]

## 3. Weighted currents on the same lattice

Use the signed-sine expansion, local modes, and notation \(g_{ji},M_{ji},f_{xi},Y_{xi}\) of LVI, with \(f_{xi}=4\sum_{j\ne i}\mathbf E_{\sigma_j}|g_{ji}|^2\) and \(Y_{xi}=\mathbf E\sum_{j\ne i}y_{ij}^2\). The two-faced corrections \(T_{xi}^s\) of LVII (5) satisfy
\[
                  T_{xi}^s-T_{yi}^{-s}=H_y-H_x,\qquad y=x+s e_i.
\]
Put \(q=4/5\) and
\[
       v_i(s)=(U_y/U_x-1)/q=b_i+s d_i,\qquad
       D'_x=D_x+\tfrac q2\sum_i b_i f_{xi}.
\]
At \(U_x=0\) use v zero. The currents and \(f_{xi}\) vanish there, and \(D'_x\) may be nonzero. Since \(q b_i\ge-1\), we have \(D'_x\ge D_x/2\). LVI (2) with weight U and the endpoint law give
\[
 \begin{split}
  \sum U\mathcal C&=\sum U D'+I_U-\tfrac12\sum_{x,i}Y_{xi}L_i U_x,\\
  \sum_{x,i} U_x\mathbf E_s v_i T_{xi}^s&= I_U/q,\qquad
  \sum_{x,i} U_x H_x\mathbf E_s v_i^2=I_U/q^2 .
 \end{split}                                                                   \tag{5}
\]
Here \(L_i U_x=2U_x-U_{x+e_i}-U_{x-e_i}\). In the second line use \((H_y-H_x)/(U_y+U_x)=U_y-U_x\) and pair endpoints, including when one value is zero. The sign and size of the extra term in \(D'\) matter.

## 4. A linear cancellation and its verification

Use the polynomial \(P_e\) of LXV §3 and the shared squared color norms \(W_{is}\) there. With \(e=.177,\ l=.6283174864\) our new pointwise inequality for \(1+qv_i(s)\ge0\) is
\[
 P_e+3q\sum_{i,j\ne i}\mathbf E_{\sigma_j} b_i|g_{ji}|^2
          +l\sum_i\mathbf E_s v_i W_{is}
 \ \ge\ .10\sum_{k,i<j,\ i,j\ne k}\mathbf E |v_i v_j|\,|V_{ik}\times V_{jk}| .     \tag{6}
\]
At the v of §3 the last term on the left sums to zero **with weight U**, since \(U_x v_i(s)=(U_y-U_x)/q\) and \(W_{is}\) is shared. At a zero site the shared norm vanishes, so this cancellation also holds there. No upper bound on v is imposed.

For clarity about the certificate, the right side is first replaced by the quadratic majorant R of LXV (6), using the two new triangular matrices in rootweight.py. Write \(\mathcal P\) for the left side of (6). For \(T_{isjr}\) the six-component arrays of LXV §3 with \(r=\sigma_j\), rootweight.py checks that
\[
     (1+\tfrac14\sum_i(b_i^2+d_i^2))(\mathcal P-R)
       -\sum_i\sum_{j\ne i}\mathbf E_{s,r}(1+qv_i(s))|T_{isjr}|_{C_1}^2
\]
is a sum of squares, with \(C_1\) positive definite, the six-by-six matrix on the last line of extra_data. The factor in front of the first parenthesis is essential to this identity. The proof uses the same 17 independent variables per color, sign blocks and coefficient re-expansion as LXV. After homogenization all identities and the positive tests are checked in integers. The three-color comparison via the ordered cross-product matrix is invariant under a common color rotation as in LXIII.

We spell out the use of (6). Define \(a=\tfrac23(1+.177+7m^2/8)\) and \(\delta=m^2/(2-m^2)\). Using the triple zero-sum projection of LVII and the opposite-triangle estimate of LXIII as in LXV §4, the extra \(3q\) term replaces \(D_x\) by \(D'_x\) since \((2/3)3q\sum_j b_i \mathbf E |g_{ji}|^2=q b_i f_{xi}/2\). Before the real-part correction the right side of the current comparison is \(a H_x\sum_i\mathbf E_s v_i^2\) plus the linear cancellation times \(2/3\). The correction has norm at most \(\delta\sqrt{H_x\sum f_{xi}}\le\sqrt2\delta\sqrt{H_x D'_x}\) by LVII. Sum with weight U in (5), writing \(D'_U=\sum U D'\), to obtain
\[
       (2q-a)I_U\le q^2 D'_U+2q\sqrt2\delta\sqrt{I_U D'_U},
       \qquad D'_U\ge 1.244\, I_U .
\]
For the last implication use the worst m, namely .10. The estimates are summable by finite overlap, \(I_U\le\sum_{x,i} (U_x^3+U_{x+e_i}^3)\), and Cauchy. In the auxiliary certificate the polynomial identities are applied locally before discarding the extra squares and the positive multiplier.

Finally \(\tfrac12\sum_iY_{xi}L_i U_x\le2 U_x(H_x-E_x)\) with E the squared-sine mean. Equations (4) and (5) give \(2.244 I_U\le C(1+.604m)Q+2\sum U(H-E)\). Combine with LXVII (1) to get (1) here. In particular the entire last price is paid for \(2c\le3.3\).

Run python3 rootweight.py and python3 rootshift.py. The second, with sharpforce.py, checks the linear cancellation for positive rational weights and the regrouping in §2 on 208 unoriented edges of rational off-shell tori. The first is the exact local polynomial certificate, independent of the two numerical fixtures.
