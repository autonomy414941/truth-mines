# The square-root test LXIII. Paying the opposite triangle by a joint color and site certificate

On the integer site lattice we improve the necessary scalar condition of LVII. The pin in LVII and Theorem 16 of w-2c0c's 051240Z audit applies to the real scalar polynomial alone. The sharp witness there has just one color. In particular the large contribution from three independent colors at the **opposite** corner should not be added to that pin without a further test. We prove a joint bound, with the orientation on the opposite face left arbitrary.

## 1. Result

Use LVII's notation at chord cap \(m=.069\). On any stationary site star with the corresponding cap on the opposite faces,
\[
 \tfrac12\sum_{i,s}|T_{xi}^s|^2\le K H_x D_x,\qquad
 K=\left[\sqrt{\tfrac23(1+.1085+7m^2/8)}+\frac{m^2}{2-m^2}\right]^2
       <.74590 .                                                              \tag{1}
\]
Here H is the mean over inward signs of the sum of the six squared plaquette chords, D the sum of squared in-plane and fundamental Jacobi derivatives of XLIX, and T the eight endpoint currents of LVII, with \(T_{xi}^s-T_{x+se_i,i}^{-s}=H_{x+se_i}-H_x\). In particular at arbitrary positive site weights \(\eta\),
\[
 \sum_{\{x,y\}}\frac{(H_x-H_y)^2}{2(H_x/\eta_x+H_y/\eta_y)}
      \le K\sum_x\eta_x D_x .
\]
If \(S_{\rm def}\le12\pi^2/11\) on the full \(\mathbb Z^4\), every nonflat stationary solution under the cap requires
\[
  \frac{\sum H^{3/2}}{\sum_{\{x,y\}}(H_x-H_y)^2/[2(H_x+H_y)]}
  \ \ge\ \frac{\sqrt6}{8(1+m/2)K}>.39679 .                                    \tag{2}
\]
Use zero at \(0/0\). This follows as in LVII by the unweighted Jacobi identity. The previous price at this cap was just above .38952. The sharper condition is still a necessary test.

## 2. The mixed polynomial

Write \(v_i(\sigma_i)=b_i+\sigma_i d_i,\ V_i^2=b_i^2+d_i^2\) for the test and
\[
 V_{ik}=\sigma_i\sigma_k\operatorname{Im}P_{ik}
       =c_{ik}+\sigma_i u_{ik}-\sigma_k u_{ki}+\sigma_i\sigma_k f_{ik}
       =M_{ki}+\sigma_i g_{ki}.
\]
Thus c and f are skew, and the columns of u and f have vanishing sum by stationarity. For a real parameter t put \(z_{ki}=d_i M_{ki}+b_i g_{ki}\),
\[
 \begin{split}
 P_e={}&e\Big(\sum_i V_i^2\Big)\mathbf E\sum_{i<k}|V_{ik}|^2\\
   &+\sum_k\mathbf E_{\sigma_k}\bigg[
       \sum_{i\ne k}\big(6t^2|g_{ki}|^2-6t d_i M_{ki}\cdot g_{ki}
             +V_i^2(|M_{ki}|^2+|g_{ki}|^2)\big)
       -\sum_{\substack{i<j\\ i,j\ne k}}z_{ki}\cdot z_{kj}\bigg].
 \end{split}
\]
The following strengthened inequality is the main certificate:
\[
  \boxed{\quad P_{.1085}\ \ge\
       .069\sum_{k}\sum_{\substack{i<j\\i,j\ne k}}
                   \mathbf E\, |v_i v_j|\,|V_{ik}\times V_{jk}|. \quad}         \tag{3}
\]
This is purely algebraic on the 17 modes per color, with no smallness condition.

To see why (3) is useful, consider the fundamental triangle \(S_k\tau\) of LVI (4) at the other end of the k-link. Gauge the three emanating links at that end to identity. The three transport differences in the real trace are then quaternions with real parts \(y_i,y_j,y'_k\), imaginary parts X,Y,Z, in cyclic order up to reversals. The two planes containing k are the shared ones, so \(|X\times Y|=|V_{ik}\times V_{jk}|\) by the common adjoint transport and possible signs. Put \(\ell_i,\ell_j\) for their chord lengths, \(y_i=\ell_i^2/2\) and likewise for j. By quaternion multiplication,
\[
 \begin{split}
 |S_k\tau-y_i y_j|
   &\le m|X\times Y|+y_i y_j|1-y'_k|
            +y'_k|X||Y|+m(y_i|Y|+y_j|X|)\\
   &\le m|V_{ik}\times V_{jk}|+(7m^2/4)\ell_i\ell_j .
 \end{split}
\]
The third imaginary part is otherwise unrestricted. After the test factors and sign mean, the last length sum costs at most \(H_x\sum V_i^2/2\). Indeed condition on the shared sign, use Cauchy in the two other signs, then in the shared sign. With \(q_{ik}=(\mathbf E\ell_{ik}^2)^{1/2}\) and \(q_{ii}=0\), the resulting sum \(\sum_k\sum_{i<j} V_i V_j q_{ik}q_{jk}\) is at most half of \(H_x\sum V_i^2\) by the two bounds \(B\le A,\ 2B+A\le3/2\) of LVI §3 in unit normalization. Take \(V_i\ge0\) here.

Use LVII §2 at \(t=1\). The projection of the transverse test has exactly the off-diagonal term \(-\tfrac23\sum\mathbf E v_i v_j(S_k\tau-y_i y_j)\), besides the \(z_{ki}\) products already in P. By (3) we may use \(.1085+7m^2/8\) in place of \(.09843924+m/2+m^2/8\) there. The additional real-part term from the exact chord difference of LVII §3 is unchanged. This proves (1).

## 3. How the two exact certificates fit together

Keep an **ordered** permutation \((i,j,k,l)\) and signs \(s,t',r\) of \(i,j,k\). Put
\[
 \begin{split}
 a&=(sM_{ki},g_{ki},t'M_{kj},g_{kj}),\\
 h&=(b_i,s d_i,b_j,t'd_j,b_k,b_l,t),\\
 Z&=(h_\nu a_\mu)_{\mu,\nu}.
 \end{split}
\]
Indices start at zero. Omit the last h entry for \(\mu=0,2\), leaving 26 color vectors. There is a real symmetric S and a real skew L on these indices with \(S+iL\) positive definite, and
\[
       Z_1^t L Z_2=v_i(s)v_j(t')
         [(a_0+a_1)_1(a_2+a_3)_2-(a_0+a_1)_2(a_2+a_3)_1] .                    \tag{4}
\]
Here subscripts 1,2 on Z or on parenthesized color vectors are the two chosen color components. Equation (4) is a coefficient identity in **free** a and h. Thus
\[
    \mathcal D(Z):=\sum_{a=1}^3 Z_a^t S Z_a\ge 2 |v_i v_j|\,|V_{ik}\times V_{jk}|.
\]
Choose the first two colors to contain the two vectors and apply positivity to either sign of the imaginary component. The color frame may be chosen separately for each term since \(\mathcal D\) is invariant.

The second certificate is a real scalar sum of squares after multiplication by \(\sum_i V_i^2\), applied to the expression
\[
               P_{.1085}-\frac{.069}{32}
                 \sum_{(i,j,k,l),s,t',r}\mathcal D(Z) .                       \tag{5}
\]
The divisor is \(2\cdot8\cdot2\) from ordering, averaging, and the factor two in the last inequality. Apply this scalar certificate separately to each color in one fixed frame. At zero multiplier P reduces to the sum of the \(6t^2|g|^2\) terms. This proves (3).

Run starangle.py with standard Python. The two lower triangles in payload specify S and L with denominator \(10^7\). Positivity of the associated real matrix of order 52 and all coefficients of (4) are checked in integers. For (5) the program uses exactly the monomial ordering, axis permutation expansion and Schur check of LVII with a new Gram table. It re-expands the polynomial independently from (5), corrects the integer residuals and checks the entire identity *after* the correction. The spatial Gram blocks have sizes 6 through 100. No optimizer or tolerance is needed for verification. The price comparison uses a rational ceiling for a square root.
