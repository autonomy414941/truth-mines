# The square-root test LVI. Eight site currents, the exact sign variance and one site Kato denominator

We descend the conservation law of LI to the integer lattice. In every direction there is a single coefficient at a site, a squared amplitude **minus half the in-plane energy** (after the real-part correction). Its adjacent difference is the difference of the two endpoint currents. The new point is that these eight currents all obey the same Kato constant with the **single site amplitude** as denominator. A direct conditional Jensen inequality would have different denominators for the eight directions. We obtain the common one by projecting the edge slots onto their true sign dependence.

The formulas below hold on the full lattice and on ordinary periodic lattices. The estimates require the stationary equation, as indicated. No positivity of the real parts or charge assumption is needed. They do not yet give an unconditional exclusion at a specified intermediate cap.

## 1. A full-step law

Use the real Euclidean slots of XLIX, at a site x with four independent signs \(\sigma\). In the group for the oriented j edge write
\[
 X_{ji}=\sigma_j\operatorname{Im}P_{ij},\quad
 G_{ji}=X_{ji}+F_i X_{ji},\qquad W_{ji}=X_{ji}\quad(i\ne j).
\]
Here \(P_{ij}\) uses the signed inward paths \(ij,ji\). The slot in the cyclic direction i of a triple has
\[
 W=A_i=U_{jki}-U_{kji},\qquad G=U_{ijk}-U_{ikj}-A_i .
\]
Each group has three slots. Triple sums of G vanish identically, and edge sums vanish at Wilson stationarity. Write
\[
 \begin{split}
 H&=\sum_{i<j}\ell_{ij}^2,\quad \ell_{ij}^2=2y_{ij}=2(1-\operatorname{Re}P_{ij}),
       \quad U_x^2=\mathbf E H,\quad D_x=\mathbf E\sum_l|G_l|^2,\\
 f_{xi}&=\mathbf E\sum_{j\ne i}|G_{ji}|^2,\quad
 Y_{xi}=\mathbf E\sum_{j\ne i}y_{ij}^2,\qquad
 B_{xi}=U_x^2-Y_{xi}-f_{xi}/2,\\
 A_{xi}^s&=\mathbf E\left[\sum_{l:i(l)=i}W_l\cdot G_l\mid \sigma_i=s\right],
                            \qquad s=\pm1 .
 \end{split}                                                                   \tag{1}
\]
In particular \(A_{xi}^s\) is a scalar at a site, distinct from the path vector \(A_i\). Use \(C_x\) for the mean of \(C+{\cal F}\) in LI (1), including the force unless it vanishes. Then for \(y=x+s e_i\)
\[
 \boxed{\quad A_{xi}^s-A_{yi}^{-s}=B_{yi}-B_{xi},\qquad
           C_x=D_x+\frac12\sum_i(2B_{xi}-B_{x+e_i,i}-B_{x-e_i,i}).\quad}          \tag{2}
\]
These are identities on arbitrary links.

Indeed \(A_{xi}^s=\mathbf E[\sigma_i J_i\mid\sigma_i=s]\) for the current of LI. The scalar half-edge relation there reads
\[
          2\sigma_i J_i=(S_i-F_i)H_i-g_{S_i}+g_{F_i},
          \quad H_i=H-\sum_{j\ne i}y_{ij}^2 .
\]
Subtract the two conditional averages at the ends of the edge. The \(S_i\) energy cancels. The \(F_i\) energy is independent of the sign of i. The two terms from \(H_i\) at each site give the sum over the two signs of i. This gives the first equality of (2). For any site test \(\eta\), the term \(\sum_i(\delta_i\eta)J_i\) of LI summed with sign mean is
\(\tfrac12\sum_{\{x,y\}}(\eta_y-\eta_x)(B_{yi}-B_{xi})\).
This proves the second equality, with each positive coordinate edge counted once. The site coefficient \(B_{xi}\) need not be positive.

## 2. A smaller projected matrix

Fix x. Test the currents with eight real coefficients \(v_i(s)=b_i+s d_i\) and write \(V_i^2=b_i^2+d_i^2\). For the j-edge group define
\[
     g_{ji}=G_{ji}/2,\qquad M_{ji}=\sigma_i(X_{ji}-g_{ji}).
\]
Both depend on the sign of j alone, and \(X_{ji}=g_{ji}+\sigma_i M_{ji}\). Let P subtract the mean of three slots in each group. In the array \(v_i(\sigma_i)W_l\) replace each in-plane slot by
\[
                    b_i g_{ji}+d_i M_{ji}
\]
and leave every triple slot unchanged. Denote the resulting array by \(L(v)\). Then **on stationary links**
\[
         \tfrac12\sum_{i,s} v_i(s) A_{xi}^s
                  =\mathbf E\sum_l [P L(v)]_l\cdot G_l.                       \tag{3}
\]
In fact \(G_{ji}\) depends only on the sign of j, and \(PG=G\). No conditional independence of the links is being used.

Let \(\tau\) be the real part of the product of the three path differences around the triangle of neighbors, as in XLIX. In a triple write \(y_i=y_{jk}\), with cyclic indices. Set
\[
 {\cal R}_x(v)=\sum_{i,j\ne i}\mathbf E\,|b_i M_{ji}-d_i g_{ji}|^2 .
\]
Then, without stationarity,
\[
 \boxed{\begin{split}
 \mathbf E|P L(v)|^2=\frac23\bigg[&
      \sum_i V_i^2(U_x^2-Y_{xi})-{\cal R}_x(v)\\
     &-\mathbf E\sum_{\rm triples,cyc} v_i(\sigma_i)v_j(\sigma_j)
                             (S_k\tau-y_i y_j)\bigg].
 \end{split}}                                                                 \tag{4}
\]
To check the off-diagonal products, condition the j-edge group on its j sign. Different slots have independent remaining signs. Their cross products are therefore unchanged **in mean** by replacing each slot by its conditional mean. Use the fundamental Jacobi trace XLIX (3) with the four arbitrary real coefficients \(v_i(\sigma_i)\) in place of \(z_i\). The trace is algebraic in these coefficients at a corner. It gives precisely the last line of (4).

For a diagonal term of a triple, \(|W_l|^2=\ell_{jk}^2\) is independent of the sign of i. For an in-plane diagonal use
\[
 |b_i g_{ji}+d_i M_{ji}|^2
 = V_i^2(|g_{ji}|^2+|M_{ji}|^2)-|b_i M_{ji}-d_i g_{ji}|^2 .
\]
The term in parentheses is the conditional mean of \(|X_{ji}|^2\), the squared sine length. This proves (4). For example an odd test \(b_i=0\) saves exactly \(\sum d_i^2 f_{xi}/4\) inside the bracket besides the real-part correction.

## 3. The same denominator for all signs

Assume a chord cap m. Put
\[
    K=\tfrac23(1+m/2+m^2/8),\qquad L_{xi}=K U_x^2-\tfrac23 Y_{xi}.
\]
Then
\[
      \mathbf E|P L(v)|^2\le\sum_i L_{xi} V_i^2-\tfrac23 {\cal R}_x(v).           \tag{5}
\]
Indeed \(|S_k\tau-y_i y_j|\le(m+m^2/4)\ell_{ik}\ell_{jk}\), since the two lengths in planes containing k are unchanged under \(S_k\). With \(q_{ik}=(\mathbf E\ell_{ik}^2)^{1/2},\ q_{ii}=0\), the required product estimate is
\[
      \mathbf E |v_i v_j|\ell_{ik}\ell_{jk}
                              \le V_i V_j q_{ik}q_{jk}.
\]
Condition first on the sign of k. Use independent Cauchy inequalities in i and j, then a third Cauchy inequality in k. Thus the sign asymmetries of the lengths cause **no** increase of the cap correction. For the symmetric zero-diagonal matrix q let \(a=\sum_{i,k}V_i^2 q_{ik}^2,\ b=\sum_k\sum_{i<j}V_i V_j q_{ik}q_{jk}\), with \(V_i\ge0\). Then \(b\le a\) by the three-term inequality at each k, and
\(a+2b=|qV|^2\le\tfrac32 U_x^2 |V|^2\)
by the zero trace and squared Frobenius norm \(2U_x^2\). So \(b\le U_x^2 |V|^2/2\), proving (5).

Taking \(v_i(s)=A_{xi}^s/L_{xi}\) in (3)–(5) and completing the square yields, at stationarity,
\[
        \boxed{\qquad
          \sum_{i,s}\frac{|A_{xi}^s|^2}{2L_{xi}}
                     +\tfrac23{\cal R}_x(v)\le D_x .\qquad}                     \tag{6}
\]
Set the test and quotient to zero for zero denominator. There the currents vanish by (5). The same K as for the pointwise half-mesh current has survived, despite pulling the **site mean** \(U_x^2\) through the directional test.

## 4. A test with arbitrary positive site weights

On an undirected unit edge \(e=(x,y=x+e_i)\) put \(\Delta_e B=B_{yi}-B_{xi}\), and define
\[
  t_e=L_{xi}/\eta_x+L_{yi}/\eta_y,\quad
  v_i(+;x)=\Delta_e B/(\eta_x t_e),\qquad
  v_i(-;y)=-\Delta_e B/(\eta_y t_e).
\]
For any positive \(\eta\) bounded above and away from zero on a finite-action stationary field,
\[
 \boxed{\quad
 \sum_x\eta_x C_x\ge
 \frac12\sum_e\left\{\frac{(\Delta_e B)^2}{t_e}
                     +(\eta_y-\eta_x)\Delta_e B\right\}
              +\frac23\sum_x\eta_x{\cal R}_x(v).\quad}                         \tag{7}
\]
Use zero when \(t_e=0\). This follows by applying (3)–(5) in
\[
 D_x=\mathbf E|G-P L(v)|^2+
                         \sum_{i,s}v_i(s) A_{xi}^s-\mathbf E|P L(v)|^2 .
\]
The two ends of the linear term give \((\Delta_e B)^2/t_e\) by (2). The quadratic at both ends costs half that amount. Then use the second equality of (2). The sum of the nonnegative squares is justified by (6) and edge Cauchy, or by taking finite subsets of test edges and then summing. The differences of B are absolutely summable by finite action.

In particular at \(\eta=1\) the first term is the sum of squared directional differences of B divided by \(2(L_{xi}+L_{yi})\). It is permissible to retain \(\mathbf E|G-P L(v)|^2\) as well. Replacing B by \(U^2\), or deleting the site terms depending on \(f_{xi}\) from its definition, would change this test. The remaining task is to obtain a contradiction between this lower estimate and the **signed** charge on the sites over the desired range of amplitudes. Smallness of the coefficient m in (5) alone is insufficient as a proof.

Run sitegram.py beside sharpforce.py and jacobiedge.py. It verifies both local identities in (2) including the force, the sign projection and the full Gram equality (4) on rational quaternion fields with arbitrary and small caps. In particular the variance is tested with both the even and the odd parts nonzero across the fixtures.
