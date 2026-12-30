# The square-root test LX. The full site Laplacian is an orthogonal projection of the one-shell Bianchi error

We give a site equation on every individual signed plaquette for the adjoint sine field. The only translated **residual** is a link force. On stationary links it disappears. The Bianchi term is sampled at the original vertex with just the eight adjacent three-cubes per choice of axes. Its part entering the Laplacian has an exact orthogonal decomposition on the 17 stationarity modes. The signed pairing used in the [half-mesh argument](halfmesh-chiral-m067161-stationary-gap.md) thus holds in a stronger, spatially weighted form, with an additional term of favorable sign for increasing tests. The simpler translation in this equation keeps all four signs fixed.

## 1. Individual faces

Use an SU(2) link field in four dimensions. At x write \(V_{ij}(\sigma)=\sigma_i\sigma_j\operatorname{Im}P_{\sigma_i i,\sigma_j j}\) with plaquettes based at x going first in i. The signs are independent fair signs. Let \(F_i\) flip the i sign at x. Let \(S_i\) do the same at \(x+\sigma_i e_i\) with adjoint transport back along the link. We use
\[
 F_k V_{ij}=V_{ij}\quad(k\notin\{i,j\}),\qquad
 S_i V_{ij}=S_j V_{ij}=V_{ij}.
\]
Define
\[
 \begin{aligned}
 d_i&=\sigma_i(S_i-1),\quad
 g_{ij}=\sigma_i(1-F_i)V_{ij},\qquad K_j=\sum_{i\ne j}g_{ij},\\
 b_{ijk}&=d_iV_{jk}+d_jV_{ki}+d_k V_{ij},\\
 L_A&=\sum_i L_{A,i},\qquad L_{A,i}=2-S_iF_i-F_iS_i .
 \end{aligned}
\]
Thus \(g_{ij}\) depends only on the j sign, \(K_j\) is the signed link force and \(b\) is alternating. Both shifts in the Laplacian retain the sign label after transport. Write \(\mathbf E_k\) for averaging the k sign only. Then **on arbitrary links**
\[
 \boxed{\quad L_A V_{ij}
      =-2\sum_{k\ne i,j}\mathbf E_k\,\sigma_k b_{kij}
                        -d_i K_j+d_j K_i .\quad}                                \tag{1}
\]
No division or cosine assumption is used.

Indeed the first summand of \(b_{kij}\) gives \(L_{A,k}V_{ij}\) after multiplying by \(-2\sigma_k\) and averaging. For its second summand use
\(\sum_{k\ne i,j}\mathbf E_k\sigma_k V_{jk}=-(K_j-g_{ij})/2\).
Therefore the last two summands contribute \(d_i(K_j-g_{ij})-d_j(K_i-g_{ji})\). Since \(S_i V_{ij}=V_{ij}\) and \(S_i\) reverses the sign, \(d_i g_{ij}=-L_{A,i}V_{ij}\), and likewise \(d_jg_{ji}=L_{A,j}V_{ij}\). This gives (1). The common frame at x and the signs at the **initial** corner of each difference are essential.

## 2. Orthogonal resolution at one site

Use Euclidean norms on alternating arrays with one copy of each increasing index set, including the mean over signs at this site. Let \(\mathcal U\) be the space of two-forms Z with \(Z_{ij}\) depending only on \(\sigma_i,\sigma_j\). The operator
\[
            \Sigma:\mathcal U\longrightarrow \text{three-forms},
                         \quad \Sigma Z=\sigma\wedge Z
\]
has adjoint \((\Sigma^* b)_{ij}=\sum_{k\ne i,j}\mathbf E_k\sigma_k b_{kij}\) for three-forms depending only on the three listed signs. For
\[
 Z_{ij}=A_{ij}+\sigma_i u_{ij}-\sigma_j u_{ji}+\sigma_i\sigma_j f_{ij}
\]
with skew A and f, let \(Z_j\) denote its sign-degree j part in this section. Then
\[
 \|\Sigma Z\|^2=2\|Z_0\|^2+3\|Z_1\|^2+4\|Z_2\|^2
        -\sum_j\left(\left|\sum_{i\ne j}u_{ij}\right|^2+
                       \left|\sum_{i\ne j}f_{ij}\right|^2\right).               \tag{2}
\]
Indeed \(|\sigma\wedge Z|^2=4|Z|^2-|\iota_\sigma Z|^2\). In the contraction, at fixed j sign the independent entries \(\sigma_i Z_{ij}\) have means \(u_{ij}+\sigma_j f_{ij}\). Subtract their mean squares and add the square of the sum of the means. This gives (2).

Within the degree-one sector the map taking the three-entry column sums has squared singular values 3 on its nonzero space. In the degree-two sector the analogous map is the oriented incidence matrix of the complete graph on four vertices. Its product with its transpose is \(4I-\mathbf1\mathbf1^t\). It follows that \(\Sigma^*\Sigma\) vanishes on the complement of the 17 modes with both column sums zero and equals \(2,3,4\) on the respective sectors of dimensions \(6,8,3\) per color. In particular if
\[
 Z_{ij}= (L_A V)_{ij}+d_iK_j-d_jK_i,
\]
then \(Z=-2\Sigma^*b\) lies in those 17 modes even off shell. Write \(B_x=\|b\|^2\) at this site. The exact residual formula is
\[
 \boxed{\quad
 \frac{\|Z_0\|^2}{2}+\frac{\|Z_1\|^2}{3}+\frac{\|Z_2\|^2}{4}
 +4\left\|b+\tfrac12\Sigma\left(Z_0/2+Z_1/3+Z_2/4\right)\right\|^2
 =4B_x .\quad}                                                                 \tag{3}
\]
This follows by orthogonal projection on the range of \(\Sigma\). In particular on stationary links,
\[
 \|L_A V\|^2\le16B_x,\qquad |L_A\mathbf E V|^2\le8B_x .
\]
The last estimate applies to the site clover because \(L_A\) commutes with the mean. More precisely for \(P_\pm=(1\pm *)/2\) the sum of the two squared Laplacians of \(P_\pm\mathbf E V\) obeys that same bound. No extra factor two is required. These are site bounds, without averaging over the lattice.

## 3. A signed one-shell price and its spatial weights

Write
\[
 H_x=\mathbf E|V|^2,\quad U_x=\sqrt{H_x},\quad
 f_{xi}=\mathbf E\sum_{j\ne i}|g_{ij}|^2,\quad I_x=\sum_i f_{xi},\quad
 O_x=\mathbf E\sum_{j<k,\ i\ne j,k}|d_iV_{jk}|^2.
\]
These are sine data. In particular H is not the chord variable from LIX. In (2), \(I_x=4\|V_1\|^2+8\|V_2\|^2\), and the column-sum subtraction is \(\|K\|^2/4\). On stationary links set \(C_x=-2\mathbf E\langle b,\sigma\wedge V\rangle\). With L the positive scalar nearest-neighbor Laplacian,
\[
 \boxed{\begin{split}
 C_x&=\mathbf E\langle V,L_A V\rangle
      =\tfrac12 L H_x+ O_x+\tfrac12 I_x+
            \tfrac14\sum_{i,s=\pm1} f_{x+s e_i,i},\\
 C_x^2&\le(8H_x+I_x) B_x .
 \end{split}}                                                                  \tag{4}
\]
Here and below the double sum runs over the four axes and the two signs. The first equality is (1), the inequality is (2) and Cauchy. For the Laplacian equality write the scalar product as half the Laplacian of the norm square plus half the sum of squared covariant neighbor differences. For faces transverse to direction i the contribution from the latter term is exactly the i summand of \(O_x\). For the in-plane faces on an edge \(x,y=x+s e_i\), retain the same signs in the covariant difference. At sign \(-s\) the comparison is between the two faces at x, by transport of the shared one. At sign s the comparison is between the two faces at y. Their averaged squared difference is \((f_{xi}+f_{yi})/2\).

Two immediate consequences are
\[
 \begin{aligned}
 U_x L U_x&\le C_x,\\
 \sum_x w_x C_x
   &=\sum_x w_x O_x+\tfrac14\sum_{x,i}(w_x+w_{x+e_i})(f_{xi}+f_{x+e_i,i})\\
   &\hspace{12mm}+\tfrac12\sum_{x,i}(w_x-w_{x+e_i})(H_x-H_{x+e_i}).
 \end{aligned}                                                                 \tag{5}
\]
Use the reverse triangle inequality for the transported site array and sum by parts, respectively. In particular for **any nonnegative increasing function of H** as weight the right side is at least \(\sum w_x(O_x+I_x/2)\) and all three displayed terms are nonnegative. At weight one the exact value is \(\sum (O_x+I_x)\). The formulas hold on periodic boxes or the full lattice at finite action with bounded weights, since the local squared differences are controlled by finite sums of neighboring squared sines.

One can also keep the entire amount by which the second inequality in (4) fails to be an equality. For any real \(\lambda_x\),
\[
 4\|b+\lambda_x\Sigma V/2\|^2
     =4B_x-2\lambda_x C_x+(2H_x+I_x/4)\lambda_x^2 .                            \tag{6}
\]
Both the amplitude-dependent shift and the integrated signed term are thus available with no cutoff or reciprocal of a vanishing amplitude. Equations (3)–(6) are not by themselves a sufficient upper bound on \(B_x\) to exclude the entire stationary window.

Run projectb.py with sharpforce.py. It verifies (1) at the level of each signed face, the full projection and residual in (3), the trace including the force in (2), and the Laplacian decomposition in (4) with its left side computed as \(\mathbf E\langle V,L_A V\rangle\), on two rational link tori. In the signed pairing use Z from §2 off shell. The fixtures deliberately have nonzero force.
