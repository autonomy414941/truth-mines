# The square-root test XXVIII. Removing all first shifts of the vertex triangle, and a fifteen percent scalar margin at imbalance one half

Here is a weighted identity that brings the stationary-star certificate to bear on the actual Wilson problem. The curvature price for the change of test is explicit. It includes a product of **two** first differences, and a change to the square on the derivative side. The leading term is now the exactly local signed vertex cubic, so both the stationary-star estimate and the common-normalization scalar estimate apply at the same sites.

## 1. Opposite and adjacent corners

Use the vertex conventions of II. For each increasing triple use all three cyclic orders i,j,k. At a signed corner write
\[
 a=V_i=V_{jk},\quad b=V_j=V_{ki},\quad c=V_k=V_{ij},\quad
 \tau=\sigma_i\sigma_j,\quad R=\operatorname{Ad}P_{\sigma_i i,\sigma_j j},
 \quad h=\operatorname{Re}P_{\sigma_i i,\sigma_j j}.
\]
In particular \(R\) is rotation by the quaternion \((h,\tau c)\). Use \(S_i\) for the reflected link translation with adjoint transport and \(\mathsf S_i\) for its scalar version. Set
\[
 a'=S_i a,\quad b'=S_j b,\qquad g_i=\sigma_i(a'-a),\quad g_j=\sigma_j(b'-b),
 \quad L_i=\sigma_i b\times c,\quad L_j=\sigma_j c\times a.
\]
Define \(G_i=\sigma_i(S_i-F_i)V,\ B=WG,\ H=KG\) as in XXV, so \(g_i=G_{i,jk}\). The two commutator densities in II are
\[
 R_0=-2\sum_{\rm triples,cyc}\sigma_i V_i\cdot N_i B_{ijk},\qquad
 R_1=-2\sum_{\rm triples,cyc}\sigma_i V_i'\cdot N_i B_{ijk},\qquad N_i=(1-S_i)/2 .
\]
Define the scalar
\[
 D_{ij}=2\tau a\cdot(1-R^{-1})b
        =-4(h\det(a,b,c)+L_i\cdot L_j).
\]
The indices on D refer to this cyclic order in its triple. The following are **pointwise**, without any summation by parts or equations of motion,
\[
 R_0=\sum_{\rm triples,cyc}\frac{\mathsf S_i+\mathsf S_j}{2}D_{ij},
 \qquad R_1=\sum_{\rm triples,cyc}\mathsf S_i\mathsf S_j D_{ij}.                \tag{1}
\]
Indeed \(N_i B_{ijk}=-\frac12\sum_{j\ne i}\sigma_j[S_i,S_j]V_j\) within this triple, since \(S_i V_j=V_j\) for distinct i,j. Also \([S_i,S_j]V_j=(R-1)b'\). For the reversed term the rotation is inverted. The two terms for \(R_1\) combine into \(2\tau a'\cdot(R-1)b'\), while those for \(R_0\) give \(\tau(a'\cdot(R-1)b+a\cdot(R-1)b')\). A single reflected edge inverts the transported plaquette and changes the sign of \(\tau\). For the diagonal use \(S_i S_j V_i=a',\ S_i S_j V_j=R b'\) and invariance of c. These give the two shifted expressions in (1).

## 2. A mixed second difference

Eliminate both first shifts with
\[
\begin{split}
 R_*&=2R_0-R_1
   =\sum_{\rm triples,cyc}\big(1-(1-\mathsf S_i)(1-\mathsf S_j)\big)D_{ij}\\
 &=\boxed{\ \sum_{\rm triples,cyc}\left[
    -4h\det(a,b,c)+4L_i\cdot L_j-2g_i\cdot(R-1)g_j\right].\ }                   \tag{2}
\end{split}
\]
Indeed the first-order terms in \(a'-a,b'-b\) cancel in (1). The coefficient paired with a,b is now \(2\tau(R-1)\), which keeps the signed cubic and reverses the mixed quartic. The last term uses **the very same** elementary rotation. It has absolute value at most \(2|c|(|g_i|^2+|g_j|^2)\), and thus the sum over all triples costs at most \(4m|G_{\rm out}|^2\) if \(|c|\le m\). Alternatively in the integral against \(\eta\), the difference between \(R_*\) and the sum of the D's can be charged exactly to
\(-\sum D_{ij}(1-\mathsf S_i)(1-\mathsf S_j)\eta\). The scalar reflections commute and preserve corner measure. One may use this alternative separately on each full reflected two-face orbit.

## 3. Weighted completion with the changed price

Take \(\eta_x>0\) bounded above and away from zero on a torus or at finite action on the full lattice. Use the sign mean and site sum for the integral. Put
\[
 q_i=\sigma_i(\eta_{x+\sigma_i e_i}-\eta_x),\quad A_i=q_i V,\quad
 U_i=q_i(S_i V-V),\quad Z=A+2U,\quad P_0=I-(W^*W+K^*K)/3.
\]
Then off shell
\[
 \boxed{\quad {\cal L}^*_\eta+{\cal S}^*_\eta
     =\int\eta\left[R_*+\tfrac23(|B|^2+|H|^2)\right],\quad}                    \tag{3}
\]
where
\[
 {\cal L}^*_\eta=-2\int A\cdot G-\tfrac94\int |P_0 Z|^2/\eta,\qquad
 {\cal S}^*_\eta=\int\eta|P_0(G+3Z/(2\eta))|^2.
\]
In particular one cannot keep the old scalar price unchanged after dropping the square.

To prove it, write \({\cal B}(J,G)=(WJ)\cdot B+(KJ)\cdot H\). The summation by parts in II at \(Y=\eta V\) gives
\[
 \int\eta(|G|^2-{\cal B}(G,G))+(A+U)\cdot G-{\cal B}(A+U,G)=\int\eta R_0 .
\]
Also \(\int U\cdot G=0\) by pairing each reflected edge, while \(KU=0\) and \(\int{\cal B}(U,G)=\int\eta(R_1-R_0)\) by reflecting in the shifted weight. Add one further U term and expand the square using \(P_0^2=P_0\). This proves (3). In general replacing 2 in Z by t gives the density \(tR_0+(1-t)R_1\). The \(-2\int A\cdot G\) part is still exactly the linear part of II (3), including the in-plane correction.

## 4. Scalar comparison against the local signed cubic

At all sites now require stationarity. Write \(u_x,\chi_x,T_x\) as in XXVII. Use
\(\ell_s^2=(1+s\chi)/2,\ f=\sqrt u,\ f_s=f\ell_s,\ R_u=\sum u^2,\ \mu=u^2/R_u,\ \alpha=|\mathbf E_\mu\chi|\). Define
\[
 {\cal A}=\tfrac12 E(f)+\tfrac32\sum_s E(f_s),\qquad
 {\cal J}=\sum_x u_x^2\sqrt{(125+37\chi_x^2)/162}.
\]
On \(\mathbb Z^4\) with positive \(R_u,\ S_{\rm def}\le12\pi^2/11,\ \sup |\operatorname{Im}P|\le m\), one has
\[
 \boxed{\qquad {\cal A}>\frac8{\sqrt6}\,j{\cal J}
                 \ \ge\ 12 j\sum_{x:u_x>0}|T_x|/u_x .\qquad}                  \tag{4}
\]
Here are verified j for the indicated upper bounds. The imbalance bounds are hypotheses.

| upper imbalance | m | j |
|---:|---:|---:|
| .5 | .3195 | 1.151 |
| .25 | .3195 | 1.190 |
| .1 | .3195 | 1.203 |
| .5 | .315397 | 1.155 |
| .75 | .3195 | 1.096 |
| .5 | .28 | 1.185 |
| .5 | .25 | 1.212 |
| .5 | .20 | 1.26 |
| .5 | .15 | 1.31 |
| .5 | .10 | 1.365 |
| .5 | .0685 | 1.400 |

Indeed apply the argument of XXVI with its \(t=\mathbf E_\mu\ell_+^2\ell_-^2\). In place of the old cubic majorant use directly
\({\cal J}/R_u\le\sqrt{1-148t/162}\) by Jensen. In the bound G of that note add \(\min(0,k\lambda_+^2/4-aD)\), which permits either sign of this coefficient by \(0\le1-z\le1\). The attached 125-bit Arb check bisects the entire rectangles, at maximum depth 27. Apply (1) of XXVII for the second inequality. With no imbalance information, one can use the radial part alone as \({\cal A}\ge2E(f)\), giving factor \(1/(s+k)>1.061\) for \(m=.3195\) by XXVI and \({\cal J}\le R_u\).

Thus for \(0<\eta\le1/u\) where u is nonzero, including \((u+\epsilon)^{-1}\), a hypothetical stationary solution necessarily satisfies
\[
 \int\eta\left[\tfrac23|B|^2+
  \sum_{\rm triples,cyc}
   \big(4(1-h)\det(a,b,c)+4L_i\cdot L_j-2g_i\cdot(R-1)g_j\big)\right]
     -{\cal S}^*_\eta+({\cal A}-{\cal L}^*_\eta)
                >\tfrac8{\sqrt6}(j-1){\cal J}.                                  \tag{5}
\]
All terms are finite under the stated regularization by XXVI §3. Equation (5) is a **necessary lower bound**. A proof of exclusion would need a conflicting upper bound on the complete expression. In particular the \(U\) terms in the price can be large on edges where the ratio of amplitudes is small. The argument gives no license to substitute the reciprocal at zeros or to charge only the mixed product term. No numerical absence of global counterexamples is invoked.

## 5. Independent checks

Run ydiag.py with biform.py for direct plaquette/derivative tests on 36 random periodic fields including negative cosines. Run twovertex.py with python-flint for (4). The latter tests domains rather than a sampling grid.
