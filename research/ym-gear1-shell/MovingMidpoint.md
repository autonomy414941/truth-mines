# The square-root test XXXIV. A moving midpoint, the whole adjacent star, and an exact positive fourth-order term

This gives a different way to price the reciprocal angular test. The scalar price gains a nonnegative fourth-order term at every amplitude ratio. In exchange there is a signed Hodge trace difference and a signed change to the projection. The neighboring stationarity equations determine **all** the incident plaquettes in the moving average from transverse differences and the first star. Their contribution to the reflected square is explicit. There is no pointwise Laplacian comparison, which runs into XXXIII.

## 1. Conventions

Use the site sum and uniform sign mean on the 16 sign choices, denoted together by an integral. At x let \(V_{jk}=\sigma_j\sigma_k\operatorname{Im}P_{\sigma_j j,\sigma_k k}\) with positively indexed components for \(j<k\), extended by antisymmetry. Use \(F_i\) for the sign flip, \(S_i\) for that flip followed by evaluation one signed edge away and adjoint transport back. In particular \(S_iV_{ij}=V_{ij}\), and \(F_iV_{jk}=V_{jk}\) if i is transverse. Set
\[
 G_i=\sigma_i(S_i-F_i)V,\quad M_i=(S_i+F_i)V/2,\quad
 {\cal H}G=(WG,KG)=\left(\sum_i e_i\wedge G_i,\sum_i\iota_iG_i\right).
\]
Write \(B=WG,\ D=KG\) (the force). Use the real parts, H, and \({\cal C}_0\) of XXXII §1. Thus H is a three-form with component \(\sum_{\rm cyc}\sigma_i V_{ki}\times V_{ij}\). Set
\[
 {\rm mix}=-2\sum_{\rm triples,cyc}
 G_{i,jk}\cdot(\operatorname{Ad}P_{\sigma_i i,\sigma_j j}-I)G_{j,ki}.
\]

For regularization append to V a constant \(\epsilon e_0\wedge e_1\) in a separate real color with trivial transport. This convention applies to linear operations and norms only. All cross products, rotations in mix, and \({\cal C}_0\) use the original three colors. Put
\[
 u=u_x=(\mathbf E_\sigma |V|^2)^{1/2},\quad \eta=\eta_x=1/u,\quad
 v_i=u_{x+\sigma_i e_i},\quad
 r_i=(v_i-u)/(v_i+u),\quad d_i=(1/u+1/v_i)/2=\eta/(1+r_i).
\]
Take \(\epsilon>0\) or strictly positive amplitudes on a torus. Set
\[
 q_i=\sigma_i(1/v_i-1/u),\quad Z_i^*=q_i(2 S_i V-V),\quad
 Z_i=3\sigma_i r_i M_i,\qquad Y=G-Z,\qquad
 \|X\|_d^2=\int\sum_i d_i |X_i|^2 .
\]

## 2. Exact angular price

For each positive edge \(e=(x,y=x+e_i)\) compare the two full arrays V at equal signs with transport along e. Let \(\gamma_e\) be their normalized real inner product with the sign average. Use \(u,v,r,d\) for its scalar data and set
\[
 a_e=(u+v)(1-\gamma_e),\quad A=\sum_e a_e,\quad
 \theta_e=\frac{2\sqrt{uv}}{u+v},\qquad E_2=2\sum_e(\sqrt u-\sqrt v)^2.
\]
Then
\[
 \boxed{\quad
 A=\int(\eta |G|^2+(q\otimes V)\cdot G)
   =E_2+P_4+\|G-Z\|_d^2-\tfrac13\|Z\|_d^2,\qquad
 P_4=\sum_e\left[
 \frac{r^2(1+2\theta_e)}{2(1+\theta_e)^2}\,d(u-v)^2+\tfrac32r^2 a_e
 \right].\quad}                                                              \tag{1}
\]
In particular the coefficient multiplying \(r^2d(u-v)^2\) is at least \(3/8\).

For a component containing i, write a,b,c for its three successive values in a common frame, b shared. With \(\delta=\eta_y-\eta_x\) the two directed terms in the first integral give
\[
 \tfrac12(\eta_x|b-a|^2+\eta_y|c-b|^2+\delta b\cdot(c-a)).
\]
This equals the mean over the two parallel comparisons \((X,Y)=(a,b),(b,c)\) of \((\eta_yY-\eta_x X)\cdot(Y-X)\). The transverse components use only a single comparison with the same expression. Summing proves the first equality including the in-plane weight correction.

Now for the d-weighted quantities the two directed comparisons are exactly the equal-sign ones. With \(\sigma_i r_i=r\) referred to the positive edge, the edge means of \(|G_i|^2,G_i\cdot M_i,|M_i|^2\) are respectively
\[
 (u-v)^2+2uv(1-\gamma_e),\qquad (v^2-u^2)/2,\qquad
 (u+v)^2/4-uv(1-\gamma_e)/2 .
\]
Thus \(\|G-Z\|_d^2-\|Z\|_d^2/3\) contributes \(a_e-\tfrac12d(u-v)^2-\tfrac32r^2a_e\). Subtract \(2(\sqrt u-\sqrt v)^2\) from \(\tfrac12d(u-v)^2\) to get the first term of \(P_4\), using \(1-\theta_e^2=r^2\).

## 3. Weighted projection without a discarded square

Use the eight disjoint groups \(\ell\) of the 24 jet entries defined by \({\cal H}\), each with its own signed orientation. A contraction group uses \(Y_{i,ij}\) for the three \(i\ne j\), a wedge group uses the cyclic \(Y_{i,jk}\). Put
\[
 \Delta_\ell=({\cal H}Y)_\ell,\quad R_\ell=\sum_{i\in\ell}r_i,\quad
 \Lambda_{i,\ell}=\frac{1+r_i}{3+R_\ell}\Delta_\ell,\qquad
 S=\int\sum_{\ell,i\in\ell} d_i |Y_{i,\ell}-\Lambda_{i,\ell}|^2 .
\]
Since \(d_i\Lambda_{i,\ell}\) is independent of i in each group,
\[
 \|Y\|_d^2=S+\int\eta\sum_\ell\frac{|\Delta_\ell|^2}{3+R_\ell}.
\]
Combining with (1) yields the following off-shell identity
\[
\begin{split}
 \sum_x\eta_x{\cal C}_0(x)={}&E_2+P_4+S+
 \tfrac13\left(\int\eta|{\cal H}Z|^2-\|Z\|_d^2\right)
 -\int\eta\sum_\ell\frac{R_\ell|\Delta_\ell|^2}{3(3+R_\ell)}\\
 &-\int\eta\left({\rm mix}+\tfrac23(|{\cal H}G|^2-4|H|^2)\right)
 -\int{\cal H}(Z^*+\tfrac23\eta Z)\cdot{\cal H}G .                             \tag{2}
\end{split}
\]
Indeed before projecting, XXVIII (2)–(3) gives
\[
 \sum\eta{\cal C}_0=A-\int\eta({\rm mix}+|{\cal H}G|^2-\tfrac83|H|^2)
                          -\int{\cal H}Z^*\cdot{\cal H}G .
\]
The spectator adds zero to this equality. Extract \(1/3\) from \(1/(3+R_\ell)\) and expand. The last pairing in (2) has a useful cancellation on shell. Only transverse components are needed there, and on those
\[
             (Z^*+\tfrac23\eta Z)_i=d_i(-3 r_iG_i+2\sigma_i r_i^2 M_i).
\]
Also \(M_i=V+\sigma_i G_i/2\) transversely and \(M_i=V-\sigma_i G_i/2\) in plane. Hence the trace difference has no quadratic term in the increments \(r,G\) at fixed V and u, by \(|{\cal H}(p\otimes V)|^2=|p\otimes V|^2\). The trace difference need not have a fixed sign.

## 4. Entire neighboring star from the first layer

Fix a directed edge in direction i. Use a prime for the field at its far endpoint transported back and evaluated as a function of **independent** signs there. The direction of the edge is \(\sigma_i\). Write
\[
 V_{ij}=A_{ij}+\tau_i N_{ij},\qquad N_{ij}=\mathbf E_{\tau_i}\tau_i V_{ij},
\]
with the other signs fixed. These two coefficients depend only on the sign in j. Then \(G_{i,ij}=2N_{ij}\), \(D_j=2\sum_{k\ne j}N_{kj}\). For \(k,j\ne i\) we know \(V'_{kj}=V_{kj}+\sigma_iG_{i,kj}\) with equal signs in k,j. Put
\[
 h_{i,j}=\sum_{k\ne i,j}\mathbf E_{\sigma_k}\sigma_k G_{i,kj}
                         -\sigma_i(D'_j-D_j)/2 .
\]
Solving the difference of the two force equations for the remaining normal coefficient, then using the shared face, gives
\[
 N'_{ij}=N_{ij}-\sigma_i h_{i,j},\qquad
 A'_{ij}=A_{ij}+2\sigma_i N_{ij}-h_{i,j}.                                      \tag{3}
\]
Indeed \(A'_{ij}-\sigma_i N'_{ij}=A_{ij}+\sigma_i N_{ij}\). At stationarity the entire neighboring imaginary array, hence its amplitude, follows from the near array and the **transverse** differences. With known real-part branch this also determines the neighboring plaquettes. Nothing in (3) holds the exterior data artificially fixed.

In particular \(S_i h_{i,j}=h_{i,j}\), and \(\bar G_{i,ij}=G_{i,ij}-\sigma_i h_{i,j}\) is the even part of \(G_{i,ij}\) under \(S_i\). Therefore
\[
 \int d_i |G_{i,ij}|^2=\int d_i\big(|\bar G_{i,ij}|^2+|h_{i,j}|^2\big).
\]
The analogous identity **inside S** matters. Let \(N_i^S=(1-S_i)/2\). Then
\[
 N_i^S(Y_{i,\ell}-\Lambda_{i,\ell})=
 \begin{cases}
  -N_i^S\Lambda_{i,\ell}&\ell\ \text{wedge},\\
  \sigma_i h_{i,j}+\tfrac32r_i\bar G_{i,ij}-N_i^S\Lambda_{i,\ell}
                     &\ell\ \text{contraction in j}.
 \end{cases}                                                                 \tag{4}
\]
For the first line both G and Z are even. For the second use \(M_{i,ij}=A_{ij}\) and \(A'_{ij}-A_{ij}=\sigma_i\bar G_{i,ij}\). The integral of d times the square in (4) plus that of the even part is exactly the corresponding contribution to S. This is a way to retain the controlled second difference without double counting it as a free extra energy.

## 5. Scope of the reduction

On the full lattice at finite action, for fixed positive regularization all the displayed global terms are absolutely summable. The original curvature and G are square summable, differences of u are square summable, the other weights and reciprocals are bounded for fixed regularization, and the added constant enters only with a difference or a coefficient which is square summable. As \(\epsilon\downarrow0\), the energy in \(E_2\) converges to the unregularized value by edge domination, since \(z\mapsto(z^4+\epsilon^2)^{1/4}\) is 1-Lipschitz on the positive half-line. Its finiteness at stationarity also follows from the exterior decay in XX. The left side of (2) converges by domination by a constant times the original squared amplitude.

Thus in the northern-hemisphere sine cap .3195 and the action window of XXXII, a stationary solution of positive action would require the last two integrals on the right of (2), taken with positive sign, **plus** the \(R_\ell\) term, **minus** the trace difference with its coefficient, \(P_4\) and S, to exceed the margin in XXXII (2) in the limit. This is a necessary lower bound on their combination. An upper bound sufficient to exclude it is open. The separate limits of those signed terms are not used.

The script checks the full off-shell identity, angular equality, weighted projection, adjacent-star reconstruction including the force difference, and both reflected parts of the square on 30 periodic fields, including small fields and negative real parts. Use NumPy and biform.py from Half mesh III. This check verifies signs and factors on the samples. It gives no global exclusion.
