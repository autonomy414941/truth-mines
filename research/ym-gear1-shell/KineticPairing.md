# The square-root test XLIII. Positive kinetic coefficients for the global weight after two different neighbor pairings

The single directed coefficients in the ground-state comparison can be negative within the action budget. The sign flip in the contraction slots and the transported edge reversal in the transverse slots give **positive** quadratic coefficients at the same time. One can then impose the whole neighboring force equation on each oriented edge, with a common coefficient for its three entries. We give the remaining comparison with all the constrained squares explicit.

## 1. Scalar shift

Use XXXVIII and XL with the full lattice of four-cubes. We first work off shell on a torus with any positive function \(\Phi\) on the cubes, or on the full lattice with \(\Phi,\Phi^{-1}\) bounded and finite squared curvature norm. Write
\[
      \eta=\Phi^{-2},\quad G_i=\sigma_i(S_i-F_i)V,\qquad
      \partial_i=\sigma_i(S_i-F_i),\qquad
      r_i=\frac{F_i\Phi}{\Phi},\quad \bar r_i=S_i r_i .
\]
Here \(S_i\) acting on a scalar simply reflects the corner along the edge. Thus \(r_i,\bar r_i\) are the two opposite neighbor ratios at the same cube. The letter V in this note denotes the actual signed sine two-form. In direction i write \(I_i,O_i\) for the orthogonal projections onto the components containing i and omitting i. Recall
\[
 I_i S_i V=I_i V,\quad O_i F_i V=O_i V,\quad
 F_i I_i G_i=I_iG_i,\quad S_i O_i G_i=O_i G_i .
\]
In the corner integral, a sum on sites with uniform sign means, define
\[
 {\cal P}=2\sum_C\eta_C u_C^2\,({\cal L}\Phi)_C/\Phi_C,\qquad
 {\cal D}=\int \partial(\eta V)\cdot G-{\cal P}.
\]
Here \({\cal L}\) is the positive scalar lattice Laplacian and \(u_C\) the cube RMS of V. Introduce
\[
 \begin{aligned}
 w(r)&=(r-1)^2(r^2+r+1)/r^3,\qquad
 t(r)=(r^2-1)(2r^2-r+2)/r^3,\\
 d_i&=(1+r_i^{-2})/2,\qquad e_i=r_i+\bar r_i-1 .
 \end{aligned}
\]
Then, writing \(w_i=w(r_i),\ t_i=t(r_i)\),
\[
 \boxed{\quad
 {\cal D}=\int\eta\sum_i\left[
   d_i|I_iG_i|^2+e_i|O_iG_i|^2+\sigma_i t_i V\cdot G_i+2 w_i V\cdot S_i V
                              \right].\quad}                                    \tag{1}
\]
For the weight of XLI §5, XLII gives \(d_i>.574,\ e_i>.005\) for all i. This does not claim positivity of the full expression.

To see (1), in one direction set \(r=r_i,\ X=S_i V,\ Y=F_i V\). The scalar expression can be written
\[
               {\cal P}=\int\eta\sum_i 2(1-r_i)
                           (|S_i V|^2-|F_i V|^2/r_i^3) .
\]
Changing signs by \(F_i\) in the second term gives \(2\eta(1-r)|V|^2\). On a shared facet the values of V and \(S_i V\) together average the entire cube. On subtracting this scalar expression the integrand in direction i, without \(\eta\), is
\[
       (X-Y/r^2)\cdot(X-Y)-2(1-r)(|X|^2-|Y|^2/r^3).
\]
Use \(X=V+\sigma_i O_iG_i,\ Y=V-\sigma_i I_iG_i\). The coefficient of \(|V|^2\) is \(2w\). The coefficients of \(\sigma_i V\cdot G_i\) on the two parts are \(t-2w,t+2w\) respectively. The two quadratic coefficients are
\[
                        (2-r)/r^3,\qquad 2r-1 .
\]
The potential of XLII §2 allows ratios for which these are negative in opposite directions.

In plane, \(\eta w(r)\) is invariant under \(F_i\), so the term \(-2\eta w_i\sigma_i V\cdot I_iG_i\) integrates to \(-\eta w_i |I_iG_i|^2\) in the same integral notation. Averaging the in-plane quadratic coefficient under that flip and subtracting w gives
\[
            \tfrac12((2-r)/r^3+2r-1)-w=(1+r^{-2})/2 .
\]
In the transverse part average the quadratic coefficient under \(S_i\) instead, giving \(e_i\). Finally \(|V|^2+\sigma_i V\cdot O_iG_i=V\cdot S_i V\). This proves (1).

## 2. Charge on the whole oriented edge

For the following decompositions separate (1) into the three pieces
\[
 {\cal D}=R+I+O,\qquad R=\int\eta\,2\sum_i w_i |V|^2 .
\]
In I use the \(d_i\) square and the in-plane linear coefficient \(t_i\). In O use the \(e_i\) square and the transverse coefficient \(t_i+2w_i\). All signs and factors \(\eta\) remain.

Fix a vertex x and a directed j-edge there, including its sign. Let brackets denote the uniform mean on the remaining eight sign choices. Put
\[
  d_0=\langle\eta\rangle,\quad
  X_i=G_{i,ij},\quad M_i=(V_{ij}+F_i V_{ij})/2,\qquad
  b_i=\langle\eta\,\sigma_i t_i\rangle M_i\quad (i\ne j).
\]
Both \(X_i\) and \(M_i\) are independent of the three remaining signs. Indeed \(V_{ij}\) depends only on the two indicated signs. Also \(\eta\,\sigma_i t_i\) is invariant under \(F_i\), and \(\langle\eta d_i\rangle=d_0\) independently of i. The contribution to I, to be summed on sites and axes and averaged on the sign of the edge, is exactly
\[
 \begin{aligned}
  \sum_{i\ne j}(d_0|X_i|^2+b_i\cdot X_i)
   ={}& d_0|D_j|^2/3+\bar b\cdot D_j-\frac1{4d_0}\sum_{i\ne j}|b_i-\bar b|^2\\
      &+d_0\sum_{i\ne j}\left|X_i-D_j/3+(b_i-\bar b)/(2d_0)\right|^2 ,           \tag{2}
 \end{aligned}
\]
where \(D_j=(KG)_j=\sum X_i,\ \bar b=\sum b_i/3\). This follows by orthogonally separating the mean and completing the remaining square. The force condition is \(D_j=0\). It has to hold at all the neighboring edges included in the sum.

## 3. The transverse constrained square

Take a three-cube incidence as in XXXVIII, using its axes in increasing order and cyclic permutations thereof. Write \(f_i=-\sigma_i V_{jk},\ g_i=G_{i,jk},\ b=\sum g_i,\ P_i=(1+S_i)/2\) as there. Put
\[
                 l_i=P_i((t_i+2w_i)f_i)/2 .
\]
The \(e_i\) are constant on the incidence. Suppose \(e_i>0\). For the eight-corner mean norms and any color array h on those corners, we have
\[
 \sum_i(e_i\|g_i\|^2-2\langle l_i,g_i\rangle)
   = 2\langle h,b\rangle-\sum_i\frac{\|l_i+P_i h\|^2}{e_i}
          +\sum_i e_i\left\|g_i-\frac{l_i+P_i h}{e_i}\right\|^2 .               \tag{3}
\]
Multiply by \(\eta_C\) and take the half sum on the eight incidences per C to obtain O. This uses \(g_i=P_i g_i\). An optimizing h for the lower bound after discarding the squares solves
\[
                \left(\sum P_i/e_i\right) h=b-\sum l_i/e_i .
\]
It exists since the kernel is the intersection of the individual kernels, orthogonal to the right side. The resulting lower bound is the exact minimum for independent vectors constrained by \(P_i g_i=g_i\) and \(\sum g_i=b\) with \(l_i\) fixed. The actual g may obey further constraints. Equation (3) with arbitrary h needs no inverse.

## 4. Comparison left after the changes of weights

Retain \(r_\Gamma=\langle\sum f_i,b\rangle\) from XXXVII, distinct from the neighbor ratio \(r_i\). Use the convention \((Z)_C=\frac12\sum_{\Gamma\subset C} Z_\Gamma\). With \(A_i=\sigma_i(\eta-F_i\eta)V,\ {\cal H}=(W,K)\), the off-shell identity is
\[
   \sum_C\eta_C(2r_\Gamma)_C-{\cal P}
           = R+I+O-\int\eta|KG|^2-\int{\cal H}A\cdot{\cal H}G .                 \tag{4}
\]
Indeed the weighted Hodge identity of IV gives \((2r_\Gamma-\|b\|^2)_C\) after testing the commutator. In the Hodge pairing the derivative of the tested field contributes \(\eta\,{\cal H}G+{\cal H}A\) after integration against \({\cal H}G\). The extra in-plane difference is odd in its own sign, hence pairs to zero against the force. Cancelling the two wedge norms gives (4).

For the full stationary field under XLI, choose any \(.998<a<1\) and the corresponding \(\Phi\). Let \(T_C=16\gamma(u_C/\sqrt6)u_C^2\). Then \({\cal P}=\sum\eta T/a\) and (4) requires
\[
 \boxed{\quad
 R+I+O-\int WA\cdot b+
       \sum_C\eta_C\big[T_C-(2r_\Gamma)_C\big]
                =-(a^{-1}-1)\sum_C\eta_C T_C .\quad}                          \tag{5}
\]
Here b in the integral denotes all components of WG. The in-plane term I uses (2) at zero force. The last charge can also be split at the actual \(H_\Gamma\) of XL, retaining both \(T_C-(H_\Gamma)_C\) and \((H_\Gamma-2r_\Gamma)_C\). All sums in (4) and (5) converge absolutely by the weight bounds and finite squared curvature norm. In (3) one can always take \(h=0\), or keep the completed square and the associated finite-dimensional optimum together.

For a nonflat field in the hemisphere of interest the right side of (5) is strictly negative. An adequate lower bound on the **combined left side** still needs proof. Positivity of the two quadratic coefficients permits (2)–(3) even in the ratio regime of the scalar witness. It does not remove the in-plane variance, signed wedge pairing or the curvature charge. In particular the coefficient \(2w\) cannot be used twice.

Run piconeshell.py with biform.py and NumPy. Thirty periodic off-shell samples check the scalar shift, both unpaired and paired formulas, both constrained squares with the actual force, and (4). Some use ratio 2.32 and arbitrary arrays h. No field equation or gap conclusion is inferred from these samples.
