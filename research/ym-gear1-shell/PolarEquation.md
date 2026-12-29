# The square-root test XVI. Polar equation, a two-facet coercive estimate and finiteness of the square-root energy

A positive global consequence of the shell equations. It addresses the singular-weight issue near curvature zeros, including exact zeros. Use IV, V, VII and the facet bound.

**Theorem.** On the full unit lattice in dimension four let the SU(2) field have finite Wilson action, with nonnegative real parts of plaquettes and peak sine at most .3195. Assume all Wilson equations. Then, writing \(R=\sum_C u_C^2\),
\[
 \sum_C e_C=2E(\sqrt u)<\infty,\qquad
 Lu\in\ell^1,\qquad \sum_C Lu=0,\qquad
 \sum_C u_C^{-1}\langle |G|^2\rangle_C<\infty
       \quad\text{if all }u_C>0\text{ and adjacent ratios are bounded both ways}
\]
where the qualification in the last assertion is only for that assertion. More generally a **symmetric** weighted derivative is always summable, see (6). For \(p=.999998\) the local inequality
\[
                       L u^p\le 2351 u^{p+1}                                  \tag{1}
\]
holds already at a cube with just its own 32 links stationary. Here \(Lh(C)=\sum_{D\sim C}(h(C)-h(D))\). In the linear Maxwell problem (1) holds with zero right side. These constants are rough. Compare XV for the obstruction through \(p=.9285\).

## 1. Angular equation

On a common facet normal to i use the shared vertices as frames, with facet averages implicit in inner products. At one such vertex put
\[
 X=V_C,\quad P=S_i V_C,\quad Y=V_D=F_i V_C,\quad N=S_i V_D
\]
using physical face orientation and parallel transport back to this vertex. Thus \(P_{\rm in}=X_{\rm in}\), \(Y_{\rm out}=X_{\rm out}\), \(N_{\rm in}=Y_{\rm in}\). In denotes planes containing i. Write \(u=u_C,v=u_D\), so \((P,X)\) and \((Y,N)\) in the half-weighted product norm have lengths u and v. Put
\[
 \begin{split}
 m_{CD}&=(\langle P,Y\rangle+\langle X,N\rangle)/2=uv\gamma_{CD},\\
 Q_{CD}&=u^2+v^2-2m_{CD},\qquad
 a_C=\sum_D v(1-\gamma_{CD}),\\
 h_{CD}&=\langle \sigma_i X,(W^* b_C)_i\rangle,\qquad b_C=WG,\quad
 B_C=\langle |b_C|^2\rangle_C.
 \end{split}
\]
Here \(\gamma=0\) if \(uv=0\), otherwise \(|\gamma|\le1\). Our symbol Y without a subscript here denotes a field on D, distinct from \(Y_C=\mathcal R_C+2B_C/3\).

At a cube stationary on its links we have
\[
     \boxed{\quad Lu(C)+a_C= T_C
            :=\frac{\mathcal R_C+B_C-\sum_D h_{DC}}{2u_C} .\quad}              \tag{2}
\]
Set \(T_C=0\) if \(u_C=0\). In this case the left side is zero too. This keeps the neighbor Bianchi terms with their signs. To prove (2), the two unprojected normal products of VII have difference
\[
 \langle X,P-Y\rangle-\langle Y,N-X\rangle
   =\langle X,P\rangle-\langle Y,N\rangle=-\Delta_{CD}.
\]
Thus \(p_{CD}-p_{DC}=(-\Delta_{CD}-h_{CD}+h_{DC})/2\) there. The K terms needed from D use just links on the common facet. Also
\[
 \|P-Y\|^2= Q_{CD}+(O_{C,i}-O_{D,i})/2,\quad
              \sum_D h_{CD}=-(\mathcal R_C+B_C).
\]
The latter follows on each triple from V §2, \(\mathcal R+B=2\langle\sum f_i,b\rangle\) with \(f_i=-\sigma_i V_{jk}\). Apply the coefficient identity after VII (2) using
\(\langle|P_0G|^2\rangle_C=\frac12\sum_D\|P-Y\|^2-B_C/3\). This gives
\[
 2(\mathcal R_C+B_C)=\sum_D(Q_{CD}+u^2-v^2-h_{CD}+h_{DC}),
\]
which proves (2).

The following elementary prices suffice:
\[
 B_C\le13u^4,\quad |\mathcal R_C|\le 3.27u^3+\tfrac83u^4,\quad
                  |h_{DC}|\le 2u\sqrt{B_D}.
\]
Indeed in V the eight three-cubes have \(\sum A_\Gamma=8u^2,\ A_\Gamma\le4u^2\), and the sum of squared chords on each is at most \(1.027 A_\Gamma\). Apply the closed-hexagon bound to each, then divide the sum by two. For the curvature use the signed expansion in Half mesh III with IV's incidence bounds, estimating each absolute cross pairing by the half sum of its two squares. For \(h_{DC}\) only the shared tangential field enters, of norm at most \(\sqrt2 u\), and one facet costs at most twice a cube mean on the b side. In particular
\[
            |T_C|\le (1.635+8u)u^2+3.61\sum_D v^2,\qquad
                          \sum_C|T_C|\le37R.                                 \tag{3}
\]

Apply (2) to cutoffs \(\chi(x/r)\) equal to one on expanding boxes, zero outside their doubles, with a smooth fixed \(0\le\chi\le1\). The square norms of their discrete Laplacians are bounded uniformly in four dimensions. As u is square summable, the paired Laplacian tends to zero by its tail. Nonnegativity and Fatou first give summability of a, then dominated convergence gives
\[
      \boxed{\quad \sum_C a_C=\sum_{\{C,D\}}(u+v)(1-\gamma_{CD})
                      =\sum_C T_C\le37 R .\quad}                            \tag{4}
\]
This also proves the two assertions about Lu. No boundary summability was assumed for square roots.

## 2. Two different covectors for the two first-order equations

We prove the local bound, for \(u>0,\ \max v\le9u\),
\[
            \sum_D (u-v)^2\le354240\,u a_C+3280 B_C .                         \tag{5}
\]
At each corner, for every i take D across the incident facet, \(t=v/u\), \(r=u_{D'}/u\) for the neighbor across the **opposite** facet parallel to it. Define
\[
 E_i=tP-Y,\qquad p_i=\sigma_i(t-1).
\]
Throughout, squared errors divided by zero t are set to zero since in that case \(Y=0\). The half-pair norm gives
\[
       \left\langle\sum_i |E_i|^2/t\right\rangle_C\le 2u a_C.
\]
Indeed the two squared errors \(\|tP-Y\|^2+\|tX-N\|^2\) sum to \(4v^2(1-\gamma)\), and each incident facet is seen with probability \(1/2\).

Stationarity says \(K(p\otimes X)=K((\sigma_i E_i)_i)\), using just in-plane entries. Consequently its pointwise squared norm is at most \(27\sum_i |E_i^{\rm in}|^2/t\). To handle the wedge equation choose a **different** covector \(s_i=\sigma_i z\) and write on out-of-plane entries
\[
                            P-X=-zX+L_i .
\]
The available errors at the two ends of the i-link are \(E=tP-X\) and \(E'=rX-P\), the latter transported back from the opposite facet. Use
\[
\begin{array}{c|c|l}
\text{case}&z&L_i\\ \hline
 t\ge1/9 &(t-1)/t & E/t\\
 t<1/9,\ r\ge2-t &1-r&-E'\\
 t<1/9,\ r<2-t &t-1&[(2-t-r)E-(1-t)^2 E']/(1-tr).
\end{array}
\]
All formulas are componentwise on these entries. In particular the two tiny-amplitude cases require no inverse of t. In the last row the absolute coefficients are at most 2 and 1 since \(2tr\le t+r,\ tr\le2t-t^2\). Thus in every row \( |L_i|^2\le 9 (|E|^2/t+|E'|^2/r)\), by weighted Cauchy. On the cube average, reversing the i-link preserves counting and norm. Hence
\[
 \langle|W(s\otimes X)|^2\rangle_C
 \le 2 B_C+108\left\langle\sum_i |E_i^{\rm out}|^2/t\right\rangle_C
\]
by \(W(s\otimes X)=W((\sigma_i L_i)_i)-b_C\) and \(\|W\|^2=3\).

For every i, \(s_i/p_i\in[1/9,9]\) when defined, with both zero otherwise. Now use the polarized exterior identity
\[
 (p\cdot s)|X|^2=\langle K(pX),K(sX)\rangle+
                         \langle W(pX),W(sX)\rangle ,
\]
where juxtaposition means tensor product. By Cauchy, its square is bounded above by
\[
 (|K(pX)|^2+|W(sX)|^2)(|p|^2+|s|^2)|X|^2 .
\]
Since \(|p|^2+|s|^2\le(9+1/9)p\cdot s\), this yields
\[
              |p|^2 |X|^2\le82(|K(pX)|^2+|W(sX)|^2).
\]
Finally \(\langle |p|^2 |X|^2\rangle_C=\frac12\sum_D(t-1)^2 J_{C|D}
 \ge\frac1{20}\sum_D(u-v)^2\), by the improved lower facet bound. This proves (5). The same proof applies to Maxwell fields, where \(B=\mathcal R=h=0\). For the facet bound there use ordinary closure in the opposite-face difference.

## 3. Consequences

Divide (5) by u. For \(u=0\) the radial cost \(e_C\) equals \(a_C\). When \(\max v>9u\), put \(s=\sum_D v\); then \(e_C\le s+8u\le17(s-8u)\le17(a_C+|T_C|)\). Else use \(e_C\le\sum_D(u-v)^2/u\). By (3),(4) and \(B_C\le13u^4,\ u\le.783\), these give, for instance,
\[
 \begin{split}
            2 E(\sqrt u)&\le 13200000 R,\\
        \sum_{\{C,D\}}\frac{Q_{CD}}{u+v}&<\infty .                           \tag{6}
 \end{split}
\]
The second assertion uses \((u-v)^2/(u+v)\le2(\sqrt u-\sqrt v)^2\) and the angular sum. Set zero over zero to zero. Since \(Q_{CD}\) is half the sum of \(\|P-Y\|^2,\|X-N\|^2\), this proves also the last assertion of the theorem. If using a bound of \(354240\sum a_C+3280\sum B_C/u+17\sum |T_C|\) in (6), the total is less than the stated rounded constant for \(R>0\).

For (1), if any \(v>9u\) then \(v^p>8u^p\), and at \(u=0\) the statement is immediate. Otherwise
\[
  t^p\ge 1+p(t-1)-(1-p)(t-1)^2\qquad(t\ge0)
\]
by the tangent to \(t^{p-1}\) multiplied by t. Now \(p>354240(1-p)\). Apply (2),(5), and \(|T_C|\le2350u^2\) in this case, obtaining (1) including the Maxwell specialization.

In the global angular identity there is also the useful exact form
\[
 \sum_{\{C,D\}}(u+v)(1-\gamma_{CD})
  =\sum_C\frac{\mathcal R_C+B_C}{u_C}
    +\frac12\sum_{\{C,D\}}(u^{-1}-v^{-1})(h_{CD}-h_{DC}).
\]
Use zero inverse at a zero amplitude. All terms involving either h there vanish because the tangential sines are shared. This follows from \(\sum_D h_{CD}=-(\mathcal R_C+B_C)\) and (2)–(4).

There is considerable slack in (5). The bound in (6) is for finiteness and removal of boundary terms. A contradiction at the action cap needs a coefficient of order four with the appropriate dependence on \(\sum u^3/R\). In particular none of (1)–(6) proves a stationary gap in the middle window.

## 4. Reproduction

Use patchpolar.py alongside shell192.py, shellflux.py, shellrobust.py and shell640.py, with python-flint and assertions. The code evaluates the two sides of (2) independently on the nine cubes of VI and VIII and all 49 cubes of the two-layer example XI. The directed radial and angular sums are respectively about \((.77049,2.73022), (1.19785,3.40532), (5.10222,10.24463)\). These are **local** sums, so the boundary term \(\sum Lu\) is still present. The calculation checks identities and constants, separately from the global argument.
