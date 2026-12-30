# The square-root test XLVI. A quaternionic equation on each diagonal with independent plaquette weights

The four link equations surrounding **one plaquette** suffice for a useful elliptic identity. One can choose either diagonal separately, in every plaquette. This gives a choice of two angular defects and a signed correction in the scalar inequality. The fundamental transverse differences in XLV appear without an adjoint Bianchi error. The formula holds also with a nonzero link residual and in lattice dimensions other than four.

## 1. Vector equation

Use unit quaternions and real Euclidean dot product. Fix a plaquette p in signed directions j,k from x to the opposite corner h. Write \(U=U_{jk}, V=U_{kj}\) for the two paths from x to h, \(D=U-V\). Thus
\[
 y_p=1-U\cdot V,\quad \ell_p=|D|=\sqrt{2y_p},\quad
 m_p=|\operatorname{Im}(U\bar V)|=\ell_p\sqrt{1-\ell_p^2/4}.
\]
Direct each of its edges from x towards h. For an edge e and a face q touching it let \(a^e_q=\operatorname{Im}P_q\) at the start of e, traversing e first. Write \(F_e=\sum_{q\ni e}a^e_q\). If e is in \(T=L U_e R\), T equal to U or V, set
\[
    \epsilon_U=1,\quad\epsilon_V=-1,\quad
    T_e(a)=\epsilon_T L a U_e R .
\]
Let \(q_e\) be the coplanar neighbor across e and \(H_e=-T_e(a^e_{q_e})\).

For each three-cube \(\Gamma\supset p\), let i be the signed direction into it normal to p. If \(T=U_{ab}\) with \(a,b=j,k\) in either order, write
\[
    T_1=U_{ia,-i,b},\qquad T_2=U_{a,i,b,-i},\qquad
    T_f=U_{i,a,b,-i},\quad
    C_T=(T-T_1)\bar T(T-T_2).
\]
These detours replace first, second, or both edges of T by the opposite paths around side faces \(q_1(T),q_2(T)\) of the three-cube. Set \(s_T=2-T\cdot T_1-T\cdot T_2=y_{q_1(T)}+y_{q_2(T)}\) and \(D_f=U_f-V_f\). This opposite-face transport has length \(\ell_{p_i}\) for the translate \(p_i\) of p by i. Then
\[
 \boxed{\quad
  (4-2y_p)D-\sum_e H_e+\sum_{\Gamma\supset p}(D-D_f)
      =\sum_e T_e F_e+
        \sum_{\Gamma\supset p}\sum_{T=U,V}\epsilon_T(s_T T-C_T).\quad}           \tag{1}
\]
All terms have the same two endpoints and transform in the same frames.

Indeed \(T_e a_p^e=D-\epsilon_T y_p T\). For a side face across one of the edges of T the contribution to the residual is \(\epsilon_T[(1-y_q)T-T_b]\), with \(T_b\) the detour at that edge. Add the two contributions. Since \(T_1\bar T T_2=T_f\), one has \(C_T=T-T_1-T_2+T_f\). The sum on this path is therefore \(\epsilon_T[T-T_f-s_T T+C_T]\). Adding both paths and the four coplanar contributions gives (1).

## 2. One equation per diagonal, and one independent weight per plaquette

At the middle vertex z of T let \(\tau_\Gamma(z)\) be the real triangle product of XLV. Its three factors are transport differences between the three neighbors of z via z and via the other corner of each square. The identity
\[
                    \epsilon_T D\cdot C_T=\tau_\Gamma(z)
\]
is exact. In fact the factors from x to \(z+i\) and then to h multiply to \(C_T\) by cancelling the two opposite i-edges through z, and the third is \(\epsilon_T\bar D\). In particular
\[
                         |\tau_\Gamma(z)|\le \ell_p\ell_{q_1(T)}\ell_{q_2(T)} .
\]
Taking the dot product with D gives
\[
 \boxed{\quad
 \sum_e(m_p^2-D\cdot H_e)+\sum_{\Gamma\supset p}(\ell_p^2-D\cdot D_f)
    =\sum_e a_p^e\cdot F_e+
       \sum_{\Gamma\supset p}\bigg[y_p\sum_{q\ {\rm side}}y_q
                             -\sum_{T=U,V}\tau_\Gamma(z_T)\bigg].\quad}          \tag{2}
\]
Here \(D\cdot H_e=-a_p^e\cdot a_{q_e}^e\), independent of the diagonal. The force projection is independent too. The two transverse scalar products and triangle sums (one set per diagonal) vary together. In a single three-cube the difference of the two \(D\cdot D_f\)'s equals the difference of the two triangle sums. This follows already from the proof restricted to its side contributions.

One can multiply (2) by arbitrary independent scalars \(h_p\) and sum. In the average on diagonals the triangle sum becomes twice the four-vertex mean on p. At stationarity the result with \(h_p=\frac14\sum_{C\supset p}\eta_C\) in dimension four recovers (1) of XLV. To see the counting on its curvature side, fix p and a three-cube through it. The two choices of the missing fourth direction have a pair of coefficients \(\eta_C+\eta_{D(i)}\) each. They sum to the four weights at p. The conditional mean on the near face has probability one half inside the three-cube. Together with the half sum over facets these give precisely \(h_p\). Equation (2) also allows weights that need not arise by that averaging.

## 3. A scalar inequality with a diagonal choice

Suppose the four links of p are stationary. For each \(\Gamma\) use the two pairs of side chords, ordered by low and high coordinate on the j and k axes relative to the given x. Concretely write \(A_0,A_1\) for the lengths on the faces parallel to i,k at j-coordinate 0,1 and \(B_0,B_1\) for the faces parallel to i,j at k-coordinate 0,1. Write \(\bar A=(A_0+A_1)/2,\ \delta A=(A_1-A_0)/2\), and likewise for B. The two product sums at the middle vertices are \(2(\bar A\bar B\mp\delta A\delta B)\). Put
\[
        L_\parallel f_p=\sum_e(f_p-f_{q_e}),\qquad
        L_\perp f_p=\sum_{\Gamma\supset p}(f_p-f_{p_i}).
\]
If \(0<\ell_p<2\), one has
\[
 \boxed{\quad
 (1-y_p)L_\parallel\ell_p+L_\perp\ell_p
   \le\sum_{\Gamma\supset p}
        \left[\frac{\ell_p}2\sum_{q\ {\rm side}}y_q+2\bar A\bar B\right]
                       -2\left|\sum_{\Gamma\supset p}\delta A\delta B\right| .\quad}     \tag{3}
\]
For the parallel terms use \(D\cdot H_e\le m_p m_{q_e}\) and the concavity of \(m(l)=l\sqrt{1-l^2/4}\), with \(m(l)m'(l)=l(1-l^2/2)\). For the transverse terms use \(D\cdot D_f\le\ell_p\ell_{p_i}\). Apply the triangle estimate to (2), divide by \(\ell_p\), and take the better of the two diagonals. At \(\ell_p=0\), (3) follows by signs. It is uniformly elliptic at a positive lower bound on the plaquette cosines. The absolute value goes **outside** the sum because the choice made here is common to all three-cubes at p.

For the minimizing diagonal at \(\ell_p>0\), the slack in (3) times \(\ell_p\) is exactly the sum of the following nonnegative terms:
\[
 \begin{aligned}
 &\sum_e\left[m_pm_{q_e}-D\cdot H_e+
       m_p\big(m_p+m'(\ell_p)(\ell_{q_e}-\ell_p)-m_{q_e}\big)\right],\\
 &\sum_\Gamma\left[\ell_p\ell_{p_i}-D\cdot D_f
         +\sum_{T=U,V}(\ell_p\ell_{q_1(T)}\ell_{q_2(T)}+\tau_\Gamma(z_T))\right].
 \end{aligned}
\]
The result uses the neighboring equation on the same four links as (1). It does not give stationarity on all nearby links, and the scalar inequality alone does not pay the critical square-root gradient. The exact vector identity and the retained slack provide additional constraints for that comparison.

Run diaglaw.py beside sharpforce.py from XXXVII with standard Python. It checks arbitrary nonstationary fields by rational arithmetic in dimensions three through five, on all orientations of a face through a starting vertex and on both diagonals. It also checks the uniform chord rewrite with the parallel correction \(y_p L_\parallel y_p\).
