# The square-root test XXV. Exact chiral facet transfer for Wilson fields, the two positive squares and a minority load above 81

This is a nonlinear identity for the one-shell stationarity remainder, following XXIV. It treats moving chiral directions on the actual plaquette arrays. The scalar advantage from selecting the minority in the [Riesz and cup audit](riesz-fractional-sobolev-single-corner-cup-repair-and-lane-emden-bridge.md) §6 does not permit using a bound on the **total** load normalized by the **total** amplitude as a bound on the minority load normalized by the minority amplitude. The quantitative failure below is for the natural projected identity. We do not infer an obstruction to all global estimates.

## 1. Definitions

Use increasing planes, Euclidean color and the 16-corner mean \(\langle\cdot\rangle_C\) of IV. At a corner (vertex x, signs \(\sigma\) pointing into C), let \(V_{ij}=\sigma_i\sigma_j\operatorname{Im}P_{\sigma_i i,\sigma_j j}(x)\) in quaternion convention. Let \(S_i\) move along that edge with a sign flip and adjoint transport, \(F_i\) flip the sign at x. Put
\[
 G_i=\partial_i V,\quad\partial_i=\sigma_i(S_i-F_i),\quad
 W G=\sum_i e_i\wedge G_i=b,\quad K G=\sum_i\iota_iG_i,\quad
 P_0=I-(W^*W+K^*K)/3.
\]
Stationarity on C's links is \(KG=0\) at its corners. In oriented axes 0123 use \(P_s=(1+s*)/2\), \(s=\pm1\), and write subscript s on a two-form or a jet for projection. The projection \(P_0\) commutes with \(P_s\). The letter b in this note is the wedge defect.

At a shared facet \(C|D\) normal to i use the mean \([\cdot]_{CD}\) over its eight vertices in the common frame. At any such vertex put
\[
 X=V,\quad Y=F_i V,\quad P=S_i V,\quad N=F_i S_i V,
 \quad g=\sigma_i G_i=P-Y,\quad w=\sigma_i(W^*b)_i .
\]
Here N means the field opposite Y inside D transported to the shared vertex, i.e. evaluate \(S_i V\) at the flipped sign. Reversing the facet swaps \(X,Y\) and \(P,N\), and uses D's own w. The in-plane parts containing i agree between P and X, and the out-of-plane parts agree between X and Y. Thus \(P-X\) is purely out of plane and \(X-Y\) purely in plane.

Use these **directed** data, with the same s in a given formula,
\[
\begin{array}{ll}
 J_{s,CD}=[|X_s|^2]_{CD},&
 r_{s,CD}=[X_s\cdot(g-w/3)]_{CD},\\
 H_{s,CD}=[X_s\cdot w]_{CD},&
 m_{s,CD}=[(X-Y)_s\cdot(g-w)]_{CD},\\
 O_{C,i}=[|P-X|^2]_{CD},& a_{s,C}=\langle|V_s|^2\rangle_C .
\end{array}
\]
O is independent of which of the two parallel facets is used. For any directed variable z write \(\Delta z=z_{CD}-z_{DC}\) with C first. For a cube variable use the analogous convention. Then
\[
               \boxed{\quad \Delta r_s=\Delta a_s-\Delta O_i/4
                                                      -\Delta H_s/3 .\quad}    \tag{1}
\]
Indeed in \(\Delta[X_s\cdot g]\) the mixed product cancels. Also \([X_s\cdot P_s]=a_{s,C}-O_{C,i}/4\), because \(|(P-X)_s|^2=|P-X|^2/2\). This proves (1). The extra m terms satisfy
\[
       \Delta m_++\Delta m_-=0,\qquad
       \Delta m_s=\tfrac{s}2 [*(X-Y)\cdot(P-X+N-Y-w_{CD}-w_{DC})]_{CD}.         \tag{2}
\]
This follows by subtraction with the sign of each w included. The expression in parentheses is purely out of plane. In particular (2) is a genuine exchange between the two sectors.

## 2. Entirely internal load and its one-shell identity

Let \(B_C=\langle|b|^2\rangle_C,\ N_i=(1-S_i)/2\) on corners. Use the unambiguous interior product \((W^*b)_i=\iota_i b\). Define
\[
 \mathcal R_{s,C}=-2\left\langle\sum_i \sigma_i V_s\cdot\iota_i(N_i b)
                                                \right\rangle_C,\qquad
 Y_{s,C}=\mathcal R_{s,C}+B_C/3 .
\]
These terms are completely internal since b uses just the three outgoing transverse derivatives on each triple. Their sum over s is the \(Y_C=\mathcal R_C+2B_C/3\) of IV. Define
\[
 D^0_{s,C}=\langle |P_0 G_s|^2\rangle_C,\qquad
 S_{s,C}=D^0_{s,C}-\tfrac34\sum_{D\sim C}r_{s,CD}^2/J_{s,CD}.
\]
At \(J=0\) use \(r^2/J=0\). With stationarity on the 32 links of C,
\[
 \boxed{\quad
 Y_{s,C}= S_{s,C}+\tfrac34\sum_D r_{s,CD}^2/J_{s,CD}
      +\tfrac12\sum_D\big(\Delta a_s-\Delta O_i/4-\Delta H_s-\Delta m_s\big),
            \qquad S_{s,C}\ge0 .
 \quad}                                                                        \tag{3}
\]
In particular this separates a divergence involving only one shell from nonnegative terms. The correction \(\Delta m_s\) cannot simply be omitted in the one-sector equation.

For positivity, \(P_0G=G-W^*b/3\) at C. At each corner use \(|P_0(p\otimes V_s)|^2=2|p|^2|V_s|^2/3\) for arbitrary p. Optimizing against \(P_0 G_s\) gives \(\sum_i|V_s\cdot(P_0G_s)_i|^2\le2|V_s|^2|P_0G_s|^2/3\). Cauchy on each shared facet and the factor two between the facet sum and corner mean give the stated \(S\ge0\). Equivalently S is the minimum remaining square in \(\langle|P_0(G_s+p\otimes V_s)|^2\rangle_C\) for a separate real \(p_i\) constant on each incident facet.

For the identity take the test \(Z=\eta V_s\), with \(\eta\) a cube weight supported at C, in II (2). This is the summation by parts identity
\[
 \int \partial Z\cdot G -(W\partial Z)\cdot b-(K\partial Z)\cdot KG
           =-2\int \sum_i\sigma_i Z\cdot\iota_i(N_i b).
\]
The nonzero derivatives of Z away from C are at shared facets. Their K tests use only the tangential edges of C, so the KG terms vanish. Exactly
\(\partial_i Z=\eta P_s G_i+\sigma_i(\eta-F_i\eta)P_s F_i V\).
The first term gives \(\eta(D^0_{s,C}-B_C/3)\), since \(W P_s G=b/2\) and \(\langle|G_s|^2\rangle_C=D^0_{s,C}+B_C/6\). The second term at a directed facet, after removing the weight difference and the counting factor \(1/2\), gives
\[
 [Y_s\cdot(g-w)]_{CD}= r_{s,CD}-2H_{s,CD}/3-m_{s,CD}.
\]
Subtract its reverse appearance and use (1). This proves (3).

## 3. The two positive edge terms at arbitrary weights

Assume global stationarity and finite action on the full lattice or a torus. Take bounded positive weights \(\eta_C\). For each sector separately multiply (3) by \(\eta_C\) and sum. The last term gives
\[
                 \tfrac12\sum_{\{C,D\}}(\eta_C-\eta_D)
                            (\Delta r_s-2\Delta H_s/3-\Delta m_s) .
\]
Use each edge once. With \(U=J_{s,CD}/\eta_C,\ V'=J_{s,DC}/\eta_D,\ r=r_{s,CD},\ r'=r_{s,DC}\) the radial terms in (3) give exactly
\[
 \frac34\sum_{\{C,D\}}
  \left[
    \frac{(\Delta a_s-\Delta O_i/4-\Delta H_s/3)^2}{U+V'}
      + \frac{U V'}{U+V'}\left(\frac rU+\frac{r'}{V'}\right)^2
  \right].                                                                     \tag{4}
\]
Use the first term alone when exactly one denominator vanishes, zero if both vanish. This is a two-variable square completion, with no loss from the smaller endpoint. All sums converge for bounded weights since the fields and their first differences are square summable, and \(r^2/J\) is bounded by the projected derivative energy after facet averaging. In particular for constant weights the right side of (4) plus \(\sum S_{s,C}\) is the **entire** summed \(Y_s\).

Taking the same \(\eta\) for the two signs cancels the m transfer on every edge. The two r squares still distinguish the relative motion of the chiral amplitudes. For example, before (4) the gain over combining r first at a directed facet is exactly
\[
        \frac{3\eta_C}{4}\frac{J_+J_-}{J_++J_-}
                           (r_+/J_+-r_-/J_-)^2
\]
when both J are positive. Taking a singular weight must first be regularized. No estimate controlling the signed gradient term for all such weights follows by dropping it.

## 4. Numerical consequence on exactly stationary patches

The following script uses VI, VIII of this series and the 640-link solution. The intrinsic side is computed directly with \(N_i b\), independently of the divergence and projected derivatives. The first test uses the arms with \(\theta=.6\). At the center in this frame the small sector is minus. The intervals give
\[
 \begin{split}
  (a_+,a_-)&\simeq(.50869719,.01681644),\\
  (Y_+,Y_-)&\simeq(1.35470534,.17686843),\qquad B_C/3\simeq.16974621,\\
     3.26598<&\ \mathcal R_-/a_-^{3/2}<3.26599,\qquad
      81.10532<Y_-/a_-^{3/2}<81.10534 .
 \end{split}
\]
Here \(\frac12\sum_D\Delta m_+\simeq.0699564\) at the center. Across the nine stationary cubes \(a_-\) sums to .127135 and \(a_+\) to 2.86998. On all 49 cubes of XI the sums are .55498 and 10.00600, and the total \(S_-\) is .435824. These finite-region sums retain boundary terms. The calculation does not assign the minority of a hypothetical global solution from these local data, and does not refute a global bound including the divergence and the retained squares. The large individual ratio is a reason to use **one common normalization** while retaining the positive two-sector terms of (4).

Run chiralfee.py with shell192.py, shellflux.py, shellrobust.py and shell640.py. The independent unprojected check facetres.py also tests the summed formula with both sectors combined before the normal projections. Use python-flint and enabled assertions.

Numerical checks in `chiralfee.py` and `facetres.py`. Use python-flint.
