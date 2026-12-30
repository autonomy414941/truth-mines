# The square-root test XLIX. The unshifted chord price on a site star, with every shift inside a one-shell quadratic form

A site weight can use the fundamental Jacobi equation without an adjoint wedge term. The price before shifting is the full chord price, bounded on the **site** by exactly the same graph as on the cube. The shifts of the triangles become source vectors on the other plaquette diagonal. The correction for using chords instead of sines in the scalar comparison includes a nonnegative square-density term. We give an identity on arbitrary fields and isolate the single remaining weighted inequality at sine cap .3195. Its sign is open.

## 1. Data

Work with 4D SU(2) Wilson links on a torus or the full lattice at finite action. Use the site sum and independent mean of the 16 signs, denoted by \(\int\). Write \(x^i=x+\sigma_i e_i\), and let \(S_i\) denote motion to that point and reversal of the i sign. Let \(F_i\) reverse just the sign at x. In products of paths all steps are inward in the specified oriented cell. Write \(E_i(x)\) for the inward link. Let \(P_{ij}=U_{ij}\overline{U_{ji}}\), \(V_{ij}=\sigma_i\sigma_j\operatorname{Im}P_{ij}\), \(y_{ij}=1-\Re P_{ij},\ \ell_{ij}^2=2y_{ij}\). Use a positive site function \(\Phi\) bounded above and away from zero and put
\[
 \eta_x=\Phi_x^{-2},\quad r_i=\Phi_{x^i}/\Phi_x,\quad z_i=1-r_i^{-2},\quad
 U_x^2=\mathbf E_\sigma\sum_{i<j}\ell_{ij}^2,\quad
 {\cal P}=2\sum_x\eta_x U_x^2{\cal L}\Phi_x/\Phi_x.
\]
Here \({\cal L}\) is the positive nearest-neighbor Laplacian. We use the path notation of XLV. For each increasing triple and its three cyclic orders i,j,k, set
\[
 \begin{gathered}
 A_i=U_{jki}-U_{kji},\quad R_i=U_{ijk}-U_{ikj},\quad B_i=R_i-A_i,
 \quad y_i=y_{jk},\quad f_i=-\sigma_i V_{jk},\\
 D_{jk}(x)=\text{transport }x^j\to x^k\text{ via }x
              -\text{transport via }x^{jk},\qquad
 \tau(x)=\Re(D_{ij}D_{jk}D_{ki}).
 \end{gathered}
\]
At a reflected point use the reflected signs. Dependent triple indices are suppressed. Define the unshifted site price
\[
 C_0(x)=\mathbf E_\sigma\sum_{\rm triples,cyc}
                  (8y_i y_j-4\tau(x)).
\]
Then XLVII (1) holds verbatim,
\[
 C_0(x)\le2U_x^2 V_x,\quad
 V_x=4\lambda_x(1+\min(\lambda_x,M_0/2)),\quad
 \lambda_x=U_x/\sqrt6,
                                                                               \tag{1}
\]
where \(M_0\) is a chord cap. Indeed the 24 incident plaquettes are now indexed by two moving axes with signed bits. The graph of adjacent pairs is unchanged, with common signed axis. The cubic incidence bound uses triples of pairs **forming triangles** of the four axes. In XLVII it uses the complementary **stars** instead. For the triangle version use XXXI §2 on the 24 chord magnitudes. For clarity the cubic term to bound is \(12\mathbf E_\sigma\sum_{\rm triples}\ell_i\ell_j\ell_k\), with the three chords of each triple in cyclic notation. Its bound is \(48\lambda_x^3\). The ordered graph quadratic term is again one eighth of the graph form on squared chords. Each pair is present with probability \(1/8\).

There are eight groups of three slots l, each slot with an axis i. The following table defines \(X,Y,W\) in each slot.

| group | ordered i | X | Y | W |
|---|---|---|---|---|
| directed j edge | \(i\ne j\) | \(\sigma_i V_{ij}\) | \(\sigma_i F_i V_{ij}\) | X |
| increasing triple | cyclic i | \(R_i\) | \(A_i\) | Y |

Write \(G=X-Y,\ M=(X+Y)/2\) in each slot, \({\cal H}\) for group sum and \(D={\cal H}G\). In triples \(D=0\) by Jacobi. At edges D is the Wilson force up to a common orientation. Thus D vanishes at stationarity. With \(Z_l=z_i W_l\) put
\[
               {\cal F}=\int\eta\big(|D|^2-{\cal H}Z\cdot D\big).
\]
Use real Euclidean inner products in the appropriate quaternion spaces, summing over indicated slots or groups.

## 2. Weighted balance

The following is an exact equality, before imposing force zero:
\[
 \begin{split}
 K&=\int\eta(|G|^2-Z\cdot G)
       =\int\eta\sum_l (r_i^{-2} X_l-Y_l)\cdot G_l\\
  &={\cal F}+\int\eta\sum_{\rm triples,cyc}
       \left[2(4-z_i-z_j)y_i y_j-4\tau(x^k)\right]
       ={\cal F}+\sum_x\eta_x C_0(x)+\Delta .                                   \tag{2}
 \end{split}
\]
For edge slots \(F_iG_i=G_i,\ F_i X_i=-Y_i\), so the integrated edge contribution is \(\int\eta\sum(2-z_i)X_i\cdot G_i\). Replace \(G_i\) by the force minus the other two entries. For \(i\ne j\) in the k-edge, \(X_i\cdot X_j=-f_i\cdot f_j\), and \(F_j\) fixes \(X_i,z_i\). Thus the force part is \({\cal F}\), and the rest is
\(2\int\eta\sum_{\rm triples,\ i\ne j}(2-z_i)f_i\cdot f_j\)
with **ordered** i,j. Here the force is invariant under all sign reversals other than that of its edge.

For transverse slots \(S_i\) exchanges the two paths of comparison in the sense that it exchanges the two norms and preserves \(A_i\cdot R_i\). This follows by gauging the normal links in that three-cube to identity. Consequently \(\int\eta z_i|B_i|^2=0\) and the integrated transverse part is
\(-2\int\eta\sum A_i\cdot B_i\).
Now \(B_i=\sum_{j\ne i}(A_j-R_j)\). The polarizations XLV (2) give
\[
 A_i\cdot(A_j-R_j)=
 \tau(x^k)-y_i y_j+ f_i\cdot f_j-y_i y_j(x^j)+f_i(x^j)\cdot f_j(x^j).
\]
Reflect the last two terms by \(S_j\), preserving \(y_i\) and changing the weight to \(\eta_x(1-z_j)\). Summation in both orders cancels the edge cross products exactly. This proves (2). Its trace counterpart, **pointwise**, is
\[
       |{\cal H}Z|^2-|Z|^2=
         2\sum_{\rm triples,cyc} z_i z_j(\tau(x^k)-y_i y_j).                    \tag{3}
\]

## 3. A change of diagonal

For each cyclic i,j,k define
\[
 P_i^*(x)=\overline{D_{ki}(x)D_{ij}(x)}\,E_i(x^k).
\]
This is a quaternion on the diagonal from \(x^j\) to \(x^{ki}\). Then
\[
      |P_i^*|=\ell_j\ell_k,\qquad
     \boxed{\quad \tau(x^i)-\tau(x)=B_i(x^j)\cdot P_i^*(x).\quad}              \tag{4}
\]
In an axial gauge along i, the two differences involving i flip sign under \(S_i\), since each is the difference of the same two links in reversed order. The third difference, \(D_{jk}\), changes by precisely \(B_i(x^j)\). The displayed expression restores the endpoint frames, so it is valid in any gauge. In particular the transverse difference is on the **other** diagonal of the plane jk.

For a triple slot let
\[
 Q_l=z_i(y_j+y_k)M_l
           -\frac{2}{\eta_x} S_j(\eta z_i P_i^*).
\]
In the second term the reversed j sign at \(x^j\) puts the endpoints at x and \(x^{ijk}\), just those of G. We claim
\[
                         \Delta=\int\eta\sum_{\rm triple\ slots} Q_l\cdot G_l . \tag{5}
\]
Indeed the change in the real products in (2) is
\(-2\int\eta\sum_{\rm triples,cyc} z_i y_i(y_j+y_k)\).
Under \(S_i\), \(y_j,y_k\) are unchanged and \(\eta z_i\) changes sign. The resulting difference uses \(y_i(x^i)-y_i=M_i\cdot G_i\). The triangle change is
\(-2\int\eta\sum_{\rm triples,cyc} z_i(\tau(x^i)-\tau(x))\),
again by \(S_i\). Apply (4) followed by \(S_j\). This proves (5). The reversed cyclic choice gives the corresponding other representation after reversing orientations.

## 4. One quadratic form with no shifted price

Use
\[
 d=(r+r^{-3})/2,\qquad t=(r^2-1)(2r^2-r+2)/r^3,\qquad
 w=(r-1)^2(r^2+r+1)/r^3
\]
at \(r=r_i\) on each slot. For the in-plane slot in group j, set
\[
 e_l=y_{ij},\qquad e'_l=F_i y_{ij},\qquad
 Q_l=4(r_i-1)\frac{e_l+e'_l}{2-e_l-e'_l} M_l .
\]
Write \(e_l=0\) in triple slots. Assume positive plaquette real parts uniformly bounded below for this step. Then
\[
 \boxed{\begin{aligned}
 \sum_x\eta_x C_0(x)+{\cal F}-{\cal P}
  &=\int\eta\sum_l\left[d_l|G_l|^2-(t_l M_l+Q_l)\cdot G_l
                     +2w_l(|M_l|^2+e_l^2)\right]=:{\cal B}.
 \end{aligned}}                                                               \tag{6}
\]
All sources depend on the central site and its first shell of cells. The mixed term uses an actual opposite diagonal and the difference of the two weights there. Replacing these by data of the normal edge at x would change the identity.

To verify (6), subtract first
\[
 {\cal P}_s=2\int\eta\sum_l(1-r_i)(|Y_l|^2-r_i^{-3}|X_l|^2)
\]
from the second form of K. Expanding gives \(d|G|^2-t M\cdot G+2w|M|^2\). Under \(S_i\), the subtracted X term transfers onto the near squared chord in a triple and onto the shared squared sine in an edge slot. In an edge slot the two squared sines now average over both signs of i. Consequently
\[
 {\cal P}-{\cal P}_s=
    2\int\eta\sum_{\rm edge\ slots}(1-r_i)(e_l^2+(e'_l)^2).
\]
But
\[
        (e'_l)^2-e_l^2
            =-2\frac{e_l+e'_l}{2-e_l-e'_l}M_l\cdot G_l
\]
by the sine square \(e(2-e)\). Also \(S_i\) preserves \(e_l^2\) and averaging \(\eta(1-r_i)\) over this reflection gives \(-\eta w_l/2\). Thus the last difference is exactly
\(\int\eta\sum_{\rm edge\ slots}(Q_l\cdot G_l-2w_l e_l^2)\).
Use (2) and (5) to conclude. At finite action all these equalities follow by absolute summability, since the shifts are bounded, and the face chords, forces and differences are square summable with finite overlap.

Here is the projected form of (6). For each group g set
\[
 N_l=(t_l M_l+Q_l)/(2d_l),\quad S_g=\sum_{l\in g}d_l^{-1},\quad
 L_g=D_g-\sum_{l\in g}N_l .
\]
Then
\[
 \begin{split}
 {\cal B}=\int\eta\bigg\{&
 \sum_g\sum_{l\in g}d_l|G_l-N_l-L_g/(d_l S_g)|^2+\sum_g|L_g|^2/S_g\\
 &+\sum_l[2w_l(|M_l|^2+e_l^2)-d_l|N_l|^2]\bigg\}.                            \tag{7}
 \end{split}
\]
The first line is nonnegative. With \(Q_l=0\), the diagonal remainder \(2w_l-t_l^2/(6d_l)\) of XLV is nonnegative with fourth-order vanishing, but (7) has extra source terms and a nontrivial group comparison.

## 5. Exact remaining test

Suppose \(\sum_p y_p\le12\pi^2/11\), all sines at most .3195 and all real parts positive. Then the chord cap \(M_0=.324\) applies. Each plaquette is seen with probability \(1/4\) at each of four vertices, so \(\sum U_x^2\le24\pi^2/11\). Equation (1) and the scalar certificate of XLVII give \(\sum V_x|f_x|^2\le.990 E(f)\) on the full lattice. For a stationary field use the positive bounded \(\Phi\) of XLI with
\({\cal L}\Phi=V\Phi/a\), \(.990<a<1\), as for the cube version. The exterior decay argument applies to the site amplitudes by finite overlap. Put
\[
 {\cal T}=\sum_x2\eta_x U_x^2 V_x,\qquad
 {\cal R}=\sum_x\eta_x(2U_x^2 V_x-C_0(x))\ge0 .
\]
Then every such nonflat stationary field requires
\[
                         -{\cal B}-{\cal R}=(a^{-1}-1){\cal T}>0.              \tag{8}
\]
The sole signed comparison left in this formulation is to bound \(-{\cal B}\) strictly below \({\cal R}+(a^{-1}-1){\cal T}\). Neither the shifted triangle nor the replacement of sine by chord has been left as an unspecified error. The group comparison in (7) has not been proved large enough. In particular this is not an exclusion of the globally stationary case.

Run sitestar.py with standard Python beside sharpforce.py and jacobiedge.py. It checks the force terms, weighted balance, trace, shifted triangle, real-part correction, midpoint projection without Q, and final (6) by fractions on three periodic fields with nonzero force and nonzero shifts. One fixture checks the .324 chord cap directly. The projection (7) with Q follows algebraically by expanding the squares.
