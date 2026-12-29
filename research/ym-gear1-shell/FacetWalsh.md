# The square-root test XXXV. Four-corner identities and an edge-odd test removing the transverse product

The transverse product in the moving midpoint identity XXXIV has no small relative coefficient by a simple estimate at sine .3195. Here are two ways to handle it. The first identifies the entire constant-weight part as a signed fifth-order correction and a product with *two* powers of curvature. The second removes the product from the curvature side for **any** weight, in exchange for a change in the local quartic and a test involving only mixed second differences of the weight. The latter operation uses the three directions of each cube together. The price is explicit and is not bounded away by assumption.

## 1. A scalar transform on a single plaquette

Use XXVIII and XXXIV. For the cyclic order i,j,k write
\[
 a=V_{jk},\quad b=V_{ki},\quad c=V_{ij},\quad
 a'=S_i a,\quad b'=S_j b,\quad
 g_i=\sigma_i(a'-a),\quad g_j=\sigma_j(b'-b).
\]
Let \(h=\operatorname{Re}P_{\sigma_i i,\sigma_j j}\),
\(R=\operatorname{Ad}(h+\tau c),\ \tau=\sigma_i\sigma_j\),
\(x=|c|^2,\ l=1-x/2,\ T=\det(a,b,c)\) and
\[
 M=\tau(b\times c)\cdot(c\times a),\quad
 D=2\tau a\cdot(1-R^{-1})b=-4(hT+M),\quad
 J=(c\times g_i)\cdot(c\times g_j),\quad
 W_{ij}=-2g_i\cdot(R-1)g_j .
\]
Here M and D denote **one cyclic pair**, and W with indices is the pair contribution to mix. Use \(s_i,s_j\) for the two scalar reflections across the corresponding edges of this square. Write \(\bar f,f_i,f_j,f_{ij}\) for the four orthogonal projections onto the even-even, odd-even, even-odd and odd-odd parts under these reflections, using the mean on the four corners. Thus \(4 f_{ij}=(1-s_i)(1-s_j)f\). The scalar h and x are invariant.

The following hold at every corner
\[
\begin{aligned}
 4\bar M&=-J-\tfrac x2 s_i s_j D,\\
 4 M_i&=\sigma_i(c\times(a+a'))\cdot(c\times g_j)+\tfrac x2 s_i s_j D,\\
 4 M_j&=\sigma_j(c\times(b+b'))\cdot(c\times g_i)+\tfrac x2 s_i s_j D,\\
 W_{ij}+8M&=-(1-s_i)(1-s_j)D.                                                 \tag{1}
\end{aligned}
\]
For the first three, put \(Z(A,B)=(c\times A)\cdot(c\times B)\). The four values of M in order \(1,s_i,s_j,s_i s_j\) are
\(-\tau[Z(a,b),-Z(a',b),-Z(a,b'),Z(a',Rb')]\). The diagonal follows by transporting the same square along the two paths. Use
\(Z(a',Rb')=Z(a',b')+x\,a'\cdot(R-1)b'\) and \(s_i s_j D=2\tau a'\cdot(R-1)b'\). The last line is the pair identity of XXVIII (2), also obtained by expanding \(g_i,g_j\).

A second average of the first line gives
\[
 l\bar M=\tfrac x2 h\bar T-\bar J/4,\qquad
 \bar D=\frac{-4h\bar T+\bar J}{l},\qquad
 \overline{W_{ij}}=\frac{2\bar J-4xh\bar T}{l}.                                \tag{2}
\]
All signs of the real part are allowed. For example after unweighted summation
\[
 \left|\int\sum_{\rm triples,cyc}
        \left(W_{ij}+\tfrac{4xh}{l}T\right)\right|
 \le \frac{2m^2}{1-m^2/2}\int |G_{\rm out}|^2,
\]
where \(|c|\le m\) for all faces. Each g occurs twice and
\(|J|\le x(|g_i|^2+|g_j|^2)/2\). In the expression with the leading wedge-square load of XXXII, the corresponding pair formula is
\[
 \overline{-4hT+\tfrac{28}3 M+W_{ij}}
          =-4h(1-\tfrac{x}{6l})\bar T-\bar J/(3l).
\]
In this loaded formula the price of the product is only \(m^2/[3(1-m^2/2)]\) times the transverse energy, less than .036 at \(m=.3195\). The separate \(8Q/3\) term is unchanged. The unweighted coefficient here does **not** apply unaltered at a variable weight. The exact additional terms for W alone are
\[
 \overline{\eta W_{ij}}=
 \bar\eta\,(2\bar J-4xh\bar T)/l
       -8\overline{\eta_i M_i+\eta_j M_j}+\overline{\eta_{ij} W_{ij}} .         \tag{3}
\]
In particular the first two oscillations can be evaluated using the single-difference formulas in (1).

## 2. An arbitrary local change of the paired test

Use a fixed triple with cyclic indexing. Now write \(D_{ij}=D\) to distinguish its three cyclic pairs. Prescribe scalar corner coefficients \(\rho_{ij},\rho_{jk},\rho_{ki}\) and let
\[
 p_{ij}=s_i s_j\rho_{ij},\qquad
 h_i=p_{ij}+p_{ki}-p_{jk},\qquad
 T_{i,jk}^{\rm add}=\sigma_i[(s_i h_i)a+h_i a'] .                              \tag{4}
\]
Fill all triples in the transverse slots of one jet with two-form antisymmetry, leaving all in-plane slots zero. This letter h with a subscript denotes the auxiliary scalar of (4). Then
\[
 \boxed{\quad S_i T_{i,jk}^{\rm add}=-T_{i,jk}^{\rm add},\qquad
 \int T^{\rm add}\cdot G=0,\qquad K T^{\rm add}=0,\qquad
 -\int (W T^{\rm add})\cdot B=\int\sum_{\rm triples,cyc}\rho_{ij} D_{ij}.
 \quad}                                                                       \tag{5}
\]
Here W without indices is wedge, \(B=WG\), and the integral is the corner mean with site sum. The identities hold on each full three-cube with its corner mean as well. The first follows from the exchange of a and \(a'\), and \(S_i g_i=g_i\) gives the second. For the last, let \(N_i=(1-S_i)/2\). In \((N_i B)_{ijk}\) the term from j is \(-\sigma_j(R-1)b'/2\), by the commutator identity of Half mesh III. Pair against (4). Its contribution with the exterior minus sign is
\[
             \tfrac14 [(s_i h_i)s_j D_{ij}+h_i s_i s_j D_{ij}].
\]
Indeed \(s_j D_{ij}=2\tau a\cdot(R-1)b'\). Both terms integrate to the same value, and the reversed contribution has \(h_j\) instead. The sum is \(\frac12\int s_i s_j(h_i+h_j) D_{ij}\), as required. This proves the assertion without any stationarity hypothesis. The three equations \((h_i+h_j)/2=p_{ij}\) have the unique solution in (4). We make no uniqueness claim among unrestricted test fields.

## 3. Removing mix

Apply (4) with
\[
 \rho_{ij}=(1-s_i)(1-s_j)\eta .
\]
Then \(p_{ij}=\rho_{ij}\). On the full three-cube decompose \(\eta=\sum_{A\subset\{i,j,k\}} \eta_{[A]}\) into exact reflection parities, odd in A, even outside A. With \(M_i=(a+a')/2\) in this slot one gets
\[
          T_{i,jk}^{\rm add}=
             4(\eta_{[ij]}+\eta_{[ki]}+\eta_{[ijk]})g_i
                     -8\sigma_i\eta_{[jk]} M_i .                               \tag{6}
\]
In particular the correction vanishes on all sums of one-coordinate weights. Its exact coefficient cost satisfies
\[
 \sum_i \mathbf E_C h_i^2
       =48\bigg(\sum_{|A|=2}\mathbf E_C\eta_{[A]}^2+
                                 \mathbf E_C\eta_{[ijk]}^2\bigg),\qquad
 \mathbf E_C |T^{\rm add}|^2\le 4m^2\sum_i\mathbf E_C h_i^2                     \tag{7}
\]
on this triple. Here the jet in (4) uses only the original color components and is extended by zero in any inert regularization color, since that color pairs with neither B nor G.

Use the same \(\eta,Z^*\) as in XXXIV. In the completion of XXVIII (3), replace \(Z^*\) by \(Z^*+T^{\rm add}\) in **both** the price and the square. On its right replace \(R_*\) by \(\sum D_{ij}\). Indeed (5) adds precisely \(\int\eta\sum(1-s_i)(1-s_j)D_{ij}\) to the curvature expression at fixed angular test. Equivalently in XXXIV (2) make exactly these changes

* replace \({\cal C}_0\) by
\[
 {\cal C}_-=\mathbf E_\sigma\sum_{\rm triples,cyc}(-4 hT-4 M)
                                     +\tfrac83 \mathbf E_\sigma|H|^2 ,
\]
* delete mix in the penultimate integral,
* replace \(Z^*\) by \(Z^*+T^{\rm add}\) in the last integral.

The positive \(P_4\), the full projected square S including the neighboring force formula, and both trace terms of XXXIV are unchanged. To see the sign directly, write the pre-projection equation in XXXIV §3 with \(R_*\) on the left before adding the reference wedge square. Changing the test on the right costs \(-\int (WT^{\rm add})\cdot B\), exactly the difference from \(R_*\) to the unshifted D sum. Only the mixed parity part of the weight in each pair contributes to this cost, even though separating the three pair weights at the jet level uses all of (6).

This is a relocation and gives no automatic smallness of the new pairing. In a uniform proof it would be incorrect to use the reduced coefficient of (2) above on all the weighted terms or to replace \(Z^*+T^{\rm add}\) by \(Z^*\) after changing the curvature side.

Run facetwalsh.py with biform.py. It compares (1)–(3), both loaded formulas, (6), (5) with the specified mixed weights, and the changed completion to direct link products on 36 off-shell periodic fields. All acceptance checks remain active with Python optimization.
