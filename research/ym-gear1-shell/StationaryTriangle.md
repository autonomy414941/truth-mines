# The square-root test XXVII. A sharp chiral commutator bound on the seventeen stationarity modes, all equality cases and the adjacent-square obstruction

We give the precise loss from averaging the leading cubic before the chiral norms at a **site**. This uses the stationarity equations at all eight incident links. The quartic step has an exact rational certificate. We also show that four balanced extremizers are incompatible on a transverse square at a sine peak below .993, and that even without a peak restriction one elementary three-cube suffices to give an obstruction when it contains the distinguished direction. This separates leading cubic estimates from the shifted, cosine and higher-order terms in the full Wilson identity.

## 1. The alternating form on a stationary star

At a site x in the frame of II take
\(V_{ij}(\sigma)=\sigma_i\sigma_j\operatorname{Im}P_{\sigma_i i,\sigma_j j}(x)\)
as a skew two-form with colors in \(\mathbb R^3\), \(\sigma\) uniform in \(\{\pm1\}^4\). In axes 0123 put
\[
 u^2=\mathbf E|V|^2,\quad \chi u^2=\mathbf E\langle V,*V\rangle,\quad
 T=\sum_{i<j<k}\mathbf E\det(V_{ij},V_{jk},V_{ki}).
\]
Use \(\chi=0\) at zero. The sign average is inside T. The leading cubic in the unweighted Wilson commutator formula is \(-12T\).

Expand, with A and C skew and zero diagonal in b,
\[
 V_{ij}=A_{ij}+\sigma_i b_{ij}-\sigma_j b_{ji}+\sigma_i\sigma_j C_{ij}.
\]
The stationarity equations are \(\sum_i b_{ij}=\sum_i C_{ij}=0\) for each j. In fact \(\sum_{i\ne j}\sigma_i(1-F_i)V_{ij}=2\sum_i(b_{ij}+\sigma_j C_{ij})\), with \(F_i\) flipping sign i. For each color a define the real skew matrix
\[
 X_a=\begin{pmatrix}A_a&-b_a^t\\ b_a&C_a\end{pmatrix}.
\]
It lies in a fixed space \(W\subset\mathfrak{so}(8)\) of dimension \(6+8+3=17\). Use \((X,Y)=\operatorname{tr}(X^tY)/2\), write \(\Pi\) for projection on W. Then
\[
 u^2=\sum_a\|X_a\|^2,\quad \chi u^2=\sum_a (A_a,*A_a),\quad
                         T=\operatorname{tr}(X_1X_2X_3).
\]
For the last identity expand the trace in three underlying axes, which must be distinct because same-axis entries vanish. At each axis the two uses of its sign must have matching Walsh bits in the sign average. The six orders of each triangle give the determinant. For the star product the complementary planes share no sign variable.

**Sharp inequalities.** On this linear space,
\[
 \boxed{\quad
 \frac{27}{2}T^2\ \le\
    \frac32 u^2 \sum_{a<b}\|\Pi[X_a,X_b]\|^2
       \ \le\ u^6\frac{125+37\chi^2}{162} .\quad}                                 \tag{1}
\]
The first inequality is Cauchy, using \((X_1,[X_2,X_3])=-T\) and the three cyclic orders. For \(j(\chi)=((1+\chi)/2)^{3/2}+((1-\chi)/2)^{3/2}\),
\[
 |T|\le\sqrt{2/27}\,u^3\,\frac{5\sqrt5}9 j(\chi).                                \tag{2}
\]
In fact putting \(p=(1-\chi^2)/4\), the squared comparison after multiplication by 81 reduces to \(44-301p+250p^{3/2}\ge0\). This decreases to zero on \([0,1/4]\). Both endpoints of (1) and the factor \(5\sqrt5/9=1.24226\ldots\) in (2) are attained under the linear constraints.

## 2. Rational proof of the middle estimate

Use the 17 rational matrices \(D_i\) in the script, mutually orthogonal with squared norms \(d_i\), and write \(X_a=\sum_i x_{ia}D_i\), \(Q=xx^t\). They consist of the six A coordinates, for each column j of b the vectors \((1,-1,0),(1,1,-2)\) on the remaining three entries, and for C the three wedges of an orthonormal basis of the sum-zero space. For \(i\le j\) take \(M_{ij}\) the symmetric unit pair (one entry for \(i=j\), two ones otherwise) and \(q_{ij}=\operatorname{tr}(M_{ij}Q)\). For \(i<j\) take \(N_{ij}=e_ie_j^t-e_je_i^t\). With either list L of pairs define for a symmetric matrix G indexed by that list
\[
 {\cal R}_L(G)=\sum_{r,s}G_{rs}\operatorname{tr}(L_r^t Q L_s Q).
\]
It is a sum of squared Frobenius norms of linear combinations of \(x^t L_r x\) when \(G\succeq0\). Consequently \({\cal R}_M(B)-q^tBq/3\ge0\) when \(B\succeq0\), by subtracting the scalar parts of the three-by-three matrices. Put \(t_{ij,h}=\operatorname{tr}(D_iD_jD_h)\) for \(i<j\). By expansion,
\[
 \sum_{a<b}\|\Pi[X_a,X_b]\|^2
   =\tfrac12 {\cal R}_N\left(\sum_h t_{\cdot,h}t_{\cdot,h}^t/d_h\right).
\]

The verifier reads two positive semidefinite matrices B and C' on the M and N lists. It constructs the unique symmetric A' by coefficient matching in the independent symmetric variables Q,
\[
\begin{split}
 q^t A' q={}&(125 u^4+37(\chi u^2)^2)/162+q^t Bq/3\\
            &-{\cal R}_M(B)-{\cal R}_N\left(C'+\tfrac34
                         \sum_h t_{\cdot,h}t_{\cdot,h}^t/d_h\right).
\end{split}                                                                       \tag{3}
\]
In these variables \(u^2=\sum_i d_i q_{ii},\ \chi u^2=q_{05}-q_{14}+q_{23}\) for the first six basis indices. A product entry \((i,j),(k,l)\) in the R expansion pairs with \(Q_{ik}Q_{jl}\). This explains the two diagonal-dependent divisors in cost. The verifier checks positivity of A' as well, proving (1).

For compact storage use simultaneous sign characters of the original axes. An A coordinate has bits i and j, a b entry has bit j, a C coordinate has character zero. A pair gets their XOR. Order pairs by character, then by second and first index. Store the two upper triangles within each character block, B then C', column first, after one common denominator. The code checks vanishing of all forbidden entries of A'. Exact Schur elimination requires positive pivots or an entirely zero residual row at a zero pivot. The ranks of B, C', A' are respectively 103, 106, 143. No tolerance, optimizer, group symmetry assumption on the field, or library outside standard Python is used by the verifier. The original search used the simultaneous axis permutations and the indicated characters, then rational projection on the equality constraints. Only (3) and the supplied data are required to reproduce the proof.

## 3. Classification

Here are all the nonzero equality cases of the second bound in (1), up to scale, axis permutation and orthogonal color frame \(e_0,e_1,e_2\). Normalize \(u=1\), let \(i,j,k\) run cyclically over 012, and write \(s=\pm1\).

* Pure. \(A_{jk}=e_i/\sqrt6,\ A_{i3}=s e_i/\sqrt6,\ b=C=0\). Here \(|\chi|=1,\ |T|=4/6^{3/2}\).
* Balanced. \(A_{jk}=a e_i,\ A_{i3}=0,\ b_{ji}=b_{ki}=s z e_i,\ b_{3i}=-2s z e_i,\ b_{i3}=0,\ C=0\), with \(a=\sqrt{15}/9,\ z=\sqrt2/9\). Here \(\chi=0,\ |T|=a^3+15az^2=5\sqrt{15}/81\). Axis 3 is distinguished.

These evaluations follow directly from the trace. In the second case the two distinct b columns have scalar profiles with dot product \(5z^2\). Thus these cases saturate both inequalities. To prove exhaustiveness, equality requires \(q\in\ker A'\). That kernel has dimension ten by the exact rank. The two pure Grams and the eight balanced Grams (four choices l of distinguished axis and two choices of s) form a basis. Indeed for each fixed column i the three possible b profiles, indexed by \(l\ne i\), are proportional on its three remaining entries to \(\mathbf1-3e_l\). Their outer products are independent (the three diagonal entries already distinguish them). Thus the sum of the two coefficients at each l is detected by the b Gram. For an A plane jk and complementary axis i, the product of \(A_{jk}\) with the b column i detects the difference at the remaining l. The pure Grams are independent.

For a positive Gram arising from three colors, different b columns have mutually orthogonal color spans, by the basis just given. One of the four columns must vanish. If column l vanishes, the three profile outer products force the balanced coefficient sums at all other axes to vanish. Positivity kills all cross terms with any vanishing vector. More explicitly, the b Gram of each other column i is now a multiple of the single profile \(\mathbf1-3e_l\) squared. Its pairing with any A plane has to be proportional to that same profile. The other distinguished axes contribute independent individual profiles to their respective complementary A plane pairings, so their differences vanish too.

If every b vanishes, the two remaining pure Grams live on orthogonal three-spaces. Positivity and rank at most three select just one. Otherwise the three nonzero columns each have rank one and their color spans exhaust color space. All A planes through l have zero cross terms with b and hence vanish. This forces both pure coefficients to vanish, using the diagonal and complementary off-diagonal A entries. The A vectors in the three remaining planes then have their norms fixed by the sum of the two balanced coefficients at l. Each such vector is orthogonal to two b spans and aligned with the third, hence the absolute difference of the coefficients equals their sum. This leaves one of the two balanced Grams. This argument uses the Gram of the actual physical components, obtained by the fixed invertible change from basis coordinates on W.

## 4. Neighbor obstruction at the sharp loss

On a link in direction i the shared \(V_{ij}\) agrees by transport after flipping \(\sigma_i\). The balanced pattern has plane squared lengths \(19u^2/81\) away from l and \(8u^2/81\) through l, independent of signs. So adjacent nonzero balanced patterns must have the same l and u, by comparing the three planes containing the link axis. If one endpoint has zero u the other cannot be balanced nonzero.

Absorb s into the frame, writing \(A_{jk}=s a u e_i,\ b_{ji}=b_{ki}=z u e_i,\ b_{li}=-2z u e_i\). On a link along l, transport sends the next three frame vectors to their negatives by the shared faces \(V_{lj}\). If s agrees this reverses the sign of T. On a link in direction \(i\ne l\), comparison of the coefficient of \(\sigma_j\) in \(V_{ij}\) fixes \(e_i\) under transport. On its orthogonal two-plane put \(J e_j=e_k,\ J e_k=-e_j\) for the cyclic order. For a positive i link with endpoint signs \(s,s'\), the change R from the new frame to the old satisfies
\[
               R(s'aJ-zI)=s aJ+zI .
\]
If \(s'=-s\), R is minus the identity in this plane. If \(s'=s\), it is a proper rotation of the same plane. A priori the sign label s can change. In particular one must check it before drawing a conclusion from a single edge.

Now consider an elementary square with directions i and l and four balanced nonzero vertices. In the common frame coordinates the l links are \(-I_3\). The possible positive i maps are rotations around the i axis by
\[
           \pi,\ 2\theta,\ -2\theta,\qquad \tan\theta=z/a=\sqrt{2/15}.
\]
The adjoint holonomy is therefore a relative rotation of two such maps. The frame coordinates need not be proper, which does not affect the absolute sine of the half angle. Zero sine is excluded by the pattern. The other possibilities are
\[
 \frac{\sqrt8}{9}u=|\operatorname{Im}P_{il}|
       \in\{\sin(2\theta),\cos\theta\}
       =\{2\sqrt{30}/17,\sqrt{15/17}\}.
\]
The second is impossible since the transverse face magnitude at this vertex is \(\sqrt{19/8}\) times as large. The first requires a transverse face magnitude \(\sqrt{285/289}>.993\). This proves the small-peak obstruction. Moreover it requires opposite choices of the two non-\(\pi\) rotations, and hence equal s along both i links and opposite s between the layers.

For a three-cube on i,j,l with all eight patterns balanced nonzero, apply the square argument on its four side faces. Then s is constant on the bottom i,j square and its maps are the two rotations of magnitude \(2\theta\) around orthogonal axes. The commutator of their quaternion lifts has real part \(1-2\sin^4\theta\) by multiplication. Its sine squared is \(4\sin^4\theta(1-\sin^4\theta)\le16/289\), contradicting \(285/289\) on that same face. The sign ambiguity of lifting an adjoint rotation has no effect on the sine squared.

Thus exact saturation of (2) cannot tile a stationary field. A **quantitative** estimate on near extremizers still needs control of the normalized adjacent transports, particularly for small u. The result above concerns the site triangle, not the whole weighted curvature identity or the stationarity gap. The three-cube uses only shared-face agreement and the adjoint holonomies in addition to the single-site classification.

## 5. Self-contained exact certificate
