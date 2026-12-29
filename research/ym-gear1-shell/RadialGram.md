# The square-root test XXIV. Sharp one-shell radial fractions 4/5 and 11/15 and how to recover 2/3 by a facet transfer

Here is a specific obstruction even **infinitesimally close to constant curvature**, followed by a repair. It concerns the linearized test around any constant Maxwell curvature. We use XV for the linear patch variables, XVI for polar angles. No small denominator or zero amplitude is involved. The repair moves the angular charge as well as the amplitude charge. The constant-background qualification is important.

## 1. The sharp constant at one cube

Take the 24 increasing face components X on a unit four-cube C. Use \(\|X\|^2=\frac14\sum |X_p|^2\). Let \(Y_d\) be the corresponding vectors on its eight neighbors d by direct translation in the linear problem. Suppose the data are curls, with the Maxwell equations on C's 32 links. Then \(\sum_d (Y_d-X)=0\). Use any constant background H of six plane values repeated independently of the transverse bits, with the same inner product and \(\|H\|=1\). Define
\[
 T_C=\sum_d\|Y_d-X\|^2,\qquad R_C=\sum_d\langle H,Y_d-X\rangle^2 .
\]
For \(h\) the six-component two-form of H including colors, write
\[
           \nu(h)=\min_{|n|=1}|\iota_n h|^2 .
\]
The exact best bound is
\[
       \boxed{\quad R_C\le \left(\frac45-\frac{2}{15}\nu(h)\right)T_C .\quad}    \tag{1}
\]
In particular it is \(4/5\) uniformly, and \(11/15\) on a self-dual or anti-self-dual background. These last two numbers are for the full energy denominator T. A chiral background here fixes the direction of the radial projection. We are not restricting the derivatives to the same chirality.

Indeed work first in one color with the ordinary 24-dimensional dot product, and take \(e_P\) equal to \(1/2\) on plane P's four slots and zero elsewhere. Stack the eight 24-vectors \(Y_d-X\). In their Euclidean ambient space let \(\Pi\) be the orthogonal projection onto the allowed differences. Let Z take the six inner products against \(e_P\) at each neighbor, and transform each pair of opposite neighbors by normalized sum and difference. The rational certificate below gives the following exact matrix on the even and odd parts:
\[
 Z\Pi Z^*=\begin{pmatrix}E&0\\0&I-K^*K/3-W^*W/5\end{pmatrix},
 \qquad K A=\sum_i\iota_i A_i,\quad W A=\sum_i e_i\wedge A_i .                 \tag{2}
\]
E preserves planes separately. On each plane \(P=\{i,j\}\) with complementary \(\{k,l\}\) it has eigenvalues \(2/3,2/5,4/7,0\) on \(e_i-e_j,e_k-e_l,e_i+e_j-e_k-e_l,\mathbf1\) respectively, using axis coordinates. The minus sign chosen on both occurrences of an odd axis is immaterial when all four are reversed together.

Here is the finite calculation behind (2). In the notation of XV take the 24-vector X with \(dX=0\) and eight unrestricted real 12-vectors \(a_d\) for the mixed faces from the central facet along the outward normal. Impose \(\sum_d R_d^t a_d=G^t X\). At each neighbor, the near and far tangential values are \(P_d X\) and \(P_d X+d a_d\), and the normal faces are \(a_d\) with orientation restored. These are exactly the realizable data by choosing the normal links zero and assigning the exterior links those increments. There are 81 free dimensions and the stacked differences have dimension 75. For any basis matrix B of this range use \(\Pi=B(B^t B)^{-1} B^t\). The code replaces normalized pair sums and differences by unnormalized ones, testing twice each block. It also checks closedness and the harmonic mean identity.

On the odd block contract against \(n\otimes h\) and sum colors. The value at unit n is exactly \(4/5-2|\iota_n h|^2/15\) since the two contraction squares add to one. The even block has norm at most \(2/3\). The scaling of \(e_P\) corresponds to H with the factor \(1/4\) in both energies. Taking the largest eigenvalue of the compressed Gram matrix proves sharpness, including for several colors. Here \(\nu(h)\le1/2\) by averaging over the axes and equality holds on chiral backgrounds.

## 2. Consequence for nonlinear polar costs on every fixed stationary neighborhood

On \(H+\epsilon X,\ H+\epsilon Y_d\) put \(u,v_d\) for their norms and \(\gamma_d\) for the cosines. Then
\[
 \sum_d(\sqrt{v_d}-\sqrt u)^2=\epsilon^2 R_C/4+O(\epsilon^3),\qquad
 \sum_d v_d(1-\gamma_d)=\epsilon^2(T_C-R_C)/2+O(\epsilon^3).
\]
Thus the required multiple of the angular cost for such a pointwise comparison is at least 2, or \(11/8\) on a chiral background. Any continuous splitting of either edge cost just by the ratio \(t=v_d/u\) with the same limiting split at one gives the same necessary multiple. Indeed a continuous multiplier on the radial cost that sums with its reversed multiplier to two has value one at one, and likewise a split of the angular charge \((u+v_d)(1-\gamma_d)\) tends to a half. Rotation of the six-vector h is not being optimized separately on each edge.

The conclusion persists with any additional fixed number of stationary shells for the true link equations, even with an added \(O(u^2)\) allowance in a test on this center. Fix a strict violation with \(\epsilon\) small and then scale the entire tangent field by \(\delta\to0\) as in XV §3 and XIII. More explicitly exponentiate a potential for the patch, solve the central equations by the implicit function theorem on the central links (the curl square is positive there), then apply XIII to this small patch. This preserves the first variation and gives exact equations on all required links. Both polar costs are of order \(\delta\), invariant under changes of the infinitesimal gauge, while the allowance is quadratic. This is a local obstruction. Nothing here constructs a nontrivial finite-action solution of the equations on the whole lattice.

## 3. Recovering the sharp fraction by an antisymmetric transfer

Define the corner jets of IV in the linear theory. For D the neighbor across an i-facet with outward normal \(t e_i\), let X,P now denote the two corner arrays on C at the shared and opposite vertices, respectively, Y,N those on D, all at corresponding transverse bits. Thus
\[
 g_{CD}=t(Y-P),\qquad g_{DC}=t(N-X)
\]
are the signed i derivatives at the respective incident corners. Write averages over the eight transverse bits with angle brackets, and put
\[
 J_{CD}=\langle |g_{CD}|^2\rangle,\qquad z_{CD}=\langle h\cdot g_{CD}\rangle,
 \qquad H_{CD}=J_{CD}-\tfrac32 z_{CD}^2 .
\]
No positivity is imposed on one directed \(H_{CD}\). Let \(\Delta_{CD}\) be the difference of the **whole** translated arrays used in §1. Exactly
\[
 \|\Delta_{CD}\|^2=(J_{CD}+J_{DC})/2,\qquad
             \langle H,\Delta_{CD}\rangle=t(z_{CD}+z_{DC})/2 .
\]
Consequently
\[
 \boxed{\quad
  T_C-\tfrac32 R_C+\tfrac12\sum_D(H_{CD}-H_{DC})
       =\sum_D H_{CD}+\tfrac38\sum_D(z_{CD}-z_{DC})^2\ge0 .
 \quad}                                                                        \tag{3}
\]
Indeed at each corner \(K g=W g=0\), by the central equations and the cube Bianchi identity. For any axis covector p the orthogonal projection \(P_0\) on the joint kernel satisfies
\(|P_0(p\otimes h)|^2=2|p|^2/3\), since \(KK^*=WW^*=3I,\ KW^*=0\). Hence \(\sum_i(h\cdot g_i)^2\le2|g|^2/3\). Jensen on each facet and the double counting of the corner mean give \(\sum_D H_{CD}\ge0\). For affine Maxwell curls with a constant derivative tensor proportional to \(P_0(p\otimes h)\) equality is attained. Such forms are closed and co-closed on the lattice when sampled at their face centers.

The transfer in (3) cancels exactly between adjacent cubes when h is common. It uses more data than a scalar split on an edge. The angular comparison is restored at the quadratic order just tested because \(R_C/4\le(T_C-R_C)/2\) is precisely \(3R_C/2\le T_C\). Extending the repair to a moving normalized field requires both its changes across facets and the nonzero wedge defect. The calculation is not that extension.

Numerical checks in `shellgram.py`. Use python-flint.
