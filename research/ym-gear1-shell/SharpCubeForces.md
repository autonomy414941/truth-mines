# The square-root test XXXVII. Sharp internal forces on three- and four-cubes, including the 32-link equality family

The six shortest paths between two opposite vertices have an area controlled by the **two-step** chords of their hexagon. The controlling length decreases when the polar force increases. This gives sharp internal-force estimates with the same equality example as the central cube of the one-shell obstruction. The proof works before imposing any exterior equations.

## 1. Constants

Use the imaginary quaternion norm, so an elementary plaquette q has sine norm \(|\operatorname{Im}q|\) and chord \(|1-q|\). Assume on a cube that every chord is at most \(2p\) with
\[
              0\le p\le 1/2,\qquad
       m=2p\sqrt{1-p^2},\quad \gamma=p/(1-p).
\]
Equivalently all real parts are at least \(h_0=1-2p^2\). This covers the nonnegative-real-part sine cap .3195 by taking \(p=\sqrt{(1-\sqrt{1-.3195^2})/2}\). For an edge inside the cube take the imaginary parts of the cube plaquettes beginning along that edge and sum them in the frame at the initial vertex. Write K for the sum of the squared lengths of these sums over the unoriented edges. Reversal acts by a common signed isometry. These are the **internal** forces of V. Let \(A_\Gamma=\sum_{q\subset\Gamma}|\operatorname{Im}q|^2\) on a three-cube and \(u_C^2=\tfrac14\sum_{q\subset C}|\operatorname{Im}q|^2\) on a four-cube. Then
\[
 \boxed{\quad K_\Gamma\ge 4(1-\gamma)A_\Gamma,\qquad
               K_C\ge (16-32\gamma)u_C^2 .\quad}                              \tag{1}
\]
Both constants are attained on nonflat fields for every \(0<p\le 1/3\), including the range of interest. No optimality outside that interval is required here.

At sine .3195 the constants exceed 3.22737 and 9.81903, improving 3.038 and 8.304 in V. At chord .3195 they exceed 3.23951 and 9.91609. In particular on the 32 link equations of C at the sine cap, the squared sine norms M of the 96 mixed faces and T of the 48 outer tangential faces satisfy
\[
   M\ge K_C/3>3.27301u_C^2,\qquad
   \sum_{D\sim C} u_D^2=(8u_C^2+M+T)/4>2.81825u_C^2+T/4                         \tag{2}
\]
for \(u_C>0\). This is Cauchy on the three exterior faces at each edge, counted once each. It does not impose equations on the outer links.

## 2. One triple and a square

On the three-cube average uniformly over its eight vertices x. Let \(\sigma_i=\pm1\) be the three inward signs and \(S_i\) translation along this edge with adjoint transport back. For cyclic i,j,k let \(P_{jk}\) be the actual plaquette starting in the signed j and k directions. Put
\[
 f_i=-(\sigma_1\sigma_2\sigma_3)\operatorname{Im}P_{jk},\qquad
 g_i=f_i+S_i f_i,\quad b=\sum_i g_i,\quad F=\sum_i f_i .
\]
Thus \(S_i g_i=g_i,\ S_j f_i=f_i\) for \(j\ne i\), and b is the three-form defect of V. Write
\[
 v=\sum_i\|f_i\|^2=A_\Gamma/2=3s^2,\quad
 3c=\sum_{i<j}\langle f_i,f_j\rangle,\quad
 w=\|F\|^2=v+6c,\quad r=\langle F,b\rangle,\quad O=\sum_i\|g_i\|^2 .
\]
Each inner product includes the corner mean. At edge e parallel to k the value \(c_e=f_i\cdot f_j\) agrees at the two endpoints. It is **minus** the dot product of the two edge-oriented plaquettes' imaginary parts. Consequently
\[
       \sum_e c_e=12c,\qquad K_\Gamma=4A_\Gamma-24c .
\]
Assume \(v>0\), as (1) is immediate at zero. Then \(-v/6\le c\le v/3\) and
\[
 \begin{split}
    2r&=24c+O,\\
    O&=\frac{72c^2}{v+3c}+
        \sum_i\left\|g_i-\frac{6c}{v+3c}(F-f_i)\right\|^2 .                    \tag{3}
 \end{split}
\]
Indeed \(\langle f_i,g_i\rangle=\|g_i\|^2/2\), while \(\sum_i\langle F-f_i,g_i\rangle=12c\) by the parallel symmetries. The sum of squared lengths of \(F-f_i\) is \(2v+6c\).

## 3. The two-step area inequality

Let \(U_a\), \(a\in\mathbb Z/6\), be the unit quaternions transporting along shortest paths from x to its opposite vertex z. In axes numbered 0,1,2 list the paths as
\[
                    012,\ 102,\ 120,\ 210,\ 201,\ 021 .
\]
The successive products \(U_a\bar U_{a+1}\) are precisely the near and transported far plaquettes of the closed hexagon, with alternating choices of near and far. Cancellation of the common edges gives
\(\sum_a\operatorname{Im}(U_a\bar U_{a+1})=-(\prod_i\sigma_i)b(x)\). For example the first is the near 01 face and the second the far 02 face transported along 1. For any unit imaginary quaternion n the scalar product of n with this sum, up to sign, is \(\sum_a\langle U_a,n U_{a+1}\rangle\). In this expression only the skew part of the cyclic shift contributes. At \(\theta=2\pi j/6\),
\[
          |\sin\theta|\le(1-\cos(2\theta))/\sqrt3 .
\]
This includes the alternating mode, on which both sides vanish. Left multiplication by n is an orthogonal complex structure. Fourier decomposition therefore gives
\[
  \sqrt3\, |b(x)|\le D_x:=\sum_a(1-U_a\cdot U_{a+2}) .                         \tag{4}
\]
This inequality differs from the one-step chord estimate in V.

A shortest path has a unique middle edge, and all six middle edges occur. At the path \(U_{a+1}\) the two alternate paths \(U_a,U_{a+2}\) replace its middle edge together with one of its two neighbors. In a common frame these are the two staples for this same middle edge. Thus \(U_a\cdot U_{a+2}=h h'-c_e\) where h and \(h'\) are the real parts of the incident plaquettes. To see the sign, gauge the three path links to the identity. The alternate paths are then both plaquettes or both inverses when each plaquette is oriented along the middle edge. Their imaginary dot product is \(-c_e\).

The middle set consists of the edges incident to neither x nor z. Define
\[
   W_x=(|F(x)|^2+|F(z)|^2)/2,\qquad
   d_x=\tfrac12\sum_{e\ {\rm middle}}(h-h')^2,\qquad d=\max_x d_x .
\]
The two poles together see every face once. They account for \(W_x-v\) of the sum of \(c_e\). Each face also meets two middle edges. Hence
\[
        D_x=D_z=3v+12c-W_x+d_x,\qquad \mathbf E_x W_x=w.                       \tag{5}
\]
Indeed \(1-hh'=(1-h^2+1-h'^2+(h-h')^2)/2\). Pair x with z in r. Cauchy and (4) give \(\sqrt3\,r\le\mathbf E\sqrt{W_x}\,D_x\). Since \(t\mapsto (3v+12c+d-t)\sqrt t\) is concave for \(t\ge0\), (5) yields
\[
                    r\le \sqrt{w/3}\,(2v+6c+d) .                              \tag{6}
\]
The minus sign in front of \(W_x\) avoids a loss from squaring the area bound before averaging. Another useful consequence is the exact variance reserve
\[
 \sqrt w\,(2v+6c+d)-\sqrt3\,r
 \ \ge\ (3v+12c+d)(\sqrt w-\mathbf E\sqrt{W_x})
 +\mathbf E W_x^{3/2}-w^{3/2}+\mathbf E\sqrt{W_x}(d-d_x).
\]

## 4. Closing the scalar comparison

Let \(k=(1-h_0)/(1+h_0)\le1/3\). For \(h,h'\in[h_0,1]\),
\[
 (h-h')^2\le k|h^2-h'^2| .
\]
Count both incidences of each face, bounding the absolute difference by the sum of distances either from 1 or from \(h_0^2\). We get
\[
 d\le2k\min(v,3m^2-v),\qquad s(1+d/(2v))\le m.                               \tag{7}
\]
For \(s\le m/\sqrt2\) the factor is at most \(1+k\). On \([m/\sqrt2,m]\) use convexity of \((1-k)s+k m^2/s\) and both endpoints.

When \(c>0\) let \(\xi=3c/v\). By (3) we have \(r\ge12c(v+6c)/(v+3c)\). Equations (6),(7) imply
\[
 \frac{2\xi\sqrt{1+2\xi}}{(1+\xi)^2}
    \ \le\ s\left(1+\frac{d}{2v(1+\xi)}\right)\ \le\ m .                      \tag{8}
\]
The left side is \(2t\sqrt{1-t^2}\) with \(t=\xi/(1+\xi)\in[0,1/2]\). Thus \(\xi\le\gamma\). The same result for nonpositive c is automatic. This proves the three-cube bound.

On a four-cube the three two-face force squares at an edge add to its three-face force square plus the sum of the individual squared lengths. Hence \(K_C=\sum_{\Gamma\subset C} K_\Gamma-16u_C^2\) and \(\sum_\Gamma A_\Gamma=8u_C^2\), proving (1). Each sum uses the eight three-dimensional facets.

## 5. Simultaneous equality

Take the central links of VI with parameter \(a\ge3\). In axes 0123 let \(T_{i3}=T_{jk}=e_i\) in cyclic 012 and extend by antisymmetry. At sign vector \(\sigma\) use the inward link
\[
            U_i(\sigma)=
  \frac{(a,\ \sigma_i\sum_{j\ne i}\sigma_j T_{ji})}{\sqrt{a^2+3}} .
\]
It inverts on flipping sign i. Direct multiplication with \(D=a^2+3\) gives
\[
 h=1-8(a-1)^2/D^2,\qquad
      -\operatorname{Im}P_{ij}\cdot\operatorname{Im}P_{ik}
                            =32(a-1)^3(a+1)^2/D^4
\]
for all distinct i,j,k. The certificate checks the polynomial identities on all 16 corners, clearing denominators and using nine distinct values for degree at most eight. Now \(p=2(a-1)/D\) ranges over \((0,1/3]\), and the last displayed dot product with its minus sign equals \((1-h^2)p/(1-p)\). This saturates all eight three-cube estimates and the four-cube one. In particular the obstruction's \(a=12\) is extremal at its own peak. Equalities on this cube say nothing about action-minimizing extensions or the full equations outside. Any stronger bound based on the same sine cap must use further information.

Run sharpforce.py with standard Python. Besides the polynomial check it verifies the path orientation, chord count, (3)–(7) and auxiliary reflection identities on 40 rational samples. The general inequalities are proved above.
