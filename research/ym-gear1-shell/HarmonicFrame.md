# The square-root test LIV. A covariantly harmonic quaternionic section and two exact first-shell Hessian identities

There is another field to which one can apply radial tests. Its incidence equations are linear for fixed links. Wilson stationarity moves **all** the curvature factors in its unweighted Hessian identity to the same vertex as the two first differences. A second exact identity gives the antisymmetric energy with no nonlinear Bianchi error. We keep the two residuals separate. In the full-lattice construction the section need not be everywhere nonzero. In particular we do not divide by its norm.

## 1. Formulas

Let a and b range over all signed coordinate directions. For an SU(2) connection write
\[
 T_a v(x)=U_a(x)v(x+a),\quad \partial_a=T_a-I,\quad
 L_U=\sum_a(I-T_a)=\tfrac12\sum_a\partial_a^*\partial_a .
\]
Use quaternion columns, real Euclidean inner products, and left multiplication. Set
\(P_{ab}=U_a(x)U_b(x+a)\overline{U_a(x+b)}\,\overline{U_b(x)}\),
\(y_{ab}=1-\Re P_{ab}\), \(v_{ab}=\operatorname{Im}P_{ab}\) regarded as a pure quaternion. The plaquette is the identity if the axes agree. In particular \(P_{ba}=\overline{P_{ab}}\) and
\[
 [T_a,T_b]=(P_{ab}-1)T_b T_a,\qquad
   \overline{U_b(x)} P_{ab}(x) U_b(x)=P_{-b,a}(x+b).                          \tag{1}
\]
The link equation is \(\sum_a v_{ab}(x)=0\) for every b. In quantities below the signs are directed, not quotiented by reversal.

Let \(\psi\) be any quaternion section and \(A_a=\partial_a\psi,\ H_{ab}=\partial_a A_b\). Use the counting sum over x in all norms and brackets. Define
\[
 \begin{aligned}
 D&=\tfrac14\sum_{a,b}\|H_{ab}\|^2,\quad
 C=\tfrac14\sum_{a,b}\langle H_{ab},H_{ba}\rangle,\quad
 B=\tfrac18\sum_{a,b}\|H_{ab}-H_{ba}\|^2,\\
 M&=\tfrac14\sum_{a,b}\langle A_a,(P_{ab}-1)A_b\rangle,\qquad
 Y=\tfrac14\sum_{a,b}\langle A_b,y_{ab} A_b\rangle,\\
 R&=\tfrac12\sum_b\langle A_b,(\sum_a v_{ab})T_b\psi\rangle,\qquad
 U_x^2=\tfrac14\sum_{a,b}y_{ab}(x).
 \end{aligned}
\]
In this convention \(U_x^2\) is the sign mean of the sum of squared chords at x, and \(\sum U_x^2=2S_{\rm def}\). On a periodic box, without hypotheses,
\[
 \boxed{\begin{aligned}
 D &=\|L_U\psi\|_2^2+2M+Y-R,\\
 C &=\|L_U\psi\|_2^2+M,\\
 B &=D-C=\sum_x U_x^2|\psi(x)|^2=M+Y-R .
 \end{aligned}}                                                              \tag{2}
\]
Consequently for Wilson stationarity and a harmonic section,
\[
                   D=2B-Y,\qquad C=B-Y .                                     \tag{3}
\]
A periodic harmonic section has zero gradient, so (3) is of interest with nontrivial conditions at infinity. Below we construct exactly such a section on the full lattice.

## 2. Proof with residuals

We have the one-shell equation
\[
 L_U A_b=\partial_b L_U\psi-
          \sum_a(P_{ab}-1)(T_b\psi+T_b A_a).                                \tag{4}
\]
This is the commutator of \(L_U\) and \(\partial_b\) by (1). Pair with \(A_b\), sum and divide by two. The left side is D, the first term on the right is \(\|L_U\psi\|^2\). The part with \(T_b A_a\) is \(2M\) after changing the base to \(x+b\) using (1) and \(T_{-b} A_b=-A_{-b}\). In the part with \(T_b\psi\) the imaginary term is \(-R\), and the real one is Y. Indeed after the same base change, summing over the new directions, the pairings \(\langle A_b,y_{ab}T_b\psi\rangle\) have the same sum as \(-\langle A_b,y_{ab}\psi\rangle\); add the two expressions.

For C use \(\partial_b^*=\partial_{-b}\), then commute \(\partial_{-b}\) past \(\partial_a\) in
\[
                    \tfrac14\sum_{a,b}\langle A_a,\partial_{-b}\partial_a A_b\rangle .
\]
The term without the commutator is \(\|L_U\psi\|^2\), as \(\sum_b\partial_{-b} A_b=2L_U\psi\). The remaining commutator acts on \(A_b\) as
\(-(P_{-b,a}-1)T_a A_{-b}\). Change base by a just as in the D calculation. This gives M, proving the second identity.

Finally \(H_{ab}-H_{ba}=(P_{ab}-1)T_b T_a\psi\). Its squared norm is \(2 y_{ab}|\psi(x+a+b)|^2\). Reindex at the opposite vertex. This proves (2).

All these calculations apply to bounded sections of square-summable covariant gradient on the full lattice with finite Wilson action. Indeed \(A,H,L_U\psi\) are square summable and all differentiated adjoint transfers above involve such fields. The remaining terms are absolutely summable by Cauchy, using \(\sum |v_{ab}|^2<\infty\) and \(\sum y_{ab}<\infty\).

## 3. Nontrivial test on the full lattice

Suppose the field in dimension four has finite action and is stationary at every link. Use the gauge of XX in which \(U_a-1=O((1+|x|)^{-3})\); the following construction only needs \(U_a-1\in\ell^2\). There is a unique bounded harmonic section with \(\psi\to1\) and it satisfies
\[
 \tfrac12\sum_a\|\partial_a\psi\|^2<\infty,\qquad
 |\psi|\le1,\qquad
       1-|\psi(x)|^2=2\sum_y G(x-y) h_y^2,\qquad
 h_x^2=\tfrac12\sum_a|A_a(x)|^2,                                            \tag{5}
\]
where G is the positive decaying lattice Green kernel.

Indeed minimize the Dirichlet sum for \(1+\varphi\) with \(\varphi\) in the completion of compactly supported sections in the covariant gradient norm. The constant column has finite energy and the completion embeds in \(\ell^4\) by the scalar lattice inequality and \(|\nabla|\varphi||\le|\partial\varphi|\) on edges. Projection gives a minimizer with \(\varphi\to0\), harmonic by finite variations. The ordinary positive lattice Laplacian L satisfies \(L|\psi|^2=-2h^2\) pointwise by harmonicity. The maximum principle gives \(|\psi|\le1\) and uniqueness by application to differences. Since \(h^2\) is summable, convolution with G is finite and tends to zero. This proves (5). Zeros of \(\psi\) are allowed. The same construction at infinity works for any nonzero quaternion boundary constant by right multiplication.

If \(D=0\), all A have constant length and hence vanish by summability. A parallel column approaching norm one gives flatness by freeness of the action of SU(2) on nonzero quaternions. Thus \(D>0\) on a nonflat field, and (3) implies \(B>0\). In particular
\[
         2S_{\rm def}=\frac{D+Y}{2}
                       +2\sum_{x,y} U_x^2 G(x-y)h_y^2 .                       \tag{6}
\]
The final term is strictly positive in this case. It is not an independent free source.

## 4. Vertex price and a quantitative necessary test

At a vertex let \(\alpha_i=\sigma_i e_i\) with independent signs and put \(a_i=A_{\alpha_i}(x)\), \(s=\sum_i|a_i|^2\). Then
\[
 M+Y=\sum_x\mathbf E_\sigma\sum_{i<j}
 \left[ 2 a_i\cdot (v_{\alpha_i\alpha_j}a_j)
           +y_{\alpha_i\alpha_j}|a_i-a_j|^2\right].                          \tag{7}
\]
This follows from the two orders in the definition of M. The formula uses **ordinary differences at a common base vertex**. In particular no diagonal link is inserted between the a's. Define \(d_x^2=\mathbf E_\sigma s^2\). For chord cap m one gets the necessary bound
\[
   0<D\le \sqrt6(1+m/4)\sum_x U_x d_x                               \tag{8}
\]
for a nonflat stationary field in dimension four.

To see this write \(r_i=|a_i|^2\). The contribution of a pair to \(2M+Y\) is
\[
       4 a_i\cdot((P_{\alpha_i\alpha_j}-1)a_j)
                     +y_{\alpha_i\alpha_j}(r_i+r_j)
        \le\ell_{\alpha_i\alpha_j}
             \big(4\sqrt{r_i r_j}+(m/2)(r_i+r_j)\big).
\]
The real part of the first quaternion is already included here. For \(s>0\) let \(u=\sum r_i^2/s^2\in[1/4,1]\). The Euclidean norm over the six pairs of the expression in parentheses is at most
\[
             s\left(4\sqrt{(1-u)/2}+(m/2)\sqrt{1+2u}\right) .
\]
The factor is decreasing on this interval for \(0\le m\le2\), by differentiation. At \(u=1/4\) it is \(\sqrt6(1+m/4)\). Use Cauchy over signs and pairs. This gives (8), including zero sites.

For example, if the computed harmonic section satisfies
\[
 \big(\sum_x d_x^2\big)^{1/2}
           < \frac{D}{\sqrt6(1+m/4)\sqrt{24\pi^2/11}},
\]
a nonflat field cannot be stationary below the action bound. This last test does not yet supply a universal estimate on the mixed-sign fourth norm. A sharp comparison must use the trace and antisymmetric constraints on H, or other information such as (5). We do not infer an action gap from (8) alone.

Run harmframe.py beside sharpforce.py with standard Python. It verifies the point equation (4), both independent pairings, the curvature formula for B, and (7), by rational arithmetic on nonstationary configurations in dimensions three through five. Both residuals are checked nonzero.
