# The square-root test XLVII. The full unshifted Jacobi price fits a 0.990 form bound with no derivative deduction

We switch from the sine to the chord at the scalar stage. The higher-order terms of the triangle price then reduce to an inequality for the graph of the 24 plaquettes. The new scalar form estimate covers the full fundamental transverse square of XLIV, even when the eight facet energies differ. We state the remaining signed terms in the weighted field equation explicitly.

## 1. Price on one four-cube

Set \(\ell_p=|1-P_p|,\ y_p=\ell_p^2/2,\ m_p=|\operatorname{Im}P_p|\), and
\[
 u_C^2=\tfrac14\sum_p m_p^2,\qquad
 U_C^2=\tfrac14\sum_p\ell_p^2,\qquad \lambda_C=U_C/\sqrt6.
\]
Fix a cap \(M>0\) on every chord. With the corner mean of XLV over the 16 vertices, define
\[
 C_0(C)=2\left\langle\sum_{\text{triples},i}Q_i\right\rangle_C
       =8u_C^2-K_C/2+\tfrac12\sum_{\Gamma\subset C}{\cal O}_\Gamma .
\]
Here \(Q_i=2[y_i(y_j+y_k)-\tau]\), K is the internal force square and \({\cal O}\) the fundamental Jacobi square. No field equation is used. Then
\[
 \boxed{\quad
 C_0(C)\le 2U_C^2 V_C,\qquad
 V_C=4\lambda_C(1+\min\{\lambda_C,M/2\}).
 \quad}                                                                        \tag{1}
\]
In particular **no** \({\cal V}_\Gamma\) term for variations of opposite lengths is required. This changes the target in XLIV at the same time. The expression is sharp at \(\lambda_C=M\) on the small equality family of XXXVII.

Use the graph on plaquettes with adjacency given by a common edge, counting **ordered** pairs in its quadratic form R. Each plaquette has eight neighbors. Labelling a plaquette by its two fixed coordinates and their bits, adjacency means one common fixed coordinate with matching bit. The triangle part of \(C_0\) is at most \(48\lambda_C^3\) by the cubic incidence inequality IV applied to chord lengths, as in XLIV §4. Its quartic part is exactly \(R(\ell^2)/8\). Indeed each unordered adjacent pair is seen at two corners, and its coefficient there is \(8y_i y_j\) before averaging. Thus (1) follows from
\[
        R(x)\le\min\left\{\tfrac23 s^2,\ \sqrt{8/3}\ s^{3/2}\right\},
               \quad s=\sum_p x_p,\quad 0\le x_p\le1,                         \tag{2}
\]
at \(x_p=\ell_p^2/M^2\), where \(s=24\lambda_C^2/M^2\).

## 2. Proof of the graph estimate

A clique has size at most three. Its fixed pairs are distinct and pairwise intersecting, so are a triangle or lie in a star. Without the upper bounds on the x's, at fixed sum one may transfer mass between two nonadjacent positive entries, keeping their sum and choosing the endpoint that does not decrease R, since it is affine on this interval. Reducing to a clique and applying Cauchy proves the first bound.

For the second, maximize \(R/s^{3/2}\) on the unit cube, assigning zero at the origin. Among maximizers choose one with as few fractional entries as possible. Such entries form a clique by the same transfer with the upper bounds imposed. Suppose there are k of them. Each has some integer number \(d_i\) of neighbors of value one. At an interior maximum in these k variables the partial derivatives of R must agree, so \(d_i-x_i\) is constant on them. They all have the same degree d into the ones and the same value, since their pairwise differences have magnitude less than one.

Let n be the number of ones, \(R_0\) the value on them alone and t the sum of the k remaining entries. Along equal variation the quotient is
\[
                  \frac{R_0+2dt+a t^2}{(n+t)^{3/2}},\qquad a=(k-1)/k .
\]
For \(k\ge2\) the sign of the derivative is the sign of
\(4dn-3R_0+(4an-2d)t+a t^2\), strictly increasing for positive t since \(d\le n\). This excludes an interior maximum. For \(k=1\) bound the numerator by \((1-t)M_n+t M_{n+1}\), where \(M_j\) is the maximum on j ones.

The full list \(M_0,\ldots,M_{24}\) is
\[
0,0,2,6,10,16,24,28,34,42,48,56,64,72,80,90,98,108,120,128,138,150,162,176,192.
\]
To verify it fix one adjacent pair inside the subset. This suffices for \(j\ge2\) by transitivity of coordinate permutations and bit flips on ordered adjacent pairs. For the other 22 bits remove their lowest set bit and add twice the number of its neighbors among the remaining vertices. For each n put \(b=M_{n+1}-M_n\) when defined. The list satisfies \(3M_n^2\le8n^3\) and never \(3M_n<2nb<3M_n+b\). The latter excludes a strict interior maximum of the linear upper envelope divided by \((n+t)^{3/2}\), by differentiation. This proves (2). Both bounds are attained at the six faces through one corner, or six faces of one three-cube, with value one there. The second is also attained on all 24.

## 3. A spectral estimate at the required action

Now take \(M=.324\), covering sine .3195 in the positive hemisphere. If \(\sum_p y_p\le12\pi^2/11\) on the full lattice then \(\sum_C U_C^2\le24\pi^2/11\), with each plaquette in four cubes. For the potential (1),
\[
  \boxed{\qquad \sum_C V_C |f_C|^2\le .990\,E(f)
                       \qquad (f\in\dot H^1(\mathbb Z^4)).\qquad}               \tag{3}
\]
The following are the details of the modified Riccati certificate of XLI. They require only the two stated bounds on U. The angular loss from XXXIX is unchanged.

Write \(L=\sqrt6 M,\ z=U/L,\ c=4/\sqrt6,\ d=.14,\ \epsilon=.015,\ a=.990\). We have \(V=cU(1+M\min\{z,1/2\})\). In XLI §2 the fee \(.010126\|V\|_2/6\) is smaller than \(\epsilon\). With \(g_0=a-\epsilon\), set
\[
 P(z)=\max\left\{\frac{g_0}{1+Mz},\frac{g_0}{1+M/2}\right\}-4Md z,
                 \quad k=c/P(1),\quad j(z)=P(1)/P(z).
\]
Then \(V/(g_0-dV)=kL z j(z)\) is increasing, \(P(1)>0\). Apply the same continuum duality and decreasing rearrangement. The available radial cost is now
\[
      \int_0^\infty (L r^2 z)^2\,dr/r\le12/11
\]
without a quartic correction. Use \(\dot q=Xzj(z)-g,\ X=kL r^2,\ g=q(2-q)\) as in XLI §3, dot meaning log-radius derivative, up to a first contact with 2. The same comparison gives \(0<y=h/X\le1\) with \(h=4q-2q^2/3+q^3/18\).

Use \(D=9(1+q)q^2(2-q)^3/20\) and let \({\cal A}\) be the primitive vanishing at zero of the polynomial pieces A in chordspec.py. On a row \((l,r,c_0,\ldots,c_5)\) use \(s=(100q-l)/(r-l)\), \(A=\sum c_i s^i/10^5\), multiplying by s on the first row. On the last row use \(A=D'+8.70g\). With \(v=z/y\) and \(B=h(A-D')+y(hD'+Dh')\), the needed inequality is
\[
 \frac{d}{d\log r}({\cal A}(q)-D(q)(1-y))\le X^2 z^2,
 \qquad\text{equivalently}\qquad
       [h^3v^2+gB+2hyD]P(z)-hBvP(1)\ge0 .                                    \tag{4}
\]
This follows by the substitution of XLI §4. The verifier first checks \(B\ge0\) at both y endpoints. The left side of the polynomial test is the larger of two expressions. Multiply the first one by \(1+Mz>0\) and certify the two tests jointly, accepting a subbox if **either** polynomial there has only nonnegative Bernstein coefficients. The accepted choice may differ between subboxes.

Use the two unit cubes in XLI for \(v\le1\) and \(v\ge1\). On the final q piece \(hD'+Dh'\le0,\ 4h\ge8.70q\) imply \(B\le8.70hg\). For \(v\ge4(2-q)\) we have \(h^2v\ge B\), sufficient since \(P(z)\ge P(1)\) on the required domain. Otherwise set \(v=4(2-q)s_1\) on the unit cube. The counts including parent nodes and auxiliary tests are
\[
4,32,196,1990,5038,6272,6028,1534,252,892,4260,10060,39 .
\]
All tests use integer bisection. Integration gives
\[
 {\cal A}(2)=60592405611/8960000000,\qquad
                   {\cal A}(2)/k^2>1.0967>12/11 .
\]
Hence a contact with 2 is impossible. The ground state argument of XLI proves (3).

## 4. Remaining term in the stationary equation

For \(.990<a_1<1\), take \({\cal L}\Phi=V\Phi/a_1,\ \Phi\to1,\ \eta=\Phi^{-2}\), using XX and XLI §5 on a finite-action stationary field. Write \({\cal T}=\sum_C2\eta_C U_C^2 V_C\), \(r_i=F_i\Phi/\Phi,\ z_i=1-r_i^{-2}\) in the corner notation of XLV, with the latter z indexed by directions. Let \({\cal B}\) be the **whole** right side of its (9). Then a nonflat field requires
\[
 \begin{split}
  &-\int\eta\sum_{\mathrm{triples},i} z_i Q_i
   +4\int\eta\sum_{i<j} (2-r_i-r_j)y_{ij}^2
   -{\cal B} -\sum_C\eta_C(2U_C^2 V_C-C_0(C))\\
  &\hspace{45mm}=(a_1^{-1}-1){\cal T}>0 .                                    \tag{5}
 \end{split}
\]
Indeed the first integral is the shift of the curvature charge from \(C_0\). In XLV (7) replace every in-plane sine by the chord in the scalar shift only. The result then uses \(U_C^2\) in all directions. To revert to the actual in-plane norm subtract \(4\int\eta\sum_{i<j}(2-r_i-r_j)y_{ij}^2\) by changing the sign i or j on the other endpoint. This proves (5). The final sum on the left is subtracted with a nonnegative summand by (1). The two signed shifts and the projected kinetic comparison still require a joint upper bound. No conclusion about a global stationary field is inferred from (3) alone.

Run chordgraph.py and chordspec.py in standard Python, with ricspec.py of XLI beside the second. The scalar Fourier comparison is that of XXXIX.
