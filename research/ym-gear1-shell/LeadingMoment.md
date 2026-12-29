# The square-root test XXI. The leading moment, chirality reversal and the flux at infinity

A global calculation for the combined test. Take the hypotheses and gauge of XX. No sign or peak condition on the core. The formulas also apply with an arbitrary finite region of nonstationarity.

## 1. A finite moment determining the entire leading term

Use \(r=|x|_2,\ n=x/r,\ R_n=I-2nn^t\) for nonzero x. Write \(f_{ij}(x)=\operatorname{Im}P_{ij}(x)\), \(A_i(x)=\operatorname{Im} U_i(x)\), and use ordinary forward exterior d and its adjoint \(\delta\). Define
\[
   a=\delta f,\qquad Q=f-dA,\qquad
   M_{ij}=\sum_y y_i a_j(y),\qquad B_{ij}=\sum_y Q_{ij}(y)-M_{ij}.              \tag{1}
\]
The sums converge absolutely. Indeed \(a=O(r^{-7})\) by XX and \(Q=O(r^{-6})\) by expanding the link product with chords \(O(r^{-3})\). The matrix M is alternating by \(\delta a=0\), tested against \(y_i y_j\), using the exact lattice product difference and \(\sum a=0\). Both polynomial tests are legitimate by absolute convergence. All identities apply componentwise in color.

The claim is
\[
                   \boxed{\quad f(x)= -\frac{R_n B R_n}{\pi^2 r^4}
                                      +O(r^{-5}).\quad}                       \tag{2}
\]
The error has first unit differences \(O(r^{-6})\). The reference term is evaluated on the lattice. Its Euclidean derivatives give the corresponding unit differences up to the orders allowed by Taylor's theorem. In particular the norm of B, and the respective norms of its chiral parts, are gauge independent among gauges as in XX. In fact a relative gauge between any two such frames has link oscillations \(O(r^{-3})\) so tends to a common rotation at infinity by summing on dyadic shells. The reflection \(R_n\) reverses orientation. Thus the leading positive chirality has norm \(|B^-|/(\pi^2 r^4)\) and conversely, including comparisons of signs based at any vertex or the RMS over the corners of a cube up to \(O(r^{-5})\).

For the proof, (4) of XX and \(d f=dQ\) give
\[
                       f=dG*a+Q-d\delta G*Q .
\]
The second difference term here is interpreted with its full lattice kernel. On the exterior the first Green differences have leading kernel \(\partial_i g\), the second ones \(\partial_i\partial_k g\) with signs according to the chosen forward and adjoint differences, where \(g(x)=1/(4\pi^2 r^2)\). The error for j differences is \(O(r^{-3-j})\), with one more power for a further difference. To see this subtract a smooth low-frequency cutoff times the corresponding continuum multiplier. The remaining rescaled symbol on a radius-t shell is \(O(t^{j-1})\) with each fixed number of rescaled derivatives, using \(L(k)=|k|^2+O(|k|^4)\). Sum dyadically as in XX. Cutting off the continuum symbol changes the exterior kernel by a rapidly decaying term by repeated integration by parts on the high-frequency shells.

In \(dG*a\) use \(\sum a=0\) and the first-order Taylor term in \(-y\). In \(-d\delta G*Q\) use the zeroth term. Thus, with \(H_{ik}=\partial_i\partial_k g\), the  ij component of the sum to leading order is
\[
 \sum_k[-H_{ik} M_{kj}+H_{jk}M_{ki}
                    +H_{ik}\sum_y Q_{kj}(y)-H_{jk}\sum_y Q_{ki}(y)]
                         =(HB+BH)_{ij}.
\]
Indeed for \(|y|\le r/2\) telescope the discrete differences, using the finite second moment of a and first moment of Q for the errors. In the complement, the local kernel sums out to radius \(3r\) cost \(O(r),O(1+\log r),O(1)\) for one, two, three differences, respectively. Use the two stated source decay bounds, and dyadic summation beyond that. These estimates give \(O(r^{-5})\) and \(O(r^{-6})\) after one more difference, including the unsubtracted Q. Since \(\pi^2 r^4 H=I/2-R_n\) and \(n^t B n=0\), this gives (2). As a sign check, compactly supported links in this frame have \(M=\sum f=\sum Q\) and hence a vanishing leading term.

## 2. The scalar flux

Use each increasing plane once with color norm. At the cube C based at x write
\[
 u_C^2=\tfrac14\sum_{p\subset C}|\operatorname{Im}P_p|^2,\qquad
             w_C=\sqrt{u_C},\quad \alpha=|B|/\pi^2 .
\]
Then \(u_C=\alpha r^{-4}+O(r^{-5})\). With \(\chi\) any smooth compact cutoff equal to one near zero,
\[
        \lim_{R\to\infty}\sum_C\chi(x/R)Lw_C
                     =4\pi^2\sqrt{\alpha}=4\pi\sqrt{|B|}.                      \tag{3}
\]
Here \(L=\sum_i(2-\tau_i-\tau_{-i})\). Move it to the cutoff and use a Riemann sum on its outer annulus. In the limit use \(-\Delta |x|^{-2}=4\pi^2\delta_0\) on \(\mathbb R^4\). This also gives zero when B vanishes. In particular moving L past a test tending to one without paying attention to the square-root tail could lose a **nonzero flux**.

For \(\alpha>0\) the following additional formulas hold:
\[
 \begin{split}
 \sum_{|x|\le R}u_C&=2|B|\log R+O(1),\\
 \sum_{|x|>R}\sum_{i<j}(1-\operatorname{Re}P_{ij}(x))
             &=\frac{|B|^2}{4\pi^2}R^{-4}+O(R^{-5}),\\
 \sum_{|x|>R,i}(w_{C+e_i}-w_C)^2&=4|B|R^{-2}+O(R^{-3}).                       \tag{4}
 \end{split}
\]
Use (2) and its first differences, giving
\(\nabla_i w_C=-2\sqrt\alpha\, n_i r^{-3}+O(r^{-4})\).
For example compare the array of all 24 face components divided by two to four copies of its leading six-vector divided by two. Their difference is \(O(r^{-5})\) with first difference \(O(r^{-6})\). Taking a norm near the nonzero leading array and then its square root gives the indicated difference. Sum using sphere area \(2\pi^2\), comparing grid cells to integrals by the first derivative bound on the principal powers.

## 3. Angular balance and absolute convergence for nonzero moment

Compare the arrays on C and a neighbor D by moving each corresponding corner back by one link with adjoint transport, using physical orientations. The inner product is the mean over 16 corners and sum over increasing planes. Let \(\gamma_{CD}\) be its cosine (zero if either array vanishes). It equals the paired facet cosine of XVI since the two corresponding half-arrays are paired at their shared facet. Set
\[
 a_C=\sum_{D\sim C}u_D(1-\gamma_{CD}),\quad
 e_C=\sum_{D\sim C}(w_C-w_D)^2,\quad T_C=Lu_C+a_C .
\]
At a stationary cube of positive amplitude, \(T_C\) can equivalently be evaluated by the signed Bianchi formula of XVI (2). The following asymptotics need only the definition and (2) above:
\[
        a_C=8\alpha r^{-6}+O(r^{-7}),\qquad e_C=8\alpha r^{-6}+O(r^{-7}).       \tag{5}
\]
For a, normalize the leading array in (2). The sum of its squared spherical derivatives is 8. Indeed rotate n to \(e_0\), and put \(B'=R_n B R_n\). The three derivatives are commutators with \(2(e_k e_0^t-e_0 e_k^t)\), \(k=1,2,3\). Their squared norms sum to \(8|B|^2\), as follows separately on the three planes through \(e_0\) and their Hodge duals. Use \(1-\gamma\) equal to half the squared distance of the unit arrays. Their differences in direction i are the leading derivatives plus \(O(r^{-2})\) by (2), including the transport error \(O(r^{-3})\). The two signs cancel the factor one half. For e use the preceding radial differences.

Also \(Lu_C=O(r^{-6})\) and its leading term is \(-8\alpha r^{-6}\) up to \(O(r^{-7})\). One justification avoiding any assumption on second differences of the link gauge is as follows. \(L f=d a+\delta d f=O(r^{-7})\) by XX, so the **array** of positive-face values on each cube, repeated at corresponding corners, also has L of order \(O(r^{-7})\) in the same frame without transport. Its inner product divided by \(u_C\) gives \(Lu_C\) plus exactly the angular term computed with untranslated colors in that frame. This term has the same leading order in (5) since the link error is \(O(r^{-3})\). This proves the claim and \(T_C=O(r^{-7})\).

Consequently for \(\alpha>0\) the following sum converges absolutely **after combining the three terms at each cube** and is fixed by (3):
\[
 \boxed{\quad
  \sum_{C:u_C>0}\frac{T_C-a_C+e_C}{2\sqrt{u_C}}
     -\sum_{C:u_C=0}\sum_{D\sim C}\sqrt{u_D}
          = 4\pi\sqrt{|B|}.\quad}                                              \tag{6}
\]
Indeed \(2 w Lw = Lu+e\) exactly. The separate terms with \(a_C\) and \(e_C\) have logarithmically divergent tails in this normalization. Equation (6) is a boundary constraint on a global completion, not a local upper bound on the combined remainder. The case \(B=0\) requires extra care for absolute convergence. The cutoff identity (3) already holds in that case.

The script checks the moment sign, the action of the Hessian and chirality reversal on a basis, and the polarized angular factor with rational arithmetic.
