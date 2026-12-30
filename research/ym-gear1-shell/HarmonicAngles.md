# The square-root test LV. A trace-free lattice Hessian and the angular loss forced by a harmonic section

We use LIV to obtain a different one-shell test for finite-action lattice Yang–Mills fields. The favorable term comes from decomposing the skew Hessian into the planes containing the radial derivative and the **other three planes**. A large fraction in those other planes helps the derivative bound. A small fraction forces a strictly smaller curvature contraction. We give an exact inequality at any amplitude and verify that it excludes nonflat configurations below \(12\pi^2/11\) in the small-cap limit, independently of the sharp shared-edge argument. At fixed cap we give explicit sufficient thresholds on the error terms, not a proof they always hold.

## 1. The four-by-four Hessian at a signed corner

Use the harmonic section of LIV for a nonflat stationary field, and let \(N^2=2S_{\rm def}\), \(m=\sup\ell_p\), \(B,D,Y\) as there. Write \(\int\) for \(\sum_x\mathbf E_\sigma\) and \(z=x+\sigma/4\). Put \(a_i=\sigma_i e_i\) and set
\[
 V_i=\sigma_i A_{a_i},\qquad f=|V|,\qquad
 Q_{ij}=\begin{cases}
       \sigma_i\sigma_j\partial_{a_i} A_{a_j}&i\ne j,\\
       A_{e_i}+A_{-e_i}&i=j .
       \end{cases}                                                          \tag{1}
\]
Then \(\operatorname{tr}Q=0\) **at every corner** by harmonicity, and
\[
 \int |Q|^2=D,\qquad
 Z_{ij}=Q_{ij}-Q_{ji}=X_{ij} T_{a_j}T_{a_i}\psi,\quad
 X_{ij}=\sigma_i\sigma_j(P_{a_i a_j}-1)\quad(i<j).
\]
Here \(X,Z\) are two-forms, defined by antisymmetry on the other order and normed with one copy of each pair. In particular do not recompute the real part of X on the reversed order. We have
\[
 \int |Z|^2=B,\quad \int |X|^2=N^2,\quad
 \int |\psi|^2 |X|^2=B,\quad
 \int |S|^2=\tfrac32 B-Y,\qquad S=(Q+Q^t)/2.                                \tag{2}
\]
Indeed the off-diagonal terms in D have exactly the required multiplicities. For a fixed direction a, \(\partial_a A_a=T_a(A_a+A_{-a})\), whereas \(\partial_{-a} A_a=-(A_a+A_{-a})\). This gives the diagonal terms upon summing. Use (2)–(3) of LIV for the rest.

Use \(F_i\) for flipping the sign at fixed x and \(S_i\) for transport of the reflected corner at \(x+a_i\) back to x. Then
\[
                Q_{ij}=\sigma_i(S_i-F_i)V_j .                               \tag{3}
\]
For \(j\ne i\), \(F_iV_j=V_j\). For \(j=i\), \(S_iV_i=V_i\). Thus this realization has the exact complementary half steps of L, with the diagonal component as the in-plane part.

Define the real four-vector
\[
           r_i=f^{-1}\sum_j Q_{ij}\cdot V_j
\]
by zero at \(f=0\). Choose the unit vector n parallel to r, arbitrary at zero. Denote projection of a two-form to \(\Lambda^2(n^\perp)\) by the subscript T and the complementary projection by R. This convention includes the point where r vanishes. Define
\[
 x_*=\frac{B}{N^2},\qquad t=\frac{\int |\psi|^2|X_T|^2}{B},\qquad
 u=\frac{\int |Z_T|^2}{B} .
\]
All three numbers belong to \([0,1]\), and \(x_*>0\) by LIV.

## 2. Two opposite angular estimates

First,
\[
             \boxed{\int |r|^2\le (15/8-3u/4)B-3Y/4 .}                        \tag{4}
\]
At a point with \(f>0\) put \(q=|V(n)|^2/f^2\). Rotate the **array indices** so that n is the first axis. The squared norm of the symmetric trace-free part of \(n\otimes V/f\) is \((1+q)/2-q/4\). The skew part pairs only with \(Z_R\). Hence
\[
       |r|\le\sqrt{1/2+q/4}\,|S| + \sqrt{1-q}\,|Z_R|/2 .
\]
The sum of the two squared multipliers is exactly \(3/4\). Square and use (2).

Second, writing \(J=(\int f^4)^{1/2}\) define
\[
 c_0=\frac{\int\sum_{i<j}y_{a_i a_j}|A_{a_i}-A_{a_j}|^2}{N J},\qquad
 P(t)=\sqrt{1-2t/3}+\sqrt{t/3}.
\]
Then
\[
   \boxed{ B\le N J\left(\sqrt{\tfrac32(1-x_*)+x_* P(t)^2}+c_0\right),\qquad
           0\le c_0\le\sqrt3 m . }                                          \tag{5}
\]
Indeed the signed contraction in LIV (7) uses the imaginary part of X paired with the two-form \(\operatorname{Im}(V_i\overline{V_j})\). At the same point put \(\tau=|X_T|^2/|X|^2\), taken zero where X is zero. Since \(|\operatorname{Im}(a\bar b)|=|a\wedge b|\), the two complementary parts of the latter two-form have norms at most \(f^2\sqrt{q(1-q)}\) and \(f^2(1-q)/\sqrt3\). For the second use the three transverse columns and sum their pairwise squared areas. The contraction including its factor two is bounded above by
\[
 2 |X| f^2\left(\sqrt{q(1-q)(1-\tau)}+(1-q)\sqrt{\tau/3}\right)
                 \le |X| f^2 P(\tau).
\]
The last inequality is the largest eigenvalue of the real symmetric two-by-two matrix with diagonal \(0,2\sqrt{\tau/3}\) and off-diagonal \(\sqrt{1-\tau}\). The function \(P^2\) is concave on \([0,1]\), since it is affine plus twice the square root of a nonnegative concave quadratic. Its maximum is \(3/2\) at \(1/2\). Apply Cauchy, then split the integral of \(|X|^2 P(\tau)^2\) with weights \(|\psi|^2\) and \(1-|\psi|^2\). Jensen on the first gives (5). The bound on \(c_0\) uses \(y\le m\ell/2\), \(|A_i-A_j|^2\le2(|A_i|^2+|A_j|^2)\) and the sum of squared pair sums at most \(3f^4\).

## 3. Fixed lattice criterion

With \(\mathfrak s=3/(4\pi\sqrt6)\) put
\[
 e_0=\frac{(J/\mathfrak s-\int |r|^2)_+}{B},\qquad
 e=e_0+\tfrac34(t-u)_+ .
\]
Equations (4)–(5) imply the exact necessary condition
\[
 1\le N\mathfrak s\,(15/8-3t/4+e)
     \left(\sqrt{\tfrac32(1-x_*)+x_* P(t)^2}+c_0\right).                      \tag{6}
\]
For example no nonflat field at \(N^2\le24\pi^2/11\) can have simultaneously
\[
                        x_*\ge .30,\qquad c_0\le .002,\qquad e\le .005 .     \tag{7}
\]
For these worst permitted values the square of the right side in (6) is below .99724. For \(x_*\ge11/35\), \(c_0=e=0\) it is below .98507. Run framemargin.py with standard Python. It takes \(N^2\mathfrak s^2\le9/44\), the maximum of P on each interval of length \(1/4096\), the left endpoint in the other t term, and integer square-root upper bounds. The endpoint check at \(x_*=1\) is algebraic only.

## 4. The errors really do vanish at small cap

Here are the details for the full lattice. Consider any putative sequence of nonflat stationary fields with \(m\to0\), \(N^2\le24\pi^2/11\). All bounds below are uniform along this sequence.

First \(0<B\le N^2\), \(D\le2B\). There is an absolute C with
\[
                    J\le C D,\qquad B\ge c>0 .                              \tag{8}
\]
For the first claim, \(h_x=(\tfrac12\sum_a |A_a(x)|^2)^{1/2}\) of LIV has \(E(h)\le D\) by the reverse triangle inequality for the full oriented array with transport. Also \(f(z)^2\le2h_x^2\), so apply the unsharp lattice Sobolev inequality. For the lower bound use
\[
        1-|\psi(y)|^2=2\sum_x G(y-x)h_x^2
                     \le 2C_H E(h)\le4 C_H B .                              \tag{9}
\]
The lattice Hardy constant \(C_H\) is finite. On the exterior, the positive function \(w(x)=(1+|x|^2)^{-1/2}\) has \(Lw/w=(1+o(1))|x|^{-2}\) by Taylor expansion. Thus the ground state identity \(E(h)\ge\sum(Lw/w)h^2\), first for finite support, pays the Green tail; bound the fixed interior by the unsharp Sobolev inequality. Translate to y. This gives \(B/N^2\ge1-4 C_H B\). In particular small B would force small N, whereas (5) and \(J\le 2 C B\) bound N away from zero.

Next \(\sup h=o(1)\). One way to see this uses no rate. At a translated alleged peak take subsequences for all links and for the bounded section, using \(|\psi|\le1\). Every limiting plaquette is flat as \(m\to0\). On the full lattice this gives a pure gauge, by cancelling elementary squares and reversed steps on contractible paths. In this gauge the limit section is bounded harmonic, hence constant by the elementary Liouville argument in LIII applied componentwise after adding constants. This contradicts a positive limiting value of h.

Consequently in (9) the **sharp exterior coefficient** can now be used:
\[
  \sup_y\sum_x G(y-x)h_x^2
              \le \frac{1}{4\pi^2}E(h)+o(1).
\]
Indeed \(G(x)=(1+o(1))/(4\pi^2 |x|^2)\) by the ordinary nearest-neighbor Green asymptotic. This follows also by subtracting \(|k|^{-2}\) with a smooth cutoff at zero in the Fourier integral. On frequency annuli of radius b the remainder is of order one with rescaled derivatives bounded, contributing \(O_j(b^4(1+b|x|)^{-j})\); the leading transform has the Euclidean coefficient. For any fixed exterior accuracy the entire interior term in the ground state comparison tends uniformly to zero by \(\sup h=o(1)\). Then let the accuracy tend to zero. Therefore
\[
             x_*\ \ge\ 1-B/\pi^2-o(1),\qquad
             \liminf x_*\ge (1+24/11)^{-1}=11/35 .                           \tag{10}
\]

Clearly \(c_0=o(1)\). For the angular mismatch,
\[
 \|Z-X\psi\|_{L^2}\le 2 N\sup_{x,a}|A_a(x)|=o(1)
\]
by (1)–(2) and two link steps. The projection acts only on the form indices and commutes with right multiplication by \(\psi\). Thus \(|\sqrt u-\sqrt t|=o(1)\) by (8). This step would be invalid if the differing endpoints of the two-forms were simply identified at fixed cap.

## 5. The radial comparison

To complete the small-cap check it suffices to prove
\[
                        J\le\mathfrak s\int|r|^2+o(1).                      \tag{11}
\]
Let \(B_n\) be the centered cardinal spline of L, n fixed. Form \(F^2(y)=\sum_z\prod_i B_n(2(y_i-z_i)) f(z)^2\) on \(\mathbb R^4\). Then
\[
 0\le\int f^4-\int_{\mathbb R^4} F^4
                \le C_n \sup h^2\, D=o(1).
\]
This is the integral of a variance of \(f^2\). Each pair in it is at bounded mesh distance depending on n. Telescope along half edges and use \(|f(z')-f(z)|^2\) bounded by the sum of the corresponding changed component squares from (3). Each changed component is counted with bounded multiplicity. The integral of a single tensor weight is \(1/16\).

Define the companion four-vector
\[
      w_i=\sigma_i f^{-1}\big(\sum_{j\ne i} Q_{ij}\cdot V_j-Q_{ii}\cdot V_i\big),
\]
zero where f vanishes. By the two complementary steps (3) the exact forward change of \(f^2\) is half the sum of \(f(r_i+w_i)\) at the start and \(f(r_i-w_i)\) at the end, just as in L (5). In particular \(\int |w|^2\le D\). The derivative estimate L (8) and the sharp Euclidean Sobolev inequality give
\[
        J\le\mathfrak s\left(k_n\int |r|^2+l_n D\right)+o_n(1) .
\]
Here \(o_n(1)\) tends to zero at fixed n. We recall a short justification that \(k_n\to1,\ l_n\to0\). For \(p=B_n,\ p_\pm(t)=B_{n-1}(t\mp1/2)\) we have \(4l_n=\int(p')^2/p\), finite for \(n\ge3\). For a convolution of j copies of \(B_3\), its score is the conditional expectation of the average of the j independent scores given their sum, by differentiating the convolution. The mean score is zero, so its second moment is at most \(1/j\) times the original one. Further convolution cannot increase it. Also
\[
  \frac{p_++p_-}{2p}=1-\frac1n-\frac{t}{n}\frac{p'}p
\]
by the centered spline recursion \((n-1)p=(n/2+t)p_-+(n/2-t)p_+\) and \(p'=p_--p_+\). Since \(|t|\le n/2\), this ratio tends to one in \(L^2(p\,dt)\). This proves the claimed kernel limits. Letting n grow **after** taking the small-cap limit gives (11).

Equations (8)–(11) imply all three conditions of (7) eventually, a contradiction. This proof works with the actual harmonic section and its Hessian. Its small-cap conclusion alone is weaker than the sharp length-only estimate in LIII. Its additional information is the exact finite-lattice tradeoff (4)–(6), which is absent from the length relaxation. The general estimates here do not show the sufficient fixed-lattice thresholds (7) throughout the required window.

The second check framecorner.py beside harmframe.py and sharpforce.py verifies the coherent Hessian, its trace with residual, both integrated norms and the forward product rule at 384 corners by fractions.
