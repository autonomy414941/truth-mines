# The signed replica estimate XVIII. Sharpness up to summability for scalar dyadic Fisher distances and one high pressure derivative

We sharpen the scalar foil XVII. For \(n=2^k\) we can achieve **any prescribed summable lower bound** \(s_k\) with \(k s_k\) nonincreasing, up to constants, for the individual zero distances. There is still no small pressure defect at 8. The nonsummable direction of XIII uses only the scalar inequalities retained here if one uses the pair \(n,4n\). Thus the threshold is sharp for this class of information, even allowing the positive measures, a prescribed finite high-temperature jet and \(C^\infty\) real limiting pressure. These are scalar models on one dyadic sequence. The additional Wilson structure remains available for a proof.

## 1. Distance from both sides

Use XVII and define \(h_k=\rho_k/(k m_k)\), \(I=[0,8]\). Let distance refer to the complex plane and truncate it at one. Then
\[
 \begin{split}
 \operatorname{dist}(I,\{Z_{2n}=0\})&\asymp h_k,\\
 \operatorname{dist}(I,\{\text{actual poles of }P'_n-P'_{2n}\})&\asymp h_k .
 \end{split}                                                                   \tag{1}
\]
The lower bounds follow from XVII (7) because \(h_k\) decreases, \(x=e^{az}\), \(a=(\log2)/8\), and the initial cosh and \(1+x\) factors stay away from I. For the upper bounds use the **negative** w branch
\[
 v=\exp\left(\frac{\log(2^{1/p}-1)+i\pi}{k}\right),\qquad
 y=v^{-1}-1,\quad w=-\rho\exp\left(-\frac{\log y}{2m}\right),\quad
 z=a^{-1}\log\frac{2-w}{1-w}.
\]
Use principal logarithms. Then \(1-(1+y)^{-k}=2^{1/p}\). The first factor of \(R_k(x)\) vanishes and none of the denominators in (3) of XVII vanishes. Indeed \(y\to1\), the reflected Q roots are near the opposite real point, and the tanh poles are remote. Thus the zero is also an uncancelled pole of the log derivative difference. Since \(\log p=k\log2+O(\log k)\),
\[
    y=1+O((\log k)/k),\quad
    \arg y\sim -2\pi/k,\quad
    \operatorname{Re}z=8-\frac{\rho}{2a}(1+o(1)),\quad
    |\operatorname{Im}z|\sim\frac{\pi}{2a} h_k.
\]
This proves (1). Zeros persist with multiplicities in the individual functions, so the first bound really does require the geometry at **all earlier** steps for its lower estimate.

The series \(\sum_k h_k\) always converges. Away from jumps the terms are comparable to \(\rho_k-\rho_{k+1}\). On jumps use geometric growth of m. For example \(m_k\) rounded up to a power of two from \(M\log k,\ M\ge128\), gives
\[
                     h_k\gtrsim \frac1{k(\log k)^{1+1/M}} .
\]
Indeed the logarithmic loss in \(\rho\) is at most \(\sum 1/(M k\log k)\).

## 2. Prescribing an arbitrary rate in the stated class

Suppose \(s_k>0,\ \sum s_k<\infty\), and \(k s_k\) decreases weakly, all conditions allowed to start at a late index. We construct an admissible m in XVII with \(h_k\gtrsim s_k\). Change finitely many starting terms as needed. Let \(a_i=2^i s_{2^i}\). It is decreasing and summable, by grouping indices in powers of two. Form
\[
 b_i=\sum_{\ell\ge0}(a_\ell-a_{\ell+1})\exp(-i/(\ell+1)),\qquad
 T_i=\sum_{j\ge i}b_j,\qquad u_i=b_i/T_i .
\]
We have \(b_i\ge e^{-1}a_i\), and \(\sum b_i\le\sum_\ell (\ell+2)(a_\ell-a_{\ell+1})<\infty\). The \(T_i\) are themselves a positive mixture of geometric sequences with ratios in \([e^{-1},1)\). Thus \(T_{i+1}/T_i\) increases weakly by Cauchy-Schwarz. Consequently \(u_i=1-T_{i+1}/T_i\) decreases weakly, \(u_i\le1-e^{-1}\), \(u_{i+1}\ge e^{-1}u_i\), and \(\sum u_i=\infty\) since \(T_i\to0\).

In \(2^i\le k<2^{i+1}\) take as target for \(m_k\) the smallest power of two at least \(128/u_i\). This target increases by a factor at most four at each block change. Implement it by at most two successive doublings at the start of each block, starting sufficiently late, so throughout a block
\[
                          64/u_i\le m_k\le256/u_i .
\]
The earlier m's may be fixed at the first target. These m are polynomially bounded in k by \(u_{i+1}\ge e^{-1}u_i\) and give \(\sum1/(k m_k)=\infty\). On the other hand the logarithmic loss in \(\rho\) within block i is at most \(u_i/64\) by the telescoping \(\log((k+1)/k)\) sum. Since \(-\log(1-u_i)\ge u_i\), throughout that block
\(\rho_k\gtrsim T_i\), using \(T_{i+1}\ge e^{-1}T_i\) and fixed normalization. Therefore
\[
               h_k\gtrsim \frac{T_i u_i}{2^i}
                      =\frac{b_i}{2^i}\gtrsim s_k ,
\]
as claimed.

## 3. Matching any fixed finite number of ordinary Wilson coefficients

Use normalized Haar probability and the trace per color in the action. Fix a positive integer d, increased to at least two. The derivatives through order \(2d\) of the actual equal-cube Wilson pressure at zero are independent of sufficiently large side by the connected-support argument of XV. Use the values on even cubes. The odd derivatives vanish by a center sign change giving \(-1\) on every plaquette, for example the link signs \((-1)^{\sum_{\nu<\mu}x_\nu}\) in direction \(\mu\). The second derivative is \(6/4=3/2\) by Haar orthogonality and vanishing cross terms between distinct faces.

Let \(V=n_0^4\) at a sufficiently large starting side in XVII. The scalar example already has a common jet through order \(2d\) by (1) there. Its starting pressure consists of
\[
  \log\cosh(z/2)+2\log\cosh(az/2)
       +\frac{h_{k_0}^{\rm den}}{V}\log\!\left(Q_{k_0}(e^{az})Q_{k_0}(e^{-az})\right).
\]
Here \(h_{k_0}^{\rm den}\) denotes the **denominator exponent** of XVII §4, distinct from the distance parameter in this note. The last term has derivatives through order \(2d\) tending to zero as \(k_0\to\infty\), since Q has degree \(2m\), roots separated from 1, and \(m h_{k_0}^{\rm den}=O(k_0 n_0)\). The limiting second derivative is \(1/4+a^2/2<3/2\).

Write \(c_j\) for the Wilson jet minus this scalar jet, \(1\le j\le2d\). Thus \(c_2\) tends to a strictly positive number and the other entries stay bounded. A probability law for X with prescribed cumulants \(V c_j\) through \(2d\) can be chosen symmetric on \([-Vb_*,Vb_*]\), where \(b_*=6-1/2-a\deg A_{n_0}/V>5\). To see this, the required even moments through \(2d\) of \(X/\sqrt V\) converge by the moment-cumulant formula to those of a nondegenerate centered Gaussian. These limiting moments are in the interior of the convex hull of \((t^2,\ldots,t^{2d})\) on a **fixed sufficiently long bounded interval**. Indeed they belong to the closed convex hull on the whole line by approximation, and a supporting hyperplane there would give a nonzero nonnegative polynomial of Gaussian expectation zero. This is impossible. Approximate the vertices of a small enclosing simplex by finite convex combinations to obtain the bounded interval statement. Thus for all large V the required moments are achieved by a symmetric law, even permitting the following additional endpoint component.

Give a probability \(V^{-2d-1}\) to a symmetric density proportional to
\[
          (1-(X/(V b_*))^2)^{9V/2-1},\qquad |X|<V b_* .
\]
The scaled moments of this contribution vanish in the limit, so use the same interior argument for the remaining probability on an interval \(O(\sqrt V)\). Multiply each \(Z_n\) by \((\mathbb E e^{zX})^{n^4/V}\), an integer power. This gives exactly the required jet and full support endpoints \(\pm6n^4\). The pressure at each fixed side has leading real asymptotic \(6b-(9/2)\log b+O_n(1)\) as \(b\to+\infty\), by the elementary Laplace endpoint integral. Here the endpoints of the preexisting finite exponential sums have positive coefficients, using their nonzero constant and highest terms. This asymptotic is an optional normalization of the example. No claim about subleading finite-volume Wilson terms is needed. The extra common factor has a fixed positive zero distance from I. It cancels from every difference, leaving (1) and (3) of XVII and the actual pressure difference poles unchanged.

## 4. One high derivative

Use the pair \(n,4n\), \(q=k-1,\ f_k=P_n-P_{4n}\). Define the real variation
\[
 L_q(f)=\max_{0\le x\le y\le8}(f^{(q)}(y)-f^{(q)}(x))/q!,
           \qquad r_k=\min(1,L_q(f_k)^{-1/q}),
\]
taking \(r_k=1\) when \(L_q=0\). The construction has
\[
                   \sum_k r_k<\infty,\qquad r_k\gtrsim s_k .                  \tag{2}
\]
For the lower bound, \(h_{k+1}\gtrsim h_k\), so (1) puts the poles of \(f'_k\) at distance at least \(c s_k\) from I. The real-centered Jensen count and differentiated Hadamard formula of XIII §3 apply since these are positive measures of the specified range. They give \(L_q(f_k)\le2(c s_k)^{-q}\) for large k. For summability use the proof of XIII (3) for this single pair. Its scalar inputs are
\[
  D^*_{2n}\le26(D^*_n)^2,\qquad
  0\le f_k\le25t_k^2/n^4\ \text{where } D^*_n\le t_k,\qquad
  D^*_{4n}\le128n^4 f_k,
\]
with \(t_k=10^{-5}3^{-k}\). These follow from XVII §1, using \(f_k=Y_n+Y_{2n}\). A positive starting interval is immediate by continuity at zero at any sufficiently large starting k. The interpolation proof then implies \(D^*_{2^j}(8)\le t_j\) at some large j if \(\sum r_k\) diverges, contrary to XVII. This proves (2). Only this single pair version is used. Other integer sides in XIII are not supplied by these models.

For example on choosing M large as in §1, the individual derivatives on I at this order satisfy
\[
          \sup_I |P_n^{(q)}|
             \le C^q(q!)^2(\log(q+2))^{(1+1/M)q}.
\]
Indeed the same Jensen estimate applies to one pressure, and \(q^q\le e^q q!\). The case with exponent exactly one on the logarithm suffices for the real Wilson implication in XIII. Hence the loss by an arbitrarily small positive exponent matters at the scalar level.

## 5. Numerical check of the explicit root

The script below evaluates the displayed branch in §1 by ball arithmetic, including an independent substitution into the peak equation. The test uses local parameters \(\rho=1/64\) in each row to check that formula. The rows are not a single trajectory of the shrinking radii. Their ratios of absolute imaginary part to \(h_k\) are from 17.73 to 17.99. Along a full trajectory \(\rho\to0\) the asymptotic constant for this branch is \(4\pi/\log2\). No actual Wilson roots are computed.
