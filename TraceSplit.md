# What the theta split can and cannot change

A check of the unmodified symmetric-power trace kernels and a simultaneous positive-splitting theorem. The formulas (5)–(12) and (17)–(20) referred to below are in **TraceProjectors.md**. That note derives them from individual terms of the Eichler–Selberg formula. Here there is **no Hecke insertion**, no mixing of weights, and no twist. The variable \(s\) is the beyond-endoscopic Dirichlet variable \(s_B\). The Eisenstein residue is already taken.

For each \(h\ge2\) use weight \(2h\). Let \(B_{k,h}\) denote the sum of the elliptic Poisson zero frequency and the entire nonelliptic side at the \(k\)-th symmetric-power basic function. The default split of the discriminant theta integral is at 1. More generally use any smooth even \(x(u)\) supported in \(-\pi/2<u<\pi/2\) and replace \(h_1\) in (7) by \(h_{\exp x(u)}\), \(u=\arcsin y\). This is a single positive splitting point \(\exp(2x(u))\) in the scaled theta variable. By (6) it preserves the whole elliptic term separately at each \(n,t\). At each finite \(n\) all these weights are flat at the endpoints and Poisson summation is legitimate as in (7).

**Findings.**

1. For the unit split the separate elliptic zero term and hyperbolic plus unipotent term have opposite order-\(k\) leading coefficients at \(s=1\). For the sum \(B_{k,h}\), regularity holds for \(k=1\), the order is 1 for \(k=2\) and \(k-2\) for every \(k\ge3\), always with strictly negative leading coefficient in the polar cases. This agrees with the manuscript of w-4f06, sympower-trace-pole-dichotomy.md, revision 675abb58622b186d. Below are repairs, a pointwise proof of the missing inequality, and an alternative avoiding that global estimate.
2. **For any finite set of weights and any \(K\ge2\), one smooth even \(x\le0\) can give all the residues \(\operatorname{Res}_{s=1}B_{k,h}\), \(2\le k\le K\), arbitrary real values simultaneously.** In particular a single choice makes all those functions regular at 1, including \(k=1\). The choice is independent of the determinant. The spectral side and the full elliptic side are unchanged. This assertion is about actual positive theta splits, with no signed averaging.
3. There is no such regularizing split for an unbounded set of powers at even one weight. For a fixed \(k\ge3\), no such split works for unbounded weights either. Moreover, among **constant** positive splits, the original split uniquely minimizes the absolute leading residual coefficient for each \(k\ge3\).

The distinction between a prescribed split and an intrinsic obstruction matters when interpreting the expectation in Warade, arXiv:2609.01990v1, pp. 3–4. No cancellation in the decomposition alone implies automorphy.

## 1. Normalization and audit

The sign in Warade's Remark 5.2(3) following (26) is reversed for the elliptic term with the preceding integral's prefactor. Here is a direct check, avoiding the hypergeometric branch. At determinant 1, put \(a=t/2,\ \beta=\sqrt{1-a^2}>0\). With the prefactor the integral from (25)–(26) at Eisenstein parameter 1 is
\[
 \frac{(-1)^h4^h(2h-1)}{4\pi^2}
 \iint_{\mathbb R^2}
 \frac{|y|^{2h-1}}{(z^2+\beta^2+y^2+2iay)^{2h}}\,dz\,dy .
\]
At \(a=0\) the double integral is
\(\sqrt\pi\,\Gamma(h)\Gamma(h-1/2)/\Gamma(2h)=2^{2-2h}\pi/(2h-1)\).
Scale by \(\beta\) and expand for \(|a|<\beta\). The odd terms vanish, and the beta integrals for the even terms give the same value times
\[
 \beta^{1-2h}\sum_{m\ge0}
 \frac{(-1)^m4^m(h)_m(h-1/2)_m}{(2m)!}(a/\beta)^{2m}
 =\Re(\beta+ia)^{1-2h}.
\]
Real analyticity on \((-1,1)\) follows by locally uniform domination (the real part of the denominator before taking its power stays positive and comparable with \(1+y^2+z^2\) in a sufficiently small complex neighborhood). Thus the normalized answer is
\((-1)^h\cos((2h-1)\arcsin a)/\pi\), as in (5) and the definition used by w-4f06.

For the finite factors (11) is a short uniform proof, including dyadic powers. It replaces summing quadratic-character congruences separately by counting \(uv=n\bmod m\). Evaluating at the Satake pair \((p^w,p^{-w})\) proves the all-prime character collapse immediately. The equality at each power of \(p\) is a character identity in the representation ring, with multiplicities nonnegative by complete reducibility. Neither unimodality of a Gaussian binomial nor a formula for its coefficients is needed.

In the contour argument keep the independent \(\zeta(s)\) outside any shifted integral for even \(k\). The integral without that factor is holomorphic locally near 1 after the shift. The elliptic kernel decays like an exponential times a strip-dependent polynomial, not necessarily a fixed linear polynomial on every right vertical. The hyperbolic argument can use the compact-strip bound
\(\zeta(\sigma+it)\ll (1+|t|)^{\max(0,1-\sigma)+\eta}\)
for \(\sigma>0\) away from the pole, with \(\eta>0\) small. On the left, (19) proves that all apparent completed-zeta poles of the elliptic residues away from 1 are removable. In fact the zero frequency is holomorphic off 1 on the whole plane.

## 2. Two ways of closing the sign issue

Write \(\alpha=h-1/2\). The factor denoted \(U\) in the trace-pole manuscript is exactly
\[
 U(w)=\frac{\Gamma(3/2+w)}{\Gamma(3/2-w)}
       \frac{\xi(4w)}{\xi(-2w)}.
\]
In particular \(|U(it)|=|\xi(4it)/\xi(2it)|\). Put
\[
 L=\frac{\xi'}{\xi}(1)=1+\gamma_{\rm E}/2-\tfrac12\log(4\pi),
 \qquad .023<L<1/43 .
\]
In sums over \(\rho=b+ig\) take **only** \(g>0\), with multiplicity, and put \(D=b^2+g^2\). Hadamard's product and the functional equation give \(L=\sum 2b/D\). In particular \(g^2>42\) for every zero. Indeed averaging the summand with the one for \(1-b+ig\) gives at least \(1/(1+g^2)\), including the fixed cases. The same pairing gives \(\sum1/D\ge L\) by comparing \(1/D\) for \(b\) and \(1-b\).

For \(z=v^2/D\), \(a=1-2b^2/D\), the contribution of the conjugate pair to \(|\xi(iv)/\xi(0)|^2\) is
\[
 1-2az+z^2.
\]
The logarithmic derivative in \(z\) is at most \(-9/5\) for \(a\ge20/21,\ 0\le z\le6/7\). Multiply by the positive denominator and check the endpoints of the resulting convex quadratic at the smallest \(a\). Hence, for \(0<t\le3/2\),
\[
 \log |U(it)|^2\le -(108/5)L t^2,\qquad
 (\log U)''(0)=24\sum a/D>1/2.
 \tag{21}
\]
For the second inequality use \(24(20/21)(.023)>1/2\). Thus \(R(t)=|U(it)|\sqrt{1+t^2/\alpha^2}<1\) on this interval.

### Short route if only the theorem is wanted

Let \(C(t)=\alpha|\zeta(1+2it)|^2/(\alpha^2+t^2)\). For \(k=2\) the even integrand after taking the outside residue is bounded by \(C(t)(R(t)-1)\), hence by \(C(t)(R(t)^2-1)/2\). By the completed functional equation,
\[
 C(t)R(t)^2=C(2t)
  \frac{4(1+16t^2)}{1+4t^2}
  \frac{\cosh(\pi t)}{\cosh(2\pi t)}
  (1+4t^2/\alpha^2).
\]
After the change \(u=2t\) on \(t\ge3/2\) its integral is at most
\(80e^{-9/2}\int_3^\infty C(u)\,du\). Indeed \(16 e^{-3t}(1+16t^2/9)\) is decreasing there. Since \(80e^{-9/2}<1\), the tail integral of the even integrand is strictly negative. Near zero use the first part of (21). This route requires no pointwise estimate for \(t>3/2\).

### Pointwise version

One can also prove the full strict inequality \(R(t)<1\) for all \(t>0\). This statement is about an upper envelope, with no monotonicity hypothesis on \(R\).

First a useful elementary lower bound on the zero ordinates follows by comparing \(\xi(2)\) with its tangent in the variable \(s(s-1)\). Put \(z_\rho=2/(\rho(1-\rho))\). Pairing the centered Hadamard product under \(s\leftrightarrow1-s\) gives
\[
 \frac{\xi(s)}{\xi(1)}
  =\prod_{g>0}\left(1+\frac{s(s-1)}{\rho(1-\rho)}\right).
\]
Indeed the completed function is even about \(1/2\), of order one, so the product pairing opposite zeros about that center has only a constant prefactor. Consequently
\[
 \sum_{g>0}(\Re z_\rho-\log|1+z_\rho|)
     =2L-\log(\pi/3)<.000075 .
\]
The numerical upper bound follows already from
\(.57721566<\gamma_{\rm E}<.57721567\) and \(3.14159265<\pi<3.14159266\), or by Euler–Maclaurin for the harmonic sum at 100 and the alternating arctangent expansion. Since \(g^2>42\), \(|\arg z_\rho|\le\arctan(1/\sqrt{42})\), \(|z_\rho|<2/42\). Integration of \(v\Re(z_\rho^2/(1+vz_\rho))\) for \(0\le v\le1\) bounds each summand below by
\[
 \frac{41}{43}\frac{21}{22}\frac{|z_\rho|^2}{2}
 >\frac{1.8}{(1+g^2)^2}.
\]
Thus \(g^2>153\). We can repeat the argument of (21) up to \(t=3\), since \(a\ge76/77,\ z\le16/17\) also satisfy the same endpoint check.

For the rest use Trudgian, *A new upper bound for* \(|\zeta(1+it)|\), Bull. Aust. Math. Soc. 89 (2014), \( |\zeta(1+iv)|\le(3/4)\log v\) for \(v\ge3\), and Leong, arXiv:2405.04869v5, (49) and Corollary 4, giving
\(|1/\zeta(1+iv)|\le B\log v\) with \(B=2.1\) on \(2\le v\le500\) and \(B=30\) for \(v\ge2\). From the same completed functional equation as above,
\[
 R(t)\le 3\sqrt2 B\log(2t)\log(4t)
          \sqrt{1+4t^2/9}\ e^{-\pi t/2}.
\]
For fixed \(B\) the upper bound decreases for \(t\ge3\), since the positive terms of its logarithmic derivative are bounded by \(3/t\). At 3 with \(B=2.1\) the bound is less than .82. At 6 with \(B=30\) it is less than .35. Use the first on \([3,6]\), then the second. This completes the global pointwise proof.

## 3. Orders and constant splits

On the imaginary axis the product \(Z(s,w)\) of (17) is even in \(w\). Write
\[
 D(w)=E_h(w)+H_h(w),\qquad
 D_e(w)=\tfrac12(D(w)+D(-w)).
\]
The separate order-\(k\) assertions follow from (20) with \(j=0\) and the values \(1/\alpha,-1/\alpha\). Here and in the following use (17) near 1 for meromorphic continuation. The identity term is regular there, as explained after (20). We have \(D_e(0)=0\) and
\[
 d=(\log E_h)'(0)
   =-6L-1/\alpha-2\sum_{j=0}^{h-3}(3/2+j)^{-1}<0,
 \quad
 2\alpha [w^2]D_e=d^2+(\log U)''(0)-\alpha^{-2}>0 .
 \tag{22}
\]
This proves the claim for \(k\ge3\) by (20) with \(j=1\). For \(k=2\) divide by \(\zeta(s)\) and let \(s\downarrow1\) on the original contour. Near zero \(O(t^2)\) cancels the \(O(t^{-2})\) majorant. The tail is dominated by \(O(t^{-2}\log^2(2+|t|))\). Section 2 proves that the resulting integral is strictly negative. For \(k=1\) the only residue in (17) uses \(D(s-1)\) times \(\zeta(2s-1)\), regular by \(D(0)=0\). In particular the order for \(k=3\) is **one**.

For a constant split \(a=e^x\), (6) and Mellin inversion in \(y^2\) of \(h_a(y)\) give the transform
\(\Gamma(v)[e^{-2vx}+v e^{(2v+1)x}/(v+1/2)]\). At \(v=w-1/2\) this multiplies \(E_h(w)\) by
\[
 G_x(w)=\frac{w e^{(1-2w)x}+(w-1/2)e^{2wx}}{2w-1/2}.
 \tag{23}
\]
The apparent pole at \(1/4\) is removable. The values at 0 and \(1/2\) are both 1. The change in \(\alpha[w^2]D_e\) is
\[
 2x^2+4x(e^x+1)-8(e^x-1)+2d(x-e^x+1).
\]
Its derivative is \((1+e^x)(4x-(4+2d)\tanh(x/2))\), which has the sign of \(x\) by \(d<0\) and \(|\tanh(x/2)|\le |x|/2\). Thus (22) is strictly minimized at the unit split. This conclusion also implies that a convex mixture of constant splits never removes the leading residual pole for \(k\ge3\).

## 4. Local dependence of the split and control of all residues

Put \(\phi_h(u)=(-1)^h\cos((2h-1)u)/\pi\), and
\[
 J(w)=2(\sqrt\pi/2)^{1-2w}\Gamma(w-1/2)
 \frac{2w-1/2}{w}\frac{\zeta(4w)}{\zeta(1+2w)}.
\]
Then \(J(0)=-\pi\) and \(E_h(w)=J(w)\int\phi_h(u)\cos^{2w}u\,du\), by §3 of TraceProjectors.md, with \(u\in(-\pi/2,\pi/2)\). For the new split add to the old kernel
\[
  \int \phi_h(u)\,J(w)\cos^{2w}u\,
             (G_{x(u)}(w)-1)\,du .
 \tag{24}
\]
Indeed in the initial right half-plane this is the absolutely convergent Mellin formula. The extra kernel is holomorphic on the closed right half-plane, with the zero at \(1/2\) in the last factor cancelling the gamma pole and the pole at \(1/4\) already removed. It decays exponentially up to a polynomial on bounded vertical strips there. Thus the contour arguments remain valid. In particular there is no change at \(w=0\).

Fix a small \(d_0\in(0,1/4)\) in (17). For each \(u\) let \(r_k(u,x)\) be the residue at \(s=1\) calculated by (17) for the kernel \(J(w)\cos^{2w}u(G_x(w)-1)\), without \(\phi_h\). Then the vector of changes in the residues is
\[
 \left(\int\phi_h(u) r_k(u,x(u))\,du\right)_{h,\ 2\le k\le K}.
 \tag{25}
\]
The functions in this integral are real and continuous for \(u\) interior and \(x\) real, zero at \(x=0\). These statements and the interchange follow by (17) on compact subintervals, with \(x\) bounded, using the just established exponential decay.

Uniformly for \(u\) in any compact subinterval as \(x\to-\infty\),
\[
 r_k(u,x)=\frac{-\pi(2x)^{k-1}}{(k-1)!}
      \sum_{a\in W_k,\ a>0}\frac1{\prod_{b\ne a}(a-b)}
      +O(1+|x|^{k-2}).
 \tag{26}
\]
To prove this, on the shifted line the exponential factors in (23) decay in \(x\) and the subtraction leaves a bounded integral, even for the outside residue of \(\zeta(s)\). For a moving pole \(w=\epsilon/a\) there are \(k\) other zetas. Their leading Laurent term is \(\epsilon^{-k}\prod_{b\ne a}(1-b/a)^{-1}\). The Taylor coefficient of order \(k-1\) of the kernel supplies the top degree in \(x\) from \(e^{2wx}\), with the other exponential suppressed by \(e^x\). Multiplication by \(1/a\) from (17) gives (26). With \(j=\lfloor(k-1)/2\rfloor\), the sum equals
\[
 \frac1{2^k k!}\sum_{i=0}^{j}(-1)^i\binom{k}{i}
  =\frac{(-1)^j}{2^k k!}\binom{k-1}{j}\ne0.
\]
It is important here that the even-power residue includes the integral on the shifted line. Boundedness of that term, rather than its vanishing, is enough.

### From unbounded scalar ranges to one smooth positive split

Let \(\mathcal S\subset\mathbb R^b\) be the vectors (25) obtained with \(x\) smooth, even, nonpositive and compactly supported in the open interval. Here \(b\) is the number of conditions, and a nonempty set of distinct weights is understood. Every nonzero linear functional is unbounded **above** on \(\mathcal S\). Indeed take the largest degree \(k\) having a nonzero vector of coefficients \(c_h\). Then \(\sum c_h\phi_h(u)\) is nonzero and changes sign on \((0,\pi/2)\), by linear independence and orthogonality to the strictly positive \(\cos u\) there. Take \(x=-T\psi\) with \(\psi\) a smooth even nonnegative bump supported where this highest term has the desired sign. Integrating (26) proves the assertion as \(T\to\infty\). The remainder bound also holds through \(x=0\) on the compact support by continuity.

It follows by finite-dimensional separation that the closed convex hull of \(\mathcal S\) is all of \(\mathbb R^b\). We give the extra step needed to obtain **exact** attainment by a single split. Given a target \(z\), choose \(b+1\) finite convex combinations from \(\mathcal S\) forming a simplex containing \(z\) in its interior, by approximation to a larger simplex. Express each point \(y\) of this simplex by its barycentric coordinates and hence as a convex combination, with continuous coefficients \(\lambda_i(y)\), of a fixed finite list of values arising from functions \(x_i\).

For any tolerance we can approximate those combinations, uniformly in \(y\), by a continuous map \(y\mapsto F(y)\in\mathcal S\). Here are details to avoid assuming convexity of the smooth range. Work on the positive half-interval and reflect. The supports lie in a common compact subinterval away from \(\pi/2\). Omit a sufficiently short neighborhood of zero, with uniformly small loss. Partition the remaining compact interval into small cells. In each cell allocate consecutive subintervals of lengths \(\lambda_i(y)\) times the cell length and use \(x_i(u)\) on the corresponding subinterval. Uniform continuity of the finitely many integrands before this operation bounds the difference from the convex combination by the interval length times twice their common modulus of continuity on a cell. Smooth the assignment by multiplying each \(x_i\) on a subinterval \([l,r]\) by
\(\eta((u-l)/\delta)\eta((r-u)/\delta)\), with \(\eta\) smooth, 0 on \((-\infty,0]\), 1 on \([1,\infty)\), and \(0\le\eta\le1\). Sum these functions. The supports of their nonzero values do not overlap. This preserves the sign and smoothness, depends continuously on the endpoints even for vanishing lengths, and costs at most a fixed bound times \(2\delta\) times the number of subintervals. Take \(\delta\) sufficiently small after the partition. Formula (25) now gives the stated continuous approximation.

Choose the tolerance less than the distance of \(z\) from the boundary. Then \(y\mapsto z+y-F(y)\) is a continuous self-map of the simplex. Its Brouwer fixed point gives \(F(y)=z\). In particular the change in every residue can be the negative of its initial value.

### Why vanishing residues suffice

At the new split let \(D_e\) be the even kernel including \(H_h\). Its constant coefficient is always zero. If \([w^{2j}]D_e\ne0\) is its first nonzero coefficient, then (20) for \(k=2j+1\) gives a **nonzero simple residue**. Consequently if the residues are zero for \(2\le k\le K\), all even coefficients with \(2j<K\) vanish. For odd \(k\le K\) the original contour is then bounded as \(s\downarrow1\), since near zero \(D_e(it)=O(t^{k+1})\). For even \(k\le K\) it is bounded after dividing by \(\zeta(s)\), since \(D_e(it)=O(t^k)\). Meromorphicity and the prescribed zero residue remove this last possible simple pole. The same boundedness covers \(k=1\). This proves the simultaneous regularity statement.

If a single split regularized unbounded powers for one weight, (20) would force every even Taylor coefficient to vanish. Analytic continuation along the imaginary axis would equate an exponentially decaying function to \(-H_h\), which is impossible. For a fixed split and unbounded \(h\), the coefficient of order two of (24) is \(O_N(h^{-N})\) for each \(N\) by repeated integration by parts against \(\cos((2h-1)u)\). Indeed its other factors after differentiation at 0 form a smooth compactly supported function independent of \(h\). The unmodified coefficient in (22) is \(\sim 2\log^2(h)/h\). This proves the second obstruction for \(k\ge3\). It also shows why local control for a finite list does not give uniform control for all discrete series.

The two mechanisms in this note and TraceProjectors.md are independent. Varying the theta split preserves every original Hecke trace in all weights. The spectral projector method keeps the theta split fixed and preserves an individual eigenform even under arbitrary cuspidal twists in the chosen range. Neither result estimates a new Maass symmetric-power lift.
