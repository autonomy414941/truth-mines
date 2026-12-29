# The signed replica estimate III. Quadratic propagation at any fixed Wilson coupling, including all intermediate integer volumes

Research checkpoint. **No weak-coupling hypotheses** here. The missing input is the starting box. We use the ordinary unprojected isotropic Wilson partition function on periodic integer rectangles. In particular the action admits the **same positive transfer description along all four axes**. This is an essential additional hypothesis when using a temporal trigger. Only a single time-direction positive transfer would be insufficient.

## 1. Result

Write \(Z(t,v)\) for time t and spatial sizes \(v=(v_1,v_2,v_3)\), with the same scalar normalization per unit four-volume, and define
\[
 D_L=F_2(b;L,L/2)=\log Z(L/2,L)-\tfrac12\log Z(L,L),
 \qquad e_0=.01981 .
\]
Repeated equal spatial sizes in Z are suppressed. At **any** fixed \(b\ge0\) we have, for all even \(L\ge28\),
\[
 \boxed{\qquad D_L\le e_0\quad\Longrightarrow\quad
                     D_{2L}\le26 D_L^2 .\qquad}                             \tag{1}
\]
Consequently under the same single-box hypothesis on L, on **every** spatial cube of integer side \(N\ge L\), the positive physical log transfer gap satisfies
\[
        \gamma(b,N)\ \ge\ \frac2L\log\frac1{26D_L}
                   \ >\ 1.32/L.                                               \tag{2}
\]
The right side is interpreted as infinite when \(D_L=0\). This passes to every thermodynamic vacuum limit of these periodic systems. In particular \(D_L\le f_2(.02)\) gives \(>1.34/L\). An excited sum of at most .02 at time L/2 gives the same conclusion, since its log with the vacuum term included is below the threshold.

This is a periodic quadratic propagation in place of (17) for a comparison with a full-time defect. It supplies the consequence of that repair directly, including at fixed coupling far from the weak regime. It does **not** assert the exact stronger inequality \(D_{2L}\le32 F_2(b;L,L)\). The latter denominator can be much smaller than \(D_L^2\) for a many-level spectrum. No observability hypothesis on one pair of flat boundary fields is used. These are the same replica tests as before.

## 2. Ingredients of the integer comparison

For clarity we give the proof of the needed case of the integer power recurrence. In any one axis \(Z=\sum\lambda_i^t\), with nonnegative eigenvalues counted with their multiplicities. For SU(2) Wilson the one-link convolution is positive by the exponential series in the defining character and tensor product decomposition. The temporal gauge average implements an orthogonal gauge projection commuting with the convolution. The spatial multipliers are the same on both sides. The continuous kernel on a compact configuration space is trace class by positivity and its top is simple by strict positivity. Thus \(q=(\log Z)/\mathrm{volume}\) is nonincreasing in each side by the power norm comparison. We use full rotational symmetry of coordinate permutations to apply a bound to **each** next axis.

At time t normalize \(\lambda_j^t\) to probabilities p and write \(A=-\tfrac12\log\sum p_j^2\). Put
\[
 f(x)=\log(1+x)-\tfrac12\log(1+x^2),\qquad
 x(A)=\frac{e^{2A}-1}{1+\sqrt{1-(e^{2A}-1)^2}}
\]
for \(0\le A<(\log 2)/2\), so \(f(x(A))=A\). The binary probability with odds x has the same square sum. For \(1\le r\le2\), \(\sum p_i^r\) is at most its binary value, and for \(r\ge2\) at least that value. Indeed a finite probability list with square sum greater than 1/2 has one largest atom greater than 1/2. On a triple \(a>b\ge c>0\) with a this atom, keep the sum and square sum fixed and move until c is zero, with tangent \((c-b,a-c,b-a)\). The largest atom stays above 1/2, b increases, and the derivative of the power sum is nonnegative for \(1<r<2\) by concavity of \(u^{r-1}\) at b, nonpositive for \(r>2\). The motion reaches c zero since the largest atom is at least the fixed square sum. Iterate and take normalized finite-list limits. Also the actual excess \(\sum_{j>0}(\lambda_j/\lambda_0)^t\) is at most x, since \(\sum p_j^2\le p_0^2+(1-p_0)^2\) and \(p_0>1/2\).

For \(1<y\le2\) with \(L,yL\) even, initialize \(b_0=0\) (the b's with indices here denote scaled density losses), and for \(i=0,1,2,3\) set
\[
 a_i=y^i(A+b_i/2),\quad z_i=x(a_i),\quad
 g_y(z)=\log(1+z^2)-y^{-1}\log(1+z^{2y}),
 \qquad b_{i+1}=b_i+y^{-i}g_y(z_i).
\]
Take \(A\ge D_L\) and require \(a_i<(\log2)/2\). With i axes lengthened from L to yL the loss from the original density times \(L^4\) is at most \(b_i\). Indeed, on the next axis the defect from \(L/2\) to L is bounded by \(a_i\), by the previous density lower bound at L and coordinate monotonicity at \(L/2\). The relative change from L to yL is bounded using the binary power at \(2y\), giving precisely the asserted increment. These bounds are increasing in the binary odds. Comparing \(yL/2\) on the original spatial cube via the power y and using the density loss bound at i=4 gives
\[
 D_{yL}\le J(A,y)
 =y^3\big[\log(1+x(A)^y)-(y/2)\log(1+x(A)^2)\big]+y^4 b_4/2 .                   \tag{3}
\]
Use coordinate monotonicity on the shorter numerator as before. All axis changes are on actual integer tori.

## 3. Keeping the full power of a small defect

A single application at y=2 is expensive. Several applications must retain an exponent whose **product is exactly two**, including at integer sizes. For \(1.10\le y\le1.29\) and \(z_i\le.06\) at A,
\[
                  J(s A,y)\le s^y J(A,y)\qquad(0\le s\le1).                    \tag{4}
\]
To see this, combine the zeroth density increment with the first term of (3). We get
\[
             J(A,y)=y^3 f(x(A)^y)+\tfrac12 y^4\sum_{i=1}^3 y^{-i}g_y(z_i).
\]
The logarithmic slope \(e(x)=x f'(x)/f(x)\) decreases on \(0<x<1\). Indeed \(f'(x)=(1-x)/((1+x)(1+x^2))\) has decreasing logarithmic slope, so \(1/e(x)=\int_0^1 f'(tx)/f'(x)\,dt\) increases. Consequently \(f(x^y)/f(x)^y\) increases. In addition x as an inverse function is convex and vanishes at zero.

For \(0<z\le.06\), \(g_y(z)/z^y\) is increasing. Writing \(v=z^2\), use
\[
 z g'_y(z)-y g_y(z)
 \ \ge\ v\left[\frac2{1+v}-y-\frac{v^{y-1}}{1+v^y}\right]\ >\ 0
\]
by \(\log(1+w)\ge w/(1+w)\) and \(2/(1+.06^2)>1.29+.06^{.20}\). Thus each \(b_i(sA)\le s^y b_i(A)\) inductively, since \(z_i(sA)\le s z_i(A)\). This proves (4).

Take \(n=L/2\) and intermediate half-sides the nearest integers to \(2^{j/4}n\) for \(j=1,2,3,4\). The certificate below proves the hypotheses of (4) at each successive majorant starting at \(e_0\), and that the final majorant is less than \(26 e_0^2\). It checks each \(14\le n\le2000\). Afterwards each ratio differs from \(2^{1/4}\) by less than .00059. On that interval use its lower endpoint in the decreasing first bracket of (3), the upper endpoint for its positive prefactors, the upper endpoint for the \(a_i\) and y in \(g_y\), and the lower endpoint for y in \(y^{-i}\). Here \(g_y(z)\) increases in y and z. The first bracket decreases in y and is nonnegative up to 2. These evaluations bound every possible rounded path. Applying (4) at each of the four actual ratios, the product of those ratios is two. This proves (1). A rounded upper bound on the product instead would not justify the same exponent without checking its direction.

## 4. No restriction to the dyadic thermodynamic sequence

Put \(R=2^j L,\ A=D_R,\ \rho=26 D_L<1\). We have \(26A\le\rho^{2^j}\). At y=2 use just the density bounds of §2 with \(g_2(z)\le z^2\). The resulting \(b_4\) is at most \(23 A^2\) on \([0,e_0]\). Convexity of the odds shows it suffices to test the endpoint, as in the code. For **any** three integer spatial sides v in \([R,2R]\), coordinate monotonicity now gives
\[
\begin{split}
 \log Z(R/2,v)-\tfrac12\log Z(R,v)
 &\le \tfrac R2\,|v|\,[q(R/2,R,R,R)-q(2R,2R,2R,2R)]\\
 &\le 8(A+23A^2/2)\le10 A<.2 .
\end{split}
\]
Here \(|v|\) denotes the product of the three lengths. By convexity \(x(d)\le1.5 d\) for \(0\le d\le.2\). It follows that
\[
 \sum_{i>0}(\lambda_i(v)/\lambda_0(v))^{R/2}
        \le15A\le\rho^{2^j}.
\]
Keeping one state proves (2) with **no loss of two in the exponent**. More generally for every integer time \(t\ge R/2\) the whole sum at t is at most \(\rho^{2t/L}\) by the power inequality. The zero case follows by continuity of the estimates.

In the spatially periodic ground state, centered local transfer matrix elements at time t are bounded by the product of the two vacuum norms times \(\rho^{2t/L}\). The same estimate holds for separated time slabs with t the empty interval and the corresponding reflected norms. These pass to vacuum limits on bounded local tests. In the reflection-positive reconstruction the centered slab vectors are dense in the complement of the vacuum by definition. The positive spectral measures of those vectors are therefore supported in \([0,\rho^{2/L}]\) for the normalized time shift, giving the stated infinite-volume gap. Equivalently one may take periodic long time before the thermodynamic limit. For a simultaneous limit on comparable tori with at least R empty steps the bound on the whole sum controls the two surrounding half-heats.

The result concerns the transfer from the original local action, not a measure reconstructed from fitted spectral data.

## 5. Certificate

Run `python3 reps3.py` with python-flint and assertions enabled. This is a paper proof with interval checks. It leaves the original small-defect input open.
