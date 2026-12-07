# Deadline survival in symmetric rendezvous on the complete graph

Two players start in distinct rooms of an unlabelled complete graph. They use the same policy with independent private randomness, have perfect recall and can move to any room or stay. Let \(T\) be the first positive meeting time and \(V_n=\inf\mathbb E T\) for \(n\) rooms. We prove
\[
                 \liminf_{n\to\infty} V_n/n > 0.733664 .
\]
The improvement over Hsuan and Tu's \(0.7153321878\ldots\) lower bound is greater than \(0.018332\) in the leading coefficient. We also improve the universal failure-probability bound at \((4-\delta)n\) steps from order \(\delta^4\) to order \(\delta^{5/2}\). The latter exponent is exact for the rare-label mask relaxation of Dani, Hayes, Moore and Russell (DHMR). [Hsuan–Tu, lower manuscript, §§5–10](https://doi.org/10.5281/zenodo.21922495) · [DHMR, Lemma 2 and Theorem 2](https://arxiv.org/abs/1609.01582)

## Reusable core & next barrier

Group independent schedules by their total time visiting rare labels. Within a group, the variance of this time controls the mismatch between the two directed set differences. The mean controls their symmetric difference through a concave quadratic with a unique maximum at half the horizon. Only a window of width \(O(\sqrt\delta)\) about that maximum can contribute at near-critical cost. For expected time, an exponential change of measure retains the contribution of simultaneous wandering, and localization of the existing cofactor argument makes the later survival probabilities additive.

The upper construction for the mask relaxation specifies times of wandering. A strategy must also assign room labels consistently across all possible opponents. Determining the true near-critical failure exponent, the exact expected-time coefficient and the value on four rooms remains open.

## The mask functional

For fixed \(t>0\) measure time in units of \(n\) slots. For measurable \(A,B\subset[0,t]\), write
\[
 X=|A|,\quad Y=|B|,\quad b=|A\setminus B|,\quad c=|B\setminus A|,
 \quad d=|A\cap B|,\qquad K(A,B)=(1-b)_+(1-c)_+e^{-d}.
\]
Define \(F(t)\) as the infimum of \(\mathbb E K(A,B)\) over iid draws from a finitely supported probability law on measurable masks. Finite support suffices for every finite game and for the upper construction below. All lower estimates also hold for random masks with jointly measurable indicators.

Fix the independent private seeds and run each policy down the history in which the players have yet to meet. This produces two iid words in private room labels before the relative permutation is sampled. For each word of length \(\lfloor tn\rfloor\), mark the slots in which the current label occurs at most \(n^{2/3}\) times in that word. Represent marked slots by intervals of length \(1/n\), leaving the final fractional slot empty. DHMR's word-uniform permanent bound gives the failure probability, for an unconditioned uniform relative permutation, at least \(K(A,B)-o_t(1)\). Conditioning on the two home labels being distinct changes any event probability by at most \(1/n\). Thus for every fixed \(t\),
\[
 \liminf_{n\to\infty}\inf_{\rm policies}\Pr(T>\lfloor tn\rfloor)\ \ge F(t). \tag{1}
\]
The words and their common law may change with \(t\) and \(n\). [DHMR, Definition 4 and Lemma 2, the displayed \(a,b,c,d\) estimate](https://arxiv.org/abs/1609.01582)

## The near-critical exponent

**Theorem 1.** For \(0<\delta\le1\),
\[
 \frac{\delta^{5/2}}{64e^4(1+\pi/2)}
 \ \le\ F(4-\delta)\ \le\ \tfrac12\delta^{5/2}.
\]
In particular (1) gives the lower bound for actual rendezvous, with \(n\to\infty\) first at each fixed \(\delta\).

**Lower bound.** Put \(t=4-\delta,\ h=(b+c)/2,\ q=|X-Y|/2=|b-c|/2\).
The positive-part product is at least \((1-h)_+^2-q^2\). For \(h\le1\) this follows by clipping the difference of squares, and for \(h>1\) the right side is nonpositive. Since \(d\le t\), we have \(K\ge e^{-t}((1-h)_+^2-q^2)\), including when the latter expression is negative.

Split each half of the mass interval \([0,t]\) outwards from \(t/2\) into bins of width \(w=\delta/2\), clipping the last and assigning each endpoint once. Condition on both masses belonging to the same bin of positive one-player probability. Independence persists. Let \(m=\mathbb E X\) in the bin and \(s(z)=\Pr(z\in A)\). Then
\[
 \mathbb E h=\int_0^t s(z)(1-s(z))\,dz\le m(1-m/t),\qquad
 \mathbb E q^2=\tfrac12\operatorname{Var}X\le w^2/8. \tag{2}
\]
The first inequality is Cauchy–Schwarz. The second follows from the range of \(X\). In bin \(j\), indexed from zero on either side,
\[
 1-m(1-m/t)=\delta/4+(m-t/2)^2/t\ge g_j=\delta/4+j^2\delta^2/16 .
\]
Jensen's inequality for the convex decreasing function \((1-h)_+^2\) gives conditional cost at least \(e^{-4}g_j^2/2\), since \(w^2/8\le g_j^2/2\). If the bin probabilities are \(p_i\) and their cost floors \(s_i>0\), then \(\mathbb E K\ge\sum_i p_i^2s_i\ge1/\sum_i s_i^{-1}\). Summing over both sides gives
\[
 \frac1{\mathbb E K}\le64e^4\delta^{-2}\sum_{j\ge0}(1+j^2\delta/4)^{-2}
 \le64e^4\delta^{-2}\bigl(1+\pi/(2\sqrt\delta)\bigr).
\]
The sum is bounded by its first term plus the integral on the positive half-line. This proves the lower bound.

**Upper bound for the relaxation.** Set \(k=\lfloor1/(2\sqrt\delta)\rfloor+1\).
Take Bernoulli parameters \(p_i=1/2+a_i\) for \(a_i=(i-(k-1)/2)\delta\), \(0\le i<k\). They satisfy \(|a_i|\le\sqrt\delta/4\). Introduce \(M\) independent Bernoulli coordinates at each level \(i\), of mean \(p_i\) under normalized length on \([0,t]\). Realize this finite product by cutting the interval into pieces of lengths equal to \(t\) times the joint atom probabilities. Each coordinate defines a deterministic mask. Sample uniformly from the \(kM\) coordinates for each player.

For different levels \(i>j\), independence in the time coordinate gives
\[
 |A_i\setminus A_j|=t p_i(1-p_j)
 \ge 1-\delta/4+t\delta/2-t\delta/16\ge1 .
\]
Hence their contribution is zero. Distinct coordinates at the same level have \(b=c=t(1/4-a_i^2)\ge1-\delta/2\), giving \(K\le\delta^2/4\). Identical choices cost at most one. Thus \(F(t)\le 1/(kM)+\delta^2/(4k)\). Let \(M\to\infty\) and use \(1/k\le2\sqrt\delta\). This proves sharpness for the relaxation. DHMR's Theorem 2 gave \(e^{-4+\delta/2}\delta^4/4096\) for actual failure; their rendezvous codes attain vanishing failure at the endpoint \(t=4\). [DHMR](https://arxiv.org/abs/1609.01582)

## A computable survival bound away from the endpoint

For \(0<t<4\), partition \([0,t]\) into mass bins. For a bin with closure \([l,u]\), \(l<u\), write
\[
 B(m)=(u-m)(m-l),\quad v(m)=m(1-m/t),\quad
 H(m)=\frac{u-m}{u-l}e^{l/2}+\frac{m-l}{u-l}e^{u/2}.
\]
Let \(G_0(h)=(1-h)_+^2\), and define
\[
 G_1(h)=
 \begin{cases}
 1-5h/4 & 0\le h\le1/2,\\
 (1+h)(1-h)^2 & 1/2\le h\le1,\\
 0 & h\ge1 .
 \end{cases}
\]
Both are convex and decreasing on \([0,\infty)\). For \(G_1\), the derivatives agree at \(1/2\) and at \(1\), and the cubic has second derivative \(6h-2\) on its active interval.

**Lemma 2.** A valid bin coefficient is
\[
 s(l,u)=\inf_{l\le m\le u}
 \frac{\max\{0,\ G_0(v(m))-B(m)/2,\ G_1(v(m))-B(m)\}}{H(m)^2}. \tag{3}
\]
For any partition with positive coefficients, \(F(t)\ge(\sum_i1/s_i)^{-1}\). Smaller positive certified coefficients also suffice.

*Proof.* Write \(\mu\) for the one-player conditional law in a bin of mass \(p>0\), and let \(d\nu=e^{-X/2}\,d\mu/Z\), \(Z=\mathbb E_\mu e^{-X/2}=1/\mathbb E_\nu e^{X/2}\). Using \(d=(X+Y)/2-h\), the bin contributes precisely
\[
 p^2 Z^2 \mathbb E_{\nu\otimes\nu}
 [e^h(1-h-q)_+(1-h+q)_+].
\]
For \(h\le1\), the integrand dominates \(G_0(h)-q^2\) and \(G_1(h)-2q^2\). For the latter, use \(e^h\ge1+h\), \(1+h\le2\), and
\((1+h)(1-h)^2-(1-5h/4)=h(h-1/2)^2\). For \(h>1\) both minorants are nonpositive. Apply (2) to the tilted law, now with \(m=\mathbb E_\nu X\), and use \(\operatorname{Var}_\nu X\le B(m)\) from \(\mathbb E_\nu[(u-X)(X-l)]\ge0\). Jensen bounds each minorant from below. Convexity of the exponential gives \(\mathbb E_\nu e^{X/2}\le H(m)\). Taking the positive part before dividing yields (3). Empty bins contribute zero; dropping cross-bin contributions and using weighted Cauchy–Schwarz proves the claim. ∎

## Localizing the existing expected-time lower bound

Write
\[
 D(x)=1-\frac{x^2}{e^{-x}+2x-1},\quad
 D(0)=1,\quad I_0=\int_0^1 D(x)\,dx,\quad L=\frac{11254877}{10^8}.
\]
**Lemma 3.** For \(1\le a\le2\), uniformly along sequences of admissible strategies,
\[
 \liminf_{n\to\infty} n^{-1}\mathbb E\min(T,\lfloor an\rfloor)
 \ge I_0+L-(2-a)^2/2 . \tag{4}
\]

*Proof.* We localize the finite lower estimate in Hsuan–Tu's proof. For a pair of seeds, let \(p=\Pr(T>n\mid\mathrm{seeds})\). Each cell of the permutation board has an exposed mass, the original probability that the permutation hits that cell and survives the prefix. Their §6 uses an atomic cutoff \(\eta\): there are \(J\le\eta^{-2}\) cells in the exceptional block. Each has mass at most \(1/(n-1)\), and every cell outside the block has mass at most \(p/D_n\) when \(D_n>0\). Here \(D_n=n(h_0-2\eta)-J-2\) with \(0\le h_0\le1\). By the union bound, \(k\) future tests can remove at most the sum of the \(k\) largest masses. For \(p,D_n>0\) the surviving probability at \(n+k\) is consequently at least
\[
 f(k)=\bigl(p-J/(n-1)-kp/D_n\bigr)_+ .
\]
Set \(f=0\) when \(p=0\) or \(D_n\le0\). This recovers the precise finite certificate used in §6, since \(\sum_{k\ge0} f(k)\ge\int_0^\infty f(x)dx=D_n(p-J/(n-1))_+^2/(2p)\) in the positive case. Moreover \(D_n\le n,\ p\le1\) imply \(f(k)\le (1-k/n)_+\). The entire lower certificate therefore fits before \(2n\). For \(a<2\) and \(k\ge\lfloor an\rfloor-n\), the discarded part of this *minorant* sums to at most \(n(2-a)^2/2+O(1)\), by summing the arithmetic progression. This bounds the loss in the proof even when the actual continuation has a much longer tail.

Hsuan–Tu §§4, 6, 9–10 combine the normalized first-\(n\)-slot survival sum with this seedwise finite certificate, on the same prefix mask law, to obtain \(I_0+L\) in the lower limit (their uniform estimates first take \(n\to\infty\), then remove the atomic and capacity cutoffs). Our sole subtraction is uniform in both seeds and cutoffs. The identity \(\mathbb E\min(T,H)=\sum_{k=0}^{H-1}\Pr(T>k)\) gives (4). This step uses their finite certificate and assembly, as the statement of their expected-time theorem alone would give no truncated bound. [Hsuan–Tu, lower manuscript and source archive](https://doi.org/10.5281/zenodo.21922495) ∎

## Expected meeting time

**Theorem 4.** In the distinct-start model,
\[
 \liminf_{n\to\infty} V_n/n > I_0+L+0.018332 > 0.733664 .
\]

*Proof.* Take \(a=63/32\). Apply (4), then add survival beyond \(\lfloor an\rfloor\) out to \(\lfloor15n/4\rfloor\). Divide \([a,15/4]\) into intervals of width \(1/128\). At each right endpoint \(t_j=j/128\), \(253\le j\le480\), use a lower bound \(S_j\) from (1) and (3). Survival decreases in time, so for each block the normalized sum has lower limit at least \(S_j/128\). There are finitely many endpoints and (1) is uniform over strategies. Floors cost \(o(1)\) in the normalized sum. Equivalently, one may apply the bounds to policies within one slot of the infimum for each \(n\).

Here is the exact finite arithmetic used in this proof. The interior bin endpoints are integer multiples of \(t_j/48\) specified by row \(\lfloor8t_j+1/2\rfloor-16\) (zero-based) of `PARTITIONS` in [verify.py](verify.py). Split each candidate mean interval \([l,u]\) into 24 equal cells. On a cell \([x,y]\), maximize \(v\) at the closest point to \(t_j/2\), maximize \(B\) at the closest point to \((l+u)/2\), and bound \(H\) above by its value at \(y\). At each endpoint exponent \(z\), enclose \(e^z\) above by its Taylor sum to degree 16 plus the degree-17 term divided by \(1-z/18\), rounding up to a multiple of \(10^{-9}\). Take the minimum of these coefficient floors, round down to a multiple of \(10^{-9}\), and form the reciprocal sum of Lemma 2, rounded down again; a zero bin floor gives \(S_j=0\). Rational arithmetic gives
\[
 \frac1{128}\sum_{j=253}^{480} S_j\ \ge\ \frac{1882029}{10^8},\qquad
 \frac1{128}\sum_j S_j-\frac1{2048}\ \ge\ \frac{18332009}{10^9}.
\]
The loss \(1/2048\) is exactly \((2-a)^2/2\).

For a rational check of the absolute headline, put \(Q(x)=2-\int_0^1e^{-xv}\,dv\). Then \(D=1-x/Q,\ Q\ge1,\ |Q'|\le1/2,\ |Q''|\le1/3\), so \(\sup_{[0,1]}|D''|\le11/6\). At the midpoints of 2048 equal subintervals, the degree-11 alternating Taylor polynomial for \(e^{-x}\) gives a lower bound for \(Q=(e^{-x}-1+2x)/x\), and hence for \(D\). Subtract the composite midpoint error \(11/(144\cdot2048^2)\). The verifier obtains \(I_0\ge301391697/500000000\). Combining the unrounded rational lower sums gives at least \(366832087/500000000\). ∎

The exact arithmetic and negative controls run with `python3 -E -B -O verify.py` from this directory. [Primary sources and previous bounds](sources.md) · [Audit scope](audit.md)
