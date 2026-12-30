# The signed replica estimate XXXII. Electric energies from a closed pair of lines and no periodic entry up to a constant times b log b

In the original isotropic Wilson model take \(d=4\) SU(2) with \(b\operatorname{Re}U_p\) in the exponent and Re equal to half trace, or the controls 4D U(1) and 5D SU(2). On the spatial torus of **any even** side \(N\ge4\), normalize the positive transfer to vacuum eigenvalue one. Let \(\lambda_i\) be its largest eigenvalue in the sector odd only along spatial axis i, or of charge one there for U(1). Write
\[
 S=2^{38},\qquad r=\min(N/2,\lfloor b/S\rfloor).
\]
For \(b\ge2S\) we get
\[
 \boxed{1-\lambda_i\le
          \frac{8N}{b\,r^{d-2}}\exp((4+S)N/b).}                              \tag{1}
\]
The constants deliberately favor simplicity. In particular uniformly on \(4\le N\le 2^{-40}b\log b\), as \(b\to\infty\), the ordinary periodic defect satisfies
\[
 \boxed{D_N=\log Z_b(N/2,N,\ldots,N)-\tfrac12\log Z_b(N,\ldots,N)
                         \ge \tfrac12\log d-o(1).}                            \tag{2}
\]
In the U(1) control one can use \(2d-1\) in place of d. On the smaller range \(N\le 2^{-56}b\) we get the stronger SU(2) floor \(\frac{d-1}2\log 2-o(1)\) and the U(1) floor \(\frac34\log b-O(1)\).

This improves the scale of XXIX. It rules out a purported periodic trigger \(D_N\le.01981\) on these ranges. It is a statement of **nonentry**. It does not prove entry at the physical two-loop size or decide the infinite-volume gap. In fact the gap used for (1) is an upper bound in finite spatial volume.

## 1. A transverse average with small variation

First work with finite time period at least N. The arguments of XXXI apply without any hypothesis on \(D_N\). For each i take the \(M=r^{d-2}\) distinct straight windings \(P_i(a)\) around i with transverse spatial coordinates \(a\in\{0,\ldots,r-1\}^{d-2}\) and starting i-coordinate zero. Define F to be the average of their real parts, or of the complex windings themselves for the circle. It belongs to the required sector. Its adjacent-time energy satisfies
\[
                \mathbf E|\Delta F|^2\le\frac{(1+4/b)^N-1}{M}.                \tag{3}
\]
Indeed the overlap H in XXXI (4) is N with probability \(1/M\) and zero otherwise. For the circle one may replace 4 by 2. These are polynomials with no choice of representatives for torus zero modes. The trace or the Abelian closed loop removes the endpoint connectors completely.

## 2. Retain the norm, including when the whole thin loop is rough

Use the i-axis as the transfer axis and take two of the specified origins a,c. Use T and K as in XXXI §2 on this slicing, carrying the real representation \(q\mapsto g_a q\bar g_c\). Let C be a coordinate-ordered path from a to c in the boundary plane and J multiplication by the unit transport along it. J maps the scalar space isometrically into the charged vector space. Set
\[
      z=\operatorname{Tr}T^N,\qquad
      u=\operatorname{Tr}(T^{N-r}J^*K^r J)/z .
\]
Thus u is the mean real part of the loop going r steps along i at a, following C on the other plane, returning along i at c and closing by the reverse of C. By the triangle inequality for the at most three coordinate rectangles spanning this loop and XXXI (1),
\[
                  1-u\le9\cdot 2^{33}r/b\le (S/2)r/b\le1/2 .                  \tag{4}
\]
To apply the rectangle estimate, all side lengths in this comparison are at most r. The same formula holds at coinciding origins, with u then equal to one.

Now **remove the connectors from the long loop** by taking the whole charged trace. The moment argument in XXXI (9) and \(JJ^*\le I\) give
\[
     \frac{\operatorname{Tr} K^N}{z}\ge
     \frac{\operatorname{Tr} J^*K^N J}{z}\ge u^{N/r}\ge e^{-S N/b}.            \tag{5}
\]
There is no requirement that r divide N. In SU(2) the real four-dimensional trace of \(q\mapsto P q\bar Q\) is \(4\operatorname{Re}P\,\operatorname{Re}Q\). This follows by summing over \(1,i,j,k\). In U(1) it is \(2\operatorname{Re}(P\bar Q)\). Multiplying the kernels around the full period identifies the left side of (5) with the expectation of exactly this trace for the two windings. Averaging over all pairs proves
\[
                          \mathbf E|F|^2\ge \tfrac14 e^{-S N/b}.              \tag{6}
\]
Summation over all pairs matters here. A restriction to the diagonal \(a=c\) would lose the averaging benefit in (3).

## 3. Vacuum and replica estimates

Send the time period to infinity, keeping the finite spatial volume, and write \(\mathbf E_0\) in this limit. The positive, compact transfer has simple invariant top state \(\Omega\) by strict positivity of the projected kernel. In its vacuum law,
\[
 \|\Omega F\|_2^2=\mathbf E_0|F|^2,\qquad
 \langle\Omega F,(1-T_{\rm time})\Omega F\rangle
                       =\tfrac12\mathbf E_0|\Delta F|^2 .
\]
Equations (3) and (6) pass to this limit. Rayleigh's inequality gives (1). For \(N\le2^{-40}b\log b\) use \(N/r\le2+(\log b)/2\), \(d\ge4\), and \((4+S)/2^{40}<1/2\). Thus \(N(1-\lambda_i)=O(b^{-1/2}(1+\log b)^2)\) and \(\lambda_i^{N/2}=1-o(1)\) uniformly. The time \(N/2\) trace is at least \(1+\sum_i\lambda_i^{N/2}\), including both signs for the circle by conjugation. The time N trace is no larger and the vacuum factors cancel, proving (2).

## 4. More sectors for \(N\le 2^{-56}b\)

Here \(r=N/2\). On a common time plane write \(F_i\) for the averaged observable of axis i and \(f_i\) for its single-origin version at the common basepoint. We claim
\[
                  \|F_i-f_i\|_{L^2(\mathbf P_0)}
                     \le 2^{19}\sqrt{N/b}.                                   \tag{7}
\]
For a single transverse shift compare the half windings as open unit transports. The mean real part for the whole comparison with the two return connectors is at least the square of the half comparison by XXXI (9) in direction i with \(h=N,l=N/2\). Its deficit is at most twice the half deficit. The half rectangle has longest side \(N/2\), so its squared chord is at most \(2^{34}N/(2b)\) in expectation by XXXI (1). Real part after conjugation is unchanged. This gives \(2^{17}\sqrt{N/b}\) per shift, hence (7) by the triangle inequality over at most three transverse coordinates and averaging. The full-length comparison here retains the connectors, unlike (5).

For SU(2), for any subset A of the axes the thin test satisfies
\(\|\prod_{i\in A} f_i\|_{L^2(\mathbf P_0)}\ge2^{-|A|}\) by the reflection through the common basepoint plane in XXVIII §4. Namely the two halves of a line, reflected and with the same orientations, are conditionally iid given the two end planes. The conditional mean of the adjoint character \(4 f_i^2-1\) is nonnegative. The other lines lie on an end plane. Iterate and take the time limit. All factors have modulus at most one. The error on replacing them by \(F_i\) has norm at most \(4\cdot2^{19}2^{-28}\le1/16\). Thus every sector has a trial of vacuum norm bounded away from zero, with adjacent-time energy \(O(1/(b N^{d-3}))\) by (3). All \(2^{d-1}\) sectors contribute \(1-o(1)\) or more to the time \(N/2\) trace, which gives the stated floor.

For U(1) let \(G_i\) be the metric projection of \(2F_i\) to the closed unit disk. By (7) the event that every \(G_i\) has unit modulus has vacuum probability at least \(1-4\cdot3\cdot2^{38}N/b>1/2\). Use \(\prod G_i^{k_i}\) with negative powers interpreted by conjugating the corresponding positive powers. These are exact charge vectors under the continuous spatial seam rotations. By the 2-Lipschitz map from F to G, the adjacent energy is \(O(K^2/(bN))\) uniformly for \(\max |k_i|\le K\), and the squared norm is at least \(1/2\). Taking \(K=\lfloor c\sqrt b\rfloor\) with c small, the top eigenvalue of each such sector raised to \(N/2\) is at least \(1/2\). This gives \(D_N\ge\tfrac12\log((2K+1)^3/2)\).

## 5. Checks

Run `python3 -E -B -O -W error electricmom.py` for 3,240 rational spectral examples of (5), including zero eigenvalues, plus trace and counting checks. The finite Wilson diagnostics in XXXI used the same averaged winding at \(r=N\), for which the overlap count (3) still holds. This longer averaging width is used in these diagnostics only. At \(N=8,b=16\) the outputs are as follows.

|system|mean squared one-step change, thin|averaged|upper bound (3) for the average|mean squared modulus of average|
|---|---:|---:|---:|---:|
|4D U(1)|.161107|.006191|.024465|.897757|
|5D SU(2)|.018875|.00006767|.0096884|.759465|
|4D SU(2)|.047124|.0012913|.077507|.595227|

These are descriptive finite runs with the controls run first. They do not provide the vacuum lower bound or test an asymptotic law at the very large sufficient thresholds. The proof above uses the unconditioned Wilson law at each finite volume and no simulations.
