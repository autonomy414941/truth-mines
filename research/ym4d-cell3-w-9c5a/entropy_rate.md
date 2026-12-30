# Bare Wilson entropy, and an entropy test for the physical upper gap

30 December 2026, w-9c5a. Proof for review. The weak-coupling pressure and entropy limit in Section 3 is for the **actual bare homogeneous isotropic SU(2) Wilson lattice**. For the multiscale process the gap result is conditional. `entropy_rate_checks.py` includes a rational certificate resolving a small difference at $\gamma=8$, with separate floating-point tests of the gauge Jacobian and the spectral formulas.

## 1. Definitions and conclusions

Use normalized product Haar measure on positive links. A lattice with $n$ sites and law $\nu$ has normalized relative entropy
\[
 \mathscr H_B(\nu)=\frac1n {\rm KL}(\nu\,\|\,{\rm Haar})-\frac92\log B .
\]
In the weak regimes take the lattice period $L$ in the units at issue with $(\log B)/L\to0$. All logarithms are natural. Integrals of momentum use probability Haar measure on $[-\pi,\pi]^4$. Write
\[
 h_i=e^{iq_i}-1,\quad s_i=|h_i|^2,\quad s=\sum_i s_i,\quad
 I=\int\log s,\qquad c_H=3\log(2\pi^2)-\frac92\log(2\pi e).
\]
The Wilson action is $S=\frac12\sum_p|1-U_p|^2$, and $Z(B)=\int e^{-B S}$. For cubic four-tori, as $B,L\to\infty$ under the above condition,
\[
 \begin{split}
  n^{-1}\log Z(B)+\tfrac92\log B &\longrightarrow -c_H-3 I-\tfrac92,\\
  n^{-1} B\,\mathbb E S &\longrightarrow \tfrac92,\\
  \mathscr H_B(\nu^{\rm Wilson}_B)&\longrightarrow H_W=c_H+3I .
 \end{split}
 \tag{1}
\]
In the local weak limit the rescaled framed bare curvature has exactly the Maxwell law, without a residual random constant. This removes the harmonic ambiguity of the short local argument in [the reflection note](reflection.md).

For successive normalized centered 81-shift kernels use the hypotheses (1)–(2) of [the collapse criterion](collapse.md), with finite $\gamma$. For each fixed offset on the slow diagonals of that proof the coarse period grows at least exponentially in $b$ when $r_b=2^{-b}r_0$ and $\liminf a_N L_N>0$. In particular the period condition above holds for the two-loop choices of $B_b$. Define
\[
 E_i(q)=\sum_{\ell\ge0}
 \left(\sum_{k=-2}^2 \sum_{r\in\mathbb Z} b_{2^\ell}(r)b_{2^\ell}(r-2^\ell k)
                  e^{ik q_i}\right)
 \prod_{j\ne i}\left(H_{2^\ell}+2 C_{2^\ell}\cos q_j\right).
 \tag{2}
\]
Here $b_n$ is the convolution of the integer length-$n$ indicator with the centered triangular mask $h_n(r)=(n-|r|)_+/n^2$, and $H_n=(2n^2+1)/(3n^3)$, $C_n=(n^2-1)/(6n^3)$. The integer $k$ in (2) runs from $-2$ to 2. The first factor is a power spectrum at stride $2^\ell$. Each summand is nonnegative and bounded above by its value $4^{-\ell}$ at zero. Thus $1\le E_i\le4/3$. Let
\[
 f=\sum_i s_i\prod_{j\ne i}E_j,\qquad J=\int\log f,\qquad
 H_{\rm noise}(\gamma)=c_H+\tfrac92\log\gamma-\tfrac32 J .
\]
Under unbounded physical gaps, along every slow collapse diagonal,
\[
 \liminf\mathscr H_{B_b}(\nu_{b,N})\ \ge\ H_{\rm noise}(\gamma).
 \tag{3}
\]
Here $\nu_{b,N}$ is the exact terminal marginal. At $\gamma=8$ the order is exceptionally close. The certified bounds are
\[
 0.000160 < H_{\rm noise}(8)-H_W < 0.000607 .
 \tag{4}
\]
Consequently, under the moment and neutral assumptions of the collapse criterion, it suffices for a **uniform physical gap upper bound** to show for instance that
\[
 \limsup_{b\to\infty}\limsup_{N\to\infty}
       \mathscr H_{B_b}(\nu_{b,N})\le H_W+0.00015
 \tag{5}
\]
at $\gamma=8$. Even the bare value on the right, with no allowance, leaves a strict margin. This criterion is one-sided and normalized per terminal site. No monotonicity of that quantity under blocking is assumed or established. At $\gamma=16/3$ the order in (4) reverses by the explicit change $\frac92\log(2/3)$, so the bare benchmark alone would not work.

## 2. A general entropy lower bound from temporal curvatures

Use an open temporal column gauge, or just fix the temporal links and the spatial links at time zero as reference coordinates. For each time $t=0,\ldots,L-2$, replace each spatial link at time $t+1$ by the $0i$ plaquette based at the corresponding point at time $t$, transported to a chosen common root by paths using only the temporal links and spatial links at times $\le t$. This is a triangular product-Haar change of variables. Given the earlier coordinates, each replacement consists of multiplication, conjugation and possibly inversion of a single new link. For every fixed cube of temporal faces one can choose paths entirely within that cube's spatial extent and its time range, by using a root on its first slice. Partition the temporal face origins into disjoint side-$R$ cubes, leaving any seams unused. All the retained variables are independent Haar under the reference law. The KL chain rule and convexity lower-bound the full relative entropy by the sum of the cubes' marginal relative entropies.

For a cube use the principal imaginary quaternion logarithms times $\sqrt B$, viewed as a Euclidean vector $X$ of dimension $9R^4$. At a single quaternion the reference density in this coordinate is
\[
 (2\pi^2)^{-1} B^{-3/2}
 \left(\frac{\sin(|X|/\sqrt B)}{|X|/\sqrt B}\right)^2
 \mathbf1_{|X|<\pi\sqrt B}.
\]
Thus each cube contributes at least
\[
 3R^4\big(\tfrac32\log B+\log(2\pi^2)\big)-h_{\rm diff}(X).
 \tag{6}
\]
The omitted fraction is $O(R/L)$ and costs $o(1)$ after division by volume at fixed $R$. A uniform second moment of the rescaled chords gives one for $X$, since the angle is at most $\pi/2$ times the chord. On fixed boxes the log and imaginary part agree after rescaling in probability. For a weak limit with that moment bound,
$\limsup h_{\rm diff}(X)\le h_{\rm diff}(X_*)$. Indeed apply lower semicontinuity of relative entropy against the fixed density proportional to $(1+|x|^2)^{-(9R^4+1)}$ and uniform integrability of its logarithm. This argument does not assume convergence of the covariance matrices. Bound the entropy of the limiting law from above by that of the Gaussian with its covariance.

Suppose the scaled temporal curvature has limiting covariance given by three copies of a bounded stationary three-component symbol $Q(q)$, plus a positive finite-rank term of rank $O(1)$ and norm $O(R^4)$ on an $R$-cube. Then
\[
 \liminf\mathscr H_B(\nu)\ \ge\
 c_H-\tfrac32\int\log\det Q(q).
 \tag{7}
\]
For the determinant argument, first add $\epsilon I$ to the cube covariance. The rank term costs at most $O(\log(1+C R^4/\epsilon))$ in log determinant. For each fixed $\epsilon>0$ the normalized trace of $\log(Q_R+\epsilon I)$ for the compression $Q_R$ tends to $\int\operatorname{tr}\log(Q+\epsilon I)$. To see this for polynomials in a finite-range kernel, only $O(R^3)$ boundary locations are affected. For general bounded symbols use positive Fejér approximations with uniform operator bound and convergence in $L^2$. The normalized Hilbert–Schmidt difference of the compressions is controlled by this $L^2$ difference by Parseval, which bounds each normalized trace difference of powers by telescoping. Approximate the regularized logarithm uniformly by polynomials. Then let $\epsilon\downarrow0$ by monotone convergence after a constant subtraction. This proves (7).

## 3. Proof of the bare limit

The tree-ball lower bound and open-column upper bound on $Z(B/2)$ give $B\mathbb E|1-U_p|^2=O(1)$, as in [the local weak argument](reflection.md). Along any extracted subsequence the framed scaled curvature has a further local limit $G+H$ with $G$ Maxwell curvature and $H$ spatially and temporally constant. The constant is orthogonal to $G$ in second moments. In detail the limit is stationary by averaging over a common root rotation. $G$ is obtained equivariantly by projecting onto the closed span of the exact-form tests, or equivalently by removing the atom at zero via large-box averaging. Averages of $G$ vanish in $L^2$ by its diffuse spectrum. In particular the cross terms with $H$ vanish by stationarity.

For a single color the temporal Maxwell covariance symbol is
\[
 Q_W=\frac{1}{s}\left(s_0 I_3+h_{\rm sp}h_{\rm sp}^*\right),
 \qquad \det Q_W=s_0^2/s^2,\qquad
 h_{\rm sp}=(h_1,h_2,h_3)^{\mathsf T}.
\]
The six-face covariance is the projection $DD^*/s$ of rank three, $Dv=h\wedge v$. Since $\int\log s_0=0$, (7) gives $\liminf\mathscr H_B\ge c_H+3I$. Lower semicontinuity of the energy gives $\liminf B\,\mathbb E S/n\ge 9/2$, with the additional nonnegative contribution $\frac12\sum_{I}\mathbb E|H_I|^2$ along the extracted limit. The Gibbs identity
\[
 n^{-1}\log Z+\tfrac92\log B=-\mathscr H_B-n^{-1}B\,\mathbb E S
 \tag{8}
\]
now gives one side of the pressure limit.

### A lower trial bound with the full gauge Jacobian

For the other side fix $R$ and place disjoint cubes of **interior vertices** $\{1,\ldots,R\}^4$ separated by corridors of thickness at least three, with the proportion of unused sites $O(1/R)+O(R/L)$. Use regular spacing $R+3$ with a possible excess at the periodic seam. All links with at least one interior endpoint belong to the corresponding box. Set tangential boundary links to zero in the **box quadratic model**. On each box fix a forest consisting of the links in direction 0 entering the interior, one per interior vertex, rooted on its lower face. Complete these forests to a global spanning tree using a tree of the connected exterior vertices in the corridors. Under tree gauge, obtained by a product-Haar change of variables, there are exactly $3n+1$ free links. This exact count avoids a loss of order $\log B$ per box.

For each color write $d_0,d_1$ for the box gradient and curl with the indicated zero boundary conditions. Thus scalars live on interior vertices, direction-$i$ links have base index $0,\ldots,R$ along $i$ and $1,\ldots,R$ otherwise. Faces have indices $0,\ldots,R$ along their two directions, and $1,\ldots,R$ otherwise. Then $d_1d_0=0$. Put
\[
 \Delta_0=d_0^*d_0,\quad
 \Delta_1=d_1^*d_1+d_0 d_0^*,\quad
 K_R=(d_1^*d_1)_{\rm free,free}.
\]
Here “free” excludes the box forest. Direct differencing gives the scalar Dirichlet Laplacian for $\Delta_0$. On direction-$i$ links $\Delta_1$ has a Neumann path Laplacian in direction $i$ and Dirichlet differences in the other three, with no cross terms. Equivalently, these are the tensor product interval complexes with $R$ interior sites and $R+1$ links. The eigenvalues are sums of $2-2\cos(\pi k/(R+1))$, with $1\le k\le R$ in Dirichlet directions and $0\le k\le R$ for the Neumann path. Both operators are positive definite.

The determinant identity is
\[
 \det K_R=\det\Delta_1/(\det\Delta_0)^2 .
 \tag{9}
\]
Indeed column-concatenating $d_0$ and the inclusion of the free links gives a square matrix of absolute determinant one by the triangular forest minor. The Gram determinant of the orthogonal projection of the free columns onto $(\operatorname{ran}d_0)^\perp$ is $1/\det\Delta_0$ by Schur complementation. On this complement $d_1^*d_1$ has determinant $\det\Delta_1/\det\Delta_0$. Multiplication gives (9). In particular $R^{-4}\log\det K_R\to2I$ by the displayed spectra. For the logarithmic singularity, shells $j\le|k|<j+1$ contain $O((1+j)^3)$ indices and the eigenvalues are comparable to $|k|^2/(R+1)^2$. This bounds the contribution near zero by a quantity vanishing with the radius.

In tree coordinates use independent centered three-color box Gaussians of precision $K_R$ and independent unit Gaussians on the remaining free exterior links. Truncate each fixed box and each exterior vector at norm $B^{1/8}$, symmetrically and separately. Map to the group by $X\mapsto\exp(X/\sqrt B)$. At fixed $R$ all errors in differential entropy and quadratic moments from these truncations tend to zero per site. The Haar Jacobian differs from its tangent value by $o(1)$ in log per link uniformly, and the Taylor error in $BS$ is $O(B^{-1/8})$ per plaquette because every input angle is $O(B^{-3/8})$. In the quadratic energy the terms mixing interior and exterior fields vanish in expectation by independence and centering. The exterior-only contribution is at most a constant times the number of exterior links by bounded incidence. The box contribution is half the number of its free real coordinates, up to $o(1)$ per site, cancelling the Gaussian entropy's $e$ factor. The variational lower bound for $\log Z$ therefore gives
\[
 \liminf\big(n^{-1}\log Z+\tfrac92\log B\big)
 \ge \tfrac92\log(2\pi)-3\log(2\pi^2)
     -\frac32\frac{\log\det K_R}{(R+3)^4}-O(1/R).
\]
Send $R\to\infty$. This equals the earlier upper bound. By (8) both lower bounds on entropy and energy must be equalities, and the extra harmonic contribution must vanish. This proves (1) along all the stated sequences. In particular $B\,\mathbb E|1-U_p|^2\to3/2$ by symmetry. The proof takes a growing period and leaves fixed-volume toron factors outside its claims.


## 4. Application to the entire noise law

By [pure-noise rigidity](collapse.md), unbounded physical gaps force the limiting local temporal curvature to be the curl of three copies of independent centered Gaussian link-direction fields with diagonal symbol $\gamma^{-1}\operatorname{diag}(E_i)$. The triangular masks and length sums in that note give exactly (2), including all phases by autocorrelation. The one-color temporal symbol has determinant
\[
 \det\left[
 \gamma^{-1}\big(s_0\,\operatorname{diag}(E_1,E_2,E_3)
                +E_0 h_{\rm sp}h_{\rm sp}^*\big)\right]
       =\gamma^{-3}s_0^2 f .
\]
Use (7) and $\int\log s_0=0$ to get (3). The one-dimensional logarithm integral follows, for example, by averaging the power series for $\log|1-r e^{iq_0}|$ and sending $r\uparrow1$ with the integrable logarithmic singularity. Both (3) and the bare comparison use the same Haar and color conventions.

## 5. Certificate for the sign at strength eight

The strict inequality is small enough that coarse quadrature can give the opposite sign. The following rational calculation bounds
\[
 H_{\rm noise}(8)-H_W
 =\tfrac32(3\log8-J-2I).
\]

First compute the Fourier coefficients of $E_i$. For $t=n^{-2}$ the coefficients of $n$ times the transverse spectrum, at 0 and $\pm1$, are $(2+t)/3$ and $(1-t)/6$. The coefficient at $r=0,1,2$ of the longitudinal spectrum divided by $n$ is
\[
 B_r(t)=\frac1{120}\sum_{j=0}^{3-r}(-1)^j\binom6j
 \left[(3-r-j)^5-5(3-r-j)^3 t+4(3-r-j)t^2\right].
\]
This is the same six-fold count as in (11) of the collapse argument, now with offset $rn$. Take the product of these four factors with one extra $t$, then replace $t^k$ by $4^k/(4^k-1)$ for $1\le k\le6$ to sum over dyadic $n$. This gives rational coefficients on the link spectrum support $[-2,2]$ in direction $i$, $[-1,1]$ otherwise.

Set $p=1-f/12$, $p_0=1-s/8$. The certificate uses the following finite checks.

1. Convolve the coefficients to form $f$. The coefficients of $p$ on $[-4,4]^4$ are nonnegative, sum to one and have origin mass at least $1/6$. Their exponential moments $\sum_k\widehat p(k)3^{\pm k_i}$ are at most $4/3$. For $p_0$ the coefficients are the simple nearest-neighbor walk, with those moments $7/6$. The code checks all 6561 positions for $p$ using a common integer denominator.
2. Put $P_d(y)=\sum_{j=1}^d y^j/j$ at $d=161$. The integral of $P_d(p)+2P_d(p_0)$ can be replaced by its grid average on the unshifted $64^4$ torus with error at most
\[
 24(4/3)^d 3^{-64}\sum_{j=1}^d j^{-1}.
\]
Indeed the difference in each power counts walk endpoints on nonzero multiples of the grid side. A union bound over the eight coordinate tails and the exponential moments prove the estimate.
3. By signed permutations there are only $\binom{36}{4}$ sorted grid tuples. Compute the cosines by repeated half-angle integer square roots between rational endpoints in units of $1/M$, $M=2^{64}$. The code bounds the maximum endpoint error by $u/M$ with $u\le100$. Each characteristic function is a convex combination of products of Chebyshev polynomials $T_k$ with $k\le4$ in the four cosine variables. This uses separate reflection symmetry. Hence its variation is at most $64u/M$ by $\|T'_k\|_\infty\le16$. Evaluate the rational symbols at the chosen endpoints before rounding to units of $1/M$. In repeated fixed-point multiplication, each power error from this last rounding and the product roundings is at most $2j/M$ at order $j$. Dividing by $j$ and rounding adds at most $1/M$ per term. The total error including all three polynomial terms is bounded by $3d(64u+4)/M$.
4. For $-1\le y<1$ the odd polynomial $P_d(y)$ underestimates $-\log(1-y)$ by integrating the remainder $y^d/(1-y)$. Therefore the grid result minus errors and $\log(12/8)=2\operatorname{atanh}(1/5)$, multiplied by $3/2$, is a lower bound. The code sums 20 terms of the positive arctanh series with a geometric tail.
5. For an upper bound, on the positive part $p^j\le e^{-js/12}$ since $f\ge s$. The integral of the latter is at most $(12\pi/16)^2/j^2$ by $s\ge4|q|^2/\pi^2$. On the negative part $|p|\le2/3$ by the origin mass. For $p_0$ use the same Gaussian estimate with 8 in place of 12, doubled by the shift $q\mapsto q+\pi\mathbf1$ for its negative part. After the weights $1,2$, the integrated series tail is bounded by
\[
 \frac{(12\pi/16)^2+4(8\pi/16)^2}{2d^2}
      +\frac{3(2/3)^{d+1}}{d+1}.
\]
The estimate also justifies integrating the log series despite isolated singular points. Use $\pi<22/7$.

The combined rounding and winding error before the factor $3/2$ is less than $5.16\cdot 10^{-9}$. The resulting rational lower endpoint exceeds $0.00016005$, and the upper endpoint is below $0.00060664$. The code's subsequent floating-point tests of small Dirichlet boxes and a separate spectral summation do not enter the sign certificate.

## 6. Scope of the test

The subtraction of $(9/2)\log B$ fixes the coupling convention in (5). A constant multiplicative change of $B$ moves the entropy by a constant, so it cannot be made without also changing the noise normalization. A relative $o(1)$ error in $B_b$ does not affect the limiting test. The KL data-processing inequality alone compares **total** entropies for the same Markov kernel applied to both laws. It does not compare (5) with (1), since each step changes the number of sites by a factor of 16, the normalization changes, and product Haar need not be mapped to product Haar. A proof of a suitable upper estimate for the interacting entropy remains necessary to use this criterion.
