# The signed replica estimate XXXIV. Gaussian tails for thin Wilson rectangles on arbitrary periodic tori

With the ordinary isotropic periodic Wilson weight \(\exp(b\sum\Re U_p)\), Re normalized to one at the identity, consider 4D SU(2) and both controls 4D U(1), 5D SU(2). Take any coordinate rectangle with positive side lengths and longer side n no larger than half the shortest period. Write W for its transport. Uniformly in the box, all \(b>0\) and integral \(k\ge1\),
\[
                 \boxed{\ \|1-W\|_{2k}\le 2^{50}\sqrt{kn/b}.\ }               \tag{1}
\]
Thus for \(a>0\)
\[
                 {\bf P}\{|1-W|\ge a\}\le 2\exp(-2^{-103}ba^2/n).
\]
The constants are intentionally large. The second moment estimate in XXXI has better constants. Here the point is the Gaussian dependence on the moment order, with no logarithm in n, even at finite time period. This is a full Wilson measure estimate.

We prove a repeated-shift bound for **nonlinear, open, dispersed path averages**. An exponential probe is split into k Gaussian factors. In each, differentiated coherent vectors give a Gram factorization up to a small *multiplicative kernel*. Its reciprocal has a controlled Hilbert factorization. For the periodic trace we compress the two endpoint gauge representations to finite degree before using Schatten Hölder. The compression will preserve exactly the required derivatives at zero. This avoids any density of pinned Polyakov loops and requires no reversible Markov chain approximation to a thermal trace.

## 1. Statement for a repeated shift

F is a probability mixture of paths with common ends in one coordinate hyperplane, distinct unoriented edges within each path and lengths at most L. Let \(A=\sum p_e^2\) where \(p_e\) is the edge usage probability. Write \(\tau^h F\) for translation h steps in a normal direction with both ends brought back along straight normal links. Let H be its period. For \(1\le h\le u,\ h<H\) put \(B=b/k\). Suppose \(R>0\), and set
\[
 m=\lceil64 R+8\log(2u)+64\rceil,\qquad
 R\sqrt{A/B}\,e^{2L/B}\le2^{-12}u^{-1/2},\qquad
 R\sqrt{A/B}\,e^{2mL/B}\le2^{-12}u^{-1/4}.                                   \tag{2}
\]
Then
\[
                           \|\tau^h F-F\|_{2k}\le128/R.                       \tag{3}
\]
It suffices to work componentwise for real polynomials f equal to an ambient coordinate of F. With normal gauge on the h-step arc, take tangent-link configurations X and Y at the two ends. Components of the difference are computed in this frame. The norm of the difference does not depend on the gauge choice.

## 2. A factored exponential probe

Use the real ambient multilinear extension f, inverses represented by conjugation. Its absolute value on the product of spheres is at most one. For a polynomial in an increment v set
\[
 \|g\|_{B}^2=\sum_\alpha\alpha! B^{-|\alpha|}|[v^\alpha]g|^2.
\]
Write \(g_Y(v)=f(Y+v)-f(Y)\). For \(i\ge1\),
\[
 \|g_Y^i\|_B\le\|g_Y\|_{B/i}^i\le
        \left(2\sqrt{iA/B}\,e^{2iL/B}\right)^i.                              \tag{4}
\]
For the first inequality apply Cauchy–Schwarz to the coefficient convolution using
\(\sum_{\alpha_1+\cdots+\alpha_i=\alpha}\alpha!/\prod\alpha_j!=i^{|\alpha|}\).
For the second use the two independent paths argument of XXXI (4) at Y. With overlap J the squared norm before taking powers is bounded by \({\bf E}[(1+4i/B)^J-1]\), and \({\bf E}J=A,\ J\le L\).

For a scalar kernel E let \(\|E\|_*\) be the infimum of \(\sup_X\|v_X\|\sup_Y\|w_Y\|\) over Hilbert factorizations \(E(X,Y)=\langle v_X,w_Y\rangle\). All our features are continuous, using uniformly converging Hilbert sums where necessary. This norm bounds the supremum norm, is submultiplicative for pointwise products by tensoring and satisfies the triangle bound by rescaling and taking direct sums. If \(\|E\|_*<1\), the pointwise reciprocal of \(1+E\) has factorization cost at most \(1/(1-\|E\|_*)\) by a direct sum of tensor powers. Use limiting costs if needed.

Set \(E_j(t)=\sum_{i=0}^j t^i/i!\). For \(|a|\le R/2\) form the coherent vector \(\psi_X(a)\) for the functional
\[
                 Q_X(a;\partial/B)|_X,\qquad
                 Q_X(a;t)=E_m(a[f(t)-f(X)])
\]
on the kernel \(e^{Bx\cdot y}\), with the vector multiplied by \(e^{-B|X|^2/2}\). Concretely apply the differential operator in x to the vector with entries \(B^{|\alpha|/2}x^\alpha/\sqrt{\alpha!}\) and evaluate at X. With the inner product conjugate linear on the left, its pairing with \(\psi_Y(c)\), divided by \(e^{-B|X-Y|^2/2}\), equals
\[
  \sum_{\alpha\ge0}\alpha! B^{-|\alpha|}
      \overline{[v^\alpha]Q_X(a;Y+v)}\ [v^\alpha]Q_Y(c;X+v).                \tag{5}
\]
This follows by the product rule as in XXXI §1, now with independent polynomials on the two sides.

For \(\Delta=f(Y)-f(X)\), the first polynomial, before conjugation and after normalization by \(e^{a\Delta}\), is
\[
 \sum_{i=0}^m {a^i\over i!}\ e^{-a\Delta} E_{m-i}(a\Delta)\,g_Y(v)^i.          \tag{6}
\]
In factorization norm \(a\Delta\) costs at most R. For \(0\le i\le m/2\), the factor \(e^{-a\Delta} E_{m-i}(a\Delta)\) differs from one by at most \(2^{-m}\). Indeed its error is at most \(e^R\sum_{l>m/2} R^l/l!\), with \(R\le m/64\). For \(i>m/2\) the factor costs at most \(e^{2R}\le2^i\). Thus for all \(i>0\) we may use \(2^i\). The sum of the resulting nonconstant costs, measuring the Y-only vector by (4), is at most
\[
 J_0=\sum_{i=1}^m \frac{R^i}{i!}
                (2\sqrt{i A/B}\,e^{2i L/B})^i < 1/(512\sqrt u).              \tag{7}
\]
Use the first condition in (2) for \(i=1\), then \(i!\ge(i/e)^i\) and a geometric sum with ratio \(6\cdot 2^{-12}u^{-1/4}\) starting at power two.

Pair the two expansions in (5). The i=0 term only pairs with the j=0 term. For \(i,j>0\), the remaining pairing of the two polynomial vectors depending respectively only on Y and X has factorization cost bounded by the product of their norm bounds in (4). Thus
\[
 \langle\psi_X(a),\psi_Y(c)\rangle
       = e^{-B|X-Y|^2/2} e^{(\bar a-c)\Delta}(1+E(X,Y)),\qquad
 \|E\|_*\le 2^{1-m}+2^{-2m}+J_0^2\le1/(1024u).                             \tag{8}
\]
This is a relative estimate for complex parameters. An absolute estimate on the exponential remainder in (5) would lose uniformity for large R.

For \(|z|\le kR\), take \(a=\bar z/(2k),\ c=-z/(2k)\) and tensor with the factorization of \((1+E)^{-1}\) for this pair. The two vector norms of that factorization may be balanced. On either same-side pairing the exponential in (8) has absolute value one. Taking k tensor copies, then multiplying by the positive spatial half weights and normalizing constants, gives the factorization
\[
     L_z(X,Y)=L_0(X,Y)e^{z\Delta}=(V^*W)(X,Y),\qquad
     |(V^*V)(X,Y)|,\ |(W^*W)(X,Y)|\le e^{k/(256u)} L_0(X,Y).               \tag{9}
\]
Here \(L_0\) is the unprojected normal one-step Wilson transfer, proportional to \(e^{-b|X-Y|^2/2}\) times those spatial weights. Interpret V and W as operators into the feature space by integration. This proves (9) with no factor depending on the number of links.

## 3. A finite charge cutoff in the thermal trace

Let P be full gauge averaging on the spatial links, \(T=P L_0=L_0P\). Let \(\Pi\) be the orthogonal projection averaging all sites except the two endpoints, where we retain all matrix coefficient spaces appearing among polynomials of degree at most \(2k\) in the group coordinates, separately at each endpoint. For coinciding endpoints one may use degree \(4k\) there. The projection is convolution by a function of gauge variables bounded in absolute value by
\[
                            r\le {2k+4\choose4}^{\,2}\le225^k.
\]
Indeed the polynomial space on the group is left and right invariant. Its orthogonal projection kernel has constant diagonal equal to its dimension for normalized Haar measure, so Cauchy–Schwarz applies. Restriction to group points can only lower the ambient count. The degree \(4k\) space at a single site is spanned by products of two degree \(2k\) spaces. The last bound follows by products of degree two spaces.

By normal gauge on the h-step arc the generating function of \(f(Y)-f(X)\) is \(\operatorname{Tr}(T^{H-h} L_z^h)/\operatorname{Tr}T^H\). To see this first integrate the normal links on the arc by changing variables in successive tangent configurations. The complementary transfer projects at both ends, and the factors \(e^{z\Delta}\) telescope. **The coefficients through degree \(2k\) are unchanged** upon replacing \(L_z\) by \(\Pi L_z\Pi\) at each step. In the Taylor expansion multiplication by f increases the endpoint degrees by at most one each, since F is covariant, or by two at a coinciding endpoint. The unmodified transfers commute with the gauge action and the initial space coming from \(T^{H-h}\) is invariant. This proves the assertion without truncating the full partition function.

For \(C=V^*V\) in (9), the compression inequality gives
\[
  \operatorname{Tr}(\Pi C\Pi)^H\le\operatorname{Tr}(\Pi C^H)
        \le r\,e^{kH/(256u)}\operatorname{Tr}T^H.                            \tag{10}
\]
The first follows by scalar Jensen on each compression eigenvector. For the second insert the gauge convolution only **once** in the H-fold product. Use the pointwise absolute domination in (9), nonnegativity of \(L_0\) and \(\operatorname{Tr}(P L_0^H)=\operatorname{Tr}T^H\). The same holds for \(W^*W\). All kernels can be used in trace integrals by their continuous Hilbert factorizations on compact spaces. Thus Schatten Hölder first for \(V\Pi,W\Pi\) at \(2H\), then for all steps at H, gives
\[
  {|\operatorname{Tr}[T^{H-h}(\Pi L_z\Pi)^h]|\over\operatorname{Tr}T^H}
        \le r^{h/H}\exp(kh/(256u))\le (225 e)^k .
\]
Cauchy's coefficient bound on the radius kR, with \(((2k)!)^{1/(2k)}\le2k\), gives the component norm at most \(30\sqrt e/R\). Combine at most four components by the triangle inequality on their squares. This proves (3) on every finite periodic box, including odd periods.

## 4. From dispersed paths to a perimeter bound at every moment order

If \(B<2^{20}n\), (1) is immediate. Assume \(B\ge2^{20}n\). We give the remaining constants. Put \(C_0=2^{31}\). The following are three uses of (3), always for \(h<H\).

|case|path and shift scales|upper bound in (3)|
|---|---|---|
|area|straight length \(l\le n\), \(u=h\le n\)|\(C_0\sqrt{lh/B}\)|
|smoothing|\(L\le2n,\ A\le100n w^{-4/3},\ u=w\ge2\)|\(C_0\sqrt{n/B}/(1+\log w)\)|
|final|\(L\le2n,\ A\le150,\ u=n\)|\(C_0\sqrt{n/B}\)|

Take respectively \(R=2^{-24}\sqrt{B/(lh)},\ 2^{-24}\sqrt{B/n}(1+\log w),\ 2^{-24}\sqrt{B/n}\). In each case \(2mL/B\le .01\log(2u)\), using \(l/B\le2^{-20}\) in the area case. For the first inequality of (2), \(e^{2L/B}<2\) and \((1+\log w)w^{-1/6}\le6\) suffice. For its second inequality use \((2u)^{.01}u^{-1/4}\le2\) after the same bound on w. This verifies the table.

Let P now denote the straight transport of length n. For \(n<64\) use the area row. For larger n use three transverse axes including the direction of the final displacement. The operators \(\tau_i\) act on open observables by translation with the two normal connectors, including for observables using all directions. They are isometries in the indicated norm with the thermal law and a uniform base point. Put
\[
 B_i(w)= w^{-1}\sum_{j=0}^{w-1}\tau_i^j,\qquad M(w)=B_1(w)B_2(w)B_3(w).
\]
Start at the largest power of two \(w_0\le\sqrt n\). Descend through powers \(w=2^j\) to \(r=2^{\lfloor2j/3\rfloor}\), down to one. Use \(\Phi_1=P,\ \Phi_w=M(w)\Phi_r\), retaining all earlier smoothings. This nesting avoids a repeated loss in \(L^{2k}\) from applying \(I-M(w)\) to an old error.

Here is the reordering estimate for \(\Phi_r\). Every random translation in the product has one run on each end of the open line. Sort the runs to collect like axes, placing any chosen i first. In each realization the final base point stays fixed. Interchanging runs of lengths a,c costs at most \(2C_0\sqrt{ac/B}\) by the area row applied to the two endpoint rectangles. The sum of square roots of run lengths on one end is at most \(3\sqrt r/(1-1/\sqrt2)<12\sqrt r\). Therefore the total error is bounded by \(144 C_0 r/\sqrt B\). The reordered expression is an average of powers of \(\tau_i\) applied to a mixture F in one i-normal plane. In each of the two other transverse directions the offset is an independent sum of uniforms, below \(2r\) and with point probabilities at most \(1/r\). The connectors use at most \(8r\) steps in all. Merge like runs before counting. Thus F has distinct edges per path,
\[
                L\le n+8r\le2n,\qquad A\le8r+n/r^2
                                           \le 100 n w^{-4/3}
\]
when \(r\) is next below w. We used \(w^2\le n,\ w^{2/3}/2<r\le w^{2/3}\). The periods exclude wrap coincidences. Since \(B_i(w)\) commutes with powers of \(\tau_i\), the smoothing row and twice the sorting error bound \(\|(I-B_i(w))\Phi_r\|_{2k}\). Telescoping the three factors with prefix contractions yields
\[
 \|\Phi_w-\Phi_r\|_{2k}
       \le 3 C_0\sqrt{n/B}\left(288 w^{-1/3}+(1+\log w)^{-1}\right).
\]
Over all \(w>1\) the sum of reciprocals \(1/(1+\log w)\) is at most \(3/\log2<5\), since the exponents read backwards increase at least geometrically by \(3/2\). Also \(w^{-1/3}(1+\log w)\le3\). The total cost is below \(13000 C_0\sqrt{n/B}\).

Finally sort the runs of \(\Phi_{w_0}\) for the desired normal direction as above. In the tangent mixture replace the endpoint connectors by the dispersed leads of XXXI §4 with \(r=w_0\). For clarity, at dyadic axial levels \(s\le r\) take offsets \(\lfloor Ys/r\rfloor,\lfloor Zs/r\rfloor\) for the independent offsets Y,Z, overriding level one to zero. In each interval \([s,2s]\) turn at a uniform integer from s to \(2s-1\), moving the transverse coordinates successively. Reflect the lead at the other end and use a straight middle segment. Each marginal at level s has atoms at most \(2/s\). Each axial edge has probability at most \(4/s^2\) in that stage by independence conditional on the turn, and each transverse edge at most \(2/s^2\) by specifying the turn and the other coordinate. There are at most \(9s\) steps per path in that stage. Thus each lead contributes at most \(1+\sum_s36/s\le73\) to A. The central part contributes at most \(n/r^2\le4\), so \(A\le150\). The length is at most \(2n\), again with distinct edges within a path. For each lead the sum of square roots of run lengths is at most \(1+\sum_s6\sqrt s\le16\sqrt r\). Sorting each back to straight connectors and axial steps costs at most \(256 C_0 r/\sqrt B\) for the two leads together.

Use the last row on this tangent mixture, keeping the outer normal average. The two errors in approximating P and its translate and the final shift give a bound of
\[
         [2(13000+144+256)+1] C_0\sqrt{n/B}\le2^{50}\sqrt{kn/b}.
\]
This proves (1). For the probability bound take \(k=\lfloor 2^{-102}ba^2/n\rfloor\) when its argument is at least one, and use the trivial bound for smaller arguments.

This Gaussian bound holds also on any periodic thermodynamic limit. For a countable test family one can sum the single-contour probability upper bounds. It applies in both massless controls, and gives no direct separation of the non-Abelian running or evidence of entry into the periodic contraction regime.

## 5. Checks

On `fork/ym-gear1-shell-7d21` in `research/ym-gear1-shell` with `ThermalTails.md` run

    python3 -E -B -O -W error thermcheck.py
    python3 -E -B -O -W error therms.py

The first checks 15 rational coherent pairings and recenterings, 42 integer circle charge tests, the constant margins and 1936 dyadic schedules. In 36 tests the vacuum-only truncation fails as expected. The second reuses the C++17 heatbath with two overrelaxations from XXXI. The systems are sampled in order 4D U(1), 5D SU(2), 4D SU(2) on sides 6 and 8 at b=4,16,64, 36 warmup and 72 measurement sweeps each.

Here are the normalized empirical norms at N=8, n=4 and b=64. Each entry is the sample norm of order 2k multiplied by the square root of b/(kn). The first panel uses a square. The second translates the average of the straight length n path and its two immediate parallel detours, with endpoint connections, by n in a third direction.

|system|square k=1|2|4|8|mixture k=1|2|4|8|
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|U(1) 4D|.903536|.835934|.797506|.761555|.782681|.724982|.693863|.662688|
|SU(2) 5D|1.285878|1.030136|.867048|.765093|1.106677|.885576|.744132|.650660|
|SU(2) 4D|1.539911|1.232446|1.034749|.910163|1.335353|1.069474|.896743|.772581|

These small samples check definitions. High empirical moments are especially sensitive to the missing far tail. They certify neither (1) nor a mass.
