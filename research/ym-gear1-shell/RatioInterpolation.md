# The signed replica estimate V. A denominator-sensitive spectral bound, a deleted face and the periodic Wilson interval through 1.19652

Paper argument and integer/interval checks. Use the original 4D isotropic SU(2) Wilson measure with the same normalization per site in both boxes. The short test is the existing one,
\[
               w=Z_b(3,4^3)/\sqrt{Z_b(6,4^3)}-1 .
\]
The first three columns below are for ordinary Wilson. The last column is a separate allowance at a matched pair, in the sense of §6.

| b | w upper | lower log gap on every integer spatial cube of side at least 4 | matching ε |
|---|---:|---:|---:|
|1.195–1.196|.020446|.076|.00050|
|1.196–1.19635|.0207997|.046|.00017|
|1.19635–1.19648|.0209348|.009|.000039|
|1.19648–1.19650|.0209469|.009|.000027|
|1.19650–1.19652|.0209716|.001|.000003|

All intervals are closed. The propagation inputs for these rows are respectively .020596, .020800, .020950, .020950, .020975 of the short-period implication, Theorem 55.1. With the previous estimates through 1.195 this yields the **lattice** intervals from 0 through the corresponding upper ends, including the indicated minimum rates. This gives a criterion in the actual time direction in every thermodynamic vacuum limit. One must still enter the criterion from weak coupling. No monotonicity of w, perturbative continuation of the measured couplings, or arbitrary-boundary trigger is used.

## 1. A norm which retains the time-six denominator

Let \(T=T_{b,h}\) have kinetic Wilson multipliers \(r_j(b)=I_{j+1}(b)/I_1(b)\) on each link at twice-spin j, and spatial probability \(\mu_h\propto\exp(h\Phi/2)\) on the cubic three-torus of side four. Here \(\Phi=\sum_p\chi_p\), full defining traces, and \(q=r_1\). The operator is the gauge-projected kernel integrated on the spatial probability. Write P for orthogonal projection off constants on that probability and \(\lambda_0\) for the top eigenvalue. The physical choice is \(b=h\). Its excited ratios \(s_i=\lambda_i/\lambda_0,\ i>0\) obey
\[
                    1+w=(1+\sum s_i^3)/\sqrt{1+\sum s_i^6}.
\]

Put \(w_*=.020975\). On \([0,1/2]\) use \(g(x)=x^3-.51x^6\), and continue by the tangent line at \(1/2\). This is increasing convex, with \(g(1/2)>w_*\). Use the unitarily invariant norm
\[
 {\cal N}(A)=w_*^{1/3}\inf\{a>0:\sum_i g(\sigma_i(A)/a)\le w_*\}.
\]
The symmetric gauge property follows by convexity and absolute monotonicity in the coordinates, then the singular-value triangle inequality in partial sums. In particular this norm respects weak submajorization. It is at most the Schatten 3 norm and equivalent to it, since the whole unit test is inside the polynomial interval. For rectangular V, \(\sqrt{{\cal N}(V^*V)}\) is also a norm, by using \(g(x^2)\). We can therefore use three-lines interpolation directly, or test against a fixed dual functional and apply scalar three-lines.

Suppose \({\cal N}(PTP)\le C\) and \(\lambda_0\ge F\), and set \(p=(C/F)^3\in[.0204,w_*]\). Interlacing and the definition of the gauge give
\[
                       w\le p[1+.013(1-p/w_*)].                                    \tag{1}
\]
Indeed the excited ratios are coordinatewise dominated by \(\nu x_i\) where \(\nu^3=p/w_*\), \(\sum g(x_i)\le w_*\). Thus \(\sum x_i^3\le X=w_* /(1-.51/8)\), \(\sum x_i^6\le X^2\) and
\[
             \sum g(s_i)\le\nu^3[w_*+.51(1-\nu^3)X^2].
\]
We used \(.51 X^2<.013w_*\). For \(R\ge .0204,\ Y\le X^2\) one has \((1+R)(\sqrt{1+Y}-1)\ge.51Y\). Apply this with the right side of (1) and \(Y=\sum s_i^6\). Thus (1) prices a concentrated high eigenvalue against its **own** denominator contribution.

### Finite input budgets

Here are all the high- and low-sector spectral inputs needed from the earlier spatial Gram and common-path estimates. They are prior finite estimates, not rerun by these small companion scripts. As in IV also use the full-trace covariance matrix bound \(G=1.47334572\) for \(\mu_h\) throughout \([1.19,1.20]\).

At the kinetic endpoints 1.19 and 1.20 the centered kernel is bounded in positive order by the previous majorant. In units of .96 the main cost is \(L+B+R\), positive, preserving eight center sectors. One may replace the signed product contribution by its positive absolute value. In each sector use the following triples for \((\|L\|,\|L\|_3,\|R\|_2)\) by Hamming weight, with multiplicities 1,3,3 and one zero triple.

| weight | 1.19 | 1.20 |
|---|---|---|
|0|.06156285, .14399343, .05949168|.07030706, .16032936, .06812767|
|1|.02768365, .05412050, .02424942|.03050126, .05921441, .02732780|
|2|.00295835, .00584048, .00570813|.00336525, .00658706, .00629805|

With a lower bound f on the **spatial** Haar partition divided by \((2I_1(h)/h)^{192}\), the all-sector squared HS and squared operator caps on B are
\[
 M^2=(A/f^2+u)/.96^2,\qquad K^2=(A'/f^2+u)/.96^2 .
\]
Pay the remaining terms by their ordinary Schatten 3 bound d, also in .96 units.

| kinetic | A | A' | u | d |
|---|---|---|---|---|
|1.19|.057262176692+.00559939293434+.00420772684282|.046957538886+.00559939293434+.00365501446964|.000004518|.00763339+.000122023/f|
|1.20|.089532760853+.01450880864223+.01671022193680|.074109277802+.01450880864223+.01291808730694|.000005438|.00881131+.000398372/f|

The lower spatial endpoint here is exactly 1.19, the upper one lies between 1.19997 and 1.20. We only change f in the indicated denominators. We retain weaker references in the other input estimates.

## 2. Endpoint certificate and interpolation

In each sector take separately sorted eigenvalues \(x,y,z\) of \(L,B,R\). Initial eigenvalue sums of their operator sum are dominated by initial sums of \(x+y+z\) by the variational principle. Let \(l,s,r\) denote the triple above. Subdivide the largest y over all lists using
\[
                  (0,.80,.92,.97,.99,.999,1)K.
\]
If the relative cell is \([a,b]\), at most one coordinate uses \(h=bK\) as its y cap. The others use \(\min(h,\sqrt{M^2-a^2K^2})\). Use upward roots in the implementation, with the same rounded K also used to define the cells.

Take \(U=.21,.11\), respectively. For each cell verify the following scalar bounds on the product of intervals \(x\le l,\ y\le h',\ z\le r\), all nonnegative:
\[
 (x+y+z)^3-U(x+y+z)^6
       \le p_i^2 x^3+m y^2+q_i z^2+w' .
\]
Here m is common, i denotes sector weight and \(w'=0\) for the smaller cap. For the larger cap take a common \(w'\) across all weights. The zero triple is covered, for instance by weight one. To verify, substitute \(t=x+y+z\) and price the three independent maxima of \(3t^2(x+y+z)-p_i^2 x^3-m y^2-q_i z^2\) against \(2t^3+Ut^6+w'\). The maximizing coordinates before clipping are \(t/p_i,3t^2/(2m),3t^2/(2q_i)\). Use the unclipped maximum as upper bound until a rounded-up clipping threshold. The resulting degree-six polynomials are checked by rational Bernstein subdivision. The code contains the multipliers. Their search is not required.

Let \(B_*\) be an upper cube root of the largest cell cost \(m M^2+w'+\sum_i\text{mult}_i(p_i^2 s_i^3+q_i r_i^2)\). The checks give

| endpoint | f | \(B_*\) | upper \(.96(B_*+d)\) |
|---|---:|---:|---:|
|1.19|1.13723|.365423521494|.358237641533|
|1.20|1.14398|.455853637391|.446412653522|

For each row \(U B_*^3\le .51 w_*\) and \(w_*^{1/3}(l+K+r)/B_*<1/2\). Consequently the scalar sum gives exactly the required gauge bound \(B_*\) for the main part, by applying g at scale \(B_*/w_*^{1/3}\), then weak submajorization. The last column includes d by the triangle inequality.

Call the last entries \(C_0,C_1\). Use IV §2 with \(\theta(b)=\log(q(b)/q(1.19))/\log(q(1.20)/q(1.19))\), at the **actual** b. The two-copy operator there is rectangular, with squared singular values the eigenvalues of \(PTP\) up to zeros. The norm just proved legitimate therefore gives
\[
 {\cal N}(PTP)\le C(b)= C_0^{1-\theta} C_1^\theta
                    e^{48G\,10^{-4}\theta(1-\theta)} .                      \tag{2}
\]
To recall the argument, interpolate the product kinetic square root and the square root of the two-copy spatial density geometrically on opposite sides of the map \(g\mapsto(g(U)-g(V))/\sqrt2\). Imaginary powers do not affect the boundary norms. Work first with finitely many kinetic labels, then take limits. Log convexity of each kinetic eigenvalue in \(\log q\) from IV allows positive comparison to the actual operator. The spatial curvature uses \((\log Z_{\rm sp})''\le48G\) twice. The upper spatial parameter \(1.19+(b-1.19)/\theta\) increases by concavity of \(\log q\), and is above 1.19997 already at 1.195. The bound \(C(b)\) increases. This check is needed for the separate floors.

## 3. Tilting the plane, then charging both spatial marks to one scalar

On the \(4^2\) plane at parameter h write K for the positive gauge-projected kinetic transfer on its Wilson probability with the same kinetic parameter. Set \(t_0=.007,\ x=q(h),\ z=q(h+t_0),\ u=1.214,\ e=8q(u)^{14}/(1-q(u)^{14})\). Then
\[
 \lambda_{\max}(K)\ge L(h)=e^{-16(.22)t_0^2}(1-q(u)^{16})^2
 [1+64x^4 z^2+32x^6(2z^2-e)^2+88x^8(4z^2-e)^2].                     \tag{3}
\]
Use the trial \(\exp(t_0\Phi_{\rm plane}/2)\). Its Rayleigh quotient equals the constant trial evaluated in plane probability at \(h+t_0\) times \(Z_2(h+t_0)^2/(Z_2(h)Z_2(h+2t_0))\), at fixed kinetic h. On the planar torus the exact character formula gives \(Z_2(v)=c(v)^{16}\sum_{j\ge0}r_j(v)^{16}\), \(c(v)=2I_1(v)/v\). Use \(r_j(v)\le q(v)^j\) by the decreasing Bessel ratios in the order. This follows also by integration by parts for the tilted first moment giving \(I_{i+1}/I_i\), since increasing i reweights by \(1-t^2\) and the conditional mean on fixed \(|t|\) increases in \(|t|\). Also
\[
       (\log c)''=q'=(1+3r_2)/4-q^2\le .22
\]
on \([1.19,u]\). This proves the prefactor. For the bracket use the 16 individual faces, 32 adjacent rectangles and 88 nonadjacent products. Their parity masks are distinct and the functions have unit Haar norm. Each face mean is at least \(2z\) by differentiating the plane partition. Merging the other fourteen by Schur orthogonality gives the rectangle and product means at least \(2z^2-e\) and \(4z^2-e\). Indeed the vacuum contributions before normalization are the isolated means, while at label j the remaining factor is \(r_j^{14}\). The inserted normalized character multipliers for two separated faces cost at most four in product. For a rectangle the handle contributes \(\chi_j/(j+1)\) on the two-face product, also giving the bound four. The denominator differs from one by at most \(q(u)^{16}/(1-q(u)^{16})\). This proves (3). In particular \(\operatorname{Tr}K^4\ge L(h)^4\) and the horizontal normalized plane factors are at least one. This gives the two floors in §2 since (3) increases with h.

For \(\mu_h\) on the three-torus let \(m=\mathbf E\chi_p\) and \(C_6=\sum_{\rm adj}\mathbf E\chi_{\rm hex}\), summed over the 1152 unordered neighboring face pairs sharing an edge. The reduced trace follows the six-edge boundary. Define
\[
        \rho=1-\frac{\langle1,K^3 1\rangle}{\operatorname{Tr} K^4},
        \qquad 1-L(h)^{-1}\le\rho\le1.
\]
This same scalar works in each spatial direction by isotropy. I claim
\[
 m\ge 2q(h)+\frac{q'(h)}{4q(h)}\rho,\qquad
 C_6/1152\ge 2 q(h)^2(1-\rho).                                        \tag{4}
\]
The first inequality improves the use of the individual plane-square derivative. Hold the horizontal law fixed while differentiating the common vertical parameter. Every nonempty gauge-invariant kinetic term has **at least four distinct nonzero links**. Its support has no degree-one vertex on this simple graph of girth four. Each nonzero label is q times a product of increasing successive Bessel ratios. This gives the positive-order bound
\[
 K'\succeq4(q'/q)(K-|1\rangle\langle1|).
\]
It applies to the kernel integrated on plane probability by congruence, and factorial convergence permits differentiation. Differentiate \(\log\operatorname{Tr} K^4\) and restore the single-link factors on 32 links per plane to obtain \(m=2q+\operatorname{Tr}(K' K^3)/(16\operatorname{Tr}K^4)\).

For the second inequality slice along the shared edge. In the marked interval multiply the kinetic convolution before gauge compression by the defining path Gram on the two-edge path of the hexagon. This is positive, and multiplication preserves positive order by the Schur product theorem. Retain the term with the two path edges fundamental and all others constant before averaging. Integration over the intermediate gauge gives half the path trace, and the two end gauges integrate the square of this trace to one. Thus the retained kernel is \((2q)^2/2\) times the constant. This argument works for both bent and straight paths. Trace against \(K^3\) and use the common \(\rho\). In particular a loss on the second right side of (4) entails a gain on the first.

## 4. A deleted plaquette bounds the individual variance

In this section \(1.196\le h\le1.20\). We need
\[
         \operatorname{Var}\chi_p\le v=.88,\qquad
         \operatorname{Var}\Phi>127\quad\text{if }m\ge .5714.                 \tag{5}
\]
Delete one face p from the spatial action. Write \(M_j\) for the expectation of its twice-spin j character under the deleted law. Then
\[
              0\le M_j\le(j+1) r_j(3h)^4 .
\]
For the sign, slice with p vertical. Its insertion replaces one kinetic link function by a positive character kernel. After gauge compression take its trace against the other three K's. This is nonnegative even though the two factors need not commute. For the upper bound condition on all links outside the four edges of p. Those four are conditionally independent. No other face uses two of them. Each has at most three staples, hence the conditional mean representation matrix on an edge or its inverse is a scalar of modulus at most \(r_j(3h)\) times a unitary matrix by central convolution. Take the trace of their product.

Set \(a_j=(j+1)r_j(h),\ a_{-1}=0,\ D_j=a_{j-1}+a_{j+1}\), \(E_0=a_2,\ E_j=a_{j-2}+a_j+a_{j+2}\) for \(j\ge1\). Restoring the face and applying the SU(2) product rule gives the three sums with coefficients \(a_j,D_j,E_j\) against \(M_j\) for the normalization, the first moment and the spin-one moment respectively. The latter two are divided by the first. Also \(D_j-2q a_j=2a'_j\ge0\). The code checks
\[
 E_1-a_2a_1\le.65(D_1-2q a_1),\qquad
 \sum_{j\ge2}E_j M_j <.032 .
\]
For the tail starting at 6 use \(E_j\le3(j+1)\) and \(r_{j+1}(3h)/r_j(3h)\le1.8/(j+2)\) by the Bessel recurrence. Since the normalizer is at least one,
\[
 \operatorname{Var}\chi_p\le 1+.166+.65(m-.564)-m^2<.88 .
\]
For the second part of (5), use the product of unit three-spheres as in IV §3. Write \(n=192,\ A=\mathbf E|\nabla\Phi|^2=24nm/h\). The integrated Bochner identity and Cauchy give
\[
 \operatorname{Var}\Phi\ge
 \frac{A^2}{2\mathbf E|\operatorname{Hess}\Phi|^2-8A}.
\]
In the diagonal blocks use the covariance matrix bound G on the four faces at an edge. In the mixed blocks of squared norm \(8+\chi_p^2\) use v. This changes the upper on the squared Hessian to \(n(96+12G+12v+60m^2)\). Substitute \(A\ge20nm\) and minimize at .5714 as in IV. This proves (5).

## 5. The tilted spatial trial through four marks

On a row \([a,H]\) use \(t=.00173,\ h=b+t\) in the constant trial, keeping the physical kinetic parameter b. The actual test function in spatial law at b is \(e^{t\Phi/2}\). As in §3 the Rayleigh quotient is multiplied by the ratio of partition functions, now bounded below by \(\exp(-48Gt^2)\), since \(H+2t<1.20\). In the following all moments are at h. Put
\[
 \begin{split}
 y&=q(a),\quad x=q(a+t),\quad d=y^2/r_2(a),\qquad \rho_*=1-1/L(a+t),\\
 D&=(1+3r_2(a+t))/(16q(H+t))-q(H+t)/4,\\
 m_*&=2x+D\rho_*,\quad C_*=1152\cdot2x^2(1-\rho_*),\qquad M_*=n m_* .
 \end{split}
\]
Then \(m\ge m_*+D(\rho-\rho_*)\ge m_* >.5714\), \(C_6\ge C_*-1152\cdot2x^2(\rho-\rho_*)\). This uses (4) and \(\rho\ge\rho_*\).

### Single and double masks

Use the parity splitting in IV, now at the true spin-one multiplier. Price the \(17184\) disjoint products and the spin-one remainder on each shared edge by
\[
 J=17184/y^8+864/(r_2(a)y^6).
\]
Here and below, a test polynomial with expectation N and inverse Haar kinetic quadratic form at most J contributes at least \(N^2/J\) by Cauchy. Add the bounds in mutually orthogonal kinetic subspaces. Put \(2k=191n m_*^2-nv+127-C_*\). Including the constant the lower bound is
\[
             F_2=1+y^4 n m_*^2+y^6 C_*^2/1152+k^2/J.
\]
Indeed the actual remainder sum P satisfies \(2P\ge191n m^2-nv+127-C_6\) by (5) and the variance of the sum. Apply the tangents of the three squares at \(m_*,C_*,k\). The surplus is at least \(A(m-m_*)+B(C_6-C_*)\), with
\[
 A=2n m_*(y^4+191k/J),\qquad B=2y^6 C_*/1152-k/J.
\]
The checks \(k,B>0,\ AD>2304x^2 B\) prove nonnegativity without pretending \(C_6\ge C_*\) separately.

### Triple and quadruple masks

Set \(S_j=\sum_p\chi_p^j,\ M=\mathbf E\Phi\), \(T(M)=nv+M^2/n\), \(J_0=\sqrt{nG}\). Use the elementary symmetric polynomials \(Y_3,Y_4\) in the distinct traces. For \(Y_4\) omit the 960 quadruples comprising four faces of a cube and call the result \(\widehat Y_4\). We have
\[
 \begin{split}
 6\mathbf E Y_3&\ge M^3+254M-\epsilon_0-3M T(M)-6nJ_0+4M,\\
 24\mathbf E\widehat Y_4&\ge M^4-6[M^2 T(M)+4MnJ_0+4n^2 G]+8[2M^2-8nJ_0]
                                   -96n-24\cdot16\cdot960 ,
 \end{split}
\]
where \(\epsilon_0=(4n)^3 c(a+t)^{-n}<.0001\). For the first inequality use
\(\mathbf E\Phi^3=M^3+2M\operatorname{Var}\Phi+\mathbf E[\Phi(\Phi-M)^2]\). On \(\Phi<0\) use the unnormalized Haar weight at most one and the lower partition bound of §3. We have \(\mathbf E S_2\le T(M),\ \operatorname{sd}(S_2)\le2n,\ \mathbf E S_3\ge2M\), the last by the nonnegative spin-3/2 insertion as in §4. For the second inequality use
\[
 24Y_4=\Phi^4-6\Phi^2 S_2+3S_2^2+8\Phi S_3-6S_4.
\]
Use Jensen on the fourth power, expand \(\Phi^2\) about M in the second term with \(0\le S_2\le4n\), use \(|S_3|\le8n\) in the covariance, \(S_4\le16n\) and charge 16 per omission. Both lower polynomials increase on \(M\ge M_*\) by the displayed derivative tests in the code. Let \(N_3,N_4\) be the resulting lower bounds at \(M_*\), after division by 6 and 24.

For orthogonality, any closed nonempty mod-two set of at most eight plaquettes on this spatial torus is the boundary of one elementary cube. Indeed the dual set of edges is a closed one-cochain. A nontrivial period needs an edge on each of sixteen disjoint parallel cycles. Thus the cochain is a coboundary. The dual site graph is the six-dimensional binary cube since \(C_4\) is a square. The smaller side of the resulting edge cut has size \(1\le s\le32\), and the cut size is at least \(s(6-\log_2 s)\). This follows by induction splitting a binary coordinate, using the difference of the two cardinalities for the crossing count and binary entropy at least twice the smaller proportion by concavity. On \(2\le s\le32\) the minimum is ten. This proves the claim. In particular the retained fourth-degree parity masks are disjoint from all earlier degrees. Equal masks on different quadruples can occur only at three faces versus the complementary three on a cube, with a common fourth face outside the six. At most \(64\cdot10\cdot186\) unordered pairs coincide.

Each quadruple has a private link per face, hence unit squared Haar norm. A link used j times has inverse-kinetic price relative to \(y^{-j}\) at most \(d^{\binom j2}\), by the spin products and the checks through 4. For i touching face pairs this gives \(d^i\), where \(i\le6\). Use \(d^i\le1+(d^6-1)i/6\) and Cauchy within each coincident pair. With IV's triple histogram this proves the following total lower bound:
\[
 \begin{split}
 B_3&=953792+197376d+9600d^2+1792d^3,\\
 B_4&=\binom{n}4+(d^6-1)1152\binom{n-2}2/6+2\cdot64\cdot10\cdot186\,d^6,\\
 \lambda_0&\ge F=e^{-48Gt^2}
 \left(F_2+y^{12}N_3^2/B_3+y^{16}N_4^2/B_4\right).                          \tag{6}
 \end{split}
\]
In the row order the lower bounds exceed \(1.49811437,\ 1.50086717,\ 1.50183398,\ 1.50219400,\ 1.50224913\). Apply (1) with \(p=(C(H)/F)^3\). All p used in these five comparisons are in the required interval.

## 6. What propagates

For the ordinary isotropic Wilson pair apply Theorem 55.1 directly at the thresholds indicated. In particular on the corresponding intervals the **full** excitation sum on every integer spatial cube of side \(L\ge4\) at every integer time \(t'\ge\max(3,L/2)\) is at most \(\exp(-ct')\) with c in the table. The earlier periodic area-law consequence applies with \(n_0\) a multiple of four, \(c n_0\ge128,\ \tau=16/n_0^2\).

For the **separate** multiplicative RT-11 sufficient test take the two integrated short-torus log budgets \(\epsilon/2,\epsilon\) after subtraction of the same scalar per site. Charge terms crossing the cuts directly on densities, and include matching errors in the log budget on the ratio. For the listed w upper and ε put \(t=(1+w)^2\). The companion checks the earlier comparison formulas
\[
 \frac{1+w}{1-\epsilon}<1+w_*,\quad
 l\ge\frac{1-2\epsilon}{2t}>.47965,\qquad
 \left(\frac{\sqrt{t-1}+1.415\,\epsilon t}{(1-\epsilon)^2(1-2\epsilon)}\right)^2
 <.04240 .
\]
Here l is the smaller gate mean. The last bound multiplies \(l^2\) for the sum of absolute gate covariances, with reciprocal ratio weight on the second term. For a successful match to the original Wilson pair at integer dilation q this gives at least \(.001/q\) at all \(L\ge4q\), subject to the same period and matching hypotheses. We have not verified the required match for the general perturbation ball. Nor do these fixed box estimates extend themselves through the scaling window.

Run powerratio.py under standard Python and slanttrial.py with python-flint and the companion qbbridge.py of IV. For the interpolation derivatives and parity histogram also run qbbridge.py and threefloor.py of IV, assertions enabled throughout. These verify the new estimates given the stated input budgets. The spectral multiplier search is unnecessary. No new step observable or Monte Carlo data are used.
