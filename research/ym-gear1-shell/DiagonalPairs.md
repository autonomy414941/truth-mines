# The signed replica estimate XXXVI. A second positive low list, diagonal pairs and the periodic Wilson interval through 1.19703

Consider ordinary isotropic 4D SU(2) Wilson at fixed cutoff on periodic boxes. Write
\[
        w= Z_b(3,4^3)/\sqrt{Z_b(6,4^3)}-1
\]
with a common normalization per site. I obtain the following extension of V. The numerical columns are for the **unmodified** Wilson test. The last column is a separate allowance for the matched log comparison in §6.

| b interval | w upper | log gap lower | matching ε |
|---|---:|---:|---:|
|1.19652–1.19674|.020637|.069|.00032|
|1.19674–1.19688|.020799|.046|.00017|
|1.19688–1.19697|.020904|.024|.000068|
|1.19697–1.19700|.020934|.009|.000040|
|1.19700–1.19702|.020958|.008|.000016|
|1.19702–1.19703|.020969|.008|.000005|

Use Theorem 55.1 at .020655, .020800, .020910, .020950 and .020970 respectively, the last twice, or use just .020975 and .001 throughout. These are lower bounds on every integer spatial cube of side at least four, hence also in every thermodynamic vacuum limit with these periodic data. Together with V this gives the fixed-lattice interval **[0,1.19703]** with rate at least .001. This uses spatial propagation after the short-time test. It does not assume a one-cube flat-boundary implication or monotonicity in b. Entry from the scaling window remains open.

## 1. Diagonal pairs

I keep the high-degree costs, the first positive low list L and the variational lower bound of V. The starting decomposition is paired paths §5, with the endpoint inputs in V §1. On the spatial Wilson probability \(\mu_h\), let P denote projection off constants. Use full defining traces \(\chi_\gamma\) on the 240 simple cycles of length four, of which 192 are squares. Put
\[
       B_4=\sum_\gamma\chi_\gamma\otimes\chi_\gamma,\quad
       x=I_2(H)/I_1(H),\quad y=I_3(H)/I_1(H),\qquad 1.19\le h\le H
\]
for a kinetic endpoint \(H=1.19,1.20\). Use the pointwise square \(\alpha_0 x^8 B_4^2/2\), \(\alpha_0=1.02\), for the products of four-strand cycles in eight §3. The distinct terms have exactly the previous prices including all assignments sharing an edge. For a diagonal term the compressed vector \(P\chi_\gamma^2\) equals \(P\chi_{2,\gamma}\), twice-spin 2. The actual coefficient of that projector before normalization of the spatial vectors is \(y^4\), since all four edges have that spin. At each endpoint \(y<.69 x^2\), so \(y^4<\alpha_0 x^8/2\). Thus the same majorant **already includes all 240 doublings**. Drop their entire separate price.

## 2. A lower bound on the constant coefficient of the neutral product

The same price units as V apply. Divide by .96 here and restore the factor outside. For two independent samples write
\[
 B_4=A+Y+\sum_{i=1}^3 W_i,\qquad A=192(2q(h))^2,\quad q(h)=I_2(h)/I_1(h).
\]
Here \(Y+A\) sums the products of square traces, and \(W_i\) the products of the 16 straight winding traces in direction i. The coherent terms are in L. The compressed neutral remainder at degree eight is the compression of
\[
         K_8=\frac{\alpha_0 x^8}{1.92}\left(Y^2+\sum_i W_i^2\right).
\]
Winding parities distinguish all other terms. Write \(n=192,\ m=\mathbf E\chi_p,\ u=m^2,\ \Phi=\sum_p\chi_p\) and \(\Sigma\) for the one-sample covariance matrix of these n traces. By independence,
\[
  \mathbf E Y^2=\operatorname{Tr}\Sigma^2+
      2u\operatorname{Var}\Phi+n^2(u-(2q(h))^2)^2.                           \tag{1}
\]
Use \(G=1.47334572\) from V. Its §4 Bochner computation with **v replaced by G** holds on the entire endpoint interval. Since \(m\ge2q(1.19)\),
\[
  \operatorname{Var}\Phi\ge
         \frac{n(20m)^2}{192+48G+120m^2-160m}>115.
\]
The fraction increases up to \(m=2\). The deleted-face coefficients of V give \(\mathbf E\chi_p^2\ge 1+3I_3(h)/I_1(h)>1.162\). Indeed in the spin-one numerator the constant coefficient is \(a_2\) and \(E_j\ge a_j\ge a_2 a_j\) for \(j\ge1\), with nonnegative deleted-face moments. Thus \(\operatorname{Tr}\Sigma^2\ge n(1.162-u)_+^2\). Using \(u>.316,\ (2q(h))^2<.322\) and minimizing the two squares in (1) gives
\[
       \mathbf E Y^2\ge n^2(.84)^2/(n+1)+230(.316)>207.
\]

Also \(\mathbf E W_i^2\ge16\). It suffices to keep the diagonal terms, since the two-copy cross terms are squares. For each straight winding \(\mathbf E\chi_\gamma^2\ge1\). Slice in its direction on the three-torus, fix temporal gauge and leave the last site transformations unintegrated. Inserting the spin-one character on that line replaces the singlet average at one site by one third of the orthogonal spin-one projection by character orthogonality. These local projections commute and the remaining transfer power is positive. Its trace against their product is nonnegative.

In the old neutral HS bound \(r_0\), the charge a for \(K_8\) is at most \(r_0\), and the degree-ten charge is at most \(r_0-a\). Orthogonal projection in the two variables removes at least \((\mathbf E K_8)^2\) from the squared HS norm. With \(z=255\alpha_0 x^8/1.92\), we can use
\[
    r_0-a+\sqrt{a^2-z^2}\le\sqrt{r_0^2-z^2}.
\]
This works also with the rounded sum \(r_0\) and requires no component price to be rounded down. After summing take the positive absolute value of the signed remainder as in V. The new neutral caps are .05927168 and .06789767. The other product caps are unchanged.

## 3. The plane and the four layers

For the connector comparison use the transfer across a \(4^2\) plane of the three-dimensional spatial probability. Use its normalization, Haar reference, parity estimate and four-layer bounds from spatial Gram, six §§3–7 and mixed §2. Let r bound the second spectral ratio, R the diagonal of the square of the transfer normalized to top eigenvalue one, T the variance multiplier on four layers, and \(K_*\) the kernel supremum before this normalization (with normalized individual kinetic multipliers). Use

| H | x upper | y upper | r | R | T | \(K_*\) |
|---:|---:|---:|---:|---:|---:|---:|
|1.19|.281367|.0543|.020|1.39|1.46|5.56|
|1.20|.283479|.0552|.021|1.42|1.49|6.25|

Here is a short independent calculation of the required constants by those methods. Use all plane Wilson link-sign pieces \(f_L\), with L running over the \(2^{15}\) distinct plaquette boundary masks. The squared Haar norm of a piece is at most \(d_i\) of six §3 for its filling size i, using \(d_{16-i}=d_i\). Write D for the full squared density bound of spatial Gram. For the 64-directed-edge nonbacktracking matrix N, let
\[
      F(z)=\det(I-zN)^{-2},\qquad F_k(z)=\sum_{n\ge k}[z^n]F\ z^n .
\]
The squared-multiplier envelope v takes \(\max_{j\ge1} j (I_{j+1}(H)/I_j(H))^2\) with \(4(H/10)^2\) as a tail bound from 4. For \(n=8,10\) generate coefficients \(c_{nt}\) of F by parity t, using the logarithmic derivative. Precisely, start at \(c_{00}=1\), enumerate rooted cyclically nonbacktracking walks w, and use
\[
            n c_{nt}=2\sum_{4\le |w|\le n} c_{n-|w|,t\oplus w}.
\]
Masks use edges with odd multiplicity. There are 973 and 4384 distinct masks, 26 and 59 orbits, with total coefficients 8208 and 71424 respectively. At these two degrees the matrix entries for Schur comparison vanish unless the two masks differ by a boundary. For filling size i of that difference take
\[
 \sqrt{d_i\min(c_{nt},c_{nu})}\,
 \begin{cases}
    x^n& |t|=|u|=n,\\
    (xH/4)^{n/2}&\text{otherwise}.
 \end{cases}
\]
This is the diagonal pairing and operator estimate of mixed §2. On the first line both masks require only unit spins and one can use x on every occupied edge. Use positive Schur weights constant on the orbits under translations and the dihedral group. Every candidate is evaluated by the maximum quotient on **all** orbits. Denote the two bounds by \(b_8,b_{10}\). Use the operator price \(U=b_8+b_{10}+\sqrt{D F_{12}(v)}\) and the absolute row integral bound \(v_0=\sqrt{D F_8(v)}\) on the part of degree at least eight. With \(B=F_8(H/4)\), the squared row norm of this part is at most \(B U\) by positivity and the diagonal bound.

Use the constant trial floor \(L_0=1+64(.281366)^6\) since \(h\ge1.19\). With the notation M and G for the plane mean and larger of the two plane Gram constants (local notation only), let \(z_R,z_W\) be the maximum row sums from the absolute plane six-cycle bounds, on rectangles and on one orientation of detours. Set \(m_R=2x^2+2x^{14}/(1-x^{14})\). Then use
\[
 \begin{aligned}
 K_* &\ge 1+96x^4+512(H/4)^6+B,\\
 r &\ge (x^4G+x^6\max(z_R,z_W)+U)/L_0,\\
 Z&=x^4\sqrt{96G+(32M)^2}+x^6\sqrt{4(32z_R+96z_W)}+\sqrt{BU},\\
 R &\ge [1+2(32Mx^4+64m_R x^6+v_0)+Z^2]/L_0^2,\\
 T &\ge R(1+2r+2r^2+2r^3+r^4)+4r^2R^2 .
 \end{aligned}
\]
In order these are the absolute kernel, compression, nonconstant row length, full squared row and variance comparisons. For example \(U<.008464,.009372\) and the required R's are below 1.341 and 1.378. The companion checks the d table and all these inequalities from the two endpoints. In the code, floating estimates of ceilings are accepted only after a strict Arb comparison to the reconstructed rational.

## 4. Common output masks of the two four-cycles joined by a link

For the remaining degree-ten doubled-link assignments use ten §4. At the endpoints of the connector g take length-four loops A and B avoiding g, each with 10 choices. These give 19200 assignments. The trace
\[
    F=\operatorname{tr}(A^0 g B^0 g^{-1})
\]
uses traceless parts on both loops. The Haar second and fourth moments are \(3/4,5/4\). The positive kernel on these traces has coefficient \(4x^8y/3\). Use three assignments to the slicing axis.

* When neither loop uses the direction of g, take that direction vertical. These 6912 are called direct. On each layer the horizontal matrix is a traceless quaternion based at the site of g.
* For the remaining planar configurations, 3072 in total, use the normal to the plane. For two marks of relative boundary parity with filling size i, the plane Gram entry costs at most \(\sqrt{5d_i/4}\) by Cauchy. Apply T to the variance.
* On the other 9216 take a direction different from that of g with exactly two traversals. Divide the weight equally when there are two such directions. The two horizontal arms up to reversal consist of a single edge on one side and a single edge with the traceless loop inserted across g on the other side. The latter has five odd letters plus two occurrences of g. The arm is a contraction of quaternion norm at most one. Inserting the full holonomy on the short loop is valid since its scalar part would be killed by the other traceless factor.

For the two groups on a vertical interval apply the common output argument of common parity §2. For two marks write p,r for their masks on one layer and q,s on the other. Let \(t=p\oplus r,\ z=q\oplus s\). The two layers of a kinetic matrix element must give the same output mask
\[
            K=L\oplus t=L'\oplus z .
\]
Sum \(\sqrt{b(L,t,K)b(L',z,K)}\) over L, with zero entry if \(t\oplus z\) is not a boundary. This follows by link-sign orthogonality under Haar and Cauchy on each common output. On either side use the following squared convolution estimates for the tensor of two arms times the plane density piece.

* For nonempty K set
\[
 b(L,t,K)=4d_{i(L)}x^{|K|}
 \begin{cases}
   (1+3x^2)/4&\text{if a private edge is found},\\
   1&\text{otherwise}.
 \end{cases}
\]
Use a private edge when L meets t outside the connector letters occurring twice on this side (no exclusions for the direct group). That edge occurs once in one arm and never in the other. It lies outside K. The first spin projection integrates it to the Haar constant. The gain \(1/4\) in squared norm follows from the four normalized real coordinates as in centered pairs §3. Traceless projection has operator norm one on the quaternion coordinates and does not spoil Bessel's inequality. All remaining spins cost at least two extra strands. For each layer with this gain one can therefore use .558 in the square root of the entry bound.
* For empty K set \(b=d_{i(L)}(c+(4-c)y)\). On the direct group use \(c=4/3\) if the two sites agree and zero otherwise by independent conjugations. At one site the singlet in the tensor of two traceless matrices gives constant projection length at most \(2/\sqrt3\) by averaging the dot product over the three components. In the last group use \(c=1\) for two arms of equal odd length, by the two endpoint singlets. For unequal odd lengths **use zero**. Indeed equality of the endpoint pair follows from K empty and L a boundary. In the \(4^2\) graph this fixes the single edge itself. Cancelling that edge in the relative trace leaves the conjugate of a traceless matrix, with zero trace pointwise. If orientations differ, reverse the arm by the fundamental invariant alternating tensor before this calculation. Every remaining even assignment has at least one nontrivial integer spin, hence price y.

For the group on a plane combine coincident masks when bounding the matrix. In each interval group combine only identical retained labels, including the direct site or the location of the repeated connector. This is legitimate for **entry majorants** by inserting square roots of total weights at both ends, since the upper matrix before combination has proportional rows on each class.

For each family and each center parity in the horizontal plane let M denote that nonnegative entry matrix with its multiplicities. The contributed pair of operator and Schatten 3 bounds before the common coefficient is
\[
       (3-j)\,A\,\big(\operatorname{Schur}(M),\ (4\operatorname{Tr}M^3)^{1/3}\big),
\quad A=\begin{cases}
 T&\text{plane},\\
 2(R+\delta)&\text{interval},
 \end{cases}
\]
where j is the number of odd winding directions. Use \(\delta=K_*[r+r^2(R-1+2\sqrt{R-1})+r^4(R-1)]\) from six §7. Indeed use the opposite-interval covariance bound on each of the two pairs of intervals and Cauchy between them, then add over the \(3-j\) possible slicings for one fixed sector. There are four layers or intervals. Positive Gram eigenvalues allow the cubic trace comparison term by term. No positivity of the entry majorant as an operator is needed.

After adding the three families and multiplying by \(4x^8 y/(3\cdot.96)\), the following **additional positive list** is available in the units of V.

| j | 1.19, operator and Schatten 3 | 1.20, operator and Schatten 3 |
|---:|---:|---:|
|0|.002684, .004814|.003115, .005560|
|1|.000342, .001004|.000392, .001145|
|2|.000024, .000111|.000028, .000126|

The companion counts 828 relative label classes for the open comparison and checks each over 32768 common masks. It sums the cubic trace using row symmetries, verifying any permutation used to identify rows on the entire corresponding matrix.

## 5. Spectral combination

Use V §§1–2 with the following changes.

1. Keep the old L and high B, in particular their operator budgets and the joint squared Hilbert-Schmidt budget \(M^2\) for B. Use the new neutral product price of §2 for the absolute remainder. For the separately added kernel d **delete** .00763339 and .00881131 respectively, as the doublings and connectors are now both included. Keep the separate high tail \(.000122023/f\) and \(.000398372/f\) with f the lower spatial floor from V.
2. For each of the sectors of weight \(j=0,1,2\) with multiplicities \(1,3,3\), use the added positive list of §4 with its own caps \((e_j,f_j)\). The weight-three sector needs only B here. Denote the sorted eigenvalues of the four positive lists by \(x,u,y,z\) in order L, added list, B, absolute remainder. The sum of the sorted lists weakly majorizes the spectrum of the sum. \(t=x+u+y+z\) has scalar price
\[
     t^3-Ut^6\le p_j^2 x^3+k_j^2 u^3+m y^2+q_j z^2+w' .
\]
Use the same grid for the largest B eigenvalue as V. As there only one slot needs the larger y cap and an additive price \(w'\). The independent maximum for the extra variable in the tangent test is at \(\min(e_j,t/k_j)\). Add the new breakpoint and include \(k_j^2 f_j^3\) in the per-sector sum. Use .21 and .109 for U.

The rational Bernstein checks give

| H | cube root upper \(B_*\) | upper \(.96(B_*+d)\) |
|---:|---:|---:|
|1.19|.369093249852|.354432526357|
|1.20|.459997494115|.441931898377|

In particular \(U B_*^3\le.51\cdot .020975\) at both endpoints, and all gauge arguments are below \(1/2\). Use the Orlicz norm of V §1, the two-copy interpolation in \(\log q\) of V §2, and the tilted variational lower bound of V §§3–5 unchanged. The six tilts in row order are .00150, .00150, .00149, .00149, .00148, .00148. Each H at the right end of a trial row obeys \(H+2t<1.20\). Divide the interpolated norm ceiling by the eigenvalue floor F, cube, then use V (1) to obtain the w column. At the last right endpoint the bound with its row floor \(F>1.50353294\) is below .020968897.

## 6. Scope and reproduction

For the **matched** RT-11 test take the integrated log errors of V §6, at most \(\epsilon/2,\epsilon\) after the common per-site subtraction, including seams. The last column checks \((1+w)/(1-\epsilon)<1+.020975\), \(l>.47965\), \(D<.04240\) with the same multiplicative formulas. Use .001 for this relaxed test if the other propagation hypotheses hold. This supplies an allowance for the comparison. It does not prove such a matching or a symmetry property of a general blocked measure.

Run the following beside powerratio.py, slanttrial.py and qbbridge.py of IV–V with python-flint. The fast option omits the connector enumeration. The full check regenerates its own plane bounds and connector prices and verifies the spectral and interpolation estimates. It takes the remaining prior sector and high estimates in V and the periodic propagation theorem as inputs.

    python3 -B -W error bellgate.py
