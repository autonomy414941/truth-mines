# The signed replica estimate XXXVII. Positive insertions, open parity blocks and the periodic Wilson interval through 1.19850

This extends XXXVI in the periodic, isotropic, four-dimensional SU(2) Wilson theory at fixed lattice spacing. The measured quantity is
\[
        w=Z_b(3,4^3)/\sqrt{Z_b(6,4^3)}-1 .
\]
Retain the same normalization per site in both factors. The following intervals are closed. The last column applies separately to the multiplicative comparison of XXXVI §6.

| b interval | w upper | log gap lower | matching ε |
|---|---:|---:|---:|
|1.19703–1.19800|.020466|.076|.00049|
|1.19800–1.19824|.020676|.046|.00029|
|1.19824–1.19835|.020795|.046|.00017|
|1.19835–1.19843|.020890|.024|.000080|
|1.19843–1.19845|.020908|.024|.000065|
|1.19845–1.19848|.020946|.009|.000028|
|1.19848–1.19849|.020956|.008|.000018|
|1.19849–1.19850|.020969|.008|.000005|

The third column uses Theorem 55.1 at .020596, .020800, .020910, .020950 and .020970. This is a lower gap for every integer spatial cube of side at least four and in the associated periodic thermodynamic vacuum limits. In particular the combined fixed-cutoff interval from zero through 1.19850 has rate at least .001. The proof uses the short-period spatial propagation theorem. It requires neither monotonicity in b nor observability from any specified boundary configuration. Matching from the weak regime to one of these tests remains open.

## 1. Inputs and normalization

Keep the decomposition, the high-sector prices, the two positive low lists, the three-lines argument and the trial states of V and XXXVI. Only the signed-product HS budgets change. I use the following archived estimates in addition to those two papers.

* M is *Mixed orientations and plane signs* §§2–4, including the sign-resolved bound on the kinetic kernel and the derivative identities.
* S is *Spatial centered pairs and open charges* §§3–5, including its identification of the real quaternion bundle by adding one spin-half edge.
* T is *Spatial ten strands and paired hexagons* §5. O is *Opposite intervals and two-cut moments* §§4–5. The common-output parity refinement applies to their unnormalized open moments.
* F is *Separate spatial floors and Wilson through 1.18* §2. Use its row variance estimate. Use the endpoint inputs of *The 1.20 endpoint and the Wilson bridge through 1.19285* §2 and the later high table already used in V.

Here and below the kinetic endpoint is \(H=1.19,1.20\), the spatial parameter satisfies \(1.19\le h\le H\). For the interpolation of V the left spatial endpoint is exactly 1.19 and the right one is between 1.19997 and 1.20. Every lower bound used inside the changed estimates is valid for this entire range. No alteration is made to an earlier certificate at an h below 1.19.

These are the additional input ceilings used from the earlier moment tables. They are stated to make a check independent of the rounding of the **old total**.

|H|winding \(w_4\)|one planar rectangle family \(B\)|doubled winding detour \(c_1\)|\(N_2\)|\(N_4\)|
|---|---:|---:|---:|---:|---:|
|1.19|5.951|36.854|103.53|142.60|211576|
|1.20|6.005|37.690|105.773|147.30|229896|

The first three entries are fourth norms. The last two are on an unnormalized open pair of planes before division by the two transfer norms. To reproduce, take the old endpoint calculation of the paired paths and common-output tables, with the original lower constants, including 1.04 in M for the old mixed mark, and the override of the remainder and squared row by the two endpoint rows, as in F. Read the winding fourth root, the rectangle and twice the detour closures of T §5a, the squared Frobenius norm of the refined common six matrix and the common-output fourth moment over the 5984 classes. My checks gave respectively
\[
 (5.950354,36.853456,103.528497,142.597700,211575.541),\qquad
 (6.004783,37.689800,105.772783,147.292033,229895.812)
\]
rounded upward. I also recovered the old neutral charges .0594916792 and .0681276613 rounded upward. These five inputs and the inherited spectral tables are prior finite estimates. The attached scripts regenerate the changed parts.

Slice the spatial \(4^3\) torus into four \(4^2\) planes with two-dimensional Wilson law \(\nu\). Use the Haar-normalized kinetic kernel \(K\), its norm \(\lambda\) on this plane, \(T_0=K/\lambda\), and top unit vector \(\psi\). Write
\[
 x=q(H),\quad q(v)=I_2(v)/I_1(v),\qquad L=1+64(.281366)^6\le\lambda .
\]
For the pair put \(J=T_0\otimes T_0=\Pi+Q\), \(\Pi=|\Psi\rangle\langle\Psi|,\ \Psi=\psi\otimes\psi\). The squared row bound R of F for \(T_0\) implies \(\|\Psi\|_\infty\le R\) and a row \(L^2\) bound R for J and Q. Use \(\|Q\|\le r\). The trace denominator is at least one.

## 2. Plane estimates

Retain in M §2 the degrees 8, 10 **and 12** by their parity masks. For the last degree the determinant has total coefficient 803616 on 17773 masks in 233 orbits. We generate the logarithmic derivative counts by a fixed initial directed step and the 128 plane symmetries, two for each directed edge. Thus the factor two in the logarithmic derivative of the reciprocal determinant square is already present. The direct counts at degrees 4, 6, 8, 10 are 96, 512, 8208, 71424. Bound the diagonal tail at the squared-multiplier envelope \(v\) of M by logarithmic differentiation of the Bass product, through Euler order four. Use the common simple cycles improvement of M for the Schur bounds. No convergence of a weight iteration is needed.

Let \(U_i\) bound the unnormalized remainder starting at 8 with multiplier \(n^i\), i from 0 to 2. For \(K_{\max}\) use the original pointwise bound before division. Use F for the squared row with the separate mean and variance. In particular the square of the nonconstant part of the row uses \(x^4\sqrt{96G}\) for degree four, where \(G=\max(G_p,G_w)\). The resulting bounds are

| H | \(U_0\) | \(U_1\) | \(U_2\) | R | r | \(K_{\max}\) |
|---|---:|---:|---:|---:|---:|---:|
|1.19|.006535|.05994|.57508|1.262905|.017279|5.551|
|1.20|.007219|.06646|.64059|1.288291|.018462|6.242|

The single-plane paired moments through order eight use the signed expansion of S. The program takes the Wilson character moments on 100 cells of [1.19,1.20], then expands the sixteen-face sum by multiplicities. On t distinct faces the two-copy correction to the product law is bounded in absolute value by \((1-x^{16-t})^{-2}-1\) times the product of absolute moments, by the two-dimensional face formula of S. The leading-vector moments follow from M §4 with the new constants.

## 3. Mixed orientations and a midpoint bound

As in M, let \(X,Y,Z\) be the three orientation sums of \(\chi_p\chi'_p-m^2\) on two independent spatial samples, \(m=2q(h)\). All defining traces are full traces. Let \(B_v=Y+Z,\ C_v=Y-Z\). Slice perpendicular to the X planes, so \(X=\sum_{i=0}^3 f_i\) has one paired horizontal mark f at each vertex. Use
\[
 \mathbf E(X+Y+Z)^4=3\mathbf EX^4+12\mathbf EX^3B_v+
      (27/2)\mathbf EX^2(B_v^2-C_v^2/3).
\]
Use \(A,C\) for the first vertical edge operators of \(B_v,C_v\). On one edge subtract the scalar \((2/3)32(P_0^2-m^4)J\) from the second insertion \(B_v^2-C_v^2/3\) there and call the residual D. Here
\[
 H_j=2j/h+2I_{j+2}(h)/I_{j+1}(h),\quad
 P_j=4+4j(j+2)/h^2-6H_j/h
\]
are the first and second symbols of M.

Use \(0\le H_j-m\le b_n j\) on a one-copy label of total degree n, with \(b_4=b_6=1.51,\ b_n=1.681\) above 6. At degrees four and six the nonzero link labels are all one. The script verifies the tighter bound there with the adjacent Bessel quotient. Put
\[
 a=x^4(G+16M^2),\quad z=x^6\max(z_R,z_W),
 \quad Z_i=\big[1.51^i(4^ia+6^iz)+1.681^i U_i\big]/L,\qquad i=1,2 ,
\]
where M in a formula is the elementary trace mean ceiling and \(z_R,z_W\) are as in M §3. In bounds below take \(m_+=2x\).

For two totals n and l let \(u=b_n n,\ v'=b_l l\), zero on constants. At a link let \(d_e=H_jH_k-m^2\). The proper path counting of M gives \(j\le n/4,\ k\le l/4\), whence
\[
 0\le\sum_e d_e\le m_+(u+v')+uv'/4.
\]
The symbols are compared before congruence by the density. Hence
\[
 0\le A\le a_1 I,\qquad -a_1I\le C\le a_1 I,\qquad
 a_1=2m_+Z_1+Z_1^2/4.
\]
For a repeated mark the residual symbol before its factor \(2/3\) is \(P_jP_k-P_0^2-2m^2d_e\). The estimate of M §3 for its excess above \(d_e^2\) vanishes for two positive labels and for a single unit label. The latter is checked using
\[
 d_-=2q(1.19)\left(2/1.20+2I_3(1.19)/I_2(1.19)-2q(1.20)\right),\qquad
 \Delta=12(q(1.20)-I_3(1.19)/I_2(1.19))/1.19.
\]
Indeed \(P_0\Delta<d_-^2+2(2q(1.19))^2d_-\). For the upper bound keep the previous excess price for all higher degrees. For a lower bound discard all distinct pairs, whose coefficients are positive, and use \(P_j\ge P_0\). Consequently
\[
 -\tfrac43 m_+^2 a_1 I\le D\le a_2 I,\quad
 a_2=2m_+^2(Z_2+Z_1^2)+m_+Z_1 Z_2+Z_2^2/16+
       \frac{4(1.167)U_2}{3(1.19)^2L}.
\]
Here the squared part expands the square of the preceding bound on the sum of the d's. The row bounds in M §3 use the same factors 1.51 and 1.681 on the respective degrees. Write S for either first insertion's absolute row integral bound.

For a nonempty path between leading states use the usual product bound with the two endpoint \(L^2\) norms and the internal suprema. If an operator E on it lies between \(-l I\) and \(h'I\), \(0\le l\le h'\), use also
\[
 |\langle U,EV\rangle|
 \le \tfrac12(h'-l)|\langle U,V\rangle|
        +\tfrac12(h'+l)\|U\|\|V\| .
\]
Delete that edge in the first summand and add the two incident powers of f. Iterate on shorter paths. This keeps, for example, a signed third moment when powers one and two meet. It applies to A with \(l=0\), and to D with \(l=4m_+^2a_1/3\). It is not used on C. Also use the exact zeros at Q adjacent to an unmarked leading endpoint.

Here are the other rules for the short trace recursion in wallmark.py. Expand any unmarked J as \(\Pi+Q\), splitting at each \(\Pi\). Without a leading projection allow assignment of every nonzero power to an incident bare edge J or Q. A bare edge carrying powers i,j costs at most \(R\sqrt{M_{2(i+j)}}\) in HS by weighted arithmetic-geometric mean, with \(M_s\) the bare horizontal moment bound. Use at least two HS factors, filling with unassigned bare edges at price R and choosing the largest operator bounds to replace. Use operator bounds elsewhere. Minimizing among the legal estimates preserves the inequality.

If two adjacent first insertions of the same kind E have a marked junction, use for that pattern the unexpanded trace. With \(g(u)=\|EJ(u,\cdot)\|_2\) one has \(\|g\|_\infty\le SR,\ \|g\|_2\le a_1 R\). Thus
\[
 \|f E J\|_{\rm HS}^2\le R^2\min(S^2 M_2,\sqrt{M_4}S a_1).
\]
For one power at the junction and one elsewhere use this square root times \(a_1 R\sqrt{M_2}\) by the two HS cut. All these estimates use absolute values only **after** the stated symbol comparisons. Expand the horizontal powers by their multinomial coefficients. For each placement of two distinct marked edges charge A and C separately with weights 1 and \(1/3\). For a repeated edge restore the subtracted constant. The resulting fourth roots p of the complete neutral square sum are below 25.060 and 25.540.

## 4. Open charged tail

Use the matrix kernel on the equivariant quaternion space of S §5, with fixed opposite corners of one face as endpoints. Let \(L_{kt}\) denote its part of degree k and parity t on product Haar. Write \(c_{kt}\) for the coefficient for one fixed-end nonbacktracking walk times the reciprocal determinant square, retaining XOR of all the edges. The factor four in the open diagonal majorant of S is **outside** c. The proof with the extra spin-half edge respects parity, including contractions at repeated links. Thus
\[
 \|L_{kt}\|\le x^k,\qquad
 \operatorname{tr} L_{kt}(U,U)\le 4c_{kt}(H/4)^k,\qquad
 \operatorname{tr} L_{kt}^2(U,U)\le4c_{kt}v^k .
\]
The last estimate uses the squared-multiplier envelope v, which need not equal \(xH/4\).

Let \(g_0\) be the plane density and \(g_i\) its component of sign parity \(i=t\oplus s\). Let \(d(i)\) bound \(\|g_i\|_2^2\) as in M. It vanishes off boundaries. In \(\operatorname{Tr} L_{kt}g_0 L_{ks}g_0\) both multipliers may be replaced by \(g_i\), by sign symmetry on each side. For \(c=c_{kt},c'=c_{ks}\) we have
\[
 0\le\operatorname{Tr} L_{kt}g_0 L_{ks}g_0
 \le 4d(i)\min\!\left\{\min(c,c')(xH/4)^k,\sqrt{cc'}\,v^k\right\}.       \tag{1}
\]
For the first alternative bound one positive operator in norm and integrate the other diagonal. For the second use HS Cauchy on \(L_{kt}g_i\) and \(L_{ks}g_i\), whose squared costs involve the **squared** diagonals. Pairing \(\min(c,c')\) directly with \(v^k\) is unjustified.

Sum (1) for the HS square at each k. For the operator at k equal to 6 or 8 use also weighted scalar Schur on the square roots of (1) as in M, since these are HS bounds on the blocks \(\sqrt{L_{kt}}g_0\sqrt{L_{ks}}\). The three open degrees give respectively 136, 888, 4746 masks with total c equal to 318, 3256, 44538. Above 10 return to S with the first five even terms subtracted. To check the whole walk series use its Fourier sum on the \(4^2\) torus,
\[
  \frac{1-v^2}{16}\sum_{u,w\in(1,0,-1,0)}
       \frac{uw}{1-2v(u+w)+3v^2}
\]
with multiplicities. This is the off-diagonal matrix element of the nonbacktracking walk generating function, obtained from the adjacency recurrence with four returns removed at length two.

There is a separate row saving on input \(V_Q\), the unit quaternion of the right-angle path Q. In degree k the price is at most
\[
          2\sum_t\sqrt{c_{kt}v^k d(t\oplus Q)} .
\]
This follows by Cauchy on the Haar row, since \(g_0 V_Q\) projects to the indicated density parity. Use ordinary Haar Cauchy in the tail. Take the minimum with the old row cost. This is solely for that input. In particular we do not apply the saving to an absolute row integral.

For the charged remainder on \(\nu\), summing the degree prices gives
\[
\begin{array}{c|ccc}
 H&{\rm HS}&{\rm operator}&{\rm row\ on\ }V_Q\\
 1.19&.059560&.041208&.061112\\
 1.20&.063990&.044523&.065621
\end{array}
\]
rounded upward. In O §4, inside the first HS bound use twice the first entry for the charged remainder. For the leading endpoint \(L^2\) bound use \(2\sqrt{Y_6\,{\rm operator}}\) by positivity, with \(Y_6\) as in S. In the sup bound applied first to 1 use twice the last entry. Keep the full cost for \(\psi-1\) and for the absolute row integral.

## 5. The two opposite doubles

Use O §5 on the doubled charged marks. In that notation \(A_j\) inserts the j-th power of the open mark on J prior to integration over the vertical links. Retain the two factors of \(\lambda\) in the normalization. Write
\[
 H_2=K_{\max}\sqrt{N_4}/L^2,\qquad P_2=\sqrt{R^3 N_4}/L .
\]
Indeed \(\|A_2\|_{\rm HS}\le H_2\) by conditional Cauchy with \(J\le K_{\max}^2/L^2\) and the integral of \(A_4\) at most \(N_4/L^2\). Also \(\|A_2\Psi\|\le P_2\) by outgoing Cauchy, using the row integral bound R and \(|\Psi|\le R\). Use
\[
 F=R^2 N_4/L^2,\quad
 G'=\min\{F,(R^2N_2/L^2)^2+2rP_2^2+r^2H_2^2\}.
\]
These bound a quadruple and the two opposite doubles. For the latter expand **both** J in \(\operatorname{Tr}(A_2 J A_2 J)\), bounding the two mixed terms by \(r\|A_2\Psi\|^2\) each. The original F bound uses the complementary kernel \(J^3\), bounded by \(R^2\).

Keep the other cut patterns of O §5, now with \(N_4/L^2\) in the weighted Hölder estimate, \(P_2,H_2\) for the marked bounds, and \(F,G'\) above. The norm of the sum on one orientation is below 65.899 and 68.876. Thus by T §5 the full c₀ ceilings may be taken to be 308.26 and 319.70. The code uses the unrounded upper roots.

## 6. Neutral compression and propagation

Take \(a=1.02x^8/.96,\ d=1.06x^{10}/.96\). Spend the constant coefficient 255 from XXXVI §2 **on the degree-eight term alone**. In the neutral block its compression cannot cost more than the square root of its HS square less the square of this constant entry with its coefficient. The degree-ten product can then be added in HS. The three charges, with the second and third per individual sector, are at most
\[
 \begin{split}
 R_0&=\sqrt{[a(p^2+3w_4^2)/2]^2-(255a/2)^2}+d(pc_0+3w_4c_1),\\
 R_1&=a p w_4+d(pc_1+w_4 c_0),\\
 R_2&=a w_4^2+2d w_4 c_1.
 \end{split}
\]
This use of the projection does not rely on a sign for the degree-ten mean. All changed product charges are on the reference probability, as required for the comparison of V.

| H | neutral | weight one | weight two | U in the scalar dual | endpoint norm ceiling |
|---|---:|---:|---:|---:|---:|
|1.19|.047240|.021432|.005709|.231|.344195507297|
|1.20|.053137|.023896|.006299|.119|.429109020162|

The dual is the two-list inequality of XXXVI with the indicated new R charges. It is verified by rational Bernstein subdivision. Apply V (2) at the right endpoint of each interval for the norm upper and V's variational trial for the lower eigenvalue bound with tilts
\[
       10^{-5}(99,87,82,78,77,75,75,74)
\]
in order. The p of V (1), the cube of the norm-to-floor ratio, lies above .0204 on every **row of bounds**. The last row has floor above 1.50707855 and w upper below .020968149. In the last column of the opening table use the integrated log discrepancies of XXXVI §6 after a common per-site subtraction, including the seams. Every row checks \((1+w)/(1-\epsilon)<1+.020975,\ l>.47965,\ D<.04240\) under that comparison. The relaxed rate .001 needs the other matched propagation hypotheses. The small numerical headroom supplies an allowance. Estimating the physical RG error is a separate problem.

## 7. Reproduction

Run with python-flint and assertions next to the scripts of IV, V and XXXVI. The check needs no numerical eigensolver or conic solver.

    python3 -B -W error wallgate.py
