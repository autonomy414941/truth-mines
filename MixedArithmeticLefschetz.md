# Mixed hard Lefschetz at totally real ample classes in all dimensions

Paper proof. The argument works over an algebraically closed field of arbitrary characteristic. It uses ordinary rational hard Lefschetz for intersection cohomology on a graph. No lifting, initial inverse correspondence, or conjectural sign is required. It extends the one-step result of totally-real-lefschetz-w-4c91.md by a different geometric construction.

## 1. Statements

Let X be smooth connected projective of dimension n. Work in geometric etale cohomology over \(\overline{\mathbf Q}_\ell\) for an invertible prime, suppressing Tate twists. Let U be a rational subspace of the numerical divisor space containing an ample class. These divisor classes act on cohomology. Fix \(0\le i<n\), and put \(d=n-i\).

**Theorem (mixed arithmetic hard Lefschetz).** Let K be any totally real number field. Let \(L_1,\ldots,L_d\in U\otimes K\) each have ample image in \(U_{\mathbf R}\) at **every** real embedding. Fix any embedding of K into \(\overline{\mathbf Q}_\ell\). Then
\[
 v\in H^i(X),\quad L_1\cdots L_d v=0,\quad
 D_1\cdots D_{d+1}v=0\quad\text{for all }D_j\in U
 \quad\Longrightarrow\quad v=0.                                        \tag{1}
\]

The product gives an isomorphism from \(H^i\) to \(H^{2n-i}\) whenever \(H^{i-2}(X)=0\), by Poincaré duality. In particular it works on **degree three of every smooth projective variety of dimension at least four with \(b_1=0\)**, with no lifting or standard conjecture. In the stated range the vanishing criterion for \(i\ge2\) can only occur in odd degrees by the existence of ample powers. A separate application in all dimensions gives the full result in degree two assuming D for one-cycles, with a recent preprint input in positive characteristic explained at the end. Together these statements give mixed hard Lefschetz in all degrees on threefolds and on fourfolds with \(b_1=0\) with that input.

For rational ample weights the ordinary mixed theorem is immediate. Cut successively by sufficiently divisible general representatives of \(d-1\) weights, use weak Lefschetz and its dual, and apply rational hard Lefschetz with the last weight. In characteristic zero all real ample weights are treated by the classical mixed Hodge–Riemann theorem. Here the issue is irrational coefficients in positive characteristic, including in nonalgebraic odd cohomology.

Write V for the joint annihilator in (1). The strategy is to realize an exact rational matrix with entries in \(\operatorname{Sym}^d U\) on copies of V. A pair of sections over X produces a copy of V with an independently chosen diagonal entry \(\prod_\nu R_{j\nu}\). To vary the d factors independently we use a sequence of centers over each marked fiber. Small corrections from extra blowups realize prescribed sums of products of d ample rational divisors, including the off-diagonal entries. All approximations are for strict inequalities. There is no appeal to preservation of nonsingularity by a limit.

## 2. The geometric setup

Use \(k=[K:\mathbf Q]\) pairs of points. On \(S=\mathbf P^1\times\mathbf P^1\) choose k distinct fibers \(C_j\) of the first projection and on each choose two distinct points \(p_j^+,p_j^-\). Let \(A\) have bidegree \((1,1)\). Take all marked second coordinates distinct. Use the same letter for classes and their pullbacks when clear.

On X choose a rational ample H in U, and smooth very ample divisors \(D_{jr}\), \(1\le j\le k,\ 1\le r\le d\), of classes in U in general position. Over each fiber \(C_j\) start with \(S_{j0}=X\times C_j\). At stage r blow up
\[
              S_{j,r-1}\cap D_{jr},
\]
where the second divisor is pulled from X, and let \(S_{jr}\) be the new strict transform and \(F_{jr}\) the exceptional divisor. This operation is independent for different j. All such transforms remain isomorphic to \(X\times C_j\), since the center is Cartier there. Write \(F_{jr}\) for total pullbacks in subsequent blowups. Thus \(S_{jr}\) has class \(C_j-\sum_{l\le r}F_{jl}\). In local coordinates with \(y=0\) defining \(C_j\) and \(x_r=0\) defining \(D_{jr}\), near the strict transform the resulting chart is
\[
                    y=x_1\cdots x_r w .
\]
We allow local equations which are units off the corresponding divisors. This also shows that each center is cut out transversally by the two indicated divisors and \(F_{jr}\) restricts to \(D_{jr}\) on the final transform.

Call the resulting variety Y. In Y blow up the disjoint sections \(X\times p_j^\pm\) in \(S_{jd}\) to obtain \(Y'\), with exceptional divisors \(E_j^\pm\). For positive rational coefficients fixed below put
\[
 \begin{split}
 M_{0\nu}&=H+A-\sum_{j,r} c_{\nu r} F_{jr}-a\sum_{j,\pm}E_j^\pm,\\
 B_j&=E_j^+-E_j^-,\qquad
 R_{j\nu}=H-\sum_r(c_{\nu r}-a)D_{jr}.
 \end{split}
\]
The base before correction satisfies the exact identities
\[
 M_{0\nu} B_j=B_j R_{j\nu},\qquad
 \left(\prod_\nu M_{0\nu}\right)B_j=B_j\prod_\nu R_{j\nu}.             \tag{2}
\]
Indeed a section on Y is cut out transversally by \(S_{jd}\) and the horizontal fiber through its marked point. The two section classes on Y are equal, and their common normal bundle on X is \(\mathcal O(-\sum_rD_{jr})\oplus\mathcal O\). With \(\xi=c_1(\mathcal O_E(1))\) on the bundle of normal lines and e the exceptional inclusion, excess intersection gives
\[
                   e_*\xi=[\text{section}]+\big(\sum_rD_{jr}\big) E
\]
where the section class is pulled back. On E the weight \(M_{0\nu}\) restricts to \(H-\sum_r c_{\nu r} D_{jr}+a\xi\). The two section terms cancel on subtraction, giving (2) with the indicated positive a correction.

We next use a fixed finite collection of pairs of curves on S. A label s specifies either a singleton \(J_s=\{j\}\) or a pair \(J_s=\{j,l\}\) of distinct indices. Take smooth graphs \(G_s^\pm\) of maps from the first line to the second of the same fixed degree, say three. They meet the marked points exactly at \(p_j^\pm\) for \(j\in J_s\), respectively. These are open choices with at most two values prescribed on distinct fibers, so such graphs exist in all characteristics. For example prescribe values of a pair of binary cubics at those points, then choose the remaining coefficients generally to avoid common zeros and the other finitely many forbidden values. The graphs are transverse to every \(C_j\). Use as many labels of either type as needed.

For each signed label \(s,\pm\) take a smooth complete intersection \(P_s^\pm\subset X\) of d very ample divisors with classes
\[
 U_{s1},\ldots,U_{sd}\in U,\qquad Z_s=\prod_{\nu=1}^d U_{s\nu}.
\]
Use independent general representatives for the two signs with the same ordered classes. Choose all divisors on X, including the \(D_{jr}\), to meet transversally, allowing empty intersections, by successive very ample Bertini. In particular the complete intersections over distinct signed labels are general relative to one another.

Let \(\Gamma_s^\pm\) be the strict transform of \(X\times G_s^\pm\) in \(Y'\). It has class
\[
 \Gamma_s^\pm=G_s^\pm-\sum_{j\in J_s}E_j^\pm .
\]
In Y the graph product is blown up successively at the \(D_{jr}\) over the section of the graph above \(C_j\), each time on the current strict transform of that section. No \(F_{jr}\) is subtracted in the divisor class, since a graph contains no entire center. At the end it contains the selected marked sections as Cartier divisors. Indeed near the strict transform of \(X\times C_j\), with z the other local surface coordinate and the graph written \(z=f(y)\), its equation is \(z=f(x_1\cdots x_r w)\) at stage r. At a selected marked point use \(f(0)=0\). The next center has local equations \(x_{r+1}=w=0\) and meets the graph transversally. The final selected section on Y is \(w=z=0\). Thus blowing up the sections leaves the graph transform isomorphic to the iterated blowup just described. By the same local equations and transversality on X,
\[
 T_s^\pm= \Gamma_s^\pm\cap (\text{inverse image of }P_s^\pm)
\]
is a smooth complete intersection of codimension \(d+1\) on \(Y'\), an iterated blowup of \(P_s^\pm\times G_s^\pm\) along the corresponding centers. We distinguish the symbol \(Z_s\) for the product class on X from the signed centers \(T_s^\pm\) on \(Y'\).

Blow up each signed center **individually** on \(Y'\). Take W to be the reduced closure of the common open set in the fiber product of these individual blowups over \(Y'\), and let \(\pi:W\to Y'\) be the projection. This is an integral projective variety of dimension \(n+2\). Write \(Q_s^\pm\) for the pullbacks to W of their exceptional divisors. We use
\[
 M_\nu=M_{0\nu}-\delta\sum_{s,\pm} Q_s^\pm,\qquad \delta>0\text{ rational}.
\]
We will verify ampleness in Section 5. W need not be smooth, and no transversality between the various graphs on \(Y'\) is required.

## 3. The exact matrix

For each label put \(b_s=\sum_{j\in J_s} e_j\in\mathbf Q^k\) in the standard basis. With G either graph of this label let
\[
 \lambda_s=A.G-a|J_s|,\qquad \kappa_s=G^2-|J_s|,\qquad
 w_s=\frac{\delta^{d+1}}{d\lambda_s-\delta\kappa_s}.
\]
For small a and \(\delta\) all denominators are positive.

**Claim.** If all \(M_\nu\) are ample, the matrix of degree-d classes
\[
 \mathcal Q=\operatorname{diag}(\prod_\nu R_{j\nu})_{j=1}^k
             -\sum_s w_s Z_s b_s b_s^t                                \tag{3}
\]
has zero kernel on \(V^k\), acting with values in \(H^{2n-i}(X)^k\).

We record two vanishing facts. For \(v\in V\), restriction to any smooth complete intersection of at least \(d+1\) of our general divisors on X is zero. Indeed for \(d+1\) such divisors the dimension is \(i-1\) and Gysin on degree i is injective by weak Lefschetz and duality in degree \(i-2\). Its value on the restriction is zero by (1). If \(i=0\) the intersection is empty. For \(i=1\) restriction to those points in degree one is zero directly. Further restrictions also vanish. Next, on \(P=P_s^\pm\) one has \((Dv)|_P=0\) for \(D\in U\), by Gysin injectivity in degree \(i+2\) and the same dual degree. These statements apply to cohomology with the stated coefficients.

On the signed center, classes from \(H^i(X)\) will still be denoted v. Let p be the pullback of the class of a point of the graph. Every exceptional divisor from blowing up \(P\times G\) above \(D_{jr}\cap P\) has zero product with v, since v restricts to zero there. The restriction of \(E_j^\pm\) for a marked point on G is the strict transform of the corresponding section over P, hence differs from p by a combination of such exceptional divisors. The other section divisors are disjoint. It follows that
\[
 B_j v|_{T_s^\pm}=\pm(b_s)_j p v,\quad
 M_{0\nu} v|_{T_s^\pm}=\lambda_s p v,\quad
 c_1(N_s^\pm)v=\kappa_s p v,\quad c_q(N_s^\pm)v=0\quad(q\ge2),           \tag{4}
\]
where \(N_s^\pm\) is the normal bundle in \(Y'\). For the last two identities use its splitting given by the defining d divisors from X and \(\Gamma_s^\pm\), and the displayed formula for the graph class. Also \(p^2=0\).

Suppose \((v_j)\in V^k\) is in the kernel of (3), and put
\[
 x=\sum_j B_j v_j,\qquad u_s=\sum_{j\in J_s} v_j.
\]
On W in degree \(i+2\) take the ordinary cohomology class
\[
 y=\pi^*x+\sum_s\frac{\delta}{d\lambda_s-\delta\kappa_s}
                    (Q_s^+-Q_s^-)u_s .                                \tag{5}
\]
All mixed terms in \((\prod_\nu M_\nu)y\) involving two distinct signed exceptional divisors vanish. Here and below, if a divisor is supported on a closed set, its first Chern class has a lift to cohomology with supports there, by triviality on the complement. A product of two such lifts is supported on the intersection. Multiplication of a supported class by an ordinary class factors through restriction of the latter to the support, by the projection formula for the closed immersion (equivalently the cohomology of the extraordinary restriction). The intersection here maps into the intersection of two of the independently chosen complete intersections on X. This is contained in an intersection of \(d+1\) of our divisors, since \(2d\ge d+1\). Thus every \(v_j\) restricts to zero there, including for the two opposite signs of a single label. This step works on singular W.

Compute the pure terms on one individual blowup and pull back to W. Suppress pullback notation, write Q for its exceptional divisor, e for the exceptional inclusion and \(\xi=c_1(\mathcal O_Q(1))\) for the dual normal-line class. Write \(\epsilon=1,-1\) for its sign. The change from \((\prod_\nu M_{0\nu})x\) in \(\big(\prod_\nu (M_{0\nu}-\delta Q)\big)x\) is
\[
 -\epsilon\delta^d e_*(\xi^{d-1} p u_s),
\]
by (4), \(Q^q=e_*((-\xi)^{q-1})\) and \(p^2=0\). Moreover
\[
 \big(\prod_\nu (M_{0\nu}-\delta Q)\big) Q u_s
 =\delta^d [T_s^\pm]u_s+
   \delta^{d-1}(d\lambda_s-\delta\kappa_s)e_*(\xi^{d-1}p u_s).
\]
Indeed the excess formula for the pullback of the center class is the pushforward of \(\sum_{j=0}^d \xi^{d-j} c_j(N_s^\pm)\), and each weight restricts to \(M_{0\nu}+\delta\xi\). All d restrictions have the same action on the relevant center classes by (4). Thus the coefficient in (5) cancels the exceptional output. The remaining contribution is \(\epsilon w_s[T_s^\pm]u_s\). Subtracting the two signs leaves \(-w_s Z_s\sum_{j\in J_s}B_j u_s\), since the graph classes on S coincide. By (2) the entire answer is \(\sum B_j(\mathcal Q v)_j=0\).

Here are details on singular W. If \(v_j\ne0\), take \(w\in H^{2n-i}(X)\) pairing nontrivially with it. Then
\[
                 \int_W y\,\pi^*(B_jw)=-2\int_X v_j w\ne0
\]
by the codimension-two section blowup formula. Each Q correction integrates to zero by factoring through its smooth individual blowup, where the exceptional divisor has zero pushforward. Pullback of a top-degree class by the proper birational maps preserves the integral, by computing with a point in a common smooth open.

The natural map from ordinary cohomology to intersection cohomology is an ordinary cohomology module map preserving the top integral. For a direct construction put \(b=\dim W\), let j denote the inclusion of a smooth dense open, and use perverse normalization. The constant complex \(\mathbf Q_\ell[b]\) is perverse-nonpositive and the canonical map to its perverse degree zero followed by the quotient onto \(j_{!*}\mathbf Q_\ell[b]\) gives the unit map. The quotient follows by applying perverse degree zero to \(j_!\to\mathbf Q_\ell[b]\to Rj_*\) with the constant open coefficients shifted by b: the first induced arrow is onto since the complement has smaller dimension, and the image of the composite is the intermediate extension. On the smooth open it is the identity. The trace statement follows by a smooth point, or top compactly supported cohomology of this open. Thus the displayed integral detects a nonzero image of y in intersection cohomology.

We use the geometric intersection complex case of rational hard Lefschetz (Beilinson–Bernstein–Deligne, Théorème 5.4.10 and the usual spreading argument). Its mixed form here follows by cutting with general members of sufficiently divisible multiples of the first \(d-1\) ample weights. For a general hyperplane the shifted restriction of the intersection complex is the intersection complex of the section, by generic restriction using the universal hyperplane. Weak Lefschetz, from Artin vanishing on the affine complement, gives isomorphisms in degree \(i+2\) through these cuts, since the final dimension is \(i+3\). Dual Gysin gives the corresponding isomorphisms back. Their composition with the remaining single hard Lefschetz map is the product of the weights, up to the nonzero multiple. This uses only geometric intersection complexes. It contradicts \((\prod_\nu M_\nu)y=0\), proving the claim.

## 4. Exact arithmetic realization

In this section the divisors on X are first chosen as rational numerical classes. At the end we scale **all** of them by one common integer, leaving the data on S and the blowup coefficients unchanged. Put
\[
 L_{j\nu}=\sigma_j(L_\nu),\qquad P_j=\prod_{\nu=1}^d L_{j\nu}.
\]
Choose H rational with \(H-L_{j\nu}\) ample for every pair of indices. We first fix the coefficients \(c_{\nu r}\). Write \(C^0_{\nu r}=1\) on the diagonal and \(\epsilon>0\) off it. For sufficiently small fixed rational \(\epsilon\), all entries of the d-tuples of divisor classes
\[
            (C^0)^{-1}(H-L_{j\nu})_{\nu=1}^d
\]
are ample, by continuity at the identity matrix. Choose fixed positive rational numbers \(\gamma_r\) decreasing sufficiently rapidly, and sufficiently small overall, so that
\[
 c_{\nu r}=C^0_{\nu r}\gamma_r,\qquad
 \sum_{l>r} c_{\nu l}<\tfrac12 c_{\nu r},\qquad
 A-\sum_{j,r}c_{\nu r} C_j\text{ is ample for every }\nu.               \tag{7a}
\]
This is possible by choosing their successive ratios small relative to \(\epsilon\). For a small rational parameter t put
\[
 a=t,\qquad \delta=t^2,\qquad \rho=t^3.
\]
Choose a rational vector-space basis \(u_1',\ldots,u_k'\) of K with
\[
 \sigma_h(u_j')=\delta_{hj}-\rho+O(t^4)
\]
using density of the rational span of any field basis under all the embeddings in \(\mathbf R^k\). For small t the approximation ensures linear independence. Define the rational matrix with entries in \(\operatorname{Sym}^d U\)
\[
 Q_{jl}=\operatorname{Tr}_{K/\mathbf Q}(u_j'u_l' \prod_\nu L_\nu).
\]
In any fixed norm it has diagonal \(P_j+O(\rho)\) and off-diagonal \(-\rho(P_j+P_l)+O(t^4)\), with the explicit diagonal correction \(-2\rho P_j+O(t^4)\).

For any two distinct indices use the target
\[
 W_{jl}=-Q_{jl}.
\]
Choose rational ample \(R_{j\nu}=(1+C\rho)L_{j\nu}+O(t^4)\), with C a sufficiently large fixed positive integer. For each j solve the exact d-by-d linear system
\[
                \sum_r(c_{\nu r}-a)D_{jr}=H-R_{j\nu}.
\]
At \(t=0\) the limiting coefficient matrix is \(C^0\operatorname{diag}(\gamma_r)\), so for all small t the matrix is invertible and the rational solutions are ample and bounded in norm, by the fixed initial choice of \(\epsilon,\gamma_r\). Set
\[
 W_j=\prod_\nu R_{j\nu}-Q_{jj}-\sum_{l\ne j}W_{jl}.
\]
Thus \(H-\sum_r c_{\nu r}D_{jr}\) tends to \(L_{j\nu}\), staying uniformly ample. The limits in \(\operatorname{Sym}^d U_{\mathbf R}\) are
\[
 \rho^{-1}W_{jl}\longrightarrow P_j+P_l,\qquad
 \rho^{-1}W_j\longrightarrow (dC+2)P_j-\sum_{l\ne j}(P_j+P_l).
\]
Each limit is interior to the cone of positive combinations of products of d rational ample classes in U. Indeed each real ample factor is a strictly positive combination of finitely many rational ample classes spanning U, by an enclosing simplex in the open cone. Products using one choice from each of the d lists span the symmetric power and occur with strictly positive coefficients in the expansion of \(P_j\). Interior is preserved by sums and by small perturbations, proving the assertion for C large. This argument uses products of d possibly different divisors, which is important in higher codimension.

For each target choose a fixed finite list of products of d rational ample classes spanning the symmetric power and admitting a strictly positive representation of the corresponding limit. Such a list exists by the preceding interior argument, subtracting a sufficiently small sum of spanning products first if necessary. For all small t the rational target \(W/\rho\) has a representation in this list with strictly positive rational coefficients bounded above and below independently of t. Indeed perturb a strictly positive representation by a right inverse of the surjective linear map, then approximate inside the rational affine fiber. Use one label s of the indicated type per product in this fixed list.

For each label assign the d classes \(U_{s\nu}\) by multiplying the corresponding d rational factors by positive rational scalars with product chosen to give exactly
\[
 w_s Z_s=\rho\,(\text{assigned coefficient})(\text{assigned product}).
\]
All scalars may be taken within a fixed factor of the d-th root of the required product, by rational approximation in the first \(d-1\) entries and exact division in the last. Since \(w_s\) is comparable to \(\delta^{d+1}\), we obtain
\[
 \|\delta U_{s\nu}\|=O((\rho/\delta)^{1/d})=O(t^{1/d}).               \tag{6}
\]
By construction (3) equals Q exactly. Multiplying H, every \(D_{jr}\), and every \(U_{s\nu}\) by one sufficiently divisible positive integer N makes all the prescribed defining divisors very ample. The resulting (3) is \(N^d Q\). Representatives can now be chosen as in Section 2. In particular the number of graphs was fixed before choosing t and N.

## 5. Uniform ampleness check

Use the notation on X **before** scaling, and explicitly include N here. On an integral curve of W evaluated on its normalization set \(h=N\deg H\), \(b=\deg A\). For a divisor symbol F, write \(F^+, F^-\) in the estimates below for the positive and negative parts of its degree, **not** its sign index, so \(\deg F=F^+-F^-\). All constants below are uniform for small t and arbitrary allowed N.

For each fixed \(\nu\) one has
\[
 \deg\left(NH+A-\sum_{j,r} c_{\nu r} F_{jr}\right)
 \ \ge\ \eta\left(h+b+\sum_{j,r} F_{jr}^-\right)                       \tag{7}
\]
with some fixed \(\eta>0\). At stage r, if the projection is not entirely in \(C_j\), the curve cannot lie over the defining divisor \(S_{j,r-1}\), giving
\[
 F_{jr}^+\le\deg C_j+\sum_{l<r} F_{jl}^-
\]
by its effective residual divisor. If \(C_j\) contains the projection, there is at most one such j. In this case
\[
 F_{jr}^+\le N\deg D_{jr}+\sum_{l<r} F_{jl}^- .
\]
Indeed for a curve not over the center, use one of the two defining equations whose divisor does not contain its projection to the previous stage. For a curve over the center, the negative exceptional line bundle is a quotient of the pullback of the two conormal summands. Its degree on the normalized curve is at least the minimum of their degrees. Thus the degree of the exceptional divisor is at most the maximum of the two defining divisor degrees, and \(\deg C_j=0\) here. The estimates also hold for curves contracted by the maps to the intermediate stages. Summing now proves (7): the terms involving earlier negative degrees use up less than half of their positive budget by (7a), the S term is bounded by the ample margin in (7a), and the X term by uniform ampleness of \(H-\sum_r c_{\nu r}D_{jr}\) relative to H. All \(F_{jr}^+\) are bounded by a constant times the expression in parentheses in (7).

For any section divisor E the two defining equations on Y have classes \(C_j-\sum_r F_{jr}\) and a horizontal fiber. These are the original defining divisors on Y, and one can use the individual section blowup since the sections are disjoint. The same maximum estimate gives \(E^+\le C_0(b+\sum F_{jr}^-)\) for a fixed constant \(C_0\). After subtracting \(a\sum E\), (7) therefore still dominates
\[
                  \eta'(h+b+\sum F_{jr}^-)+a\sum E^-
\]
for some \(\eta'>0\). Here sums over E or Q include both signs.

For each individual correction blowup use the same argument with its \(d+1\) defining divisors, namely the graph transform and the d classes \(NU_{s\nu}\). The degree of the graph transform is at most \(C_1 b+\sum E^-\). By (6), \(N\delta\deg U_{s\nu}\le C_2 t^{1/d}h\), using a fixed norm and openness of the ample cone about H to bound degrees. Thus
\[
 \delta\sum Q^+\le C_3\{\delta(b+\sum E^-)+t^{1/d}h\}.
\]
As \(\delta/a=t\to0\), shrinking t if necessary gives
\[
 \deg M_\nu\ \ge\ \eta''(h+b+\sum F_{jr}^-)+\tfrac a2\sum E^-+\delta\sum Q^-       \tag{8}
\]
for a fixed \(\eta''>0\). These estimates hold on W because all individual morphisms exist there.

For the fixed final data (so the next comparison ample divisor can depend on t and N), this implies ampleness, not merely strict positivity on curves. There is an ample divisor on W which is a linear combination of the indicated classes: at each smooth blowup use a sufficiently large multiple of the previous ample pullback minus the exceptional divisor, and on the final graph use the sum of the pullbacks of ample divisors on the individual blowups, since it is closed in their product. The absolute degree of each of the classes in this combination is bounded by a fixed multiple of the right side of (8), by the preceding positive part estimates and (8) itself. Thus each \(M_\nu\) minus a sufficiently small positive multiple of that ample divisor is nef, proving ampleness.

## 6. Conclusion and the degree-two application

Over \(\overline{\mathbf Q}_\ell\) the matrix Q is \(T^t\operatorname{diag}(\prod_\nu\tau(L_\nu))_\tau T\) for the invertible matrix T of all embeddings of K evaluated at the chosen basis. If a nonzero v violated (1), apply \(T^{-1}\) to the tuple supported at the fixed embedding with entry v. This gives a nonzero tuple in \(V^k\) killed by (3), contradicting the claim. This proves the theorem.

For \(i=2\), take U to be the full rational divisor space, enlarging it if needed. For \(n\ge3\), multiplication by \(\prod_{\nu=1}^{n-2}L_\nu\) induces a numerical isomorphism from divisors to one-cycles, by the real Hodge index theorem on divisors at a real embedding, then by nonvanishing of the determinant over K at every embedding. One can prove the real divisor assertion by the usual variation argument. For a product of \(n-2\) real ample weights the pairing has at most one positive direction by rational approximation and cutting smooth surfaces. If x is radical, vary one weight by \(t h\) for a fixed rational ample h. The inequality
\[
 Q_t(x,x)-Q_t(x,h)^2/Q_t(h,h)\le0
\]
forces its derivative at zero to vanish. Thus x is isotropic for the form with that weight replaced by h. It is also orthogonal in this new form to the old weight, which has positive square. It is therefore radical for the new form by negative semidefiniteness on that orthogonal complement. Repeating reaches the usual nondegenerate rational divisor form, forcing \(x=0\).

Assume D for one-cycles on X. Every product of \(n-1\) rational divisors is then equal in cohomology to \(\prod_{\nu=1}^{n-2}L_\nu\) times a divisor with extended coefficients. Indeed all linear relations over the extended coefficient field between numerical classes of rational cycles are generated by rational relations, which vanish in cohomology by D. Hence any kernel vector in degree two satisfies (1) and must vanish. Together with the unconditional \(H^{i-2}=0\) case this proves the applications in Section 1.

**External input for the degree-two corollary only.** In characteristic zero the one-cycle assumption follows by the classical Lefschetz theorems. In positive characteristic it follows from *The Tate conjecture for divisors in positive characteristic*, 19 December 2026, Main Theorem or Corollary 14.1, a recent preprint not independently verified here. Descend X, a rational ample class h and a numerically trivial one-cycle z to a finitely generated field. Then the inverse image of z under \(h^{n-2}\) in degree two is invariant up to the standard Tate twist. The divisorial Tate theorem puts it in the span of divisors. Pairing z with all divisors and using the ordinary divisor index theorem for h shows that z vanishes in cohomology. See also Pham, hexagon:2612.04925v1, Theorem 1.4(a). Neither this input nor any higher standard conjecture enters (1).

Total reality and simultaneous ampleness at all embeddings are essential hypotheses of the argument. In particular density of these points does not yield hard Lefschetz at arbitrary real parameters. The theorem gives no algebraicity of inverse maps and no general Hodge standard sign.


## 7. Frobenius support and comparison

Over a finite field over which a basis of U is defined, the kernel of the mixed map in degree i injects by the finite list of basis products of \(d+1\) divisors into a direct sum of copies of \(H^{i-2}(X)(-1)\). Indeed after these products apply the inverse of the \((d+2)\)-th power of any fixed rational ample class to identify the target, with the stated twist. This is equivariant for Frobenius with the divisor twists understood. In particular we get injectivity on every generalized eigenspace whose eigenvalue is absent from the lower twisted group, with no semisimplicity assumption. Over \( \mathbf F_q\), eigenvalues not divisible by q as algebraic integers are examples. The same injection works for any Galois action fixing the divisors.

For comparison, T. Ito, *Weight-monodromy conjecture for p-adically uniformized varieties*, arXiv:math/0301201v3, Conjecture 2.4, concerns a **single real ample divisor** in the much more specialized setting of Assumption 2.1, with zero odd cohomology and even Betti numbers equal to numerical ranks. The real numerical criterion of two-sided-inverse-w-4c91.md gives that statement via Ito's Lemma 2.3. The theorem here treats products at totally real coefficients without the Betti hypothesis, and in particular handles nonalgebraic odd degrees. Neither implication from density nor general real mixed hard Lefschetz is claimed.
