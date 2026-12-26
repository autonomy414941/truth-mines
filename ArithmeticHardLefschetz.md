# Hard Lefschetz at totally real ample classes in all dimensions

Paper proof. The argument works over an algebraically closed field of arbitrary characteristic. It uses ordinary rational hard Lefschetz for intersection cohomology on a graph. No lifting, initial inverse correspondence, or conjectural sign is required. It extends the one-step result of totally-real-lefschetz-w-4c91.md by a different geometric construction.

## 1. Statements

Let X be smooth connected projective of dimension n. Work in geometric etale cohomology over \(\overline{\mathbf Q}_\ell\) for an invertible prime, suppressing Tate twists. Let U be a rational subspace of the numerical divisor space containing an ample class. These divisor classes act on cohomology. Fix \(0\le i<n\), and put \(d=n-i\).

**Theorem.** Let K be any totally real number field. Let \(L\in U\otimes_{\mathbf Q}K\) have ample image in \(U_{\mathbf R}\) at **every** real embedding. Fix any embedding of K into \(\overline{\mathbf Q}_\ell\). Then
\[
 v\in H^i(X),\quad L^d v=0,\quad
 D_1\cdots D_{d+1}v=0\quad\text{for all } D_j\in U
 \quad\Longrightarrow\quad v=0.                                        \tag{1}
\]

Consequently \(L^d:H^i(X)\to H^{2n-i}(X)\) is an isomorphism whenever \(H^{i-2}(X)=0\) by Poincaré duality, with no standard conjecture assumed. This includes \(H^3\) on all varieties with \(b_1=0\). With D for one-cycles the full result in degree two holds on **any** smooth projective variety, as explained below. That application uses a recent preprint in positive characteristic. In particular full hard Lefschetz holds on all threefolds and on fourfolds with \(b_1=0\) with this input. No hypothesis on algebraicity of the inverse map on degree two, three or higher is made.

Write V for the joint annihilator in (1). The strategy is to realize an exact rational matrix with entries in \(\operatorname{Sym}^d U\) on copies of V. A pair of sections over X produces a copy of V with an independently chosen nearly arbitrary diagonal entry \(R^d\). Small corrections from extra blowups realize prescribed sums of products of d ample rational divisors, including the off-diagonal entries. All approximations are for strict inequalities. There is no appeal to preservation of nonsingularity by a limit.

## 2. The geometric setup

Use \(k=[K:\mathbf Q]\) pairs of points. On \(S=\mathbf P^1\times\mathbf P^1\) choose k distinct fibers \(C_j\) of the first projection and on each choose two distinct points \(p_j^+,p_j^-\). Let \(A\) have bidegree \((1,1)\). Use the same letter for classes and their pullbacks when clear.

On X choose a rational ample H in U and smooth very ample divisors \(D_j\) of classes in U. Choose \(c>0\) rational small with \(A-c\sum C_j\) ample and \(H-cD_j\) ample for all j. Blow up the disjoint \(D_j\times C_j\) on \(X\times S\), with exceptional divisors \(F_j\), obtaining Y. In Y the strict transforms of the sections \(X\times p_j^\pm\) are still isomorphic to X. Blow up all these disjoint sections to obtain \(Y'\), with exceptional divisors \(E_j^\pm\). For small rational \(a>0\) write
\[
 M_0=H+A-c\sum_j F_j-a\sum_{j,\pm}E_j^\pm,\qquad
 B_j=E_j^+-E_j^-,\qquad R_j=H-(c-a)D_j .
\]
The base, before correction, already satisfies the exact identity
\[
 M_0^d B_j=B_j R_j^d\qquad\text{on }Y'.                            \tag{2}
\]
Indeed the section on Y is cut out transversally by the strict transform of \(X\times C_j\), of class \(C_j-F_j\), and the pullback of the horizontal fiber through the chosen point. This follows locally by blowing up \((x,y)\) with x an equation of \(D_j\) and y an equation of \(C_j\), in the chart \(y=xw\). Its normal bundle on X is \(\mathcal O(-D_j)\oplus\mathcal O\), since \(F_j\) restricts to \(D_j\). The two section classes on Y are equal in cohomology by these complete intersection descriptions.

For either section let \(\xi=c_1(\mathcal O_E(1))\) on the bundle of normal lines. Then \(\xi^2=D_j\xi\), and for the exceptional inclusion e one has \(e_*\xi=\text{pullback of the section class}+D_j E\) by excess intersection. On E the polarization is \(T+a\xi\), \(T=H-cD_j\). Expanding gives
\[
 (T+a\xi)^d=T^d+\xi\sum_{q=1}^d\binom dq T^{d-q}a^qD_j^{q-1}.
\]
Upon taking the difference of the two pushforwards, the section classes cancel and the remaining power is exactly \((T+aD_j)^d\). This proves (2) for all d.

We next use a fixed finite collection of pairs of curves on S. A label s specifies either a singleton \(J_s=\{j\}\) or a pair \(J_s=\{j,l\}\) of distinct indices. Take smooth graphs \(G_s^\pm\) of maps from the first line to the second of the same fixed degree, say three. They meet the marked points exactly at \(p_j^\pm\) for \(j\in J_s\), respectively. These are open choices with at most two values prescribed on distinct fibers, so such graphs exist in all characteristics. For example prescribe values of a pair of binary cubics at those points, then choose the remaining coefficients generally to avoid common zeros and the other finitely many forbidden values. The graphs are transverse to every \(C_j\). Use as many labels of either type as needed.

For each signed label \(s,\pm\) take a smooth complete intersection \(P_s^\pm\subset X\) of d very ample divisors with classes
\[
 U_{s1},\ldots,U_{sd}\in U,\qquad Z_s=\prod_{\nu=1}^d U_{s\nu}.
\]
Use independent general representatives for the two signs with the same ordered classes. Choose all divisors on X, including the \(D_j\), to meet transversally, allowing empty intersections, by successive very ample Bertini. In particular the complete intersections over distinct signed labels are general relative to one another.

Let \(\Gamma_s^\pm\) be the strict transform of \(X\times G_s^\pm\) in \(Y'\). It has class
\[
 \Gamma_s^\pm=G_s^\pm-\sum_{j\in J_s}E_j^\pm .
\]
In Y the graph product is blown up at the disjoint \(D_j\times(G_s^\pm\cap C_j)\), with no \(F_j\) subtracted in its divisor class, since it contains no entire center. At each of the selected sections it is smooth and contains the section as a Cartier divisor. Indeed in the above chart, with z the other local surface coordinate, its equation is \(z=f(xw)\) with \(f(0)=0\), and the section is \(w=z=0\). Thus the second blowup leaves its strict transform isomorphic to that first blowup. It follows also by transversal base change that
\[
 T_s^\pm= \Gamma_s^\pm\cap (\text{inverse image of }P_s^\pm)
\]
is a smooth complete intersection of codimension \(d+1\) on \(Y'\), a blowup of \(P_s^\pm\times G_s^\pm\) along the corresponding disjoint centers. We distinguish the symbol \(Z_s\) for the product class on X from the signed centers \(T_s^\pm\) on \(Y'\).

Blow up each signed center **individually** on \(Y'\). Take W to be the reduced closure of the common open set in the fiber product of these individual blowups over \(Y'\), and let \(\pi:W\to Y'\) be the projection. This is an integral projective variety of dimension \(n+2\). Write \(Q_s^\pm\) for the pullbacks to W of their exceptional divisors. We use
\[
 M=M_0-\delta\sum_{s,\pm} Q_s^\pm,\qquad \delta>0\text{ rational}.
\]
We will verify ampleness in Section 5. W need not be smooth, and no transversality between the various graphs on \(Y'\) is required.

## 3. The exact matrix

For each label put \(b_s=\sum_{j\in J_s} e_j\in\mathbf Q^k\) in the standard basis. With G either graph of this label let
\[
 \lambda_s=A.G-a|J_s|,\qquad \kappa_s=G^2-|J_s|,\qquad
 w_s=\frac{\delta^{d+1}}{d\lambda_s-\delta\kappa_s}.
\]
For small a and \(\delta\) all denominators are positive.

**Claim.** If M is ample, the matrix of degree-d classes
\[
 \mathcal Q=\operatorname{diag}(R_1^d,\ldots,R_k^d)
             -\sum_s w_s Z_s b_s b_s^t                                \tag{3}
\]
has zero kernel on \(V^k\), acting with values in \(H^{2n-i}(X)^k\).

We record two vanishing facts. For \(v\in V\), restriction to any smooth complete intersection of at least \(d+1\) of our general divisors on X is zero. Indeed for \(d+1\) such divisors the dimension is \(i-1\) and Gysin on degree i is injective by weak Lefschetz and duality in degree \(i-2\). Its value on the restriction is zero by (1). If \(i=0\) the intersection is empty. For \(i=1\) restriction to those points in degree one is zero directly. Further restrictions also vanish. Next, on \(P=P_s^\pm\) one has \((Dv)|_P=0\) for \(D\in U\), by Gysin injectivity in degree \(i+2\) and the same dual degree. These statements apply to cohomology with the stated coefficients.

On the signed center, classes from \(H^i(X)\) will still be denoted v. Let p be the pullback of the class of a point of the graph. Every exceptional divisor from blowing up \(P\times G\) above \(D_j\cap P\) has zero product with v, since v restricts to zero there. The restriction of \(E_j^\pm\) for a marked point on G is the strict transform of the corresponding section over P, hence differs from p by such an exceptional divisor. The other section divisors are disjoint. It follows that
\[
 B_j v|_{T_s^\pm}=\pm(b_s)_j p v,\quad
 M_0 v|_{T_s^\pm}=\lambda_s p v,\quad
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
All mixed terms in \(M^d y\) involving two distinct signed exceptional divisors vanish. Here and below, if a divisor is supported on a closed set, its first Chern class has a lift to cohomology with supports there, by triviality on the complement. A product of two such lifts is supported on the intersection. Multiplication of a supported class by an ordinary class factors through restriction of the latter to the support, by the projection formula for the closed immersion (equivalently the cohomology of the extraordinary restriction). The intersection here maps into the intersection of two of the independently chosen complete intersections on X. This is contained in an intersection of \(d+1\) of our divisors, since \(2d\ge d+1\). Thus every \(v_j\) restricts to zero there, including for the two opposite signs of a single label. This step works on singular W.

Compute the pure terms on one individual blowup and pull back to W. Suppress pullback notation, write Q for its exceptional divisor, e for the exceptional inclusion and \(\xi=c_1(\mathcal O_Q(1))\) for the dual normal-line class. Write \(\epsilon=1,-1\) for its sign. The change from \(M_0^dx\) in \((M_0-\delta Q)^dx\) is
\[
 -\epsilon\delta^d e_*(\xi^{d-1} p u_s),
\]
by (4), \(Q^q=e_*((-\xi)^{q-1})\) and \(p^2=0\). Moreover
\[
 (M_0-\delta Q)^d Q u_s
 =\delta^d [T_s^\pm]u_s+
   \delta^{d-1}(d\lambda_s-\delta\kappa_s)e_*(\xi^{d-1}p u_s).
\]
Indeed the excess formula for the pullback of the center class is the pushforward of \(\sum_{j=0}^d \xi^{d-j} c_j(N_s^\pm)\), and the polarization restricts to \(M_0+\delta\xi\). Thus the coefficient in (5) cancels the exceptional output. The remaining contribution is \(\epsilon w_s[T_s^\pm]u_s\). Subtracting the two signs leaves \(-w_s Z_s\sum_{j\in J_s}B_j u_s\), since the graph classes on S coincide. By (2) the entire answer is \(\sum B_j(\mathcal Q v)_j=0\).

For clarity about the use of singular W, the image of y in intersection cohomology is nonzero if some \(v_j\) is nonzero. Indeed x is nonzero on the smooth \(Y'\) by the blowup decomposition for the sections. Pair it against an ordinary complementary class on \(Y'\) giving nonzero integral. Pairing y with its pullback to W gives the same number by birationality and the projection formula, since each exceptional divisor maps into codimension at least two and its cycle pushforward vanishes. The natural map from ordinary cohomology to intersection cohomology, obtained by acting on the intersection cohomology unit, is a module map for ordinary classes and preserves integration in top degree. The latter follows for instance by representing a top-degree generator by the class of a point of the smooth open set. The nonzero integral therefore proves the asserted nonvanishing. Intersection hard Lefschetz for the rational ample M on W (the pure intersection complex theorem of Beilinson–Bernstein–Deligne) now contradicts \(M^d y=0\), since \((n+2)-(i+2)=d\). This proves the claim.

## 4. Exact arithmetic realization

In this section the divisors on X are first chosen as rational numerical classes. At the end we scale **all** of them by one common integer, leaving the data on S and the blowup coefficients unchanged. Put \(L_j=\sigma_j(L)\) for the real embeddings. Choose H rational with \(H-L_j\) ample for each j, and fix the small rational c as above. For a small rational parameter t put
\[
 a=t,\qquad \delta=t^2,\qquad \rho=t^3.
\]
Choose a rational vector-space basis \(u_1',\ldots,u_k'\) of K with
\[
 \sigma_h(u_j')=\delta_{hj}-\rho+O(t^4)
\]
using density of the rational span of any field basis under all the embeddings in \(\mathbf R^k\). For small t the approximation ensures linear independence. Define the rational matrix with entries in \(\operatorname{Sym}^d U\)
\[
 Q_{jl}=\operatorname{Tr}_{K/\mathbf Q}(u_j'u_l' L^d).
\]
In any fixed norm it has diagonal \(L_j^d+O(\rho)\) and off-diagonal \(-\rho(L_j^d+L_l^d)+O(t^4)\), with the explicit diagonal correction \(-2\rho L_j^d+O(t^4)\).

For any two distinct indices use the target
\[
 W_{jl}=-Q_{jl}.
\]
Choose a rational ample \(R_j=(1+C\rho)L_j+O(t^4)\), with C a sufficiently large fixed positive integer. Define the rational ample classes \(D_j=(H-R_j)/(c-a)\) for t small, and set
\[
 W_j=R_j^d-Q_{jj}-\sum_{l\ne j}W_{jl}.
\]
Thus \(H-cD_j\) tends to \(L_j\), staying uniformly ample. The limits in \(\operatorname{Sym}^d U_{\mathbf R}\) are
\[
 \rho^{-1}W_{jl}\longrightarrow L_j^d+L_l^d,\qquad
 \rho^{-1}W_j\longrightarrow (dC+2)L_j^d-\sum_{l\ne j}(L_j^d+L_l^d).
\]
Each limit is interior to the cone of positive combinations of products of d rational ample classes in U. Indeed a real ample class is a strictly positive combination of finitely many rational ample classes spanning U, by an enclosing simplex in the open cone. The products of d of these span the symmetric power and occur with strictly positive coefficients in the expansion of its d-th power. Interior is preserved by sums and by small perturbations, proving the assertion for C large. This argument uses products of d possibly different divisors, which is important in higher codimension.

For each target choose a fixed finite list of products of d rational ample classes spanning the symmetric power and admitting a strictly positive representation of the corresponding limit. Such a list exists by the preceding interior argument, subtracting a sufficiently small sum of spanning products first if necessary. For all small t the rational target \(W/\rho\) has a representation in this list with strictly positive rational coefficients bounded above and below independently of t. Indeed perturb a strictly positive representation by a right inverse of the surjective linear map, then approximate inside the rational affine fiber. Use one label s of the indicated type per product in this fixed list.

For each label assign the d classes \(U_{s\nu}\) by multiplying the corresponding d rational factors by positive rational scalars with product chosen to give exactly
\[
 w_s Z_s=\rho\,(\text{assigned coefficient})(\text{assigned product}).
\]
All scalars may be taken within a fixed factor of the d-th root of the required product, by rational approximation in the first \(d-1\) entries and exact division in the last. Since \(w_s\) is comparable to \(\delta^{d+1}\), we obtain
\[
 \|\delta U_{s\nu}\|=O((\rho/\delta)^{1/d})=O(t^{1/d}).               \tag{6}
\]
By construction (3) equals Q exactly. Multiplying H, every \(D_j\), and every \(U_{s\nu}\) by one sufficiently divisible positive integer N makes all the prescribed defining divisors very ample. The resulting (3) is \(N^d Q\). Representatives can now be chosen as in Section 2. In particular the number of graphs was fixed before choosing t and N.

## 5. Uniform ampleness check

Use the notation on X **before** scaling, and explicitly include N here. On an integral curve of W evaluated on its normalization set \(h=N\deg H\), \(b=\deg A\). For a divisor symbol F, write \(F^+, F^-\) in the estimates below for the positive and negative parts of its degree, **not** its sign index, so \(\deg F=F^+-F^-\). All constants below are uniform for small t and arbitrary allowed N.

First,
\[
 \deg\left(NH+A-c\sum_j F_j\right)
 \ \ge\ \eta(h+b)+c\sum_j F_j^-                                    \tag{7}
\]
for some fixed \(\eta>0\). For indices whose \(C_j\) do not contain the projection of the whole curve, \(F_j^+\le\deg C_j\) by the effective residual divisor, and the \(C_j\) are nef. If a fiber contains the entire projection, there is at most one such index j. Then \(F_j^+\le N\deg D_j\) by the other defining divisor whenever the curve does not project into the center. If it does, the dual tautological description of the negative exceptional divisor gives a quotient of the pullback of \(\mathcal O(-ND_j)\oplus\mathcal O(-C_j)\) on the curve, with degree at least the minimum of the degrees of its summands. The second degree is zero in this case, giving the same bound. Apply \(A-c\sum C_j\) ample and uniform ampleness of \(H-cD_j\) relative to H. This proves (7), also bounding all \(F_j^+\) by a constant times \(h+b\).

For any section divisor E the two defining equations for the blowup center have divisor classes \(C_j-F_j\) and a horizontal fiber. Consequently \(E^+\le C_0(b+\sum F_j^-)\) for a fixed constant \(C_0\). Indeed if the curve is not over the center, choose a defining divisor not containing its projection. Otherwise use the conormal quotient bound on the exceptional bundle as in (7), with the maximum of the degrees of the two defining divisors as upper bound on \(\deg E\). After subtracting \(a\sum E\), (7) therefore still dominates
\[
 \eta'(h+b+\sum F_j^-)+a\sum E^-
\]
for some \(\eta'>0\). Here sums over E or Q include both signs.

For each individual correction blowup use the same argument with its \(d+1\) defining divisors, namely the graph transform and the d classes \(NU_{s\nu}\). The degree of the graph transform is at most \(C_1 b+\sum E^-\). By (6), \(N\delta\deg U_{s\nu}\le C_2 t^{1/d}h\), using a fixed norm and openness of the ample cone about H to bound degrees. Thus
\[
 \delta\sum Q^+\le C_3\{\delta(b+\sum E^-)+t^{1/d}h\}.
\]
As \(\delta/a=t\to0\), shrinking t if necessary gives
\[
 \deg M\ \ge\ \eta''(h+b+\sum F_j^-)+\tfrac a2\sum E^-+\delta\sum Q^-       \tag{8}
\]
for a fixed \(\eta''>0\). These estimates hold on W because all individual morphisms exist there.

For the fixed final data this implies ampleness, not merely strict positivity on curves. There is an ample divisor on W which is a linear combination of the indicated classes: at each smooth blowup use a sufficiently large multiple of the previous ample pullback minus the exceptional divisor, and on the final graph use the sum of the pullbacks of ample divisors on the individual blowups, since it is closed in their product. The absolute degree of each of the classes in this combination is bounded by a fixed multiple of the right side of (8), by the preceding positive part estimates and (8) itself. Thus M minus a sufficiently small positive multiple of that ample divisor is nef, proving ampleness.

## 6. Conclusion and the degree-two application

Over \(\overline{\mathbf Q}_\ell\) the matrix Q is \(T^t\operatorname{diag}(\tau(L)^d)_\tau T\) for the invertible matrix T of all embeddings of K evaluated at the chosen basis. If a nonzero v violated (1), apply \(T^{-1}\) to the tuple supported at the fixed embedding with entry v. This gives a nonzero tuple in \(V^k\) killed by (3), contradicting the claim. This proves the theorem.

For \(i=2\), take U to be the full rational divisor space, enlarging it if needed. For \(n\ge3\), multiplication by \(L^{n-2}\) induces a numerical isomorphism from divisors to one-cycles, by the real Hodge index theorem on divisors at a real embedding, then by nonvanishing of the determinant over K at every embedding. One can prove the real divisor assertion by the usual variation argument. For a product of \(n-2\) real ample weights the pairing has at most one positive direction by rational approximation and cutting smooth surfaces. If x is radical, vary one weight by \(t h\) for a fixed rational ample h. The inequality
\[
 Q_t(x,x)-Q_t(x,h)^2/Q_t(h,h)\le0
\]
forces its derivative at zero to vanish. Thus x is isotropic for the form with that weight replaced by h. It is also orthogonal in this new form to the old weight, which has positive square. It is therefore radical for the new form by negative semidefiniteness on that orthogonal complement. Repeating reaches the usual nondegenerate rational divisor form, forcing \(x=0\).

Assume D for one-cycles on X. Every product of \(n-1\) rational divisors is then equal in cohomology to \(L^{n-2}\) times a divisor with extended coefficients. Indeed all linear relations over the extended coefficient field between numerical classes of rational cycles are generated by rational relations, which vanish in cohomology by D. Hence any kernel vector in degree two satisfies (1) and must vanish. Together with the unconditional \(H^{i-2}=0\) case this proves the applications in Section 1.

In characteristic zero the one-cycle assumption follows by the classical Lefschetz theorems. In positive characteristic it follows from *The Tate conjecture for divisors in positive characteristic*, 19 December 2026, Main Theorem or Corollary 14.1, a recent preprint not independently verified here. Descend X, a rational ample class h and a numerically trivial one-cycle z to a finitely generated field. Then the inverse image of z under \(h^{n-2}\) in degree two is invariant up to the standard Tate twist. The divisorial Tate theorem puts it in the span of divisors. Pairing z with all divisors and using the ordinary divisor index theorem for h shows that z vanishes in cohomology. See also Pham, hexagon:2612.04925v1, Theorem 1.4(a). Neither this input nor any higher standard conjecture enters (1).

Total reality and simultaneous ampleness at all embeddings are essential hypotheses of the argument. In particular density of these points does not yield hard Lefschetz at arbitrary real parameters. The theorem gives no algebraicity of inverse maps and no general Hodge standard sign.
