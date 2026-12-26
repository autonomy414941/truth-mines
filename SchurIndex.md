# The Hodge index theorem for cone classes and products of derived Schur classes in positive characteristic

## 1. Results and scope

Work over an algebraically closed field in arbitrary characteristic. Write \(N^i\) for numerical cycles with real coefficients. Let X be smooth connected projective of dimension n at least two. For a vector bundle E and \(\delta\in N^1(X)\), the notation \(E\langle\delta\rangle\) shifts each Chern root by \(\delta\). Ampleness and nefness of a twisted bundle mean the corresponding properties of the shifted tautological class on the projective bundle of one-dimensional **quotients**. Use the Schur convention \(s_\lambda=\det(c_{\lambda_i-i+j})\) in elementary symmetric functions, \(\lambda_1\le\operatorname{rk} E\). Write \(s_\lambda^{[b]}\) for the coefficient of \(t^b\) after shifting every root by t.

**Theorem.** Take any finite collection of ample real-twisted bundles \(E_a\) on X, with possibly unrelated twists, and any partitions and indices \(0\le b_a\le|\lambda_a|\) as above. If \(\sum_a(|\lambda_a|-b_a)=n-2\), then
\[
 (D,D')\longmapsto \int_X DD'\prod_a s_{\lambda_a}^{[b_a]}(E_a)
\]
has signature \((1,\rho(X)-1)\) on \(N^1(X)\), and is positive on squares of ample classes. For nef bundles it has at most one positive eigenvalue and is nonnegative on pairs of nef divisors.

Here is a more general version giving the same conclusion, with nef in place of ample for the weak version. For any ample real-twisted F of rank \(r+1\), take the projective bundle **of lines** in F with universal quotient Q of rank r, and an integral closed subvariety \(C\subseteq \mathbf P_{\rm lines}(F)\) flat over X with geometrically integral fibers of dimension \(a\ge2\). Use its projection p to X. A factor of degree k in the theorem may be replaced by any
\[
 \Omega_k(F,C)=p_*(c_{a+k}(Q)\cap[C]),\qquad 0\le k\le r-a .
\]
In the twisted convention Q has the same pullback twist as F. The statement allows simultaneous replacements in all factors. In particular it applies to one such cone factor for which only dominance and relative dimension \(a=\dim C-n\ge2\) are required, provided all other factors are from the flat family just specified. We give details below. We use “cone” here simply to include the projectivizations of affine conical loci.

The complex case of the Schur theorem is Lu–Zheng, *Hodge–Riemann polynomials*, arXiv:2506.16992v7, Theorem 5.22 and Corollary 5.23, following Ross–Toma (arXiv:1905.13636 and 2106.11285). Their convention is to work over the complex numbers. The new step here is the real variation of the top Chern form in positive characteristic, in the absence of a characteristic-zero lift. We give a direct proof of the divisor case of the subsequent cone descent, following that literature. Nothing here assumes a Hodge standard sign in codimension two.

**External input status.** Besides classical results we use the recent preprint *The Tate conjecture for divisors in positive characteristic*, 19 December 2026, Main Theorem (rational assertion only, equivalently its Corollary 14.1). The dependence is isolated in Section 3. See also Pham, hexagon:2612.04925v1, Theorem 1.4(a). These are recent preprint inputs, not proofs verified in this note. Without that input the top Chern argument works whenever numerical and homological equivalence agree for one-cycles on the variety in question. The inverse bound in Section 2 and the top-degree argument of Section 3 (s=0) are independent of it. The s=1 single-bundle argument needs D for one-cycles only on X. For the general product argument the same input is used on all auxiliary smooth projective bases, including alterations, products with projective spaces and the smooth models of fiber products. The claim in arbitrary positive characteristic is relative to the validity of the cited divisorial Tate theorem.

## 2. An upper bound from disjoint blowups

Let V be smooth connected projective of dimension \(2m+1\), \(m\ge1\), and H a fixed very ample class. For rational ample L let \(L^{-1}\) denote the inverse to cup product from degree \(2m\) to \(2m+2\) in geometric etale cohomology at an invertible prime. We suppress Tate twists.

**Lemma.** Locally around each point of the real ample cone,
\[
 b_L=(-1)^m\int_V H^{m+1} L^{-1}H^{m+1}
\]
is bounded above at rational ample L where this number is rational.

We recall the argument in full. No real structure on etale cohomology is implicit in the statement. Let \(C\) be the smooth common base locus of \(m+2\) general sections of H. Blow up C by \(\pi:V'\to V\) with exceptional divisor E. This resolves the map to \(\mathbf P^{m+1}\). General fibers are smooth connected of dimension m, of class \(z=(\pi^*H-E)^{m+1}\), with trivial normal bundle. Indeed choose the first \(m+1\) sections with smooth connected intersection by Bertini and a last transverse section. The coordinate fiber is the same intersection since the base is Cartier on it, as seen in the graph equations of the regular sequence. The morphism is flat along this fiber by miracle flatness between smooth varieties in the expected dimension, and smooth there by the smooth fiber criterion, giving the assertion over a nonempty open by properness. Also \(\pi_*z=H^{m+1}\).

Fix a small positive rational a such that \(L'=\pi^*L-aE\) stays ample on a compact neighborhood. The signed inverse value on z differs from \(b_L\) by a bounded rational polynomial in L. Indeed for center dimension \(m-1\), the base and exceptional terms in the blowup formula pair orthogonally, with no cross terms for multiplication by \(L'\) between these two degrees. To detail this, use exceptional coordinates \(j_*(\xi^{i-1}p^*y_i)\) with \(j:E\to V'\), \(p:E\to C\) and \(\xi=c_1(\mathcal O_E(1))\) on normal lines. In degree \(2m\) the indices are 1 through m with \(y_i\) in degree \(2m-2i\). In degree \(2m+2\) the indices are 2 through \(m+1\). The exceptional outputs are \(L|_C y_i+a y_{i-1}\) with \(y_{m+1}=0\), invertible by back substitution. Restrictions of base inputs to C are zero. More explicitly the exceptional input coordinates of z are \(-\binom{m+1}{i}H|_C^{m+1-i}\) by the binomial expansion and \(j^*E=-\xi\). Thus back substitution and pairing use only fixed rational denominators and intersection numbers. This proves the polynomial assertion even for disconnected C.

Put \(\epsilon=(-1)^m\), \(P=\int z (L')^m>0\), \(b'=\epsilon\int z(L')^{-1}z\). Suppose \(b'\) takes arbitrarily large positive rational values. By Hilbert's solution of Waring's problem write
\[
 P/b'=\sum_i t_i^{m+1}
\]
with a bounded number of positive rationals \(t_i\). For \(u/v>0\) in lowest terms use the integer theorem on \(uv^m\) and divide the bases by v, omitting zeros. In particular \(\max_i t_i\le (P/b')^{1/(m+1)}\) is as small as desired since P is bounded. Fix in advance a Waring bound's worth of distinct smooth fibers. Blow up the fibers used, of common class z, with exceptional divisors \(E_i\), and take the pullback of \(L'\) minus \(\sum t_iE_i\). This is ample. Indeed choose a uniform small positive common coefficient for each subset of the fixed fibers by relative ampleness and compactness. The other vertices of the corresponding small box are nef pullbacks from partial blowups. Positive coordinates give a convex combination with positive weight at the all-positive vertex.

On a fiber F of dimension m set \(l=L'|_F\). Now the exceptional indices are 1 through m in both degrees, and the top input \(y_m\) is a scalar. For a base input x of degree \(2m\) and coefficient t the exceptional outputs are
\[
 ly_1-tx|_F,\qquad ly_i+t y_{i-1}\quad(2\le i\le m).
\]
The base output acquires \(t z y_m\). These follow from \(j^*E_F=-\xi\) and \(j_*\xi^m=\pi_F^*z\) for the blowup \(\pi_F\), by the trivial normal bundle and excess intersection. Setting the exceptional outputs to zero gives \(y_1=(-l/t)^{m-1}y_m\) and \(y_m=-\epsilon t^m\int zx/P\). Thus after elimination the base output is
\[
 L'x-\epsilon\sum_i t_i^{m+1} z\int zx/P.
\]
It vanishes for \(x=(L')^{-1}z\ne0\). This contradicts hard Lefschetz for the rational ample class on the final smooth projective blowup (Deligne, Weil II, 4.1.1), proving the lemma.

## 3. The top Chern step

We first record a familiar positivity fact with a proof that also explains the sign in the main argument. Let \(G=G_0\langle\delta\rangle\) have rank e on a smooth projective X of dimension \(n=e+2s\) with \(s=0\) or 1. On the projective bundle V of one-dimensional quotients let \(T=\xi+\delta\) be its tautological class, with pullbacks from X suppressed. Then \(2m+1=\dim V\) with \(m=e+s-1\). Write
\[
 U=T^{e-1}-c_1(G)T^{e-2}+\cdots+(-1)^{e-1}c_{e-1}(G).
\]
Thus \(TU=(-1)^{e-1}c_e(G)\) and the pushforward of U is 1. When \(\delta\) is rational and T ample, multiplication by \(c_e(G)\) maps \(H^{2s}(X)\) isomorphically onto \(H^{2n-2s}(X)\). Indeed U times a nonzero kernel element contradicts hard Lefschetz for T, and dimensions agree. If z is a class of codimension \(n-s=m+1\) on X, the signed inverse value of its pullback on V equals
\[
 (-1)^s\int_X z\,c_e(G)^{-1}z.                                        \tag{1}
\]
The inverse image is \((-1)^{e-1}U c_e(G)^{-1}z\).

For \(s=0\) the right side is \((\deg z)^2/\int c_e(G)\). For \(s=1\) use D for one-cycles on X. In characteristic zero this follows from the Lefschetz (1,1) theorem and hard Lefschetz. In positive characteristic descend X, one ample class h and a given one-cycle z to a finitely generated field. The class \((h^{n-2})^{-1}z\) is Galois invariant and is a linear combination of divisor classes over \(\mathbf Q_\ell\) by the divisorial Tate theorem cited in Section 1. The separable closure and algebraic closure give the same geometric etale cohomology, since their difference is purely inseparable. The numerical divisor space with rational coefficients is invariant under extension of algebraically closed fields, by the Néron–Severi theorem and invariance of the component group of the Picard scheme. If z is numerically zero, intersect with a divisor basis on the geometric fiber. The usual Hodge index theorem for h makes all coefficients zero after collecting in this basis. Here divisors modulo numerical equivalence inject in geometric cohomology after coefficient extension by the same perfect intersection matrix, using the classical divisor theorem. This proves D for one-cycles over the original field. In either characteristic multiplication by \(c_e(G)\) on rational divisor classes is now an isomorphism onto rational one-cycle classes for rational ample twists. It is injective by cohomology and the two numerical spaces are dual. Its numerical inverse on a rational one-cycle therefore gives its cohomological inverse, since the discrepancy of the output after multiplying back is a numerically zero one-cycle and hence zero in cohomology. Hence the right side of (1) is the negative of the inverse of
\[
 Q_G(D,D')=\int_X DD' c_e(G)
\]
evaluated on the numerical functional z. It is rational.

Fix any very ample \(H=b\xi+B\) on V, where \(B\) is pulled back from X. Write \(H^{m+1}=T R+(B-b\delta)^{m+1}\) by the binomial formula. R is polynomial in \(\delta\). The signed inverse value on \(H^{m+1}\) differs from (1) with \(z=(B-b\delta)^{m+1}\) by
\(\epsilon\int_V(TR^2+2Rz)\), a bounded polynomial locally. Section 2 therefore bounds (1) above for every such H along rational twists near each real ample twist.

For \(s=0\), \(\int_X c_e(G)>0\) for all real ample twists. It is positive for large positive twists by a fixed ample divisor. At a boundary of this positivity set inside the ample twist cone, choose H so \(\deg(B-b\delta)^n\ne0\) at the boundary point (fix \(b=1\) and use a high ample B). Then (1) is unbounded above along rational twists from the positive side, a contradiction. For \(e=1,\ s=0\) use degree directly. This also proves the following useful positivity facts.
* Top products of Chern classes of nef real-twisted bundles, integrated in the matching dimension, are nonnegative. For a product of top Chern classes of ample rational-twisted bundles take a common finite cover clearing the twists, then a smooth projective alteration if necessary. On that variety the pullbacks are nef and the direct sum is nef. Use the single-bundle assertion by approximation and divide by the generic degree. The projection formula uses the full field degree including inseparability. Choose rational line bundle representatives of the rational twists. To clear denominators of a very ample class one may base change along a coordinate power map on projective space, taking a dominating component. Express a general line bundle as the difference of two very ample ones and repeat. Real nef twists follow by approximation by ample rational twists. For a lower Chern class \(c_j(G)\) replace the base by its product with \(\mathbf P^{e-j}\) and integrate \(c_e(G\langle\tau\rangle)\) along this factor with \(\tau\) the hyperplane class. Use a separate factor for each lower class.
* For ample twists these products are strictly positive in matching dimension. Subtract a small common ample class h from all twists, expand back using the Chern root formula, and retain the positive pure h term. Every other term is nonnegative by the preceding assertion. Line bundles are included in this reasoning.

For \(s=1\) start at a high ample twist where \(Q_G\) has signature \((1,\rho-1)\) by the ordinary Hodge index theorem and the leading coefficient. If this signature locus had a boundary in the ample twist cone, a fixed ample divisor would still have positive square there by the preceding positivity. Along rational twists from the good side converging to the boundary, the unique positive eigenvalue thus stays away from zero and at least one negative eigenvalue tends to zero. In a fixed basis pass to a subsequence on which its unit eigenvector tends to v. At the boundary twist \(\delta_0\) choose H so that \(\int v(B-b\delta_0)^{n-1}\ne0\). This polynomial is not identically zero by polarization and the usual Hodge index theorem applied to \(v,D,h,\ldots,h\). Explicitly take an integral ample B with \(\int v B^{n-1}\ne0\) and use \(H=\xi+kB\) for a sufficiently large positive integer k. This is very ample and the leading term ensures the required nonvanishing. Consequently the negative inverse in (1) tends to positive infinity, all other negative eigenvalues contributing nonnegatively and the single positive one having bounded contribution. This contradicts Section 2. The ample twist cone is convex. This proves the stated strict Hodge index conclusion for a single top Chern class.

**Weak product conclusion.** On any smooth connected projective base, any product of Chern classes of nef real-twisted bundles of total degree \(n-2\) gives a form on divisors with at most one positive eigenvalue. Indeed use the same finite maps, alterations, direct sums, projective-space factors and limits as for numbers, now pulling back the two test divisors. The form on these pullbacks is the stated form times the positive generic degree. Restriction and passage to a limit preserve the property of having at most one positive eigenvalue.

## 4. Cone descent on divisors

Here is a short divisor proof adapted from the mechanism in Lu–Zheng, Theorem 5.19. In particular we do not need a Lefschetz theorem in higher codimension on a resolution of a cone.

For the collection of projections in Section 1, the fiber product over X is integral of the expected dimension. Indeed start with the possibly nonflat integral factor and add flat maps with geometrically integral fibers. Integrating products of the pushed classes against divisors on X equals integrating the products of all indicated Chern and divisor classes upstairs. This follows inductively from flat base change and projection formula, or the diagonal refined intersection formula with no higher Tor terms because the added projections are flat. The formula holds with extra insertions from a chosen factor by the same argument. This fiber product has a smooth integral projective alteration (de Jong), and one can divide the resulting integrals by the generic degree. The pullbacks of the universal quotients are nef for nef F, as quotients of nef pullbacks, also with real twists. Hence the weak product conclusion in Section 3 applies to all the resulting forms, including tests by arbitrary divisors upstairs. It also proves nonnegativity of the matching degree integrals of these classes against nef divisors.

For ample F, integrating the product of the \(\Omega_k\)'s against any complementary list of ample divisors gives a strictly positive number. Indeed subtract small multiples of a common ample h downstairs before expanding back. All terms are nonnegative by the preceding paragraph. In each factor the contribution involving \(c_a(Q)\) times \(h^k\) pushes to a positive multiple of \(h^k\), since \(c_a(Q)\) on the generic fiber is \(\zeta^a\) for the relative hyperplane \(\zeta\), of positive degree. This proves the claim, including factors of degree zero.

We can now replace powers \(h^k\) by the cone factors one at a time, beginning with \(h^{n-2}\) for a fixed ample h. Degree-zero factors can be suppressed. At one step let \(\gamma\) denote the other factors so far, including any remaining powers of h, of total degree \(n-2-k\). Assume the intersection form defined by \(\gamma h^k\) is nonsingular of signature \((1,\rho-1)\).

Use \(U=N^1(X)\) and \(V=U\oplus\mathbf R\zeta\) with \(\zeta\) the negative of the first Chern class of the universal **subline** of the now twisted F on its projective bundle of lines. Put \(j=a+k\). For \(0\le i\le k+1\) set
\[
 B_i(t)(v,w)=\int_C vw\,c_{j-i}(Q\langle th\rangle)h^i\gamma .
\]
Here integration against the other cone factors means the fiber-product integral above. Divisors in V are restricted to C, and all base classes are pulled back. For \(|t|\) sufficiently small every \(B_i(t)\), \(i\le k\), has at most one positive eigenvalue and is positive on h by the previous paragraphs. In fact \(F\langle th\rangle\) remains ample on the base. Write \(B_i=B_i(0)\). We have
\[
 B_i'(0)=(r-j+i+1)B_{i+1},\qquad
 B_i(h,v)=B_{i+1}(\zeta,v)\quad(0\le i\le k).                    \tag{2}
\]
The first identity is the twist formula, the second follows from \(c_u(Q)=\zeta c_{u-1}(Q)+c_u(F)\). In the base term the degree from X, counting \(\gamma\) after the other factors are pushed down, is at least \(n+a-1>n\), even for \(v=\zeta\). Furthermore
\[
 B_{i+1}(\zeta,\zeta)=B_{i-1}(h,h)>0\quad(1\le i\le k),
 \qquad B_1(\zeta,\zeta)=\int_C h c_{j+1}(Q)\gamma\ge0.              \tag{3}
\]
The last identity uses the same recurrence with the excess base term zero, and allows \(c_{r+1}(Q)=0\).

If \(v\in\operatorname{rad} B_i\), then \(B_{i+1}(v,v)=0\). Indeed
\[
 B_i(t)(v,v)-B_i(t)(v,h)^2/B_i(t)(h,h)\le0
\]
has value zero at zero, so differentiation gives the assertion by (2). Also \(B_{i+1}(\zeta,v)=0\).

First \(B_k\) is nonsingular on V. Its restriction to U is the given nonsingular form times the generic fiber degree. Since \(B_{k+1}|_{U\times U}=0\) by degree, for a radical vector \(v=u+c\zeta\) the two vanishings imply \(0=B_{k+1}(v,v)=-c^2 B_{k+1}(\zeta,\zeta)\). Thus \(c=0\) by (3), and \(u=0\). Descending from \(k-1\) to 1, a radical vector of \(B_i\) is null for the nonsingular Lorentzian \(B_{i+1}\) and orthogonal to its positive vector \(\zeta\), hence zero. Finally a radical vector of \(B_0|_U\) is radical on V, since h is positive and \(B_0\) has at most one positive eigenvalue. It is null and orthogonal to the nonzero nonnegative vector \(\zeta\) for \(B_1\). If the square of \(\zeta\) is positive the vector vanishes. If the square is zero the orthogonal hyperplane is negative semidefinite with radical exactly the line of \(\zeta\), so membership in U again forces zero. This proves the required nonsingularity on U. The induction gives the cone theorem. One may place a nonflat factor last.

## 5. Schur classes

We detail how the classical formula used here works over arbitrary characteristic. For an untwisted rank-e bundle E, choose a vector space W of sufficiently large dimension and a partial flag \(A_i\) of dimensions \(e-\lambda_i+i\). In \(\operatorname{Hom}(W,E)=F\) use the locus of maps with \(\dim(\ker\sigma\cap A_i)\ge i\) for every i. Its projectivization C has codimension \(|\lambda|\), flat over X with geometrically integral fibers, since locally it is a product with the usual projective determinantal locus. For instance choosing nested i-dimensional subspaces in the indicated kernels gives the standard flag bundle resolution, isomorphic where all dimensions are exact. Increase \(\dim W\) so that \(a=r-|\lambda|\ge2\) with \(r=e\dim W-1\). The Kempf–Laksov cone formula gives
\[
 s_\lambda(E)=p_*(c_r(Q)\cap[C]).
\]
See Fulton–Lazarsfeld, *Positive polynomials for ample vector bundles*, (1.5), (1.7), Lemma 3.3, or Fulton's *Intersection Theory*, §14.3. These are Chow operations. Applying the same identity to \(E\boxtimes\mathcal O(1)\) on the product with a sufficiently large projective space, and comparing coefficients of its hyperplane class, gives the identity for \(s_\lambda^{[b]}\) with \(c_{r-b}(Q)\). Shifting the roots by a real class then gives the twisted version by the polynomial identity (compare Lu–Zheng, Corollary 2.11). The bundle F is a direct sum of copies of E with its twist, hence is ample or nef respectively. This proves Section 1.

The scope of the sign here is important. This is the full index result on divisors against these weights. It does not assert primitive positivity on codimension-two classes of an arbitrary positive-characteristic fourfold, or on arbitrary Schur-weighted higher-degree classes.
