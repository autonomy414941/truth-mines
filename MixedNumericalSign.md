# Strict mixed numerical Hodge–Riemann one degree beyond complementary dimensions

Paper proof. Smooth connected projective X of dimension n over an algebraically closed field of arbitrary characteristic. Use one invertible prime and geometric rational etale cohomology. Write \(C_\ell^j\) for the coefficient-field span of classes of rational algebraic cycles of codimension j, and \(N^j\) for cycles modulo numerical equivalence, here with real coefficients.

**Theorem.** Let \(0\le 2r\le n\). Suppose that on X alone
\[
              \dim C_\ell^j(X)=\dim C_\ell^{n-j}(X)
                                    \qquad(0\le j<r).                   \tag{1}
\]
Then, with \(P=L_1\cdots L_{n-2r}\) any product of real ample classes and M any further real ample class, one has
\[
 P:N^r(X)\xrightarrow{\sim}N^{n-r}(X),\qquad
        (-1)^r \int_X P z^2>0
                      \quad(0\ne z\in N^r(X),\ PM z=0).                  \tag{2}
\]
In particular the equality in degree r is **not** required. There is no hypothesis on any other variety. The input is the local implication from full complementary dimensions to the ordinary numerical sign proved in general-numerical-sign-w-4c91.md, Theorem B. No divisorial Tate statement is used in this implication.

**Unconditional homological version.** If all the weights are rational ample, any rational cycle z satisfying \(P M{\rm cl}(z)=0\) satisfies the non-strict mixed inequality. Indeed restrict to a general smooth complete intersection Y of sufficiently high multiples of the factors of P, of dimension \(2r\). On \(H^{2r+2}(Y)\) Gysin is injective by dual weak Lefschetz, and applied to the restricted \(Mz\) gives a positive multiple of \(PMz\). Apply Theorem A of the same reference on Y. This gives no strictness at zero norm.

## 1. Rational weights and a section through each prescribed test

The claim for \(r=0\) is positive mixed volume. For positive r take rational ample weights throughout this section, leaving z real. Let Y be any smooth complete intersection of the indicated high multiples with smooth partial intersections. For each \(j<r\), restriction to Y in degree \(2j\) and Gysin back in complementary degree give
\[
 \dim C_\ell^j(X)\le\dim C_\ell^j(Y)
       \le\dim C_\ell^{2r-j}(Y)\le\dim C_\ell^{n-j}(X).
\]
The first and last inequalities are weak Lefschetz and its dual, and the middle inequality is ordinary hard Lefschetz on Y. By (1) they are equalities. Thus all lower cohomological spans on Y come from X, and Y satisfies the full dimension hypothesis, the middle being tautological. In particular \(N^{r-1}(Y)\) is spanned by restrictions from X. To verify this last assertion, pair the restricted cycles against a rational complementary numerical basis of Y. Over the coefficient field the matrix has maximal rank by the cohomological surjectivity and numerical nondegeneracy. Its entries are rational, so it also has maximal rank over the reals.

If \(PMz=0\) numerically on X, then \(Mz|_Y=0\) numerically by this spanning and projection formula. The strict ordinary sign on Y with weight \(M|_Y\) gives the nonnegative inequality on X. Equality forces \(z|_Y=0\) numerically, for **every** such Y. When \(n=2r\) take \(Y=X\).

For \(n>2r\), any specified smooth r-dimensional subvariety S in X lies in one such Y. Indeed each individual linear system can be chosen sufficiently high to generate the conormal fibers along S and first jets away from S, by global generation of the ideal at an earlier multiple and multiplication by very ample sections. At the jth partial intersection the conormal rank-failure condition at a fixed point of S has codimension
\[
                         n-r-j+1\ge r+1>\dim S.
\]
Off S the nontransverse common-zero condition has codimension \(n+1\) in the jets. Thus general tuples have the desired smoothness; connectedness follows by weak Lefschetz. Consequently equality forces \(z\cdot S=0\) for every smooth r-fold S. Their classes span \(N^{n-r}(X)\) by the smooth degeneracy-locus construction of smooth-dimension-test-w-4c91.md, Section 3, including the complete intersections for the subtracted ample power. Numerical duality proves \(z=0\). This proves strictness. In particular the kernel of P is zero since it is contained in the primitive space and has zero square. Surjectivity follows by numerical duality.

## 2. Real weights without a uniform family of sections

Induct on r in (2). The lower assertion gives mixed hard Lefschetz for \(P M^2\) in degree \(r-1\) at all real ample weights. Consequently the projection
\[
                         v\longmapsto v-M(P M^2)^{-1}P M v
\]
onto the primitive space along \(M N^{r-1}(X)\) varies continuously in the weights. Nonnegative sign therefore follows there by rational approximation. This also proves the direct sum decomposition used below.

Suppose now \(Pz=0\). If P has at least one factor write \(P=L P'\), fix the extra primitive weight **equal to L**, and vary just the displayed factor, to \(P_t=(L+tD)P'\) for an arbitrary divisor direction D. Then
\[
                  L P_t z=0\quad\text{for all }t
\]
by commutativity and \(Pz=0\). The signed square \((-1)^r\int P_t z^2\) is a linear function of t, nonnegative on a neighborhood of zero and zero at zero. It vanishes identically. For all sufficiently small t the nonnegative primitive form consequently pairs z to zero against that whole primitive space by polarization. Its pairing against \(L N^{r-1}\) is zero as well by the displayed equation. By the direct sum and numerical duality \(P_t z=0\). Hence \(DP'z=0\) for every D, by linearity. We may replace this factor by any rational ample class and repeat for each remaining factor. We arrive at a rational product killing z, which is impossible unless z is zero by Section 1. The empty product is the identity.

Finally the pairing with weight P is nondegenerate. Its blocks on the primitive space and \(M N^{r-1}\) are orthogonal and complementary, so nonnegative sign on the first block is strict away from zero. This proves (2).

## 3. Consequences

The same statement holds under comparison of numerical and homological equivalence for cycles on X of **dimensions strictly below r**. Indeed that comparison identifies the upper cohomological spans with the corresponding numerical spaces after scalar extension, by nonsingular rational intersection matrices. The lower spans have dimension at least the numerical rank and at most the upper dimension by hard Lefschetz. This proves (1). Thus for codimension two the strict mixed numerical statement needs only the one-cycle comparison on X. In positive characteristic that comparison is supplied by the rational part of the recent preprint on the Tate conjecture for divisors, dated 19 December 2026, by the descent argument in codimension-two-standard-I-w-4c91.md. Its proof is not independently checked here. The implication itself is independent of that reference.

For example the universal smooth surface comparison in dimension five from smooth-dimension-test-w-4c91.md would give (2) through codimension three on all varieties, as well as the degree-two Lefschetz inverse. These are implications; the surface comparison is open in the present proof.
