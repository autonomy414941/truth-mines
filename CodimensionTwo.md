# Numerical Hodge standard for codimension two by mixed Lefschetz and exterior powers

Paper proof. Throughout, varieties are smooth connected projective over an algebraically closed field, unless specified otherwise. Write \(N^j(X)\) for rational cycles of codimension j modulo numerical equivalence and use geometric rational etale cohomology at an invertible prime \(\ell\), suppressing Tate twists. Integration means degree. Cohomological degrees in even cohomology are generally indexed by **codimension**. All products of varieties in the proof are finite, though their lengths are not bounded in advance.

## 1. Results and dependencies

**Theorem A.** Suppose that on every smooth projective fourfold numerical and \(\ell\)-adic homological equivalence agree on rational **one-cycles**. Let X be smooth projective of dimension \(n\ge4\) and L rational ample. Then
\[
  L^{n-4}:N^2(X)\ \xrightarrow{\sim}\ N^{n-2}(X),\qquad
  \int_X L^{n-4}z^2>0\quad
     (0\ne z\in N^2(X)_{\mathbf R},\ L^{n-3}z=0).
\]
Thus numerical standard I holds in codimension two. For \(n=4\) this gives the full numerical Hodge standard conjecture.

**Theorem B (local version).** On one fourfold with the one-cycle hypothesis, nonnegativity holds for every primitive real linear combination of products of divisors. In fact Sections 2–5 need only a rational graded subalgebra as in Section 2 with formal dimension four and the ordinary divisor index theorem. In particular if x,y are rational nef divisors with ample sum, \(x^4=y^4=0\), and positive
\[
       \alpha=\int x^3 y,\quad \beta=\int x^2 y^2,\quad \gamma=\int xy^3 ,
\]
it suffices that the four cubic monomials span a two-dimensional cohomological space to conclude \(\beta^2\ge 2\alpha\gamma\).

**External input.** In positive characteristic the hypothesis of Theorem A follows from the recent preprint *The Tate conjecture for divisors in positive characteristic*, 19 December 2026, Main Theorem, rational part. See also Pham, hexagon:2612.04925v1, Theorem 1.4(a). The reliance on this recent theorem is explicit. Its proof has not been independently verified in this paper. In characteristic zero the one-cycle statement is classical, and Theorem A is then already known by Hodge theory.

For clarity, given a one-cycle z on a fourfold and an ample integral h, descend the data to a finitely generated field. In positive characteristic the inverse image of the class of z under \(h^2:H^2\to H^6\) is invariant by Galois, with the appropriate twists. Hence it is in the span of divisor classes by the cited theorem, and stays so after extending the algebraically closed field. If z is numerically zero, the ordinary Hodge index theorem for divisors with weight \(h^2\) kills every coefficient in a divisor basis. Here one uses the classical identification of rational divisors modulo numerical equivalence with their cohomology classes, and nondegeneracy of the rational intersection matrix also after extension of scalars. This proves the required hypothesis. In characteristic zero use comparison, hard Lefschetz and the Lefschetz (1,1) theorem.

The other nonclassical input is the geometric estimate and mixed theorem proved in the companion papers *A two-sided estimate for inverse Lefschetz intersections* (Sections 1–3) and *Real mixed hard Lefschetz without a Hodge sign hypothesis* (Sections 2–4). We specify exactly which version of the argument is used. It has no Tate or Hodge sign dependency. In particular none of the large powers, sections or projective bundles in the proof is assumed to satisfy a standard conjecture.

The strategy is to force every infinitesimal variation of a certain reflection to have real spectrum. A nonreal eigenvalue would give a kernel of a mixed product by a cyclic arrangement of ample classes. Coupling to arbitrary symmetric matrices detects a positive direction in the sum of the images of several different variations. An alternating square then detects the sign on any primitive sum of divisor products. Finally finite smooth splitting covers and a strictness argument by complete intersections through surfaces pass to all codimension-two cycles.

## 2. Which algebras can be used

We detail the passage to real linear algebra. In particular, an algebra used after cutting need not be the entire numerical ring of the section.

On X of dimension n consider the following data.

* \(C\) is a graded \(\mathbf Q_\ell\)-subalgebra of the cohomological span of algebraic classes in even degrees, containing the unit. We require \(\dim C^j=\dim C^{n-j}\) for all j.
* R is a finite-dimensional graded rational algebra, with perfect pairing by top integration in dimension n. There is a graded surjection \(C\to R\otimes\mathbf Q_\ell\) respecting the unit and integration. Each basis element of R has a lift in C given by the class of a rational algebraic cycle.
* Use rational divisors whose classes lie in C and have rational images in R, and real combinations of those divisors. When ampleness is asserted it refers to actual divisor classes on X. We require at least one such rational ample divisor.

The first example consists of all algebraic spans C on a fourfold and its numerical ring R. In degree two the dimension equality is automatic. In degrees one and three it follows from the one-cycle hypothesis: the rational intersection pairing between divisors and curves has rank \(\dim N^1\), and on the hypothesis both cohomological spans have exactly this dimension. The numerical map on the spans is obtained by intersecting with a complementary numerical basis. For the second assertion of Theorem B we will use a smaller algebra instead.

**Mixed property.** For \(2j<n\), a product of \(n-2j\) allowed real ample classes is an isomorphism \(R^j_{\mathbf R}\to R^{n-j}_{\mathbf R}\). For rational ample classes the assertion on C follows from ordinary mixed hard Lefschetz by injectivity and equal dimensions. Ordinary mixed hard Lefschetz here follows by weak Lefschetz and its dual after cutting by all but one of the weights, then hard Lefschetz. Passing to R gives surjectivity, hence bijectivity.

Here are precise details on applying the real proof of the companion paper. It suffices to consider a finite-dimensional rational space of allowed divisors containing the weights. In the monic extension of Section 3 of *Real mixed hard Lefschetz*, use R as coefficient algebra and use C as the cohomology subspace throughout. The very ample generators in Section 3a are chosen inside that finite-dimensional space, using openness and rational simplexes there. The real roots are approximated in this same space. Finite flat pullback and the projective bundle formula embed the monic extension of C in cohomology of the actual covering projective bundle. The dimensions in complementary degrees agree, by the symmetric monomial basis. Ordinary hard Lefschetz for the integral tautological polarization makes the complementary powers on this subspace invertible. The monic extension of R is its paired quotient and has the same inverse pairings on the chosen lifts, with integration multiplied by the degree of the cover. Indeed each complementary map is surjective on the quotient and the quotient dimensions are equal. In particular all inverse tails for any rational lift of a test are rational.

In Section 3b choose the rational cycle lifts stipulated above as the base coefficients of the tests. The smooth centers used there have classes \(\lambda z+\mu M^k\) with z a chosen test and M the integral tautological polarization. Thus these classes and all their M multiples lie in the stated cohomology subspace and have rational images in the paired quotient. Auxiliary bundles in their construction need not have all Chern classes in C. The only other uses of their Chern classes are bounds on normalized numerical intersection polynomials, valid with arbitrary fixed base classes. The estimate in Section 2 of that paper therefore bounds the formal inverse matrices after division by the covering degree. The limit is invertible, and the monic constant-coefficient argument of Section 4 gives the mixed property on R. This proof uses no passage to the limit of invertible matrices without the uniform inverse bound.

**Operations.** The data are preserved by taking external tensor products using sums of allowed divisors. This is immediate from Künneth and the perfect tensor pairing. They are also preserved by a smooth complete-intersection cut by sufficiently divisible very ample representatives of k allowed rational ample classes, \(k<n\). Denote their product by P, including the integral multipliers. On the section take
\[
               C'=C/\operatorname{ann}_C(P),\qquad
               R'=R/\operatorname{ann}_R(P).
\]
Integration on the new top degree is integration after multiplication by P. This gives a perfect pairing on \(R'\). The map to the quotient descends because a class killed by P maps to one killed by P. In cohomology, below and at the new middle restriction is injective by weak Lefschetz and multiplication by P is injective by mixed hard Lefschetz completed with further ample classes. Strictly above that middle the Gysin map back is an isomorphism by dual weak Lefschetz. At the middle itself we have already used injectivity of restriction and of multiplication by P. Hence the kernel of restriction is exactly the annihilator. For \(2j\le n-k\) the image in degree j has dimension \(\dim C^j\). In complementary degree \(n-k-j\) multiplication by P is surjective onto \(C^{n-j}\), by factoring a mixed isomorphism starting at \(C^j\). Thus the symmetry holds. Rational lifts restrict, proving the assertions. We will use ample classes on the section obtained by restricting ample classes on the product. Factors are cut **before** taking the next product. Individual pullbacks to a product, which may only be nef, are never substituted as ample weights in the mixed property.

A graded vector-space summand stable under the chosen operators and with stable complement may be tracked through these operations. Cutting replaces it by its own quotient by the annihilator, since the action splits. A nonzero kernel vector there contradicts the mixed property of the whole space. An exterior power of a summand is available as the alternating summand of an external tensor product by using sums of the same divisor on all factors. The corresponding raising operator acts on the exterior power by derivation. All cycle degrees are even in cohomology, so the alternation is the usual one. Idempotents here need only be linear algebra on R. No geometric permutation action on a chosen section is assumed.

Use centered weights \(j-n/2\) in codimension j. Every raising operator increases weight by one. Under products the weights add. Under a cut by k classes the surviving weights increase by \(k/2\).

## 3. Real spectrum and symmetric matrices

### 3.1 A cyclic test

Suppose a summand in Section 2 has only weights \(-1/2,+1/2\), with raising by a rational ample L identifying the two spaces. We denote the bottom space by U. For each allowed divisor direction D preserving the splitting, define \(T=L^{-1}D\) on U. Then **T has only real eigenvalues**.

Indeed, let u be a complex eigenvector with nonreal eigenvalue \(\lambda\). On m copies, take the external tensor of u. Each of m divisors is a sum of pullbacks of classes \(c_{ij}L+d_{ij}D\) on the individual factors. Every repeated use of one factor kills the tensor. Hence the coefficient of the tensor of Lu in the product is the permanent of the m by m matrix with entries \(c_{ij}+d_{ij}\lambda\). The source has centered weight \(-m/2\), so mixed hard Lefschetz requires this permanent to be nonzero whenever every summand divisor is ample.

For \(m\ge3\) take z on the diagonal and 1 in the cyclic next position in every row. Set all other entries to zero. The only permutations supported are the identity and the full cycle. Thus the permanent is \(z^m+1\). Choose m large enough that its simple root \(z_0=\exp(i\pi/m)=c_0+d_0\lambda\) gives \(c_0L+d_0D\) ample, using the real basis \(1,\lambda\) of the complex numbers and openness at L. Now approximate the first \(m-1\) diagonal entries by \(c+d\lambda\) with rational c,d, replace every zero by a sufficiently small positive rational number, and solve exactly for the last diagonal entry. Indeed the equation is linear in that entry with coefficient \(z_0^{m-1}\ne0\) before perturbation. The solution stays near \(z_0\), so all entries still represent ample classes. Only the last row needs real coefficients when L and D are rational. In that case the first \(m-1\) rows could equivalently be used as a geometric cut, followed by the single real product on the paired quotient, since the bottom injects under those rows by completing with one rational ample class. This contradiction proves the claim. Complexification is used only on a finite-dimensional real algebra.

### 3.2 A source of arbitrary symmetric matrices

For every integer \(h\ge2\) there is a two-degree example as above with \(U=\mathbf Q^h\) and with every rational symmetric h by h matrix available as \(L^{-1}D\). We give details to identify genuine algebraic classes and the direct summand.

Let E be any elliptic curve, \(V=H^1(E,\mathbf Q_\ell)\), with its alternating pairing. Use \(E^h\times E^{h-1}\). For the full data of Section 2 on this variety one can use the classical Lefschetz standard conjecture for abelian varieties. Alternatively one may use the subalgebra generated by the coordinate and pairwise divisor classes as follows. In the exterior algebra of the copies of V, let \({\rm SL}(V)\) act simultaneously, preserving the pairings and integrations. Its invariants are algebraic: the invariant tensors in tensor powers of V are spanned by pairwise alternating contractions (the classical first fundamental theorem for dimension two), and antisymmetrization gives pair classes in the exterior algebra, represented by point pullbacks and diagonal classes minus axes. In a symplectic basis all these operations have rational matrices. Taking the rational span of these products gives R, whose scalar extension is the invariant algebra C. The pairing on invariants is perfect by complete reducibility and equivariance of the full pairing. This construction uses no conjecture on algebraic cycles on E or its powers.

Write \(\mathbf Q^h=U_0\) for the coordinate index space. In degree \(h-1\) of the first factor, the \({\rm Sym}^{h-1}V\) isotypical component is
\[
      {\rm Sym}^{h-1}V\otimes\bigwedge^{h-1} U_0
\]
with coefficient extensions understood. In degree \(h+1\) it is the dual by Poincaré duality. It occurs in no other degree. Indeed the maximum weight in degree j is \(\min(j,2h-j)\), its parity is j modulo two, and at \(j=h-1\) the highest weight space is obtained by wedging \(h-1\) copies of a highest vector in distinct positions. On the second factor the same representation occurs only in degree \(h-1\) with multiplicity one. Take the invariants pairing these two isotypical components. This gives the required summand in total codimensions \(h-1,h\), with complement stable under the separate invariant divisors. All decompositions can be made over the rational symplectic model just described. For instance the isotypical projectors are polynomials over the rationals in the two separate \(\mathfrak{sl}_2\) Casimirs, by the distinct rational eigenvalues on distinct highest weights.

Use the signed omitted-index basis of \(\bigwedge^{h-1} U_0\) and its dual. On the first factor take the pullback of a point by \(\sum a_i p_i:E^h\to E\) for an integral vector a, using addition on E. On degree-one cohomology the pullback is the corresponding linear combination on copies of V. The resulting matrix between the two multiplicity spaces is \(aa^t\) up to one nonzero common scalar. Indeed pair a highest weight wedge omitting i and a lowest weight wedge omitting j with the pulled-back point \((\sum a_i v_{+,i})\wedge(\sum a_j v_{-,j})\) for a symplectic basis. Only the two omitted entries contribute. The signed basis removes the order signs and the common scalar is nonzero by the top wedge. Pairing with the second factor changes only the common normalization. The sum of coordinate point classes, with an ample class added on the second factor, realizes the identity as reference L. The second-factor class acts by zero on this summand. Rank-one matrices span the rational symmetric matrices, as required.

### 3.3 Coupling to several symmetric matrices at once

In the situation of Section 3.1, let \(T_i=L^{-1}D_i\) be any finite list of directional operators on the same summand. For arbitrary real symmetric matrices \(B_i\) of one common size,
\[
                        \sum_i T_i\otimes B_i
                 \quad\text{has entirely real spectrum}.                 \tag{1}
\]
This includes directions with an added scalar multiple of the unit. We first prove it with rational data.

Write the specified sum as \(\sum_{i=1}^k X_i\otimes Y_i\) with \(\sum X_i=\sum Y_i=0\) by appending \((-\sum T_i,0)\) and \((0,-\sum B_i)\). The second factor is realized as in Section 3.2 (or by a projective line in size one). Take the product of the two examples and \(m=k-1\) further projective lines. There are \(k+1=m+2\) factors here, counting each two-degree example as one. On the external tensor of the summands, maps all the way from bottom to top are computed by a permanent, with entries in different columns acting on different factors. No commutation between entries of a single column is used.

Cut by k rows of ample polarizations. In row i take on the first two factors the classes acting by \(I+\epsilon X_i,\ I+\epsilon Y_i\) relative to their units, and on each line take the unit. Use a small positive rational \(\epsilon\) so all the classes are ample. Multipliers to make the rows very ample contribute a common positive scalar to both following computations and can be suppressed. The tensor summand occupies only two degrees after the cut, since operators of degree k kill all but its two bottom degrees. The full bottom survives by hard Lefschetz completed with one unit row. The next surviving space identifies with the original top via multiplication by the k rows, since the completed product maps the bottom isomorphically onto the top. This also follows directly for small \(\epsilon\) by continuity at zero. Thus in the ratio of two final-row operators we can identify the top by that multiplication.

Take as reference last row the units on every factor. Its bottom-to-top map tends to \((k+1)! I\) as \(\epsilon\to0\). For a divisor direction take +1 on one scalar column and minus the unit on the first column, with all other entries zero. The resulting bottom-to-top map is
\[
 \begin{split}
  &(m-1)!\sum_{i\ne j}(I+\epsilon X_i)\otimes(I+\epsilon Y_j)
                -m!\sum_j I\otimes(I+\epsilon Y_j)\\
  &\hspace{28mm}=-(m-1)!\epsilon^2\sum_i X_i\otimes Y_i .
 \end{split}
\]
Indeed fixing one scalar column leaves \(m-1\) such columns and fixing the first target leaves m scalar columns. The two constant terms cancel by \(m=k-1\), and the linear terms sum to zero. Apply Section 3.1 to the ratio on the actual cut, rescale by a nonzero real number to remove the factors including \(\epsilon^2\), and pass to the limit. Real-rootedness of monic characteristic polynomials of fixed degree is closed. This proves (1), first for rational directions and symmetric matrices with \(\epsilon\) tending to zero through positive rationals, then for real data by density in the fixed rational direction spaces and closure of real-rootedness.

## 4. A reflection obtained from an exterior power

Suppose a summand occupies weights \(-1,0,1\) with spaces
\[
                         U,\quad M,\quad U^* .
\]
Assume it carries a perfect symmetric pairing between bottom and top, used for the displayed identification, and a nondegenerate symmetric form S on M. Assume the divisors considered are self-adjoint between complementary weights for this pairing. Thus a reference ample L acts by \(A:U\to M\) and \(A^t S:M\to U^*\), and directions \(D_i\) act by \(B_i,B_i^t S\). Assume
\[
                  G=A^t S A>0 .
\]
We may reverse the entire pairing before imposing this hypothesis. Write
\[
 B_i=A H_i+F_i,\qquad
 H_i=G^{-1}A^t S B_i,\quad A^t S F_i=0 .
\]

**Lemma.** The restriction of S to \(\sum_i F_i(U)\) is negative semidefinite.

Let \(r=\dim U\ge1\). Take the exterior power of order \(r+1\), by using \(r+1\) factors as in Section 2. Its bottom and top are
\[
            \det U\otimes M,\qquad \det U^*\otimes M
\]
in weights \(-r,r\). Use one direction B, and set \(A_t=A+tB,\ G_t=A_t^t S A_t\). On the original three spaces the exponential of the raising operator \(L+tD\) is the unipotent block matrix with diagonal identities, first subdiagonal \(A_t,A_t^t S\), and bottom-left block \(G_t/2\). On the exterior power, its bottom-to-top coefficient is
\[
    Q(t)=\pm\det(G_t/2)\,R_t,\qquad
    R_t=I-2 A_t G_t^{-1} A_t^t S .                                      \tag{2}
\]
Indeed take a minor with the r bottom columns and one middle column, the r top rows and one middle row. Ordering the top rows first, the upper-left block of the minor is \(G_t/2\). Its Schur complement gives the indicated matrix entry. The sign depends only on ordering. Also
\[
 Q(t)= \left.(L+tD)^{2r}\right|_{\rm bottom}/(2r)!
\]
on the exterior power, using the derivation actions of the sums. This follows by expanding the exterior power of the exponential, or differentiating it at a common scalar parameter and using its initial value.

Cut the ambient product by \(2r-1\) copies of the unit class (sum of the pullbacks of L). The exterior summand now has two degrees. The bottom survives by \(Q(0)\) invertible. As in Section 3.3, multiplying by the cutting product identifies its new top with the previous top. On the bottom, the operators \(Q(0)^{-1}Q'_i(0)\) for the several directions equal \(2r\) times the directional operators of Section 3.1, since the raising operators commute. The scalar logarithmic derivatives from the determinant in (2) can be subtracted by directions proportional to L. Hence (1) holds for the list \(R_0^{-1}R'_i(0)\).

Use the splitting \(M=AU\oplus P\), \(P=(AU)^\perp\). The matrix \(R_0\) is minus the identity on AU and the identity on P. Differentiating the orthogonal projection \(A_tG_t^{-1}A_t^t S\), the terms from \(A H_i\) cancel. In the displayed splitting one gets
\[
 R_0^{-1}R'_i(0)=
       \begin{pmatrix}0&2G^{-1}F_i^t S|_P\\ -2F_i&0\end{pmatrix}.        \tag{3}
\]
Couple to symmetric matrices \(C_i\) on a Euclidean space and put \(\mathcal F=\sum F_i\otimes C_i\). The square of the sum of (3) tensored by \(C_i\) has upper-left block
\[
         -4 (G^{-1}\otimes I)\mathcal F^t(S|_P\otimes I)\mathcal F ,
\]
and its off-diagonal blocks are zero. By (1) the square cannot have a negative eigenvalue. Since \(G>0\), a positive direction of the pulled-back symmetric form would give just such a negative eigenvalue, by conjugating with the positive square root of \(G\otimes I\). Finally choose \(C_i\) exchanging the zeroth and i-th basis vectors and killing all others. Applied to \(\sum u_i\otimes e_i\), the map \(\mathcal F\) gives \((\sum F_i u_i)\otimes e_0\). This proves the lemma. The case of no directions is immediate.

## 5. The sign on sums of divisor products

Let \(n=4\) and use the data of Section 2 with the divisor Hodge index theorem on \(R^1\). Take L rational ample. On the square take the alternating tensor summand and cut by four copies of \(L_1+L_2\), where subscripts denote pullbacks. In the uncut alternating space the bottom codimension is one, with vectors
\[
                      1\wedge u=1\otimes u-u\otimes1,\qquad u\in R^1.
\]
Its centered weight is \(-3\), since the alternating part in degree zero vanishes. The top weight is 3. After cutting the surviving weights are \(-1,0,1\). Restriction does not kill any vector in the two bottom degrees before cutting by injectivity. The pairing on the alternating part is perfect by orthogonality to the symmetric part, both before cutting and in the paired quotient. Use the negative of one half of the intersection form on this part, suppressing the positive multiplier from integral cuts. The chosen divisors are always sums of the same divisor on the two factors and preserve both parts.

On the bottom, G of Section 4 is computed by the sixth power of \(L_1+L_2\), since four powers made the cut. Binomial expansion gives
\[
  G(u,v)=20\int L^3u\int L^3v-15\int L^4\int L^2uv .
\]
The two terms with the divisors on different factors have coefficient \(\binom63\), the two with both on one factor have coefficient \(\binom62\). Hence G is positive definite: on the line L its value is \(5(\int L^4)^2\), and on the orthogonal primitive divisor space use the ordinary Hodge index theorem.

Suppose \(z=\sum_i D_i u_i\) in \(R^2_{\mathbf R}\), with \(Lz=0\). Replace the list by the symmetrized list of pairs, taking half of each order, so that \(\sum_i D_i\wedge u_i=0\). Expand the first entries in a fixed rational basis of the allowed divisor space and take the real coefficients into the second entries. Both the product sum and the vanishing alternating sum are unchanged. Thus the directional data in Section 4 can be taken rational. The middle vector
\[
        \sum_i (D_{i,1}+D_{i,2})(1\wedge u_i)=1\wedge z
\]
is orthogonal to \(AU\). Indeed, in pairing with \( (L_1+L_2)(1\wedge v)\) use five powers of \(L_1+L_2\) on the square. Every potentially contributing term has at least one L on the factor with z, and vanishes. Thus this vector equals its projection \(\sum_i F_i u_i\), with the bottom identified with \(R^1\). The lemma gives nonpositivity of its middle form. By expansion this says
\[
                    -\int_X L^4\int_X z^2\le0 ,
\]
since the cross term contains \(L^2z\) and vanishes. This proves the first assertion of Theorem B.

For the second, suppose \(\beta^2<2\alpha\gamma\). In the algebra of the two given divisors the three quadratic monomials have pairing matrix
\[
       \begin{pmatrix}0&\alpha&\beta\\
                 \alpha&\beta&\gamma\\
                 \beta&\gamma&0\end{pmatrix},
 \qquad \det=\beta(2\alpha\gamma-\beta^2)>0.
\]
The cubic space is two-dimensional by hypothesis and pairs perfectly with x,y by testing \(x^3,y^3\). In particular every cubic monomial is a rational linear combination of those two, by the rational intersection matrix. Thus the algebra in cohomology has rational model with perfect pairing and dimensions \(1,2,3,2,1\). But the displayed form has one positive and two negative eigenvalues, by the determinant and the nonsingular indefinite upper-left minor. Multiplication of the divisor space by \(L=x+y\) gives a subspace with one positive and one negative eigenvalue by the divisor Hodge index theorem. The remaining negative line is primitive by perfect pairing in degrees one and three, contradicting the just-proved sign. This also proves the claimed cut through the entire range below 2 including the boundary \(16/9\).

## 6. Finite splitting and the fourfold theorem

We give the geometric details of the passage to arbitrary cycles. In particular the polarization used upstairs must be ample, not merely big and nef.

**Finite splitting lemma.** Given a finite list of vector bundles on a smooth projective variety X, there is a finite surjective morphism \(f:Y\to X\) with Y smooth projective connected such that all the pulled-back bundles admit filtrations by subbundles with line bundle quotients.

For a bundle of rank \(d+1>1\) take the projective bundle of one-dimensional quotients. In it take d general divisors in the N-th power of a very ample system for \(N>\dim X\). We claim that their intersection has dimension zero on every fiber. Inductively, after \(i-1\) cuts with the expected dimensions, the fibers are complete intersections of pure dimension \(d-i+1\). If \(i\le d\), to contain one of the finitely many irreducible components of a fixed fiber imposes at least \(N+1\) conditions. In fact two sections of the initial very ample bundle with nonconstant ratio there have linearly independent monomials of degree N on the component. The incidence of dimension failure is closed by upper semicontinuity for the projective family. Its fibers over the base therefore have codimension at least \(N+1>\dim X\) in the parameter space. A general member avoids it. The dimensions cannot be smaller by projectivity, ampleness and the dimension theorem. This proves the claim. Bertini for a very ample complete system gives smoothness, also in positive characteristic. One may take a connected component, since every component has the dimension of X and is finite over X. Pull back the tautological quotient sequence there. Its kernel has rank one less. Repeating on kernels and then on the other bundles proves the lemma. These finite maps between smooth varieties of equal dimension are also flat by miracle flatness.

On a smooth fourfold every rational class of codimension two is a rational combination of degree-two Chern polynomials in finitely many vector bundles. Indeed for an integral codimension-two subvariety take a finite locally free resolution of its structure sheaf and use the leading term of the Chern character (Grothendieck–Riemann–Roch, or Fulton, *Intersection Theory*, Chapter 15). The codimension-two character of a bundle is \((c_1^2-2c_2)/2\). Apply the lemma. Thus a given real numerical class pulls back to a sum of products of divisors, using a finite rational spanning list. Numerical equivalence is preserved by pullback by projection formula. If \(Lz=0\) numerically then \(f^*z\) is primitive for the ample \(f^*L\) on Y. Apply Section 5 on Y and divide by \(\deg f>0\). The degree is the entire function-field degree including any inseparable factor, invertible in the rationals by the finite flat pull-push formula. The one-cycle hypothesis is used on this new smooth **fourfold**, not on its powers or high-dimensional sections.

This gives nonnegativity on the entire numerical primitive space on X. The numerical middle pairing is perfect. The block \(L N^1(X)\) is nondegenerate by divisor index, with orthogonal complement exactly \(\ker L\) by duality with divisors. Therefore the primitive form is nondegenerate and nonnegative, hence positive definite. This proves Theorem A for fourfolds.

## 7. Higher dimensions and strictness

Let \(n\ge5\) and take \(z\in N^2(X)_{\mathbf R}\) with \(L^{n-3}z=0\). On any smooth fourfold Y cut by \(n-4\) sufficiently high multiples of L, every numerical divisor comes from X by the Grothendieck–Lefschetz theorem (in the complete-intersection form, SGA 2, XII). Equivalently, for this step one can use weak Lefschetz in degree two together with the one-cycle theorem in dimension n derived from the same divisorial Tate input as in Section 1. We give the divisor argument from SGA 2, to keep the hypothesis on fourfolds only. For a smooth chain down to dimension four the successive Picard restriction maps are isomorphisms. In the use below one can take such a chain with all equations of one common sufficiently large degree m relative to a very ample H. For clarity, the vanishings for extension across the infinitesimal neighborhoods require no Kodaira vanishing here. If \(X_j\) is cut by j of the equations and \(\dim X_j\ge4\), then
\[
             H^a(X_j,\mathcal O_{X_j}(-tmH))=0
                   \qquad(a=1,2,\ t\ge1).
\]
Indeed the Koszul resolution on X uses negative twists \(-(t+b)mH\) at position \(-b\), \(0\le b\le j\). The groups on X in degrees \(a+b<n\) vanish by Serre duality and Serre vanishing uniformly in \(t,b\) for m large. This verifies the Picard extension step, with the effective Lefschetz theorem of SGA 2 for algebraization. Hence \(\left.z\right|_Y\) is numerically primitive, by pairing \(L|_Y\,z|_Y\) against the restricted divisors. The fourfold statement gives
\[
                           \int_X L^{n-4}z^2\ge0.
\]
In case of equality the restriction vanishes numerically on every such Y.

We justify using sections through a prescribed smooth surface S in X. Choose a very ample integral multiple H of L. For large m the ideal of S twisted by \((m-1)H\) is generated. Thus sections at twist m generate first jets off S, by multiplication by the very ample system, and generate the conormal fibers along S. A general tuple of \(n-4\) sections cuts out a smooth fourfold, with all partial intersections smooth. Indeed for j initial equations and a fixed point of S, the bad rank locus on conormal values has codimension
\[
                        (n-2)-j+1\ \ge 3>\dim S .
\]
Off S the bad first jets for each initial intersection have codimension \(n+1\), including vanishing of the values. The dimension count and finiteness of the set of j suffice. The smooth complete intersections are connected by ordinary weak Lefschetz. Hence in the equality case \(z\cdot[S]=0\) for every such smooth surface.

For completeness, smooth projective surfaces in X span the numerical group of dimension two. Put \(c=n-2\). Given any rational cycle of codimension c, take an integral virtual bundle with character zero below c and character in degree c a fixed nonzero multiple of that cycle, using structure sheaves as in Section 6. Write the virtual bundle as \([U_+]-[U_-]\). Embed \(U_-\) as a subbundle in a sum of copies of a high power of H by dual generation. Add the locally free quotient to \(U_+\), and trivial summands if needed. This gives a bundle G of rank \(R\ge c\) whose class differs from the virtual bundle by a sum of line powers of H. By Newton identities
\[
                   c_c(G(tH))=\lambda z_0+\mu(t)H^c
\]
for the given cycle \(z_0\), with \(\lambda\ne0\) and \(\mu\) of degree c and positive leading coefficient. For large t choose \(R-c+1\) general sections. Their first degeneracy locus is smooth of dimension two with the displayed class, by the determinantal formula. Indeed the second rank drop has codimension \(2(c+1)>n\) in the values, and a nontransverse first drop has codimension \(c+(n-c+1)=n+1\) in the jets. The jets are generated using generation at \(t-1\) and very ampleness of H. The positive leading degree ensures nonemptiness. Disconnected smooth loci can be handled componentwise. Finally \(H^c\) itself is represented by a smooth complete intersection, proving the spanning assertion.

It follows that z is numerically zero in the equality case. The form \(\int L^{n-4}uv\) on \(N^2(X)\) restricts on \(L N^1(X)\) to the ordinary nondegenerate divisor form. Its orthogonal complement is precisely the indicated primitive kernel by numerical duality. Hence the full pairing is nondegenerate. Numerical duality again gives the asserted isomorphism. This finishes the proof.

## 8. Applications and scope

For a smooth fourfold in \(\mathbf P^3\times\mathbf P^3\) with Picard number two and both projections of maximal dimension, apply Theorem B with the restrictions of the two hyperplane classes, whenever all three mixed degrees are positive. The first and last mixed degrees are positive by dominance and finiteness of the other projection on a general fiber (the embedding identifies that fiber with a curve in three-space). The middle is positive by log concavity. The cubic span has dimension two under the one-cycle theorem. This gives the sharp target inequality without numerical restrictions on the normal bundle or bidegree.

Let Y be a smooth projective threefold with first Betti number zero. Suppose a smooth connected surface S in Y has a surjective morphism to a smooth projective curve C of positive genus g, and F is the class of a fiber. Then
\[
                          [S]\cdot F\le0 .
\]
Indeed the graph over S gives a class on \(C\times Y\). Keep only its Künneth component in \(H^1(C)\otimes H^3(Y)\) using the algebraic degree-one projector of C. This is primitive for a sum polarization because \(H^5(Y)=0\) by duality and \(H^3(C)=0\). Its square is \(-2g\,[S]\cdot F\). In detail, the induced map \(u:H^1(C)\to H^3(Y)\) is pullback followed by Gysin. Its transpose composite is \([S]\cdot F\) times the identity by self-intersection on S and projection formula to C. The correspondence trace for the degree-one projector contributes the minus sign. Theorem A gives the asserted inequality, including in the presence of singular fibers or inseparability. No extension of the map beyond S or sign assumption about ramification was used.

Theorem A concerns the **numerical** group. Nonnegativity on algebraic classes satisfying cohomological primitivity follows, but this argument alone does not turn a numerically zero codimension-two cycle into a zero cohomology class. It also does not assume numerical hard Lefschetz in higher codimension or prove B for arbitrary dimension.
