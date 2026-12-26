# The comparison conjecture for surfaces of geometric genus at most one with moving curves

*Proposed proofs in positive characteristic. This paper uses the two preceding arguments on adjoining moving curves and on special divisors. It does not use a conjectural positivity assertion, a Tate theorem for divisors on surfaces, or a lifting of the surface.*

## 1. Results

Let k be an algebraically closed field of characteristic p, and fix \(\ell\ne p\). Write \(H^i\) for geometric étale cohomology with \(F=\mathbf Q_\ell\) coefficients. All varieties are smooth, connected and projective over k. D means equality of homological and numerical equivalence for rational algebraic cycles, in all codimensions. The comparison in a single codimension j is denoted by \(D^j\).

Let S be a surface, C an arbitrary curve, and set
\[
                 T=C\times B_1\times\cdots\times B_m,\qquad m\ge1.
\]
The curves \(B_i\) are of genus \(g_i\ge1\), of p-rank \(f_i\ge\min(2,g_i)\), with full connected algebraic symplectic monodromy on first cohomology over \(\overline{\mathbf F}_p\). Here we take the identity component of the Zariski closure of the geometric Galois action over a finitely generated field of definition over \(\overline{\mathbf F}_p\). Finitely generated extensions do not change this component. The curves may repeat. There is no assumption on the fields of definition of C or S relative to these curves.

**Theorem 1.** Write \(t(S)=b_2(S)-\rho(S)\), \(p_g(S)=h^2(S,\mathcal O_S)\), \(g=\min_i g_i\) and \(f=\min_i f_i\). Each of the following conditions suffices for \(D(S\times T)\).
\[
         t(S)<4g,\qquad p_g(S)<f,\qquad p_g(S)\le1.                   \tag{1}
\]
One may adjoin arbitrary powers of the Jacobians of the indicated moving curves. One may omit C. The hypotheses on a moving curve of genus one mean just that its j-invariant is transcendental over the prime field.

For example this gives \(D^2(C\times S\times B_1)\) and \(D^3(S\times C\times B_1\times B_2)\) for **every** K3 surface and every curve C with any moving curves as above. In particular the two moving curves in the fivefold statement may be arbitrary elliptic curves of nonconstant j-invariant. They may coincide, the K3 surface need not be constant, and there is no characteristic restriction other than invertibility of the coefficient prime. The conclusion in (1) is not limited to K3 surfaces.

The boundary in the last condition when \(f=1\) uses an additional idea. An isotropic image with the minimum nonzero slope cost has to involve a single moving elliptic curve. Its multiplicity is an arithmetic character. Rationality of the whole Frobenius polynomial and the denominators of crystalline slopes force this character to come from a **constant elliptic** factor of C. A specialization to a new divisor then kills this possibility.

## 2. Inputs and projectors

We recall precisely what is needed from the two accompanying papers.

* [MC], *Numerical and homological equivalence after adjoining moving curves*, Theorem A and Proposition 2.1. With base field of constants \(\overline{\mathbf F}_p\), adjoining any list of the \(B_i\) preserves D for a product of curves and abelian varieties already satisfying D. In the joint connected arithmetic algebraic monodromy on first cohomology of finitely many curves including the \(B_i\), each distinct isogeny class among \(J(B_i)\) contributes its own simple normal symplectic factor, acting in the standard representation on the corresponding first cohomology. On the other first cohomologies this factor acts only on copies coming from that same Jacobian, and by the same standard representation. The splittings on first cohomology are given by rational divisor correspondences.
* [SD], *Numerical correspondences kill new divisors even with bad reduction on the target*, Proposition 5.1. For an elliptic curve E of nonconstant j, **any** elliptic curve J, and any surface S, one has \(D(S\times E\times J)\). The proof specializes the two curves to an isogenous pair without assuming good reduction of S at that place.

The first input uses semisimplicity and the homomorphism theorem over finitely generated fields, with the slope range of first cohomology to identify the simultaneous symplectic factors. Distinct isogeny classes give distinct simple factors since otherwise the standard representation would occur on a first cohomology having no such abelian subvariety, contrary to [MC], Proposition 2.1. In particular, since products of two curves are surfaces, we have
\[
                 D(T^2),\qquad D(D_0\times T)\ \text{for every curve }D_0
                                                                         \tag{2}
\]
by starting with \(C^2\) and \(D_0\times C\). D for surfaces here is just the divisor and degree comparison.

On S use the classical algebraic Künneth projectors. Split the second cohomology orthogonally into the divisor span and its nondegenerate orthogonal complement W of dimension \(t(S)\). This projector is algebraic over the rationals by the inverse intersection matrix on the Néron–Severi space. We use an algebraic projector e to W. The other summands factor cohomologically, by rational correspondences, through points and curves with Tate shifts. For degree one one can restrict to a smooth ample curve, with left inverse given by its Gysin followed by the classical degree-one inverse on S. For degree three use the same Lefschetz isomorphism. The degree projectors and the injection and retraction can be compressed to the indicated degrees. These operations require no comparison on a product with S.

## 3. The isotropic image

Let z be a numerical zero on \(T\times S\). Regard it as a correspondence from T to S. Every composition with a rational algebraic correspondence is still numerically zero by transposition of complementary tests. The part of z outside e therefore vanishes in cohomology by (2), using also D on T by a section. We may replace z by \(ez\). With its natural shift, its only possibly nonzero action has the form
\[
                           H^{2a}(T)(a-1)\longrightarrow W.             \tag{3}
\]
Here a is an integer, and an out-of-range input gives the zero map. The equality \(D(T^2)\) gives \({}^tz\,z=0\) on cohomology. Hence the image L of (3) is totally isotropic in W. Indeed the cup pairing of any two outputs is the pairing of an input with their transpose composite on the other input, irrespective of the degree shift.

Descend the data to a common finitely generated field K over the prime field. We may pass to a finite extension so the joint arithmetic algebraic group G on the first cohomologies of the curves is connected, and all divisor splittings are defined. This G is reductive by abelian semisimplicity. The input in (3) is a representation of G, including the Tate twist since the similitude is available from a curve. The kernel is Galois-stable, hence G-stable by Zariski closure. Thus L, as a **quotient of the input**, carries the G-action without any reductivity requirement on the cohomology of S.

Let H be the product of the distinguished simple symplectic factors. We may extend scalars to \(\overline F\) to discuss irreducible constituents. On \(H^1(C)\) the summands are copies of the distinguished standards and a summand \(W_0\) on which H acts trivially, by [MC]. In even degrees of T all H-invariants are spanned by classes of rational products of divisors and fundamental classes. Indeed use the decomposition into degree slots of the curves. The degree-one slots are even in number. A single occurrence of \(W_0\) would leave an odd number of standard slots, which admit no invariant because some factor acts by its central negative identity on an odd number of slots. Otherwise pair the standards belonging to each factor by the symplectic first fundamental theorem. Each pairing tensor is a mixed diagonal transported by rational divisor correspondences. Degree zero and two slots require only fundamental classes and points.

The map (3) kills those invariants since a rational cycle input gives a divisor on S whose class belongs to W. Complete reducibility therefore excludes any trivial H-constituent of L. If L is nonzero, a nontrivial constituent has dimension at least \(2g\). This follows, for instance, from the orbit count below. Nondegeneracy of W and total isotropy give
\[
                                  t(S)\ge 2\dim L\ge4g .             \tag{4}
\]
This proves the first test.

## 4. A slope estimate using only the geometric genus

Spread the data over a smooth geometrically integral base over a finite field, with good reduction after shrinking. We take the constant field of K and allow finite extensions or a smaller nonempty smooth open as needed. Choose a good closed point of cardinality q such that \(h^2(\mathcal O)\) on the surface equals its generic value by semicontinuity and each p-rank is at least its generic value. Such an open exists by the openness of the p-rank lower bound. Put \(v(q)=1\) for one valuation over p of algebraic numbers. A slope is the resulting valuation of an eigenvalue of geometric Frobenius. We identify algebraic eigenvalues with elements of \(\overline F\) by one embedding.

**Lemma 4.1.** If \(\sigma\) runs with multiplicity over the slopes on the entire \(H^2(S)\) at this point, then
\[
                     \sum_{\sigma}(1-\sigma)_+\le p_g(S).             \tag{5}
\]
In addition the denominator of any reduced slope divides its multiplicity.

**Proof.** Use the free quotient M of the second crystalline cohomology of the special surface over the Witt vectors. Its semilinear p-Frobenius modulo p has rank at most \(p_g(S)\). In fact before taking the free quotient the reduction of crystalline cohomology modulo p injects naturally into de Rham cohomology by the derived base change isomorphism and universal coefficients. Frobenius on the de Rham complex in characteristic p kills positive-degree forms and takes functions to p-th powers. It factors as a semilinear map through the sheaf of functions in degree zero, so the image on second cohomology has dimension at most \(h^2(\mathcal O)\). Passing to the free quotient cannot increase this rank. This uses no torsion-freeness or degeneration of the Hodge spectral sequence.

Consequently the r-th exterior power of semilinear Frobenius maps its integral lattice into \(p^{\max(0,r-p_g)}\) times that lattice, by elementary divisors. Iterate \(\log_p q\) times to get the bound \(\max(0,r-p_g)\) on the smallest normalized valuation on that exterior power for q-Frobenius. Thus the sum of the r smallest slopes is at least \(r-p_g\). Taking r the number of slopes less than one gives (5). The assertion on denominators is the slope classification of isocrystals after base change to an algebraically closed residue field. Equivalently the slope subspace has integral p-valuation of the determinant of its semilinear Frobenius, equal to the slope times its dimension. The comparison of the characteristic polynomials with étale cohomology is the Katz–Messing theorem. \(\square\)

Since L is totally isotropic, L and \(L^\vee(-2)\) both occur in a Frobenius-stable filtration of \(H^2(S)\), as the subspace L and the quotient by \(L^\perp\). Thus
\[
                  p_g(S)\ \ge\sum_{\sigma\text{ on }L}|1-\sigma| .    \tag{6}
\]
The inequality uses the two slopes \(\sigma,2-\sigma\) with multiplicities. It requires no Frobenius semisimplicity on the surface.

## 5. Counting the symplectic weights

Fix one distinguished factor of genus h and p-rank \(f_i\). The slopes of its standard first cohomology at the chosen point are \(s_j,1-s_j\), \(0\le s_j\le1/2\), \(1\le j\le h\). Put
\[
                 a_j=1/2-s_j,\qquad 2\sum_j a_j\ge f_i .
\]
Divide Frobenius on the standard space by \(\sqrt q\) to obtain a symplectic element u. Its lift to the distinguished simple normal factor in G is unique, with the chosen square root, and the remaining factor of Frobenius centralizes that symplectic group. Indeed on the standard representation the remaining action is scalar, and that representation is faithful on the distinguished factor. As a result, on any isotypic summand of L, the slope multiset is the union of translates of the weight valuations for u, one translate for each multiplicity eigenvalue. All valuations used here are valuations of algebraic numbers since the standard eigenvalues and the L eigenvalues are algebraic and the other eigenvalues are quotients. This argument works after taking the semisimple part for purposes of computing eigenvalues.

Consider a nontrivial irreducible representation of that factor with highest weight \(d_1\ge\cdots\ge d_h\ge0\) in the usual torus coordinates. Its Weyl orbit \(\mathcal O\) consists of all signed permutations of d. Every orbit weight occurs. If there are r nonzero entries, the orbit has size at least \(2^r\binom hr\ge2h\), since \(\binom hr=(h/r)\binom{h-1}{r-1}\) and \(2^{r-1}\ge r\). This also proves the dimension bound in Section 3.

For any common real shift c, the sum of absolute values of
\[
                       c+\sum_j w_j a_j,\qquad w\in\mathcal O,
\]
is at least \(|\mathcal O|d_1\sum a_j/h\). Indeed average over all signed permutations with a distinguished entry of size \(d_1\). Each orbit weight occurs equally often. Conditional on the position j of that entry and all other signs and entries, the average of the two absolute values with opposite distinguished sign is at least \(d_1 a_j\). The distinguished position is uniform. Taking c to include the multiplicity shift and the subtraction of one, we obtain a contribution to (6) of at least
\[
                            2d_1\sum_j a_j\ \ge\ d_1 f_i               \tag{7}
\]
for every such copy. This proves the second test of Theorem 1.

If \(p_g(S)\le1\) and L is nonzero, pick a factor acting nontrivially. Equations (6)–(7) force it to be an elliptic factor E with standard highest weight one and multiplicity exactly one. The other distinguished factors act trivially on this copy, by commutation and the absence of characters on a connected semisimple group. There is no complementary summand. Indeed a complement may be taken H-stable and would have some distinguished factor acting nontrivially. To add the slope contributions in this assertion use the simultaneous H-isotypic spaces, which are Frobenius-stable since the action on H is inner by the argument with u on each factor. The first standard copy already costs one and the complement would cost at least one more.

## 6. The elliptic boundary

Suppose then that L has just this two-dimensional standard action. Rational correspondences suffice to reduce (3) to a nonzero map
\[
                        V\otimes W_0\longrightarrow L,\qquad
                                 V=H^1(E).                            \tag{8}
\]
Here are the details. Take degree slots as in Section 3. In order to have a single standard for E and trivial representations of the other distinguished factors, the number of standard slots for E must be odd and every other standard count even. Thus \(W_0\) must occur once by parity. For the other factors insert all pairings. For E leave one slot free and insert pairings in all remaining slots. These maps span the standard isotypic space on the output of the insertions, since the intertwiners from V are obtained by the symplectic first fundamental theorem with one extra dual slot. All insertions are algebraic over the rationals, including the splitting of \(H^1(C)\). The total degree shift is zero after restoring the suppressed slots by points and fundamental classes. At least one precomposition must be nonzero, giving a numerically zero codimension-two correspondence from \(E\times C\) to S with the indicated action.

On the multiplicity space \(\operatorname{Hom}_H(V,L)\) the joint arithmetic group acts by conjugation of the two actions. This is a line after scalar extension, with character \(\lambda\). Evaluation identifies L with \(V\otimes\lambda\) as arithmetic representation. Equation (8) gives a nonzero arithmetic quotient \(W_0\to\lambda\). These descriptions include all twists, as (8) is of weight two without a shift.

**Lemma 6.1.** After finite extension, the line \(\lambda\) occurs on the first cohomology of an elliptic curve defined over a finite field.

**Proof.** It is a lisse character over some smooth open of a finite type model of K, with values in a finite extension of F. For example it is a quotient of a direct summand of the lisse first cohomology of C. The geometric image is finite. Indeed take a sufficiently large positive power so that the compact image lies in a subgroup of the units on which the logarithm is an isomorphism to an additive group. The logarithm restricts on the geometric fundamental group to a Frobenius-invariant element of the first cohomology of the geometric base. This cohomology of a smooth base over a finite field has weights at least one, so the element vanishes. A further finite étale extension kills the finite geometric image (choose an open subgroup excluding the nonidentity elements of that finite image). Thus the character factors through the Galois group of the finite constant field.

Now choose a good closed point as before for this new model, with E ordinary. Denote its cardinality by q. Let \(\beta\) be the value of the character on geometric Frobenius, an algebraic integer of weight one since the character occurs in first cohomology. Its slopes at all p-adic places lie in \([0,1]\). Let \(\gamma,\gamma'\) be the two roots for E, choosing \(v(\gamma)=0\). Both \(\gamma\beta,\gamma'\beta\) occur in the second cohomology of the surface. For each distinct rational conjugate \(\beta_j\) of \(\beta\), the eigenvalue \(\gamma\beta_j\) occurs there too. Indeed apply the same conjugation to the pair of products and use rationality of both characteristic polynomials. The conjugation may permute the two elliptic roots. The resulting numbers for fixed \(\gamma\) and distinct \(\beta_j\) are distinct, even if some other products coincide.

Write \(d=[\mathbf Q(\beta):\mathbf Q]\). The conjugates have mean normalized valuation \(1/2\), since complex conjugation pairs \(\beta_j\) with \(q/\beta_j\). The contribution of these d products alone to the left side of (5) is therefore \(d/2\). In particular \(d\le2\).

A quadratic Weil number need not in general come from an elliptic curve. Here a slope strictly between zero and \(1/2\) is impossible. It would occur in \(H^2(S)\) by the unit root products just found. Its denominator is at least three and hence so is its multiplicity by Lemma 4.1, exceeding the bound in (5). By conjugation the only possibilities are the pair \(0,1\), or slopes all \(1/2\).

In the first case \(\beta\) is ordinary imaginary quadratic and is an elliptic Frobenius eigenvalue by Honda–Tate. Explicitly the center has degree two, p splits in the quadratic field with the two integral slopes, and all division algebra invariants vanish. In the second case \(\beta/\sqrt q\) is a root of unity by Kronecker, using the slopes and the fact that \(\beta\) and \(q/\beta\) are integral. It agrees after taking a common power with a supersingular elliptic eigenvalue. Extend the constants first to the residue field of the closed point and then further as necessary. As the character factors through the constant field, agreement on this Frobenius power gives the claimed occurrence on a constant elliptic curve J. \(\square\)

Finally semisimplicity and the homomorphism theorem for abelian varieties over the enlarged finitely generated field show that there is a rational divisor correspondence from J to C whose action on first cohomology, followed by projection to \(W_0\) and the quotient to \(\lambda\), is nonzero. Indeed choose a lift of the character by complete reducibility and a projection from \(H^1(J)\) to that character over \(\overline F\). The resulting equivariant map lies in the scalar span of algebraic maps by linear descent for the Hom space and the homomorphism theorem. Some rational map therefore has nonzero composite. Precomposing (8) on the C slot yields a numerically trivial correspondence from \(E\times J\) to S with nonzero class. This contradicts [SD], Proposition 5.1. Thus L must vanish and the third test follows.

The result without C follows by taking \(C=\mathbf P^1\) and using a section. The assertion on adjoining powers of Jacobians follows by domination from additional copies of the curves via the sum of the Abel maps on \(g_i\) copies. This map is generically finite and surjective by Riemann–Roch, and pullback followed by pushforward is multiplication by its degree on rational cohomology. The bounds are unchanged. This proves Theorem 1. \(\square\)

## 7. Variants and sources

For the genus tests one may replace \(p_g(S)\) by any upper bound on the left hand side of (5) valid on a nonempty common good open. Such an open pulls back under a generically finite base change, and the normalized slopes at closed points are unchanged on residue field extension. In the second test alone a single suitable good point suffices. For the third, one can also keep a specified good closed point if the lisse representations and the required correspondences are defined throughout that open. The finite étale cover in Lemma 6.1 has a point over it. No constancy of the entire Newton polygon is otherwise needed.

In particular, the argument rules out a failure for a moving elliptic curve and an arbitrary other curve when the surface has geometric genus one. It does not show that every rank-one summand of first cohomology is elliptic, or settle the unrestricted case of two arbitrary constant curves and a surface.

* [MC] and [SD] are the accompanying proposed papers cited in Section 2. Only the statements specified there are used. References for the arithmetic homomorphism theorem, the symplectic invariant theorem and the monodromy of an elliptic curve of nonconstant j are given in [MC].
* For the comparison and slope inputs see N. Katz and W. Messing, *Some consequences of the Riemann hypothesis for varieties over finite fields*, Invent. Math. 23 (1974), for the crystalline comparison of Frobenius polynomials, the crystalline to de Rham comparison of Berthelot and the Dieudonné–Manin classification. Only the free isocrystal and derived reduction of crystalline cohomology for a smooth proper variety over a perfect field are required.
* For the weight bound on the smooth base see P. Deligne, *La conjecture de Weil II*, Publ. Math. IHÉS 52 (1980), Section 3.3. For the finite-field classification see J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*, Séminaire Bourbaki, exp. 352.
