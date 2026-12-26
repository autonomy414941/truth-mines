# Numerical lines and the Lefschetz standard conjecture in positive characteristic

## 1. A rank criterion

Fix a positive characteristic p and \(k_0=\overline{\mathbf F}_p\). Let \(\mathcal N\) be the pseudo-abelian rigid category of pure numerical motives with **rational coefficients** over \(k_0\), including all Tate twists. Let
\[
                P=\operatorname{Pic}(\mathcal N)
\]
be the abelian group of isomorphism classes of tensor-invertible objects. Rank means \(\dim_{\mathbf Q}(P\otimes_{\mathbf Z}\mathbf Q)\), without finite generation. Write \(\mathbb L\) for the Lefschetz line of weight two. We keep the usual cohomological sign in the symmetry and suppress twists on cohomological operators when they are understood.

**Theorem 1.** The following are equivalent.

1. The Lefschetz standard conjecture B holds for smooth projective varieties over all algebraically closed fields of characteristic p, for geometric rational etale cohomology at a single fixed prime \(\ell\ne p\).
2. The group P has rank one.
3. Every invertible numerical motive of weight w over \(k_0\) has even weight and square isomorphic to \(\mathbb L^w\).
4. Every simple rational numerical motive M of weight w over \(k_0\) satisfies \(M\simeq M^\vee\otimes\mathbb L^w\).

In particular the universal assertion at one prime gives the universal assertion at every invertible prime. The weight-zero part in (3) may be nontrivial of exponent two. We do not assume or conclude that every invertible numerical motive is a Tate motive.

The direction from (2) to (1) uses the companion theorem *Prime-field reduction for Lefschetz inverses and numerical comparison*, Theorem B. It needs no new positivity assertion. The direction from (1) to (4) uses Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic*. For the local result below, no input from either companion theorem is necessary.

**Theorem 2 (individual test).** On any smooth connected projective \(X^n\) over \(k_0\) fix \(0\le j<n\). Write \(D_j\) for the line in numerical motives given by the **ordinary** determinant of \(h^j(X)\), using the symmetric projector for odd j. Define the weight-zero numerical line
\[
                     A_j(X)=D_j^{-2}\otimes\mathbb L^{j b_j},
                     \qquad b_j=\dim H^j(X).
\]
Then
\[
         B_j(X)\quad\Longleftrightarrow\quad A_j(X)\simeq 1
             \quad\Longleftrightarrow\quad A_j(X)\text{ has finite order}.
                                                                         \tag{1}
\]
Here \(B_j\) refers to the inverse in this single degree. There is no lower-degree assumption. The numerical line does not depend on the prime, or on a choice of polarization. Consequently either the inverse exists for every polarization and every prime, or the line has infinite order. In the latter case a homological lift of this line has a morphism from the unit nonzero in realization, all of whose positive tensor powers are nonzero in realization and zero in numerical motives.

The determinant method has classical precedents. Compare Bruno Kahn, *Motivic zeta functions of motives*, Lemma 2, Conjecture 2, Proposition 2 and Corollary 1(d), including the implication from a stronger Picard conjecture to conservativity on finite-dimensional motives and the determinant identity under B. Our ordinary determinant on a pure odd component uses the line itself, inverse to the corresponding factor in the superdeterminant convention. Here the criterion uses the rank of the numerical Picard group over a single prime-field closure. The two additional points for the universal equivalence are propagation from that field and the control of **arbitrary** rational numerical lines in the converse. No finite-dimensionality assumption on Chow motives is used.

## 2. What can be lifted

Write \(\mathcal H\) for the rational category modulo homological equivalence for the given cohomology. Over \(k_0\) every smooth projective variety and finite list of cycles descend to a finite field. The Kunneth projectors are algebraic by the classical Frobenius construction of Katz–Messing. Indeed the factors of the Frobenius characteristic polynomial in different degrees are relatively prime by the distinct weights, and the usual polynomial projections give the required projectors without semisimplicity of Frobenius on cohomology. These factors are independent of the invertible prime by the Weil conjectures and the zeta function. Thus their images in \(\mathcal N\) are independent of the prime. This gives the weight grading on \(\mathcal N\), since maps between distinct weights already vanish in \(\mathcal H\). Finite sums with twists are graded in the same way, and the grading is inherited by summands.

For clarity, the functor \(\mathcal H\to\mathcal N\) is full and essentially surjective after idempotent completion, and reflects isomorphisms. Here are the needed elementary details. On a finite sum of homogeneous pieces of the same weight, any endomorphism zero in \(\mathcal N\) has zero categorical traces of all positive powers. Each is the ordinary trace with a common sign. Hence the endomorphism is nilpotent by Newton identities in a faithful finite-dimensional realization. This applies separately to each of finitely many weights. Thus a lift x of a numerical idempotent has nilpotent error \(x^2-x\), so iteration of \(x\mapsto 3x^2-2x^3\) gives an actual homological idempotent with the same numerical image. This proves essential surjectivity. Maps between such summands lift by compression. A morphism whose numerical image has an inverse admits a lift of that inverse. The two composites are identities plus nilpotents, hence invertible. This proves reflection of isomorphisms.

An invertible numerical object has endomorphism ring \(\mathbf Q\), so has just one weight. Choose a homological lift in that weight. Its categorical dimension has square one. Indeed the dimension of an invertible object times the dimension of its dual equals one, and the two categorical dimensions agree. On the lift this is a signed ordinary dimension, so its cohomology is a single line. The lift is itself invertible by the evaluation morphism or by reflection of isomorphisms. In particular no unproved fiber functor on the numerical category is used here.

## 3. The determinant dichotomy

On \(h^j(X)\), the realized commutativity constraint is the ordinary switch times \((-1)^j\). Use the alternating idempotent on \(b_j\) factors for even j and the symmetric idempotent for odd j. Both thus give the ordinary determinant in realization, a one-dimensional object. For \(b_j=0\) the determinant is the unit and the inverse assertion is empty. The weight of the determinant is \(j b_j\). The construction gives the stated prime-independent numerical line.

With \(d=n-j\), multiplication by \(L^d\) gives a morphism
\[
                f:h^j(X)\longrightarrow h^{2n-j}(X)\otimes\mathbb L^{-d}
                            \simeq h^j(X)^\vee\otimes\mathbb L^{j}.
\]
All terms here are in \(\mathcal H\). Poincare duality gives the indicated identification. In realization this is an isomorphism by hard Lefschetz. Its determinant, tensored with the dual of the source determinant, is therefore a morphism
\[
                            a:1\longrightarrow\widetilde A_j            \tag{2}
\]
nonzero in realization, where \(\widetilde A_j\) is the indicated lift of \(A_j\).

If the numerical line has finite order q, its q-th power is already isomorphic to 1 in \(\mathcal H\) by Section 2. The morphism \(a^{\otimes q}\) becomes a nonzero rational scalar under that identification, hence is invertible. Compose \(1_{\widetilde A_j}\otimes a^{\otimes(q-1)}\) with its inverse to give a left inverse to a. Its realization is a two-sided inverse between lines, so faithfulness on homological motives makes it an actual inverse. Thus \(\det(f)\) is invertible in \(\mathcal H\).

For completeness the ordinary adjugate argument in this category needs only the determinant projector and rigidity. Use the same sign-adjusted exterior construction on \(b_j-1\) factors. Pair these with the last factor using the determinant projector. The induced morphism from this penultimate power to the dual of the object tensored with the determinant has an inverse given by including the determinant in the tensor power and contracting one slot with the dual. On ordinary vector spaces the two composites are nonzero rational scalars times the identity, with common scalar determined by the normalization of the alternating idempotent. This can be checked on an ordered basis with one vector omitted. Super switches introduce at most the fixed parity sign. Divide by this scalar and use faithfulness. Applying the penultimate power of f and the inverse determinant therefore gives the dual of the inverse of f by the usual exterior-algebra identity. Dualizing gives the desired rational correspondence. This is also the determinant criterion of Kahn, Lemma 2.

Conversely an algebraic inverse, compressed by the degree projectors, inverts f and trivializes (2). This proves (1). For an infinite-order line every positive power is nontrivial, hence has no map from the unit in the semisimple numerical category of Jannsen. The corresponding powers of (2) remain nonzero between one-dimensional realizations. This proves the last assertion as well.

## 4. The rank equivalence

The weight map on P takes \(\mathbb L\) to 2, so its kernel is torsion exactly when P has rank one. Under that rank condition, all the degree-wise lines in (1) are torsion. This proves every complementary inversion over \(k_0\) at every prime. The prime-field reduction quoted in Section 1 proves (1) of Theorem 1. Neither numerical positivity nor the existence of a cohomological realization on \(\mathcal N\) is needed in this implication.

We detail the converse, including the role of rational coefficients. Assume all B over \(k_0\) at the fixed prime. Ordinary Lefschetz strings, their primitive projectors and the inverses between their levels are algebraic. To recall the construction, compress the inverse at bottom degree j on the remainder after removing all longer strings. Its shift leaves only the two endpoints. If this is v, with \(d=n-j\), the operators \(L^s v L^{d-s}\) project to its successive levels. Subtract their sum and continue. The last middle remainder needs no inverse. This works at the level of homological motives and passes to numerical motives.

By numerical semisimplicity, any simple summand of a finite sum of twists of varieties therefore occurs, up to twist, in some primitive piece \(P^j(X)\), with \(j\le n\). Choose a rational idempotent in that primitive piece giving this simple summand, and lift it to a homological idempotent e supported on the same primitive bottom. Let
\[
                  u=e v
\]
be its inverse tensor on \(X^2\), where v is the full primitive endpoint inverse just described. In the middle take v to be the primitive projector. We have \(u L^d=e\) on the bottom and zero elsewhere, so u is not numerically zero. Its class belongs to \(P^j(X)\otimes P^j(X)\) and is primitive in codimension j for \(H=L_1+L_2\) since \(H^{2d+1}u=0\). Thus the companion primitive sign theorem gives
\[
                 0<(-1)^j\int_{X^2} H^{2d} u^2
                         =\binom{2d}d\,\operatorname{Tr}(e^\dagger e),    \tag{3}
\]
where the adjoint is for \(\int_X x y L^d\) on the primitive part. To check the equality, only the product \(L_1^dL_2^d\) contributes. Geometric transpose of u is the inverse tensor of the adjoint under this pairing. The supertrace of \(u^t L^d u L^d\) is the intersection with one transpose and is \((-1)^j\) times the ordinary trace on degree j. This gives (3) also in odd degree. Crucially e and u came from **rational** cycles. No ordering on the cohomology field and no sign assertion for arbitrary coefficient-field projectors are used.

The restriction of the primitive pairing to the numerical image of e must now be nonzero. Otherwise \(e^\dagger e\) would vanish numerically by the factorization of that restriction through e and its dual, contradicting (3) by the trace. It gives a nonzero morphism of the simple object to its dual twisted by \(\mathbb L^j\), hence an isomorphism since both are simple. Twisting back gives the claimed isomorphism at weight w.

For a line the restriction in odd degree would be an alternating form on a one-dimensional realization and therefore zero already homologically. Hence its weight is even. The self-duality gives the square relation of (3) of Theorem 1. Conversely either the square relation or the assertion about all simples forces the weight-zero subgroup of P to be killed by two, since every invertible object is simple. Both imply rank one, completing the equivalence.

## 5. Further explicit consequences and limits

The proof separates two sources of difficulty.

* A single variety not satisfying \(B_j\) over \(k_0\) produces the particular infinite-order normalized determinant \(A_j\), along with its tensor powers of nonzero homological sections invisible numerically. It is enough to exclude infinite order on these specific lines to get universal B, regardless of other elements of P. This direction uses only Theorem 2 and prime-field reduction.
* A failure of B over any algebraically closed extension of \(k_0\) also forces such an example over \(k_0\). More precisely if the initial range through i fails on a polarized n-fold of transcendence degree of definition b, the alteration in prime-field reduction has dimension \(2n+b\) and fails \(E_i\). Hence \(B_{2i}\) fails there, so its \(A_{2i}\) has infinite order. This is uniform in the sense of the dimension bound, without asserting an effective choice of alteration.
* Conversely an infinite-order weight-zero numerical line anywhere in this rational category would disprove universal B by (3) and the primitive sign theorem. An order-two line gives no such contradiction.

One may formulate the rank-one assertion as the absence of a second rationally independent direction next to the Lefschetz line. Showing that absence remains an open step here. The result does not prove the stronger Picard conjecture that all numerical lines over \(k_0\) are Tate, nor D for arbitrary cycles.

### Sources

* N. Katz and W. Messing, *Some consequences of the Riemann hypothesis for varieties over finite fields* (1974).
* U. Jannsen, *Motives, numerical equivalence, and semi-simplicity* (1992).
* B. Kahn, *Motivic zeta functions of motives*, Lemma 2, Proposition 2 and Corollary 1(d), at https://webusers.imj-prg.fr/~bruno.kahn/preprints/zetamot.pdf .
* Companion paper proofs, *Prime-field reduction for Lefschetz inverses and numerical comparison*, Theorem B, and *Primitive intersections of algebraic cycles in arbitrary characteristic*, Theorem A.
