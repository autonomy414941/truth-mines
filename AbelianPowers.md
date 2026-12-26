# The comparison conjecture on powers of abelian surfaces with an arbitrary surface factor

*Proposed paper proofs. These use the companion papers on special divisors and torus specialization. They do not require a general positivity or Tate conjecture.*

## 1. Results

Work over an algebraically closed field k of positive characteristic p. A variety is smooth, projective and connected. We use geometric étale cohomology with coefficients \(F=\mathbf Q_\ell\), for any \(\ell\ne p\), and rational algebraic cycles. D denotes equality of numerical and homological equivalence, with a superscript for the codimension when needed. Put \(k_0=\overline{\mathbf F}_p\) inside k. A constant abelian variety means one defined up to isomorphism over \(k_0\).

**Theorem A.** Let S be an arbitrary surface and A a nonconstant abelian surface. If \(p\ge5\), then
\[
                                  D(S\times A).
\]
Moreover
\[
                                  D(S\times A^m)\qquad(m\ge1)           \tag{1}
\]
if A is simple, or if A has no constant ordinary elliptic isogeny factor. No independence assumption between S and A is required.

These conclusions hold also in characteristics two and three unless A is simple ordinary with quadratic endomorphism algebra. In that remaining case \(D(S\times A)\) suffices for (1), and we obtain (1) unconditionally if A has a good nonsimple specialization. For any nonconstant nonsimple A with a constant ordinary elliptic factor J and any \(m\ge2\) one has exactly
\[
                         D(S\times A^m)\iff D(S\times J^2).             \tag{2}
\]
Here and throughout, isogeny, simplicity and the endomorphism algebra are geometric.

**Theorem B.** For every abelian surface A, including constant ones, and any S, the assertions D on \(S\times A^m\) for all \(m\ge1\) are equivalent to the following bounded tests.
* For p-rank two it suffices to test \(D^2(S\times A^2)\).
* For p-rank one use \(D^2(S\times A^2)\) and \(D^3(S\times A^4)\). The second test is needed in the argument only for a constant simple A.
* For p-rank zero no test is required.

In particular the bounds do not grow with the powers or depend on S. Section 6 identifies the very specific four-slot test left at p-rank one. A sufficient comparison in degree two on the indicated product need not include any claim about higher codimensions on it.

In each unconditional all-powers case, for an arbitrary variety X and \(m>0\),
\[
                        D^2(X\times A^m)\iff D^2(X\times A).            \tag{3}
\]
One may also replace any copies of A in (1) by a curve with Jacobian isogenous to A. For instance this gives \(D^3(S\times A\times C)\) for a genus-two curve C with simple nonconstant Jacobian A when \(p\ge5\).

## 2. Inputs and conventions for the proof

An isogeny can be used in either direction by the degree formula or a quasi-inverse. Nonconstancy is invariant under isogenies for abelian surfaces of positive p-rank. Indeed every finite subgroup scheme of a constant abelian surface of positive p-rank descends to \(k_0\). For a subgroup of prime order different from p use finite étale torsion. In order p, subgroups of type \(\mathbf Z/p\) and \(\mu_p\) descend by étale torsion and duality. The space of homomorphisms from \(\alpha_p\) has dimension at most \(2-f\le1\), where f is the p-rank, by the connected-étale decomposition and Dieudonné theory (the a-number is at most the dimension of the local-local part). Thus there is at most one subgroup of this type, already defined over \(k_0\), as the a-number is unchanged on base extension. Apply this successively on the quotients along a composition series. These arguments allow replacement by a principally polarized isogenous surface and the addition of prime-to-p level after finite extension.

Use algebraic degree projectors on both surfaces and abelian varieties. In a product of abelian varieties resolve cohomology into tensor words in first cohomologies. The exterior powers are algebraic summands by addition and diagonal maps, with the usual signs as in [TS, Section 3.2]. All contractions by polarizations, their inverse tensors and permutations are rational algebraic with the appropriate twists. The inverse pairing in degree one uses the classical Lefschetz inverse there. We may also use endomorphisms of abelian varieties. All these operations preserve numerical triviality by transposing tests, as does exterior product with an arbitrary cycle. Computations of spans may use the coefficient closure \(\overline F\). Whenever taking a linear combination over this field we apply a comparison assertion to the individual rational cycles first.

We use the following inputs from the companion papers.

1. If \(D(P^2)\) holds for a product P of abelian varieties, every numerically zero correspondence
\[
                           H^{2a}(P)(a-1)\longrightarrow H^2(S)
\]
kills the transport of all codimension-a algebraic classes at **any good projective reduction of P**, by [TS, Lemma 2.1]. No good reduction of S is required. The proof uses a strictly semistable alteration of S and divisor index on the components as in [SD, Sections 2–3]. One may extend the valuation over dependent data. The kernel is stable under the connected arithmetic algebraic monodromy on the source. Indeed one may take a common finitely generated field of definition, and such an enlargement preserves connected algebraic monodromy.
2. For full connected geometric symplectic monodromy on \(H^1(A)\), (1) is [TS, Theorem B]. Its proof only needs the symplectic group contained in the connected arithmetic group. For elliptic curves, [SD, Proposition 5.1] gives \(D(S\times E\times J)\) if E is nonconstant and J arbitrary.
3. To prove (1) for all powers, once D on the abelian powers is known, it suffices to prove the even-input assertion into \(H^2(S)\) for all S and all powers. Indeed target degrees zero and four reduce to D on the source. For odd target degrees use the degree-one inverse on S and restriction to an ample curve C in S. Tensor this numerical-zero correspondence with restriction from \(H^1(A)\) to \(H^1(B)\) for an ample smooth curve B in A. This restriction is injective and nonzero. The even assertion with one more copy of A and surface \(C\times B\) applies. This is [TS, Section 7].

For a good specialization at a point of a smooth spread one can take the valuation of the exceptional divisor of the blowup there in codimension greater than one. More generally one may work on the normalization of the blowup of a center. Over a closed point of a finite-field spread we retain the finite-field fiber over the enlarged residue field. All use of Frobenius on such a fiber is over a finite field of definition of the original fiber. We can always take a power of Frobenius to lie in the connected group and define the auxiliary endomorphisms.

## 3. Supersingular reduction and p-rank one

**Lemma 3.1.** An abelian variety B with potentially good supersingular reduction at some discrete valuation satisfies \(D(S\times B^m)\) for every S and every m. This also holds for B itself supersingular.

**Proof.** Recall two facts about a supersingular abelian variety Y of dimension g over an algebraically closed field.
* Its even cohomology is algebraic in the coefficient span, with a rational algebraic basis whose rational span contains the classes of all rational cycles.
* The usual primitive Hodge sign on rational algebraic classes is strict for any polarization.

Here are direct details. Up to isogeny write Y as \(E^g\) for a supersingular elliptic curve E. For a given polarization we may arrange a product of positive rational multiples of the curve polarizations by repeatedly taking the polarized complement of an elliptic factor. For any fixed set of \(2b\) degree-one slots, group them in pairs in a fixed order. Each \(H^1(E)\otimes H^1(E)\) has a basis of rational mixed divisor classes, since \({\rm End}^0(E)\) has dimension four and acts faithfully after extending coefficients. Its pairing is negative definite over the reals by the divisor index theorem. The remaining slots, of degrees zero and two, have the polarized cohomology of a product of projective lines. The resulting spaces for distinct sets of degree-one slots are orthogonal, since the two degrees in every slot must add to two. They are stable under the product Lefschetz operator, acting only on the remaining slots. The tensor product of the b negative forms has sign \((-1)^b\), and in codimension r one needs the primitive sign in codimension \(r-b\) on the projective lines. This is the classical complex Hodge theorem on that product with the identical rational calculation. There is no further permutation sign since each grouped pair has even total degree. Thus the total sign is \((-1)^r\). The displayed algebraic bases have rational nonsingular pairings against complementary algebraic bases. Integration in those pairings gives rational coordinates for every rational cycle.

On a generic power of B use the classical algebraic Lefschetz decomposition for abelian varieties. Each primitive part of a numerical zero is represented by a rational numerical zero, using the inverse on the corresponding string. Extend an ample bundle over the good abelian model with ample special restriction, choosing a relative polarization, and use its generic class for this decomposition. Such a relatively ample bundle is available for a projective abelian scheme, after extension if needed. A primitive part specializes to a primitive rational algebraic class, and the scalar primitive square remains zero by smooth proper base change. Hence it is zero in cohomology by the strict sign just proved. This proves D on every generic power. By Section 2, input 1, the entire even input is killed, and input 3 finishes the proof. For an already supersingular B use the same algebraic bases directly. \(\square\)

**Lemma 3.2.** Let A be simple nonconstant of p-rank one, with \({\rm End}^0(A)\ne\mathbf Q\). Then A, up to isogeny, has a good supersingular specialization.

**Proof.** Spread a principally polarized isogenous A with level \(N\ge3\), prime to p, over a smooth variety over \(k_0\), with constant p-rank one. Spread the action up to isogeny of its endomorphism division algebra D, including the identity and multiplication relations. Choose a smooth curve mapping nonconstantly to the moduli of the polarized surfaces, by cutting the base or taking a curve through a quasi-finite multisection over its image. After any base change the unital D-action remains injective by simplicity of the algebra D. A change of the absolute endomorphism algebra on the curve does not matter.

Pass to a finite cover of the curve to have semistable reduction over its smooth projective completion. The toric part at any boundary point is preserved by the endomorphisms by the Néron property. Toric rank one would give a unital map from D to \(\mathbf Q\) on the rational character lattice, impossible. In toric rank two let G be the identity component of the Néron model at that place. The generic Verschiebung extends from the smooth \(G^{(p)}\) to the Néron model, and lands in G by connectedness on the fibers. Its composite with relative Frobenius is multiplication by p by separatedness. On the special torus this makes Verschiebung an isomorphism, so its differential is generically invertible. This would imply ordinarity. Hence the polarized family has good reduction everywhere. The polarization and level extend over the complete curve by good reduction. In particular the degree of the Hodge determinant is positive by ampleness on the moduli space.

If there is no supersingular fiber, the p-rank is exactly one everywhere. We give the contradiction explicitly. On the complete curve write M for first relative de Rham cohomology and W for its Hodge Lagrangian. Write \(\Phi:M^{(p)}\to M\) for Frobenius. The Hodge and conjugate filtrations give
\[
     \ker\Phi=W^{(p)},\qquad {\rm im}\Phi\ \text{Lagrangian of rank two}.
\]
The stable rank of the iterates is the p-rank. Thus the second iterate has image U a line bundle on which \(\Phi:U^{(p)}\to U\) is an isomorphism. Indeed the first rank is two and any consecutive equality of ranks on a geometric fiber implies stabilization. Consequently \(\deg U=0\), and U is disjoint from W. Put \(L=W\cap U^\perp\). Pairing with U gives \(W/L=U^\vee\).

The symplectic plane \(M'=U^\perp/U\) has the line L as image of \(W\cap U^\perp\). Its induced Frobenius has kernel \(L^{(p)}\). To see this, the preimage of U in \(M^{(p)}\) is \(W^{(p)}+U^{(p)}\), and the entire image of \(\Phi\) lies in \(U^\perp\). The second iterate on the quotient vanishes, so the rank-one image there equals L. Hence \((M'/L)^{(p)}\simeq L\). Since \(M'/L=L^\vee\), we have \(\deg L=0\), contradicting the positive degree of \(\det W\). A fiber of p-rank zero is supersingular in dimension two by the symmetry and denominator condition for Newton slopes.

For use on the original base one detail is important. A supersingular fiber might have occurred at a boundary of the chosen curve. Compactify the fine moduli space projectively and take the closure of the image of the original base. The point just found is in this closure by the extension of the curve map and lies in the open fine moduli space. A discrete valuation centered at it on the function field of the image, extended to the original function field, gives the claimed good specialization by the universal abelian scheme. \(\square\)

## 4. The connected group in the simple moving case

Let A be simple nonconstant of positive p-rank. Work over a finitely generated field over the prime field with endomorphisms defined and connected arithmetic algebraic monodromy G on \(V=H^1(A)\), after finite extension. It is reductive and its commutant is the geometric endomorphism algebra (up to opposite) tensored with F, by semisimplicity and the homomorphism theorem. Write \(\chi\) for the multiplier of the symplectic polarization pairing, with geometric Frobenius value q at a point over \(\mathbf F_q\).

Write e for the degree of the center of the division algebra of endomorphisms and d for its index. Over \(\overline F\) the representation is
\[
                           V=\bigoplus_{i=1}^e U_i^{\oplus d},
                 \qquad \dim U_i=r,\qquad edr=4,                      \tag{4}
\]
with inequivalent irreducibles. Indeed the commutant splits into e matrix blocks of size d, and all central eigenspaces have equal dimension by rationality of the characteristic polynomial of a generator of the center acting on first cohomology.

The case \(r=1\) would make G a torus. Its geometric image is then finite. For detail, spread over a smooth geometrically connected base over a finite field, splitting the torus over a finite coefficient extension. On a finite-index open subgroup all characters take values in the domain of injectivity of the logarithm. The logarithm on the geometric fundamental group would give an arithmetic invariant in geometric first cohomology of the corresponding smooth cover, zero by the lower weight bound one. Thus after a finite extension the first cohomology representation factors through the constants. At a good closed point, extending the constants to its residue field, it agrees with that of the constant abelian variety given by that fiber by smooth proper base change. By the homomorphism theorem this gives an isogeny, since invertibility is open among equivariant maps and rational combinations of homomorphisms are dense in their F-span. This contradicts Section 2.

For \(r=4\) we have full symplectic derived group. Indeed the derived group acts irreducibly by Schur's lemma on the connected center, and has rank at most two. Two simple factors would give two standard two-dimensional slots with symmetric tensor pairing, impossible. In rank two the simple types are \(A_2,B_2,G_2\), of which only \(B_2=C_2\) has a four-dimensional irreducible, the symplectic standard representation, by the dimension formula. In rank one the representation would be a symmetric cube. Its Frobenius slopes, including any scalar shift, would form an arithmetic progression. A good closed point in the open of constant p-rank gives either
\[
                            0,0,1,1\qquad\text{or}\qquad
                            0,\tfrac12,\tfrac12,1,
\]
neither possible. This proves the assertion, hence (1) by [TS]. In view of Lemmas 3.1–3.2, we have settled all simple moving cases of p-rank one.

It remains to discuss ordinary A with \(r=2\). Every irreducible two-dimensional representation in (4) restricts to a standard \({\rm SL}_2\) on a single simple factor of the derived group, and is trivial on the others. If \(d=2\) there is one such type and its multiplicity is two. Its determinant is \(\chi\), by the polarization. If \(e=2\), write \(U,U'\) for the two types.

**Lemma 4.1.** For \(e=r=2\) the derived group acts by the full product of the two standard special linear groups. The determinants of U and \(U'\) are both \(\chi\).

**Proof.** Otherwise there is a single diagonal simple factor up to conjugacy, since automorphisms of \({\rm SL}_2\) are inner. If either summand pairs nondegenerately with itself, then both do by inequivalence and the symplectic pairing. Both determinants then equal \(\chi\). The connected central scalars must agree because their squares agree, making the representations of G equivalent, a contradiction. Thus they pair with each other, \(U'=U^\vee\otimes\chi\), and \(\psi=\det U/\chi\) is a nontrivial character, again by inequivalence.

At every closed point in a good ordinary open of a smooth spread over a finite field write \(\alpha,\beta\) for the eigenvalues on U. Those on \(U'\) are \(q/\alpha,q/\beta\). Every number-field conjugation preserves the two packets or interchanges them. Indeed they are the eigenspaces for the two embeddings of the quadratic field. The traces of powers of Frobenius and of their products with a generator of that field are rational, by the characteristic polynomial theorem for endomorphisms on the good abelian fiber. Solving these two equations separates the packet traces with the asserted Galois action.

At one p-adic place either the slopes on U are 0 and 1, or they coincide, by ordinariness. The same alternative holds simultaneously at every conjugate place by the packet description. In the first case \(\alpha\beta/q\) is a unit at every finite place and has absolute value one at all complex places. In the second the same holds for \(\alpha/\beta\). By Kronecker the corresponding number is a root of unity. Its order is bounded independently of the point, since all numbers lie in the splitting field of a quartic over the rationals, of degree at most 24.

Choose a common multiple h of the possible orders. Thus the Frobenius elements lie in the union of the loci
\[
              \psi^h=1,\qquad
               {\rm tr}(U(g)^h)^2=4\det(U(g)^h).
\]
Both are proper closed conjugacy-invariant subsets, the second by the presence of the standard special linear group. This contradicts Frobenius density in the connected group by Chebotarev. The product derived group follows. Its two standards cannot pair with each other, so each has determinant \(\chi\). \(\square\)

## 5. Proof for ordinary simple nonconstant A

Use the remaining \(r=2\) description above. D holds on all powers of A. Indeed a rational algebraic vector in a tensor word is invariant under the derived product. Each invariant functional is spanned by diagrams of contractions for the standard factors by the symplectic first fundamental theorem. These contractions, and the inverse pairs as well, are in the coefficient span of rational algebraic operations. For \(e=2\) use the two coefficient projections by endomorphisms and the restricted polarization. In multiplicity two the commutant supplies the whole matrix algebra on the multiplicity, and one can move any pairing to any pair of copies from a nonzero entry of the perfect polarization. Thus the contractions kill a numerical zero. Invariant functionals separate invariants by complete reducibility. The tensor resolution of Section 2 gives the claim.

Consider a numerical-zero correspondence into \(H^2(S)\) with input a word of even length. Work over \(\overline F\) and split the slots as in (4). Each standard torus has weights \(+1,-1\). Every simple summand of the tensor power on t slots contains weight zero when t is even, and weights \(+1,-1\) when t is odd, by the elementary \({\rm SL}_2\) weight strings.

If the numbers of slots on each type are even, choose any good closed point. In each standard representation divide Frobenius by \(\sqrt q\) and choose a torus containing this semisimple element. For multiplicity two use the same eigenbasis on both copies. Every basis tensor of weight zero in each type is a product of pairs with Frobenius value q, hence in the coefficient span of algebraic classes by Tate's theorem on divisors on the abelian square over the finite field. By Section 2 the **whole** indicated weight space lies in the kernel. Since the kernel is stable under the derived group it contains each simple summand, regardless of multiplicities. This settles multiplicity two as well.

Two odd counts are possible only in the product case \(e=2\). The mixed representation \(U\otimes U'\) is irreducible and occurs in \(H^2(A)\). The other two summands there are determinant lines, accounting for precisely the divisor space. Indeed the lines are in the coefficient span of rational divisors by applying the two endomorphism projections to the inverse polarization tensors, followed by exterior projection. There is no invariant in the mixed representation.

A good nonsimple reduction of A gives an additional divisor. An elliptic subvariety has nonzero divisor class of square zero, whereas a simple abelian surface has no rational nonzero divisor class of square zero. For the latter fact a nonzero rational Néron–Severi class gives, after clearing denominators, a nonzero homomorphism to the dual, hence an isogeny, whose degree is the square of the Euler characteristic of the line bundle. If there were no additional divisor, the rational Néron–Severi spaces would agree under specialization, contradicting this calculation. The specialization on divisor classes is injective with the same form, by smooth proper base change and divisor comparison. Thus a mixed component of an additional divisor is nonzero. By Section 2 the kernel on \(H^2(A)\) of any numerical-zero map to \(H^2(S)\) contains the two old divisor lines and this additional vector, hence the whole irreducible mixed representation.

For clarity, this gives \(D(S\times A)\) directly. On a pair of surfaces the remaining Künneth terms in codimension two are Tate or pair complementary odd degrees. The latter reduce to divisor comparison by the classical degree-one inverse on the degree-three side. All other codimensions are covered by the classical B on the product in degree two and divisor comparison, using Lefschetz for the comparison in codimension three.

For \(p\ge5\) the required reduction exists by Tayou [Ta, Theorem 1.4]. Indeed choose a nonconstant smooth curve in an ordinary spread as in Lemma 3.2. Over its function field the theorem gives infinitely many good nonsimple specializations, hence one inside the chosen open. If already nonsimple at the generic point of the curve, the elliptic subvariety spreads after finite extension and we can use a closed point directly. A point of the spread supplies the valuation as in Section 2.

We finish the power argument even if we only know \(D(S\times A)\) for the particular S. Use the given S and target degree j equal to 1 or 2, reducing 3 to 1. In a quotient of a tensor word mapping injectively, with its twist, to \(H^j(S)\), an irreducible derived type with highest weights \(d_1,d_2\) satisfies
\[
                                  d_1+d_2\le j.                         \tag{5}
\]
Indeed at a common good ordinary point of the data, with A ordinary and no ordinariness needed on S, the two standard determinants are q. Each standard has slopes 0 and 1 by the determinant and ordinariness. The normalized Frobenius is in the product of special linear groups, so the extreme valuations on the twisted constituent are \(j/2\pm(d_1+d_2)/2\), normalized at q. The eigenvalues in \(H^j(S)\) have slopes in \([0,j]\) by integrality and duality. The quotient calculation is valid since its kernel is stable under the product, and the remaining Frobenius action is a common scalar.

For \(j=1\) it therefore suffices to leave one free standard slot. For \(j=2\) with two odd counts leave one slot of each type. The other slots can all be filled with algebraic pair insertions. To verify sufficiency, every intertwiner from the tensor product of the indicated free standards to the word is a combination of pairing diagrams. No two free inputs can be contracted to each other since they have different types. Thus the images of the insertions span the required isotypic component. The one-slot test is zero since a numerically trivial map \(H^1(A)\to H^1(S)\) of degree zero can be precomposed with a surjection from a curve by the degree-one inverse, giving a numerical-zero divisor on the curve times S. For the two slots, pull the mixed piece from \(H^2(A)\) to the tensor product by addition and project to the two types, giving the whole \(U\otimes U'\). These projections are combinations of rational operations and the test is zero by \(D(S\times A)\). This proves (1), with the stated conditional version in characteristics two and three.

## 6. The constant cases and the precise residual tests

Here is a useful way to handle a constant factor without assuming a comparison on its product with S. Use a common finite field of definition of the constant data with square cardinality q, and normalize all first cohomology eigenvalues by \(\sqrt q\). Enlarge it so that all roots of unity generated by the normalized eigenvalues are killed under this powering. By geometric simplicity we mean simplicity after every extension, including those used here.

### 6.1. The constant surface

For a constant abelian surface A there are at most two distinct nontrivial inverse pairs \(\lambda_i,\lambda_i^{-1}\) of normalized eigenvalues, apart from the eigenvalue 1. Choose a simultaneous eigenbasis over \(\overline F\). The eigenvalue 1 occurs in a symplectic space of even dimension. Every pair of basis vectors on distinct tensor slots with mutually inverse normalized eigenvalues is in the coefficient span of rational algebraic pairs by Tate's theorem for divisors on the square. This includes any two normalized eigenvectors of eigenvalue 1.

As always, we may project to target degrees \(j=0,1,2\), reducing higher degrees by Tate factors or algebraic Lefschetz operations on S. Take one basis tensor with possible nonzero image. Cancel inverse pairs, including pairs of 1's, and write \(c_i\) for the signed number of remaining occurrences of \(\lambda_i\) or its inverse, and \(\epsilon=0,1\) for the remaining number of 1's. The number of free slots is
\[
                        b=\sum_i |c_i|+\epsilon,\qquad b\equiv j\pmod 2.
\]
At a common good point of the data over a finite extension of the chosen field, the normalized tensor has eigenvalue a corresponding power of \(\prod_i\lambda_i^{c_i}\). Since a nonzero image is an eigenvector on \(H^j(S)\) after adjustment to weight j, integrality and duality give
\[
             \left|\sum_i c_i v(\lambda_i)\right|\le j/2
                          \qquad\text{at every place over p},           \tag{6}
\]
where \(v(q)=1\). This reasoning is independent of semisimplicity on S. Use the lisse action on a spread including the map and the constant source, and compare the eigenvalues as algebraic numbers. Extending the finite field scales both sides of the unnormalized valuation comparison equally.

For A ordinary all nontrivial coordinates have \(v(\lambda_i)=\pm1/2\). There is no 1. When there are two inverse pairs, both relative signs occur among the places. Otherwise one of \(\lambda_1\lambda_2^{\pm1}\) is a unit at every finite place and has all absolute values one at infinity, contradicting the choice of distinct pairs after powering. Therefore
\[
                                  b\le j.
\]
When the p-rank is one and there is just one nontrivial pair, the pair contributes the ordinary slopes and the remaining two eigenvalues are normalized 1's. Then \(|c_1|\le j\) and parity again gives \(b\le j\). This includes any product of one ordinary and one supersingular elliptic curve.

In p-rank one with two distinct pairs we have exactly one valuation of absolute value \(1/2\) and one zero in each coordinate list at a p-adic place. Both assignments occur, for otherwise one of the normalized numbers is a root of unity. Hence \(|c_1|,|c_2|\le j\). For \(j=0,1\) parity still gives \(b\le j\). For \(j=2\) the only new possibility beyond \(b\le2\) is
\[
                  b=4,\qquad |c_1|=|c_2|=2.                           \tag{7}
\]
A nonsimple surface of p-rank one cannot have these two distinct pairs. P-rank zero was settled in Lemma 3.1.

To translate the tests, precompose the original numerical-zero map with the indicated pair insertions, leaving only b free degree-one slots, one on each of b copies of A. The result is a combination of numerical zeros, with rational maps obtained before extending coefficients. For \(b=0\) the test is a number or a divisor on S. For \(b=1\) it is the one-slot test of Section 5. For \(b=2,4\) and \(j=2\) we have a numerical-zero map from \(H^b(A^b)\) to \(H^2(S)\) with its required twist. Its class on \(A^b\times S\) has codimension \(2b+1-b/2\). Apply the algebraic inverse of Lefschetz on the first factor changing degree \(4b-b\) to degree b. This gives a numerical-zero class of codimension \(1+b/2\) on the same product, detected by \(D^{1+b/2}(S\times A^b)\). Thus the bounded tests of Theorem B suffice. One may restrict the extra degree-three test to the four-slot images in (7), meaning that only their evaluations must vanish. This statement makes no assumption that the individual coefficient-field eigenlines are defined over the rationals.

### 6.2. A product with one moving elliptic factor

In the nonsimple nonconstant case write A up to isogeny as \(E\times J\) with E nonconstant. If J is also nonconstant use [SD, Theorem 3]. If J is constant supersingular, take a reduction of E with the same j-invariant as J, with good reduction after finite extension by the integral j criterion. It exists by extending the valuation at that value of the transcendental j-invariant. Lemma 3.1 applies.

Suppose J is constant ordinary. For one copy use [SD, Proposition 5.1]. For higher powers use the connected geometric \({\rm SL}_2\) on E and the constant normalized eigenbasis on J. On a tensor word decompose the E-slots by highest weight d, and the J-slots by the signed count c of the normalized eigenvalue from one fixed inverse pair. These subspaces are stable under the arithmetic image, after defining J over the constants. We may test the restriction of the map to each separately, using a common good ordinary point for E. A nonzero quotient of the given isotypic part contains the full simple type under \({\rm SL}_2\). The two extreme Frobenius valuations on it are
\[
                              j/2+c\,a\ \pm d/2,
                       \qquad a=\tfrac12\ \text{or}\ -\tfrac12 .
\]
Indeed the normalized E action is a single element of \({\rm SL}_2\) and the J part acts by a scalar, as in (5)–(6). Since both extremes lie in \([0,j]\),
\[
                                  d+|c|\le j.
\]
It suffices to use d free E-slots, by the symplectic first fundamental theorem. More explicitly, intertwiners from d slots to all the E-slots are spanned by pairing diagrams. Any contraction between two inputs kills the symmetric power of degree d, leaving only pair insertions and permutations to span the indicated isotypic component. All but \(|c|\) of the J-slots can be taken in algebraic pairs by Tate. Thus there are at most two free elliptic slots. The tests with zero or one slot are as above. For two slots at least one moving, use [SD, Proposition 5.1]. For two constant slots the precise test remaining is on \(S\times J^2\), proving sufficiency in (2). Necessity follows by sections and isogeny. The use of slopes here is essential to the stated bound for the constant factor.

This finishes Theorems A and B. Indeed in every all-powers statement the bounded tests also follow necessarily from the product comparisons. The single-copy test used in small characteristic, and the constant pair test in (2), follow from \(D^2(S\times A^2)\) by projection and sections, isogeny and the degree-three comparison for a product of two surfaces recalled in Section 5.

Finally, for (3) project a codimension-two numerical zero on \(X\times A^m\) to degree i on \(A^m\). For \(i\ge2\) one can restrict X to a surface by weak Lefschetz in degrees at most two, or first multiply by projective space in small dimension. For \(i=0,1\) use points on all but one copy and the single-copy comparison. The converse is by sections. Curves with the indicated Jacobian can be used by the rational algebraic summand argument of [TS, Section 7].

## References and scope

* [SD] *Numerical correspondences kill new divisors even with bad reduction on the target*, especially Sections 2–3 and 5–6. [TS] *The comparison conjecture on all powers of a generic surface or a symplectic abelian variety with an arbitrary surface factor*, Sections 2–4 and 7. Both are companion proofs.
* [Ta] S. Tayou, *Picard rank jumps for K3 surfaces with bad reduction*, arXiv:2203.09559v2, Theorem 1.4. We use it only for the ordinary quadratic case in \(p\ge5\).
* For the classical abelian results we use J. Tate, *Endomorphisms of abelian varieties over finite fields*, the homomorphism and semisimplicity theorems over finitely generated fields as recalled by Yu. Zarhin, arXiv:1012.5083v3, pp. 1–2, and D. Mumford, *Abelian Varieties*, for the degree and endomorphism calculations. We use the standard supersingular isogeny theorem of Oort and the usual Dieudonné classification of the Newton slopes for abelian surfaces.
* For the proof with p-rank one one may equivalently use the quasi-affineness of Ekedahl–Oort strata, F. Oort, *A stratification of a moduli space of abelian varieties*. In genus two there is a single final type of p-rank one. We gave the degree argument on the curve, using the Hodge and conjugate filtrations on first de Rham cohomology, the Néron mapping property, semistable reduction for abelian varieties and ampleness of the Hodge determinant on the fine Siegel moduli space. See S. Bosch, W. Lütkebohmert and M. Raynaud, *Néron Models*, and G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*.
* We use the weight bounds of P. Deligne, *La conjecture de Weil II*, Frobenius density over finite fields, and the classical Lefschetz inverse for abelian varieties as in S. Kleiman, *The standard conjectures* (1994).

No comparison for arbitrary constant pairs of surfaces is implied. In particular (2) does not discard the possible obstruction from a pair of equal constant ordinary elliptic curves.
