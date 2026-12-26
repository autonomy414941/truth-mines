# The comparison conjecture on all powers of a generic surface or a symplectic abelian variety with an arbitrary surface factor

*Proposed proofs, in positive characteristic. We use the semistable surface lemma of the accompanying paper on special divisors. The monodromy and specialization arguments below do not use a new Hodge standard assertion or any new Tate theorem.*

## 1. Theorems

Work over an algebraically closed field k of characteristic p, using geometric étale cohomology over \(F=\mathbf Q_\ell\), \(\ell\ne p\), and rational algebraic cycles. A variety is smooth, connected and projective unless otherwise indicated. Write \(D^r\) for equality of homological and numerical equivalence in codimension r and D for all r together.

**Theorem A.** Take any finite list of geometric generic degree-\(d_j\) surfaces \(T_j\) in three-space, \(d_j\ge4\), with independent parameters. Then for any surface S, all nonnegative integers \(a_j\) and any variety X,
\[
 \begin{split}
                 &D\big(S\times\prod_j T_j^{a_j}\big),\\
                 &D^2\big(X\times\prod_j T_j^{a_j}\big)
                                      \ \Longleftrightarrow\ D^2(X).
 \end{split}                                                           \tag{1}
\]
Independent parameters means the generic point of the product of the full smooth parameter spaces over the algebraic closure of the prime field, followed by any algebraically closed extension. The surfaces can also be repeated by taking powers. S and X may be chosen after all the parameters and can depend on them arbitrarily. This holds for every positive characteristic, including \(p\mid d_j\), and every invertible prime.

Say an abelian variety A of positive dimension has **full symplectic monodromy** if the identity component of its geometric algebraic monodromy on \(H^1(A)\) over \(\overline{\mathbf F}_p\) is the entire symplectic group for a polarization. Use a finitely generated field of definition over those constants. Finitely generated enlargement does not change the connected image, by the open image on absolute Galois groups. For a curve B this condition means the same assertion for its Jacobian.

**Theorem B.** For any A of full symplectic monodromy, any surface S and every \(m\ge0\),
\[
                                  D(S\times A^m).                       \tag{2}
\]
The assertion includes \(D(S\times B^m)\) for every curve B of full symplectic monodromy and also arbitrary products of copies of such a B and its own Jacobian. There is **no p-rank condition**, no bound on the geometric genus or transcendental rank of S, and no independence condition on S. It gives for example \(D^3(S\times B^3)\) on the resulting fivefolds. For arbitrary X and \(m>0\), \(D^2(X\times B^m)\) is equivalent to \(D^2(X\times B)\), and the analogous assertion holds with A in place of B.

Theorems A and B may be combined. The same conclusion D holds on the product of S with all the indicated powers, provided the hypersurface parameters are independent generic parameters over an algebraically closed field of definition of A.

**Theorem C.** One can use several pairwise geometrically nonisogenous full symplectic abelian varieties \(A_1,\ldots,A_t\) in (2) with arbitrary powers, under either of the following hypotheses.

* For every nonempty even subset I of the indices, there is a simultaneous good reduction of all the abelian varieties to geometric finite-field abelian varieties such that I can be partitioned into pairs whose reductions have a common simple isogeny factor for each pair.
* Each \(A_i\) has positive p-rank, and for each pair of indices there is a good reduction of **those two** to geometric finite-field abelian varieties sharing a simple isogeny factor. The places can differ and no other abelian variety needs good reduction there.

We allow finite extensions of the field of definition before taking good reduction. In these sufficient conditions one may use any discrete valuation with the stated good geometric fibers, including a valuation centered at a point of a smooth model as in Section 2. The empty condition for a single factor in the first case recovers Theorem B. In Theorem C too one may add the independent generic surfaces of Theorem A.

This includes for example any tuple of nonconstant elliptic curves, with arbitrary dependencies, and full symplectic factors admitting simultaneous good supersingular reduction. The latter need not be elliptic. If a factor is the Jacobian of a curve, copies of the curve are allowed in place of any number of its copies.

### Strategy

We use a specialization on the source, even when the surface target does not have good reduction. The only classes needed at a special point are certain products of pairs and sometimes single vectors. In symplectic type every even tensor constituent has weight zero, and all of that weight space comes from products of divisors at one finite-field point. In orthogonal type one must also allow a single signed coordinate. At a Fermat surface or a chain of four monomials, diagonal automorphisms and explicit lines supply everything needed. Generic comparison on the square of the source is verified independently. This step handles the possible orientation tensors without assuming an algebraic volume class.

## 2. Killing acquired algebraic classes in every even degree

Let P be a source of dimension n with algebraic Künneth projectors, satisfying \(D(P^2)\). In particular D holds on P by pullback and a section. Let
\[
                           u:H^{2a}(P)(a-1)\longrightarrow H^2(S)
\]
be given by a numerically trivial rational correspondence z, so its codimension on \(P\times S\) is \(n+1-a\). We may project to these degrees algebraically on both factors. All compositions with rational correspondences remain numerically zero by transposition of complementary tests.

**Lemma 2.1.** At any good projective reduction of P, u kills the transport to the geometric generic fiber of every algebraic class of codimension a on the geometric special fiber. No good reduction hypothesis on S is needed.

**Proof.** By \(D(P^2)\) the action of \({}^tz\circ z\) is zero. Thus any x as in the lemma, viewed with the corresponding divisor twist on the output, satisfies
\[
                                \int_S (u x)^2=0.                       \tag{3}
\]
Apply the argument of [SD, Sections 2–3] with this good source. We specify the changes in degrees. Over a complete trait with algebraically closed residue field, after finite extension take a projective strictly semistable alteration of the target only, by de Jong, Theorem 6.5. Write \(f:S'\to S\) for the generic generically finite dominant map and h for a relatively ample class. The pullback correspondence \(z'\) has action \(u'=f^*u\), and
\[
                         \int_{S'}(u'x)^2=0,\qquad
                         \int_{S'}(u'x)h=0.
\]
The first follows by degree and (3). For the second, \({}^tu'h\) is represented by a numerical zero of codimension \(n-a\) on P, thus zero by D on P.

Let \(\mathscr P,\mathscr S'\) be the good and semistable models. On their product over the trait, regular by smoothness over \(\mathscr S'\), take closures of the cycles and the degree \(n+1-a\) component c of the Chern characters of their structure sheaves, computed by finite vector bundle resolutions with the prescribed rational coefficients. This has the desired generic restriction by the leading term formula. The class x of codimension a extends on the good model by proper smooth base change to a class \(\widetilde x\) with twist a. Integration over the smooth proper projection of relative dimension n gives
\[
               b=({\rm pr}_{\mathscr S'})_*
                    (c\,{\rm pr}_{\mathscr P}^*\widetilde x)
                         \in H^2(\mathscr S',F(1)).
\]
Its restrictions to the smooth components are rational divisor classes, and on the whole special fiber it is invariant over a finitely generated field by descent of the restricted vector bundles, the special algebraic input and the smooth integration. In this paragraph x may be taken to be the class of a cycle with rational coefficients. The statement for their F-span follows by linearity.

For precision, the semistable surface lemma [SD, Lemma 2.1] adds a rational vertical divisor to b to make the component restrictions primitive separately. Their h-degrees have sum zero and the correction matrix is a negative connected graph Laplacian with edge weights the degrees of the double curves. The sum of their squares remains zero by the generic trace identity, obtained in top degree by lifting a smooth point of each component. The divisor index theorem kills every restriction. The remaining kernel on the whole special fiber has weights at most one before twisting, by the normal crossing resolution. There is no invariant class there after twist one by the weight theorem on the smooth proper strata, after spreading the finite diagram. Proper base change gives zero on the total space and hence on the generic fiber. Thus \(u'x=0\) and \(ux=0\) by degree. \(\square\)

A good reduction of P at a place of a smaller field of definition can be used after any finitely generated enlargement containing S and the cycles. Extend the discrete valuation first by giving a transcendence basis independent residues, then across a finite extension. For a point on a smooth integral parameter space one may use the generic point of the exceptional divisor of its regular local blowup when the point has codimension greater than one. These residue extensions do not lose the special algebraic classes. All algebraic cycles and varieties used here have finite fields of definition in the sense of finite generation over the prime field. Numerical triviality is preserved under extension of algebraically closed fields, by spreading and specializing tests on the fixed variety.

The kernel of u on the source is Galois-stable and therefore stable under its connected arithmetic algebraic monodromy, even for S chosen dependently. This follows by taking a common finitely generated field of definition and using the fact that stability of a subspace is closed. Thus it suffices to generate the desired summands under connected monodromy from classes as in Lemma 2.1. All spanning statements can be checked after extending the coefficient field to \(\overline F\).

## 3. Comparison on the generic source, including orientations

Write P for any product of the powers in Theorems A–C, omitting S. Write \(V_i=H^1(A_i)\) and \(U_j\) for the primitive \(H^2(T_j)(1)\), the orthogonal complement of the hyperplane. We use the product group
\[
                     H=\prod_i {\rm Sp}(V_i)
                                  \times\prod_j {\rm SO}(U_j) .         \tag{4}
\]
In statements about these group actions we omit twists. All the symplectic and orthogonal forms come from the indicated polarizations.

### 3.1. Monodromy

The connected arithmetic group on the \(V_i\) is reductive by semisimplicity for abelian first cohomology over finitely generated fields. Its derived group projects onto the symplectic group of each \(V_i\). Each projection uses one simple normal factor isomorphic to that symplectic group, by simple connectedness. If two used the same factor, they would be isomorphic representations of it. Indeed their dimensions would agree and the standard representation is preserved by automorphisms of the symplectic group. On the connected center the scalar actions would also agree, since their squares are the common cyclotomic character. Thus the two first cohomologies would admit a nonzero equivariant map, by descent of the Hom space from \(\overline F\). The Tate–Zarhin–Mori homomorphism theorem would give a nonzero homomorphism of the corresponding abelian varieties. Each is geometrically simple by Schur's lemma and the full symplectic action, so this contradicts nonisogeny. The argument can be made with all needed endomorphisms defined after a finite extension. The resulting product of symplectic factors is contained also in the connected geometric group since the arithmetic quotient by the geometric image is abelian.

For a full smooth system of degree d in three-space the primitive dimension is
\[
                             d(d^2-4d+6)-3>8 .
\]
The connected geometric monodromy is the full special orthogonal group by Katz [Ka, Theorem 2.2.4 and Section 2.4], including characteristic two, as in [SD, Section 4]. The independent generic parameters allow the monodromy of each system separately, fixing the other data, by taking all the other parameters as constants. Thus the joint connected monodromy contains their product. Combining with the projection to the symplectic factors gives (4). Indeed the connected actions on the twisted orthogonal spaces already lie in their special orthogonal groups and can be canceled by the independent factors just found. All assertions persist on enlarging by finitely generated fields. We use only the connected group, so no determinant character of a full disconnected monodromy group is needed.

### 3.2. Rational tensor operations

P and all its powers have algebraic degree projectors by the classical theorems for surfaces, abelian varieties and products. Projection of a hypersurface factor to \(U_j\) is rational algebraic, with the remaining pieces given by points, the hyperplane and the fundamental class, since \(H^1=H^3=0\). On an abelian variety \(H^b=\bigwedge^b H^1\) and the degree projectors can also be obtained by interpolating multiplication by an integer greater than one. The exterior space is a rational algebraic summand of the tensor power: cup product is restriction by the small diagonal, and the map in the other direction is pullback by addition followed by the projection to degree one in every factor and division by \(b!\). Indeed the degree-one generators are primitive for addition, and expansion gives the alternating tensor by graded commutativity. These constructions apply also to the geometric good fibers. We use good reductions of the abelian factors as abelian varieties and the hypersurfaces as smooth hypersurfaces.

The contractions for \(U_j\) are algebraic by integration of cup products, and inverse tensors by the projected diagonal. Those for \(V_i\) use the polarization with cup product and integration, with inverse tensors supplied by the classical degree-one Lefschetz inverse. Permutations are rational correspondences, with the usual graded signs. Thus all the operations on the resulting tensor words through these pairings, including antisymmetrization and the restoration of Tate factors, are rational correspondences of the appropriate shifts.

**Lemma 3.1.** D holds on all powers of P. For this assertion there is no good reduction or matching hypothesis on the distinct symplectic factors.

**Proof.** Project a numerical zero into a tensor word as above. Its class is H-invariant by (4), since the cycle is defined over a finitely generated enlargement. The invariant linear functionals on a tensor word separate its invariant vectors by complete reducibility. By the first fundamental theorems, each functional is spanned over the coefficient closure by products of contractions on symplectic slots, and contractions and oriented determinants on orthogonal slots. Pairs of determinants for the same orthogonal factor reduce to a determinant of pairings, up to a nonzero scalar, so at most one determinant for each type is needed.

For one such functional perform just its contractions and on the remaining slots apply the alternating projectors, **without evaluating any determinant**. These are rational algebraic operations. The output is still a numerical zero, lying in a tensor product of lines \(\bigwedge^{\dim U_j}U_j\), up to Tate factors. Its self-pairing is zero by numerical triviality, using the algebraic product pairing. The pairing on this one-dimensional space is nondegenerate, by the determinant of each nondegenerate symmetric form. Consequently the output vanishes, as it also does if no determinant slots remain. Thus all invariant functionals vanish on the initial invariant vector. This proves the lemma after retracting the tensor summands. \(\square\)

No cycle representing a volume form on a generic hypersurface has been postulated. Evaluating an individual determinant as an algebraic correspondence would require more than the argument uses.

## 4. The weight spaces that suffice

Use the standard torus coordinates on the classical groups over \(\overline F\), with weights \(\pm\epsilon_j\) on the standard module and an additional zero weight in odd orthogonal dimension. The nonzero weight lines in the standard representation come in opposite pairs.

**Lemma 4.1.** In a tensor power of a standard representation, each irreducible summand contains the following weights.
* For a symplectic group or an even special orthogonal group, it contains zero for an even power, and every \(\pm\epsilon_j\) for an odd power.
* For an odd special orthogonal group it contains zero in every case.

Here we need the orthogonal assertions only in dimensions greater than eight. To prove the lemma, take an occurring weight of minimum squared length in the given summand. All its coordinates are integers. If two are nonzero, subtract the root with the corresponding two signs in those positions. This gives an occurring weight of smaller length by the root string property. A single nonzero entry in type B can similarly be reduced by the short root. In type C an absolute value at least two can be reduced by a root of the form \(\pm2\epsilon_j\). In type D such an entry can be reduced using a second, zero position and a root with two signs, again decreasing the squared length. For types C and D the coordinate sum has the parity of the tensor exponent. The Weyl groups are transitive on the signed coordinate weights in question, giving the assertion. \(\square\)

For a product of groups use the indicated weights simultaneously on the irreducible tensor product. It is important that we will have **entire weight spaces** in the kernel. If a group-stable kernel contains the entire weight space of a weight which occurs on an irreducible summand, it contains that summand. This deals with arbitrarily large multiplicities. In an exterior summand it suffices to supply the corresponding whole weight space of the tensor power and project.

### 4.1. Symplectic pairs at finite-field points

At a good finite-field reduction of A, geometric Frobenius on its first cohomology is semisimple and has similitude q for the residue cardinality q. Divide by \(\sqrt q\) and choose a symplectic torus containing the resulting element. At this step all varieties at the special point can be put over a common finite field. A tensor of two basis vectors of opposite torus weights, in two copies of \(H^1(A)\), has Frobenius eigenvalue q. Thus it belongs to the coefficient span of rational divisor classes on the product by Tate's theorem for divisors on abelian varieties over finite fields. This applies also if some eigenvalues coincide. Semisimplicity allows a full eigenbasis, and the Tate assertion is about the whole fixed space after twist. Every pure weight-zero basis tensor on any even number of slots can be paired in this way. All such tensors are algebraic in the indicated span.

For two different types with a common simple isogeny factor after geometric reduction, extend the finite field to define the factor maps. The two standard modules then have a common Frobenius eigenvalue and also the two complementary eigenvalues for the pairing. Choose a signed weight on the first and a signed weight on the second whose eigenvalues multiply to q. Every pure basis tensor of that pair of total signed weights can be made by pairing opposite occurrences within each type and leaving precisely one coordinate on each for the cross pair. Tate's theorem on the mixed product gives that last pair too. In particular the whole required joint weight space is algebraic in the coefficient span.

### 4.2. Orthogonal pairs and singles

For an orthogonal space of odd dimension it will suffice to find a good reduction with a basis of hyperbolic pairs and an additional nonisotropic vector, so that all the opposite pair tensors and the additional singleton are algebraic in the coefficient span. Indeed every basis tensor of weight zero is a product of these classes. For even dimension use hyperbolic pairs only, with the two **single vectors** of one distinguished pair also algebraic in that span. Then in addition to weight zero we can supply the entire weight space for a signed weight belonging to that pair, by using one singleton and matching everything else. The coordinate torus defined by such a basis is available in the full special orthogonal group. Section 5 constructs the reductions for every degree. The pair tensors are classes on squares, while single vectors are divisor classes on the individual surfaces.

## 5. Explicit special surfaces in all characteristics

On the special hypersurface let U be the primitive degree-two cohomology with twist one. Suppose a finite abelian group of automorphisms gives distinct one-dimensional characters on U over \(\overline F\), with no repeated character. The orthogonal form pairs an eigenspace nondegenerately with its inverse character and makes it orthogonal to all others. All character projectors are in the coefficient span of graphs, compressed to U. Hence the tensor of two vectors of opposite characters from one-dimensional dual lines is in the algebraic span, by identifying the form with the projected diagonal. Each self-inverse line is nondegenerate. We will explicitly exhibit divisor classes for the single vectors required in Section 4.2.

We compute traces by the tame fixed-point formula. For an automorphism of finite order prime to p, its alternating cohomological trace equals the Euler characteristic of its fixed locus. This is the usual Lefschetz formula for a tame action (equivalently the graph-diagonal excess formula on a smooth fixed locus). On these surfaces subtract three to get the primitive trace, since the only other cohomology consists of the top, bottom and hyperplane.

### 5.1. Fermat for \(p\nmid d\)

Use \(\sum x_i^d=0\) and the action of \(\mu_d^4/\mu_d\) by diagonal multiplication. The characters of U are the tuples
\[
                    c_i\ne0\pmod d,\qquad \sum c_i=0\pmod d,
                           \qquad i=0,1,2,3,
\]
each once. For a direct verification let \(g=(\lambda_i)\), and let \(j_\nu\) count the entries equal to \(\nu\in\mu_d\). The fixed locus is the disjoint union of Fermat sections in the corresponding coordinate blocks. In j coordinates the Euler characteristic is
\[
                       \big((1-d)^j-1+jd\big)/d,
\]
by the tangent sequence, including the empty cases \(j=0,1\). Summing and subtracting three gives \(d^{-1}\sum_\nu(1-d)^{j_\nu}\), exactly the sum of the displayed characters by averaging the condition on \(\sum c_i\). This proves the assertion.

Fix \(\alpha^d=\beta^d=-1\) and a primitive d-th root \(\zeta\). Use the \(d^2\) lines
\[
               L_{ab}:\quad x_1=\alpha\zeta^a x_0,\qquad
                                    x_3=\beta\zeta^b x_2 .
\]
Their Fourier sums with coefficients \(\zeta^{ra+sb}\) for \(r,s\ne0\bmod d\), using the corresponding coefficient roots, give nonzero primitive vectors of characters \((r,-r,s,-s)\) up to simultaneous inversion. Indeed a line has square \(2-d\) by adjunction. Distinct lines with exactly one index equal meet in one point with distinct tangent directions, and otherwise are disjoint. Hence pairing the Fourier sum with \(L_{00}\) gives \(2-d-1-1=-d\). If d is even there is just one self-inverse character, given by \(r=s=d/2\). This supplies the required singleton in the odd dimensional space. For odd d there is no self-inverse character and one obtains a distinguished pair of divisor lines by using \((r,s)=(1,1)\) and its negative. The two lines are mutually dual under the form.

### 5.2. A chain for \(p\mid d\)

Put \(m=d-1\). The surface
\[
                 x_0^d+x_1^m x_0+x_2^m x_1+x_3^m x_2=0
\]
is smooth. The derivatives in the first three variables at a putative singularity force successively \(x_1=x_2=x_3=0\), which is impossible on the surface. Take the cyclic group of order \(m^3\), with a generator acting by weights
\[
                              0,\ m^2,\ -m,\ 1
                                  \pmod {m^3}
\]
on the four coordinates. The action is tame. For a nonidentity element of order dividing m the fixed locus is the smooth plane chain curve of degree d in the first three coordinates, and the last coordinate point. The same derivative calculation gives smoothness of the curve. The primitive trace is \(-m^2+m\). If the order divides \(m^2\) but not m, the fixed locus consists of d distinct points on the first coordinate line (spanned by the first two coordinates) and the two other coordinate points, giving primitive trace m. For order not dividing \(m^2\) all eigenvalues are distinct and only the last three coordinate points occur, giving trace zero. The distinctions follow by taking differences of the four weights, using \(\gcd(m,m+1)=\gcd(m,m^2-1)=1\).

At the identity the dimension is \(m^3-m^2+m\). Thus as a character of \(C_{m^3}\) the representation is
\[
              {\rm Reg}_{m^3}-
                 {\rm Ind}_{C_m}^{C_{m^3}}1+
                 {\rm Ind}_{C_{m^2}}^{C_{m^3}}1.                       \tag{5}
\]
Every occurring character has multiplicity one. The trivial line is supplied by the invariant line \(x_0=x_2=0\) after subtracting \(1/d\) times the hyperplane. It is nonzero by its degree and square. If m is odd this is the only self-inverse line and it supplies the singleton.

If m is even there is one further self-inverse character, the sign. It too is algebraic. Choose \(\alpha^m=-1\), a primitive m-th root \(\xi\), and the lines
\[
                   D_j:\quad x_2=0,\qquad x_1=\alpha\xi^j x_0 .
\]
The generator permutes them in a cycle. The alternating sum is primitive and pairs with \(D_0\) to \(2-d-1=-m\), since distinct lines meet with distinct directions at the last coordinate point. Thus it is a nonzero sign vector. The two self-inverse lines are orthogonal and nondegenerate, giving a plane of algebraic classes over the coefficient closure. Choose a hyperbolic pair in it. Both single vectors and their products are algebraic in the requisite span. All other pairs come from the graph projectors. This completes the construction, including \(p=2\).

## 6. Proof for even inputs

Take a numerical-zero correspondence from P to S as in Section 2. Split the source into tensor words by the rational operations in Section 3.2. Work on a word with even total degree, so the total number of symplectic slots is even. The slot types are the symplectic spaces \(V_i\) and orthogonal spaces \(U_j\) with possible Tate factors. We may test the map by precomposition from the tensor powers before exterior projection. Equivalently apply Lemma 2.1 to the resulting numerical-zero map on the product with one copy for each slot. Lemma 3.1 applies to that product. Degree changes in this operation are even and use the natural Tate twists.

First assume the first matching condition of Theorem C, including at most one symplectic type without additional conditions. Choose the set I of types occurring an odd number of times. If empty, take any good finite-field point for the abelian factors by spreading them together. If nonempty, use the given simultaneous good reduction for its pairing. At the same time let the hypersurface parameters specialize to the choices in Section 5. To justify simultaneity, extend the valuation on a field defining the abelian factors to the independent parameters. After adjoining finite constants, write each parameter in a parameter chart as its desired special value plus a uniformizer times a new variable. Give the new variables independent residues. The resulting valuation remains discrete with the required specializations. In the absence of abelian factors use a valuation at the indicated parameter point as in Section 2. No conditions are imposed on other data.

For each irreducible H-summand take the weights in Lemma 4.1. For paired odd symplectic types choose signed weights giving the cross pair in Section 4.1. For even orthogonal dimension use a signed weight from the distinguished plane whenever needed. All required **joint weight spaces** are in the span of special algebraic classes by Sections 4–5, using external products and permutations. Their classes are killed by Lemma 2.1. By H-stability the entire map on the word is zero. This proves the even-input assertion in the first case.

### 6.1. Why pairwise matching suffices at positive p-rank

Now suppose every \(A_i\) has positive p-rank and just the pairwise reductions in Theorem C are known. At an arbitrary common good finite-field point where every p-rank is still positive, consider Frobenius on the quotient by the kernel of the map of the word. Such a point exists on a suitable nonempty open by spreading, including the target and the correspondence. Use the natural twist so this quotient embeds in untwisted \(H^2(S)\). Its Frobenius slopes at a p-adic place normalized by \(v(q)=1\) are thus in \([0,2]\), by integrality and duality on S.

An irreducible constituent nontrivial on b of the symplectic groups contributes an eigenvalue spread at least b. Here is the verification. Use just the product of the symplectic factors. Frobenius normalizes this product and acts on it by conjugation by the tuple of standard Frobenius operators divided by \(\sqrt q\). The remaining operator centralizes it and acts on the multiplicity spaces, including the other tensor factors and the Tate twist. Decompose into symplectic isotypic spaces. For each of the b nontrivial factors the highest weight has first coordinate at least one. The valuations of the normalized standard eigenvalues are \(\pm a_j\), with \(a_1=1/2\) and the other \(a_j\) between zero and \(1/2\), by positive p-rank. Signed permutations of the highest weight and its negative therefore give valuation spread at least one in this factor. These spreads add on the tensor product, and multiplication by a fixed eigenvalue on its multiplicity space does not change the spread. The numbers being compared are algebraic since the multiplicity eigenvalues are quotients of algebraic eigenvalues. This argument only uses eigenvalues, so there is no need for semisimplicity on S.

It follows that the nontrivial symplectic support of a surviving constituent has size at most two. For a word with no odd types the preceding simultaneous argument already works. If there are odd types then each acts nontrivially on every constituent by its central sign. Thus exactly two odd types must occur in a surviving word, and every other symplectic type must act trivially on its image. This last assertion passes from constituents to the image by complete reducibility of the product of symplectic groups.

For each such other type it therefore suffices to test its invariant tensors. They are spanned by rational algebraic pair insertions by the symplectic first fundamental theorem. Precompose with these insertions, suppressing the other abelian factors and retaining the two odd types and all hypersurface factors. These are numerical-zero maps from smaller products to which the first argument applies using **only** the pairwise good reduction. In particular one does not assume good reduction of the removed abelian factors there. Thus the maps vanish, completing the even-input assertion.

### 6.2. The elliptic example

A nonconstant elliptic curve has full connected geometric monodromy, by connectedness of the symplectic level covers of modular curves away from their level, and is ordinary. For two nonconstant j-invariants x and y, use \(x=y\) on the special fiber if they are independent. If dependent, take the smooth projective function-field curve over the algebraic closure of the prime field. For large a the rational function \(x^{p^a}-y\) has a pole and cannot vanish at a pole of either function since the orders at common poles differ. Any zero gives finite j-invariants differing by a Frobenius power. After extending the valuation and making a finite extension the reductions are good by the integral j criterion, and they are isogenous. Thus the second condition applies, after consolidating repeats and isogenous factors. These arguments were also used in [SD, Section 5].

## 7. Odd inputs and consequences

Now take an arbitrary numerical zero on \(P\times S\), projected to individual degrees of the two factors. For target degrees zero and four use D on P, already proved. For target degree two we have finished. For degree three compose with the algebraic inverse to the degree-one Lefschetz map on S, reducing to degree one. To test the latter, restrict to a smooth ample curve C on S, which is injective in degree one. Thus we need to kill a numerical-zero action
\[
                            H^{2a+1}(P)\longrightarrow H^1(C)
\]
with the prescribed twist. If P has no abelian factors there is no odd degree. Otherwise take any abelian factor A and a smooth curve D in it with \(H^1(A)\to H^1(D)\) injective by weak Lefschetz, using A itself in dimension one. Tensor the correspondence with this restriction projected to degree one. This is still a numerical zero by exterior product and projection formula. Its source is a component of \(H^{2a+2}(P\times A)\) and its target one of \(H^2(C\times D)\). The even-input assertion already proved, with arbitrary surface target and one more copy of A, kills it. Since the additional map is nonzero the original map is zero as well. The degree projectors and Poincare duality now give D on the whole product.

For a curve of positive genus, \(H^1\) is an algebraic summand of the cohomology of its Jacobian, by the Abel map and the degree-one inverse. For an explicit retraction one may use the transpose of pullback, composed with an inverse polarizing isomorphism for the induced pairing, or the standard divisor correspondence describing homomorphisms of Jacobians. More explicitly, the pullback on \(H^1\) is an isomorphism, whose transpose on complementary degrees is an isomorphism as well. Compose this transpose with the algebraic Lefschetz inverse on the Jacobian. This gives an algebraic isomorphism in the other direction from \(H^1\) of the curve, which is sufficient for detection. Degrees zero and two reduce to points. Thus the assertions for curves follow by projection and composition. Use the degree formula for isogenous replacements of abelian factors.

For (1), project a numerical zero of codimension two on \(X\times P\) to degree k on P. For \(k\ge2\), restrict X to a smooth complete intersection surface if \(\dim X>2\). Its cohomology in degree \(4-k\) injects by weak Lefschetz. If \(\dim X<2\), first enlarge it by a projective space to dimension two. This proves vanishing in these components by the already proved surface case. For \(k=0\) use a point of P and \(D^2(X)\). For products of the hypersurfaces there is no first cohomology. For products of abelian varieties and curves the first cohomology is detected on the individual factors by sections at points of the other factors. This proves the assertions in Theorem B as well. Necessity follows by pullback and sections. More generally in the combined statements one needs just the individual comparisons for X times each distinct abelian or curve factor in addition to \(D^2(X)\). This proof uses no algebraic degree projector on X.

The same argument by composition allows any target whose diagonal factors cohomologically as a sum of rational compositions through points, curves and surfaces with shifts. For example the comparison persists if a surface factor is replaced by a variety obtained from such a factor by taking a projective bundle. No assertion about arbitrary pairs of constant surfaces is made.

## References and dependencies

* [SD] *Numerical correspondences kill new divisors even with bad reduction on the target*, Sections 2–4, especially the proof of the semistable surface lemma. This is a companion paper proof. It uses A. J. de Jong, *Smoothness, semi-stability and alterations*, Publ. Math. IHÉS 83 (1996), Theorem 6.5, proper base change, the divisor index and comparison theorems, and weights on smooth proper strata.
* [Ka] N. M. Katz, *Larsen's alternative, moments, and the monodromy of Lefschetz pencils*, Theorems 2.2.4–5 and Section 2.4 for the hypersurfaces. For Frobenius bounds see P. Deligne, *La conjecture de Weil II*.
* For the finite-field divisor assertion on abelian varieties use J. Tate, *Endomorphisms of abelian varieties over finite fields*, Invent. Math. 2 (1966). For semisimplicity and the homomorphism theorem over finitely generated fields see the summary and references in Yu. Zarhin, *Homomorphisms of abelian varieties over geometric fields of finite characteristic*, arXiv:1012.5083v3, pp. 1–2. For degree projectors and Lefschetz inverses on abelian varieties see S. Kleiman, *The standard conjectures* (1994).
* The invariant tensor descriptions are the classical first fundamental theorems for symplectic and special orthogonal groups. For the fixed-locus calculation one may apply the graph intersection formula in a smooth projective variety to a tame finite-order automorphism. The fixed locus is smooth, the derivative has no fixed vector on its normal space, and the excess bundle is its tangent bundle. The top Chern number is its Euler characteristic. For the intersection and excess formulas see W. Fulton, *Intersection Theory*.
