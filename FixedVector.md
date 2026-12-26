# A fixed-vector criterion for the Lefschetz standard conjecture

## Abstract

We prove that the universal Lefschetz standard conjecture is equivalent to the following weak form of nilpotence. No numerically trivial rational self-correspondence of degree zero has a nonzero fixed vector in cohomology. Equivalently the passage from homological to numerical motives is conservative. The universal statements use algebraically closed fields in a fixed characteristic, including geometric function fields. We use geometric rational etale cohomology at a fixed invertible prime.

For an individual X we construct a single test correspondence on a power of one generic hypersurface of \(X^2\). We prove unconditionally that the correspondence is numerically zero. If B holds on X it is homologically zero. If B fails it has eigenvalue one. It is the sum over all pairings of copies of one modified diagonal, with a normalization. A partial supertrace, followed by a contraction recurrence at a negative even dimension, proves numerical vanishing. We need no realization of numerical motives, Kunneth conjecture, or positivity theorem. In bounded cohomological degree i the testing hypersurface can be taken of dimension \(2i+1\).

## 1. The theorems

Let X be smooth projective connected of dimension n over an algebraically closed field of arbitrary characteristic. Use rational cycles and geometric \(\mathbf Q_\ell\)-cohomology at an invertible prime, with twists suppressed in linear algebra. For a very ample class L, \(B(X)\) means that the inverses of
\[
              L^{n-j}:H^j(X)\longrightarrow H^{2n-j}(X)
                        \quad(0\le j<n)
\]
are realized by rational algebraic correspondences. Write \(B_{\le i}\) for the assertion through degree i. Use the convention that a cycle of codimension \(\dim S+a\) from S to T shifts cohomological degree by \(2a\). Composition is written right to left. Trace in the category of correspondences is supertrace, the even minus odd trace. Its value is a rational intersection number. Numerical equivalence to zero is equivalent to vanishing of this trace after composition with every reverse test of complementary shift, by transposed intersection.

**Theorem A.** For \(n\ge2\) take a smooth geometric generic member \(Y^{2n-1}\) of the complete system of a sufficiently high multiple of \(L_1+L_2\) on \(X^2\). There is a rational correspondence Z of degree zero on \(Y^k\), defined by (1)–(3) below, such that
\[
        Z\equiv_{\rm num}0,\qquad
        B(X)\quad\Longleftrightarrow\quad Z_*=0
               \quad\Longleftrightarrow\quad 1\text{ is not an eigenvalue of }Z_* .
\]
Here \(Z_*\) is on the full cohomology of \(Y^k\). Neither the value of k nor the numerical vanishing requires knowing whether B holds. All the auxiliary choices allowed in the construction give this equivalence.

**Theorem B.** The following universal assertions are equivalent. Quantify over all smooth projective varieties over all algebraically closed fields of the chosen characteristic. Equivalently one can take one algebraically closed universal domain of infinite transcendence degree over its prime field.
1. The Lefschetz standard conjecture holds.
2. Every numerically trivial rational self-correspondence of degree zero acts nilpotently on cohomology.
3. No such correspondence has eigenvalue one on cohomology.
4. The quotient from rational pure motives modulo homological equivalence to rational numerical motives is conservative, meaning it reflects isomorphisms.

These conditions are also equivalent to universal algebraicity of the even projector. Statement 4 concerns the equivalence relation quotient. It is distinct from conservativity of a cohomology realization on a category of mixed or Chow motives. In statement 3 the test is on the geometric cohomology, with no algebraicity required of the fixed vector.

**Bounded-degree form.** For \(2\le i<n\), \(B_{\le i}(X)\) admits the same single-correspondence test using a power of a \((2i+1)\)-fold. Thus for all X in any dimension, the test for degree two uses powers of fivefolds. In this assertion the dimension of the power itself is not bounded. The fields of definition in the geometric generic construction matter. For instance testing only varieties over \(\overline{\mathbf F}_p\) does not suffice in the proof for X over that field.

## 2. Construction

Put
\[
 A=X^2,\quad H=L_1+L_2,\quad T=dH,\quad m=2n-1,\quad
                 U=j^*,\quad V=j_*,\quad VU=T                          \tag{1}
\]
for \(j:Y\to A\) over the geometric generic point. Write T also for cup product. Let \(\mathcal R\) be the graded algebra of numerical correspondences of all shifts on X. Choose in \(\mathcal R\otimes_{\mathbf Q}\mathcal R\) a symmetric generalized inverse g of T of shift \(-2\) in cohomological degree, normalized so \(TgT=T\) and \(gTg=g\) numerically. Lift g as a symmetric sum of **exterior products of correspondences on X**, of the indicated total shift.

Here is why the choice can be made. The algebra \(\mathcal R\) is finite-dimensional and semisimple. This follows from numerical semisimplicity, or directly as follows. A numerically nilpotent element has zero supertrace, since the supertraces of all large powers of a lift are zero and Vandermonde applied to distinct nonzero eigenvalues gives this also for the first power. The Jacobson radical therefore pairs to zero against the whole algebra, so is zero by numerical duality. Finiteness follows by bounding the ranks of rational intersection matrices by Betti numbers. The tensor product is again semisimple in characteristic zero, hence admits inner inverses by matrix algebra over division rings. Take the homogeneous component of the needed shift and average with its transpose. Both operations preserve \(T g T=T\). After these two operations replace the result h by \(g=hTh\). The identities \(ThT=T\) and \(T^t=T\) give \(g^t=g,TgT=T,gTg=g\), all in the numerical tensor algebra. Exterior products preserve numerical equivalence, by projection formula. In particular the identity holds numerically on A. It is essential later that the lift be made in exterior products and not only in the larger algebra on A.

On Y use
\[
             w=1-UgV,\qquad D=\operatorname{str}w,\qquad
             k=1-D/2,\qquad b\ge\sum_j\dim H^j(Y),\quad u=w^b .           \tag{2}
\]
Here b is any such integer. We prove below that D is negative and even. Both w and u are symmetric, numerically idempotent, with the same numerical class, since \(w^2-w=U(gTg-g)V\equiv_{\rm num}0\). For each perfect matching P of \(\{1,\ldots,2k\}\), form the product over its unordered pairs, using the two-factor projections of \(Y^{2k}\). Define
\[
              Z=\frac1{k!}\sum_P\ \prod_{\{a,c\}\in P}
                             {\rm pr}_{ac}^*u
                    \quad\in {\rm CH}^{mk}(Y^k\times Y^k)_{\mathbf Q}.   \tag{3}
\]
The first k slots are the source and the last k the target. All signs in the cycle sum are plus. Cohomological permutations on odd inputs carry their usual signs.

## 3. A trace identity on Y

Write
\[
                        H^*(Y)=E\oplus R .
\]
Here \(E=\ker(V|H^m(Y))\) is the vanishing space of dimension e, and R is its orthogonal complement for Poincare duality. Weak and hard Lefschetz show that R is precisely the image of U, with V injective on R and mapping it isomorphically onto \({\rm im}\,T\). Indeed in the middle the pairing on \(U H^m(A)\) is the Lefschetz pairing for T, and outside the middle use weak Lefschetz and its dual with the ordinary Lefschetz strings. Write \(B_0=\dim R\). This is bounded independently of d. Adjunction and the Euler characteristic formula give \(e=(\int_A H^{2n})d^{2n}+O(d^{2n-1})\). Take
\[
                         e>\max(8,B_0+2B_0^2)
\]
and d sufficiently high for the geometric monodromy on E to be the full symplectic group, in Zariski closure. This is the odd-dimensional case of Deligne, *La conjecture de Weil II*, 4.4, as summarized for degree \(d\ge2\) by Katz–Pandharipande, *Inequalities related to Lefschetz pencils and integrals of Chern classes*, Introduction. Use Serre vanishing to identify the section system with that from ambient degree-d equations for d large. These results apply including in characteristic two. R is constant.

The action of w on E is the identity and w preserves R. It is self-adjoint. Since \(w^2=w\) numerically, every positive power has supertrace D. Vandermonde as above shows D is the signed dimension at the generalized eigenvalue one, so \(|D+e|\le B_0\). Its parity is even, since complementary degrees on the generalized one-spaces are paired perfectly by self-adjointness and the middle one-space is symplectic. In particular D is a negative even integer. We do not assume w idempotent in cohomology.

For every geometric rational algebraic endomorphism F of Y of degree zero, its action on E is scalar, say \(a_E(F)\), since it commutes with connected monodromy by finite descent, while R is trivial. We claim
\[
                      \operatorname{str}(w F w)=D\,a_E(F).               \tag{4}
\]
In fact F has cohomological action \(U c V+\lambda\,1\) for a rational cycle c of codimension m on \(A^2\). To see this, normalize the field trace of F down to the parameter field. Its action is unchanged because it commutes with full monodromy, which is connected on the only nonconstant part. Inseparable degrees count with their multiplicities. Spread the cycle by closure to the two-point incidence over the system. Off the diagonal this is a projective bundle on the ordered distinct pairs of A since the system separates points. The parameter hyperplane vanishes on the generic fiber. The projective bundle formula and localization thus leave a cycle from \(A^2\), and the diagonal incidence is irreducible of codimension m, giving the scalar term. More explicitly use the full incidence over the full projective parameter space for the off-diagonal bundle calculation, extend the ambient coefficients by localization to \(A^2\), and then restrict to the smooth parameter open and apply localization along its relative diagonal. The same order of operations applies in Section 8. Now \(\lambda=a_E(F)\), and the trace of the ambient term after sandwiching vanishes by cyclicity, numerical idempotence and \(V w U=T-TgT\equiv0\). This proves (4), also for linear combinations after extending coefficients.

## 4. Killing the skew derivatives by partial trace

All cohomological tensor operations in this section use the categorical switches, hence the signs for super vector spaces. The total Poincare pairing is supersymmetric. Its skew operators identify, up to Tate twist, with
\[
     \mathfrak h=\bigwedge\nolimits^2_{\rm super}(E\oplus R)
                   =\mathfrak h_E\oplus(E\otimes R)\oplus\mathfrak h_R .
\]
Since E is odd, \(\mathfrak h_E={\rm Sym}^2 E\) in ordinary vector spaces, the adjoint representation of \({\rm Sp}(E)\).

Consider a degree-zero algebraic endomorphism F of the square, acting on \(\mathfrak h\) and extended by zero on the complementary square summand. Suppose it is sandwiched by \(w\otimes w\), meaning an actual expression with those two outer factors, and zero on \(\mathfrak h_E\). Then
\[
                             \operatorname{str} F=0.                     \tag{5}
\]
Indeed it preserves the three displayed blocks by monodromy, as adjoint, standard and trivial types are distinct and the first two irreducible. For each nonzero eigenvalue take the projector P onto its generalized eigenspace as a polynomial in F with zero constant term over an algebraic closure of the coefficient field. This remains algebraic with extended coefficients and sandwiched.

The middle block of P is identity on E tensored with an even projector on R. Denote the superdimension of the latter's image by a, and the supertrace of P in the last block by c. Both are integers and \(|c|\le B_0^2\). Take the partial supertrace of P over the second copy of \(H^*(Y)\). This algebraic endomorphism on the first factor is sandwiched by w, with full supertrace \(-e a+c\). Its supertrace on E is \(-e a/2\). Indeed insert the linear projection to E in the first slot to calculate that trace. Only the mixed block contributes. It has exactly one E slot, and the two choices of position give equal contributions by the signed switch. Thus the partial trace acts on E by the scalar \(a/2\). Because w is identity there, (4) gives
\[
                              -e a+c=D a/2.
\]
The bound \(|2e+D|\ge e-B_0>2B_0^2\) forces \(a=c=0\). This holds at each nonzero eigenvalue. It proves (5), without a nilpotence claim for F.

From now on write W for the image of w **modulo numerical equivalence**. Concretely this just means placing w on the indicated slots of numerical correspondences. It is a self-dual summand up to twist, with the induced pairing, since w is symmetric and numerically idempotent. A contraction is given by the pairing and a pair insertion by its inverse, the latter represented by the symmetric cycle w. Composition of the two on a closed loop gives D. We use no cohomology realization of W.

For any rational algebraic tensor z on t slots of W consider the skew derivative
\[
                    f_z:\bigwedge\nolimits^2 W\longrightarrow W^{\otimes t},
                    \qquad A\longmapsto A z,                            \tag{6}
\]
with the degree twists given by the pairing and the codimension of z. For a codimension-r tensor this correspondence has codimension \(r+m\) on \(Y^2\times Y^t\). A pair contraction lowers codimension by m. Here one contracts the skew kernel with each of the t slots and adds the resulting tensors. This is a correspondence by the pairing, switches and pushforward. Equivalently one may start with the full square, use \(x\otimes y-y\otimes x\) with categorical switch, and avoid the factor \(1/2\).

We have \(f_z=0\) numerically. Indeed take an actual representative of z with w applied to all its slots, use the exterior and \(w\otimes w\) projectors on the input of (6), and project the output slots by w. On the ordinary cohomology space \(\mathfrak h_E\) the input projection is the identity. Its action on z there is the infinitesimal monodromy action, which kills the representative by finite descent. Extra output projections preserve this zero. Compose with any algebraic reverse test, projecting its output onto the indicated square summand with the outer w factors. The composite has degree zero, is sandwiched as in (5), and kills \(\mathfrak h_E\). Its supertrace vanishes. This suffices for numerical vanishing of (6), since the projections may be applied on the reverse side by numerical idempotence and cyclicity.

## 5. A contraction at negative dimension

For a symmetric tensor z with t slots in W and \(t\ge2\), contraction of (6) gives the numerical identity
\[
              (D+t-2)z=\sum_{j=2}^t \eta_{1j}\,{\rm cap}_{1j}z ,         \tag{7}
\]
where cap contracts those two slots and \(\eta\) inserts the inverse pairing in the same positions.

Here is a check of the coefficient and the signs. Temporarily in an ordinary orthogonal space with orthonormal basis, take the skew operator \(A_{ij}=e_i e_j^t-e_j e_i^t\), and sum the component of \(A_{ij} z\) with j in the first slot over j. Action on the first slot gives \((1-D)z\), with i the free index. The action on slot a for \(a>1\) gives pair contraction and reinsertion minus the switch of slots 1 and a. Each switch fixes symmetric z. This calculation is the diagram identity for the contraction map on (6), before setting the derivative equal to zero. It holds in any rigid symmetric pairing calculus, including the geometric switches here. Indeed prior to evaluation on z both sides are sums of pair diagrams on t inputs and t outputs with coefficients polynomial in the loop value. Evaluation on ordinary spaces of every sufficiently large dimension verifies their equality formally, since there the pair diagrams are independent by assigning a different basis label to each pair. Thus no ordinary vector-space interpretation at a negative dimension is being assumed.

Let \(P_t\) denote the sum over all matchings of t slots of pair insertions, for even t, and \(P_0=1\). For even \(t<2-D\) every numerical symmetric algebraic tensor of middle codimension \(tm/2\) in these slots is a rational scalar multiple of \(P_t\). Prove this inductively using (7), since all single contractions of a symmetric tensor agree after relabeling the remaining slots. The sum of the insertions of \(P_{t-2}\) in (7) is exactly \(P_t\), by the unique partner of slot 1.

Now take \(t=2-D=2k\). We claim \(P_t=0\) numerically. Otherwise choose an algebraic test z pairing nontrivially with it. We may project every slot by w and symmetrize, since \(P_t\) has these properties numerically. The test is of the same middle codimension. Its first contraction is a scalar multiple of \(P_{t-2}\) by the induction. That scalar is nonzero, since otherwise pairing z with each matching would give zero. But (7) has zero left side and this nonzero scalar times \(P_t\) on the right. This contradiction proves the claim. Since \(u=w^b\) is the same numerical projector, this proves **unconditional numerical triviality of Z**.

The number of slots is sharp for this symmetric relation. Direct contraction gives
\[
                     {\rm cap}_{12}P_t=(D+t-2)P_{t-2}.
\]
The terms pairing 1 with 2 give the loop D, and each matching after deletion has \(t-2\) additional ways to attach the two slots. Repeated contraction therefore gives a nonzero scalar for every earlier even t.

## 6. The square detects the inverse without a parity hypothesis

Suppose \(U g V\) is singular on even cohomology. It has degree zero, so take a homogeneous nonzero vector v of even degree in the kernel. Then \(u v=v\). Acting by (3) on \(v^{\otimes k}\), a matching with an internal source pair gives zero, since \(\langle v,u v\rangle=0\) by degree: m is odd. All other matchings join source to target by a permutation and give \(v^{\otimes k}\), without signs since v is even. There are \(k!\) of them. Consequently \(v^{\otimes k}\) is a nonzero fixed vector of Z.

It remains to show that invertibility of \(U g V\) on the even part forces \(B(X)\). By Cayley–Hamilton a polynomial in \(UgV\) without constant term acts as identity there, using the cohomology coefficient field. Expanding each positive power and using \(V U=T\) gives
\[
               T h T=T\quad\hbox{on }H^{\rm ev}(X^2),\qquad
                        h\in\mathcal S\otimes\mathcal S,                 \tag{8}
\]
where \(\mathcal S\) is the \(\mathbf Q_\ell\)-algebra spanned by actions of rational correspondences of all shifts on X. Indeed each term between the outside U and V is \(g(Tg)^a\), in this tensor product by construction. There is no assertion about the odd part of (8).

Let F be \(H^*(X)\), J the Jacobson radical of \(\mathcal S\), and \(F_0\) the associated graded for the filtration \(J^a F\). Write l and \(l_0\) for L on F and on its graded space. The product filtration is preserved by all of \(\mathcal S\otimes\mathcal S\), separately on the even-even and odd-odd products. On each of these the rank of T equals the rank on the graded: \(hT\) is idempotent of that rank by (8), also on the graded, and traces agree. In particular the rank of
\[
                             Q(l)=l\otimes1+1\otimes l
\]
is unchanged under passage to the graded on the square of each parity separately.

We recall the tensor-rank argument, in the form needed here. For one parity let \(\lambda,\mu\) be the multisets of Jordan block lengths of \(l,l_0\), respectively. Put \(g_a=\operatorname{rk}l^a-\operatorname{rk}l_0^a\ge0\), with \(g_0=0\). On a pair of blocks of lengths a,b the nullity of the tensor sum is \(\min(a,b)\), for example by taking the cokernel of \(x+y\) in the ring modulo \(x^a,y^b\). Replacing one multiset at a time in this sum gives
\[
           \operatorname{rk} Q(l)-\operatorname{rk} Q(l_0)
                          =\sum_{b\in\lambda\sqcup\mu} g_b.
\]
Indeed \(\dim\ker(l^b)=\sum_{a\in\lambda}\min(a,b)\). If some \(g_a>0\), take the first index a attaining the maximum. Its second difference \(g_{a-1}-2g_a+g_{a+1}\) is negative. This equals the multiplicity in \(\lambda\) minus that in \(\mu\) of the length a. Hence a occurs in \(\mu\), contradicting the displayed rank equality. Thus the ranks of every power agree on both parities.

For \(z=l^a\) lift an inner inverse of z in the semisimple quotient \(\mathcal S/J\) to v in \(\mathcal S\). On the graded \(zv\) is idempotent of rank \(\operatorname{rk}z\). Its generalized one-space on F therefore has dimension \(\operatorname{rk}z\) and is contained in the image of z. Its projector, a polynomial in \(zv\) with zero constant term, has the form \(zv'\) with \(v'\in\mathcal S\), hence \(zv'z=z\). Take the homogeneous component of \(v'\) of shift \(-2a\), permissible since the algebra is spanned by homogeneous actions. Its restriction to degree \(n+a\) is the desired complementary inverse over \(\mathbf Q_\ell\).

### 6.1. Rational coefficients

Descend in order of increasing bottom degree j. Having obtained the inverses below j over the rationals, remove their whole Lefschetz strings with algebraic projectors, starting at degree zero. Namely on the current remainder compress the inverse in bottom degree h on both sides to \(v_h\). By the degree range this acts only from the primitive endpoint to the bottom. Remove
\[
                     \sum_{a=0}^{n-h} L^a v_h L^{n-h-a}
\]
from the remainder. This is the string projector by the Lefschetz decomposition. The resulting projector Q commutes with L and leaves degrees from j through \(2n-j\).

The previous paragraph gives the inverse over \(\mathbf Q_\ell\) as a linear combination of rational correspondences. Choose a rational linear combination c of the same shift such that \(v=Q c Q\) is invertible from the remaining top degree to the bottom. This is possible by nonvanishing of a determinant polynomial and rational density, with the zero-dimensional case omitted. Then \(v L^{n-j}\) is invertible on the remaining bottom and zero elsewhere. Its ordinary traces of all positive powers there are rational by the signed trace formula, since it is supported in that single degree. Newton identities and Cayley–Hamilton give a rational polynomial for its inverse there. Compose this polynomial with v and add the already known inverses on the lower strings. This gives the rational complementary inverse in degree j. No even projector was used. The implication from absence of a fixed vector to B is proved.

## 7. The converse

Assume \(B(X)\). It gives all degree projectors by the same string construction, including the remaining middle. There is also an actual algebraic inner inverse s of T on A in cohomology. Indeed the algebraic string decompositions on each factor identify every pair of strings with a tensor of the bottom spaces times the truncated two-variable monomial module. On the latter use ordinary rational linear algebra for multiplication by \(d(x+y)\). All matrix units between levels of each individual string are algebraic by the compressed inverse and powers of L. Thus this construction supplies \(T s T=T\) on all cohomology.

The operator \((T-TgT)s\) on A is numerically zero and preserves degree. Each positive power has zero trace in every separate degree, by composing with the algebraic degree projectors on A and using the signed trace formula. It is therefore nilpotent. On \({\rm im}\,T\) it acts as \(1-Tg\). Via the isomorphism \(V:R\to{\rm im}\,T\) this is w on R. The nilpotence exponent on R is at most \(\dim R\) for nonzero R. Thus u in (2) kills R and is the identity on E. In particular \(D=-e\).

The class of u now belongs to \(E\otimes E\), since it is the orthogonal projector onto E. The sum in (3) is invariant by all geometric permutations of its \(2k=e+2\) slots. But on these odd slots this means an ordinary alternating tensor in a space of dimension e. It is zero. This proves Theorem A.

## 8. Bounded degree and the universal consequence

If \(2\le i<n-1\), first take a geometric generic complete intersection \(S^{i+1}\) of \(n-i-1\) independently varying members of the same very ample system on X. We have
\[
                            B_{\le i}(X)\quad\Longleftrightarrow\quad B(S).
\]
Here are details. A primitive inverse in degree \(j\le i\) is the inverse tensor of the primitive pairing \(\int_X xy L^{n-j}\), after removal of lower strings. Restriction is an isometry onto the primitive part on S by weak Lefschetz and the equality of pairings. For primitivity use also injectivity of Gysin on the relevant upper degree. Thus the forward implication follows by restricting primitive tensors on both factors and restoring the known string inverses successively.

Conversely an algebraic primitive inverse tensor on \(S^2\) in codimension j is cohomologically invariant, since both degree-j groups come from X. Trace and spread as in Section 3. Off the diagonal the two-point incidence is an iterated projective bundle on distinct pairs of X. The diagonal incidence has codimension \(i+1>j\), so no term there contributes. After removing parameter hyperplanes the tensor is the restriction of a rational cycle of codimension j on \(X^2\). Its doubly primitive part gives the original inverse tensor. In order of increasing j, the lower string projector Q on X is already algebraic and compresses that ambient cycle to its primitive part in both factors: on the two sides of a tensor of total degree \(2j\) only degree j on each can remain. This proves the reverse implication. For \(i=n-1\) take \(S=X\). Theorem A on S proves the bounded-degree assertion.

For Theorem B, assertion 1 gives algebraic degree projectors, so the proof of nilpotence in Section 7 applies to every numerically trivial degree-zero self-correspondence. Indeed the even projector alone and its complement give the ordinary traces of all positive powers separately on even and odd cohomology up to sign. These traces vanish by numerical triviality, so both restrictions are nilpotent by Newton identities. This direction is the familiar sign-to-nilpotence argument. Assertion 2 implies 3, and 3 implies 1 by Theorem A, with curves and points classical. Under assertion 2, endomorphisms killed by the numerical quotient act nilpotently also on finite sums of motives with twists and on summands. To see this, realize any such finite sum, up to a common twist, as a summand of a disjoint union of products with projective spaces, using the projective space projectors. Alternatively in the presence of assertion 1 use the degree projectors on each summand of the sum, respecting the shifts in total degree. Lift a numerical inverse of a morphism. Each composite differs from identity by such a nilpotent in the homological category. The finite geometric series gives a left and a right inverse. This proves 4. If 4 holds, \(1-Z\) is invertible in the homological category for any numerically trivial Z, proving 3 on realization.

Over a single universal domain descend X and the chosen polarization to a finitely generated subfield, pass to its algebraic closure and take the required generic parameters inside the universal domain. Base extension preserves numerical vanishing by spreading and specializing tests, and preserves geometric cohomology. Algebraic realization of a fixed correspondence action also descends between algebraically closed fields by spreading the cycle and specializing at a rational point of a smooth connected parameter open. This justifies the universal-domain formulation. The same arguments apply if the test varieties are required connected, by using assertion 1 in the finite direct sum argument.

## 9. Comparison and limits

The two-point spread and tensor-rank ideas have a direct precedent in Hanyong Wang, *The standard sign conjecture and Lefschetz inverses on the square*, 15 December 2026, DOI 10.5281/zenodo.25234082. Specifically his Theorem 1.1 tests the even projector on very general complex hypersurfaces (also an exchange variant), Proposition 2.2 gives the two-point reduction, and Lemma 4.1 supplies the nilpotent rank comparison including the square case used in Section 6. We make no novelty claim for those steps. Nor do we need a distinction between 2 and 3 for rational endomorphisms already known to be algebraic over \(\mathbf Q\), where polynomial spectral separation at zero works. The new input here is a proved numerical relation on a single power and the implication from just a fixed-vector test on that relation. Choosing g in a tensor product on X gives (8) in an algebra preserving the product radical filtration. This bypasses a need to control the other parity or to assume a sign projector. The correspondence (3) is also distinct from assuming a rational-equivalence nilpotence conjecture such as that of Voevodsky.

The first stage, numerical triviality of Z, has been proved without conjectures. The assertion that Z has no fixed vector remains equivalent to the requested Lefschetz inverse, and is not proved here. In particular the proof gives no permission to replace a geometric generic point by the set of all its finite-field specializations.
