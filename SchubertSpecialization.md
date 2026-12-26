# Specializing translated intersections in flag varieties

*Proposed paper theorem in arbitrary characteristic.*

## 1. Statements

Let \(M=G/Q\) be a rational homogeneous space over an algebraically closed field, with G connected reductive and Q a parabolic subgroup. Let
\[
        i:X^n\hookrightarrow M^{n+c},\qquad s=n-c
\]
be a smooth connected closed subvariety. Cohomology is geometric rational etale cohomology with coefficients in \(\mathbf Q_\ell\), for any invertible prime, with twists suppressed. Write \(N^aH^d\) for geometric coniveau, the classes zero off a closed subset of codimension at least a. Use an ample hyperplane h of M, also denoting its restriction by h.

Write the fundamental class of X in the Schubert basis of codimension c. A Schubert variety Z of this codimension is **in the support** if its coefficient is nonzero. This refers to the Schubert expansion, without asserting an inclusion between X and Z. We call X *bulky* if it meets every c-dimensional subvariety. In this case every Schubert variety of codimension c is in the support. Indeed the dual Schubert variety has dimension c, and general translation gives a proper nonempty intersection and hence a positive coefficient.

**Theorem A.** Suppose \(1\le j\le s\). If \(v\in H^j(X)\) and \(i_*v=0\), then for every Schubert variety Z in the support,
\[
                    v\, i^*[Z]\ \in\ N^{c+1}H^{j+2c}(X).               \tag{1}
\]
In particular for bulky X,
\[
        h^{n-j}\ker\big(i_*:H^j(X)\longrightarrow H^{j+2c}(M)\big)
                     \ \subset\ N^{n-j+1} H^{2n-j}(X).                 \tag{2}
\]
For odd j the kernel is the whole group. Thus for odd j the entire complementary cohomology is supported on a closed subset of dimension at most \(j-1\).

**Theorem B.** For bulky X the following hold.

* If \(s\ge1\), then \(H^1(X)=0\).
* If \(s\ge2\), then \(H^{2n-2}(X)\) is spanned by classes of curves.
* If X and the embedding are defined over a finite field with q elements, then, in each degree \(1\le j\le s\), all eigenvalues of geometric Frobenius on \(H^j(X)\) are divisible by q as algebraic integers. The ambient flag variety and its Schubert structure may be split after extension.

No standard conjecture, semisimplicity conjecture for Frobenius, or divisorial Tate conjecture is used in these statements. For the second assertion we need the strengthened specialization in Section 4. The curve-span conclusion alone puts a Tate condition on degree two. With comparison of numerical and homological equivalence for curves it implies algebraicity of all of \(H^2(X)\) and the degree-two Lefschetz standard conjecture \(B_2(X)\). In particular the latter follow classically in characteristic zero. In characteristic p the further implication follows, for instance, from the recent preprint on divisorial Tate cited at the end. The proof below separates that dependency. The supplementary result for products in Sections 7 and 8 needs no Tate input even for the lower group.

Over the complex numbers Section 6 also gives a direct proof of holomorphic vanishing in the range of Laterveer's Theorem 30 for bulky subvarieties of rational homogeneous spaces. It answers the corresponding cases of his Remark 37. The main issue here is how to replace the positive integral of a holomorphic form in arbitrary characteristic.

## 2. The invariant cycles of one translated intersection

Use the incidence
\[
        I=\{(x,y,g)\in X^2\times G:\ gx=y\},\qquad p:I\to G.
\]
We identify X with its image. The map to \(X^2\) is a locally trivial bundle with fiber Q. Indeed the principal Q-bundle on M has sections over translates of the opposite big cell. With such sections the fiber is identified with Q by left and right translations. Consequently I is smooth and integral of dimension \(\dim G+s\). The map p is projective. If it is not dominant, no general translate meets X. We handle this empty case in Section 4. Otherwise let S denote the geometric generic fiber of p, with maps \(r_1,r_2:S\to X\), and \(\pi\) the geometric monodromy on a sufficiently small smooth dense open of G. The fiber may be singular or nonreduced. We use ordinary cohomology on S.

**Lemma 1.** In case of dominance the pairing
\[
          (u,w)\longmapsto\int_S u w H^{s-j},\qquad
                H=r_1^*h=r_2^*h,\quad 0\le j\le s                    \tag{3}
\]
is perfect and stays perfect on invariants. Moreover, over the algebraic closure of a finite field,
\[
                   H^j(S)^\pi=\operatorname{im}(H^j(X^2)\to H^j(S)).    \tag{4}
\]
For applications over arbitrary fields it suffices to have (4) over the algebraic closure of a finite field and spread the consequences in Lemma 2 below.

*Proof.* Over a smooth open U of G with all direct images lisse, let \(d=\dim G\). Smoothness of the total space and proper duality give
\[
  \mathbb D_U Rp_*\mathbf Q_\ell
        \simeq Rp_*\mathbf Q_\ell[2(d+s)](d+s).
\]
After removing the base shift \([2d](d)\) this is precisely duality between \(R^a\) and \(R^{2s-a}\) with fiber twist s. The pairing arises from multiplication followed by the adjunction trace for p. The relative trace here is the one for a morphism between smooth spaces. Equivalently factor its graph as a regular embedding followed by a smooth projection and use the fundamental-class trace. After shrinking to the flat locus this formation commutes with fiber restriction by Tor-independent base change. On the fiber it uses the scheme fundamental cycle, including its lengths. There is also a direct factorization as the pullback of the graph incidence on \(M^2\times G\), cut out in the expected codimension on \(X^2\times G\). This accounts for the multiplicities used in (5) below.

The first pullback of h is relatively ample since the incidence embeds over G in \(X\times G\). Over U, the perverse cohomology in degree b of \(Rp_*\mathbf Q_\ell[d+s]\) is \(R^{s+b}p_*\mathbf Q_\ell[d]\). Relative hard Lefschetz for the smooth total space therefore gives the ordinary isomorphisms for H. Semisimplicity of the geometric local systems follows by decomposition. Since (3) is invariant, it pairs the trivial constituents perfectly and pairs them to zero with the nontrivial simple ones. No identification of the intersection complex of the geometric generic fiber is needed.

Here are details of (4) over a finite-field closure. Compactify p projectively over a projective compactification of G, for instance by closing I in \(X^2\) times the compactified group. Use intersection cohomology on this closure, with the usual cohomological indexing. Decomposition for this proper map lifts each invariant to an intersection cohomology class on the closure. Indeed the trivial summand in the degree-j local system extends as an intermediate extension of full support. Its degree-zero sections with ordinary indexing lift from the degree-zero intersection cohomology of the base. Restriction of the resulting lift factors through \(H^j(I)\), since I is smooth. Thus one may use the part of weights at most j of \(H^j(I)\), by purity of projective intersection cohomology.

For the bundle \(I\to X^2\) the sheaves \(R^b\) are geometrically constant. Its transition group acts on Q by left and right translation and is connected, hence acts trivially on cohomology. For \(b>0\) all weights of \(H^b(Q)\) are strictly greater than b. To see this, remove the split unipotent radical and work with a connected split reductive Levi group E over a finite extension. In the Leray sequence for \(E\to E/B_E\), the cohomology in fiber degree u of the Borel subgroup is that of its torus, pure of weight \(2u\). The base is cellular. In total degree b all terms with \(u>0\) have weight greater than b, and the possible weight-b term comes by pullback from the flag variety. Its positive-degree cohomology is generated over the rational coefficient field by Chern classes of character line bundles, trivialized on E. Here one can use the rational characteristic homomorphism for the full flag variety, passing to the simply connected covering for the character lattice if necessary. Hence the weight-b contribution is zero. The same assertion for Q follows.

Now Leray for \(I\to X^2\) and smooth projectivity of X show that the part of weights at most j comes from \(H^j(X^2)\). This proves (4). All these arguments may be made over a finite extension and then on geometric cohomology. The only consequence we will need in general is spread directly in Lemma 2. \(\square\)

**Lemma 2.** On the geometric generic intersection, for \(0\le j\le s\),
\[
          r_1^*u=r_2^*u\quad(u\in H^j(X)),\qquad
          r_1^*(\ker i_*)=0 .
\]
The same assertions hold over a dense open of parameters.

*Proof.* First work over a finite-field closure. For \(u,w\in H^j(X)\) and either choice of \(a,b\in\{1,2\}\),
\[
      \int_S r_a^*u\,r_b^*w\,H^{s-j}
       =\int_M (i_*u)(i_*w)h^{s-j}
       =\int_X u w\,i^*[X] h^{s-j}.                                    \tag{5}
\]
For distinct projections use the graph of the translation, which acts trivially on ambient cohomology. For the same projection intersect with a general translate of X, then apply self-intersection. The expected-dimensional fiber is cut out in smooth \(X^2\) by a regular sequence of length \(\dim M\), so the refined class is the scheme cycle. Factors in the formulas are kept in the order u then w, including for odd j.

Induct on j, starting with equality on constants. Products in the image (4) with both degrees below j can be written with the first projection alone by induction. Hence (5) and nondegeneracy on invariants give both assertions, testing the difference or the specified pullback against all invariant classes. In degree zero the kernel assertion is vacuous since \([X]\ne0\). Both statements hold on an open by lissity.

For completeness the identities extend to the stated generality without a specialization theorem for monodromy groups. Spread the group, parabolic, immersion, ample class and incidences over an integral scheme of finite type over a prime ring, shrinking so that the varieties and group have their required smoothness, dimension and projectivity properties. If p is dominant on the geometric generic fiber of this model, shrink the group parameter space to a dense open with p flat, surjective there and all relevant proper direct images lisse. For each finite residue field of the model meeting this open, the nonempty open in its connected geometric group fiber contains the generic point of that fiber. The argument just given applies. On the whole open the two restriction maps, the Gysin map on the constant families over the group, and its kernel are maps or subobjects of lisse sheaves, with the stated formation of restrictions and Gysin compatible with base change. Vanishing of their differences or composites can be checked on any geometric stalk in a connected component. This proves the result, also after extending algebraically closed fields. \(\square\)

## 3. A specialization lemma with geometric support

We recall the part of specialization used here, to distinguish it from injectivity of a specialization map in the reverse direction.

**Lemma 3.** Let a projective family over a smooth pointed curve have a morphism to a fixed smooth projective X. Suppose that the pullback of a class \(v\in H^j(X)\) is zero on the geometric generic fiber. Let T be an s-dimensional component of the special fiber lying in the closure of an integral component of relative dimension s dominating the curve. There is a smooth projective s-fold D mapping properly, dominantly and generically finitely to the reduced T such that the class from X vanishes on a dense open of D.

*Proof.* Pass to a strictly henselian or complete trait at the point and use a horizontal component through T. One may select a geometric generic component after a finite extension, since the closures cover the horizontal part and one of them contains the generic point of T. Apply the semistable alteration theorem over a trait, after further finite extension, to obtain a projective strictly semistable model mapping properly and generically finitely onto that closure. We use the version with alteration of the generic fiber allowed. In the compactification form of that theorem the open immersion is surjective here, since the altered scheme is proper over the trait and the projective model is integral. Proper surjectivity gives an irreducible component D of the special fiber dominating T. Its dimension is s, and in a strictly semistable model it is smooth.

Write \(\mathcal V\) for that model, with special fiber F and geometric generic fiber V. Proper comparison identifies
\[
             H^j(V)=H^j(F,R\Psi_{\mathcal V}\mathbf Q_\ell).
\]
Under the natural map from \(H^j(F)\) to the group on the right the class pulled from X maps to its generic restriction, which is zero. This is compatibility of specialization with the global class on the model. On the open of D away from other components the morphism is smooth. The unit from the constant sheaf to nearby cycles is an isomorphism there. Restricting the zero class therefore proves the assertion. This argument does not require a lift of a prescribed cohomology class from an individual component of F. \(\square\)

In degree one vanishing on a dense open of a smooth D implies vanishing on D. In degree two it implies membership in the span of divisor classes. These are consequences of purity, by removing codimension at least two before using the Gysin maps of the remaining smooth disjoint divisors. In particular if \(v\in H^2(X)\) also pairs trivially with every curve on X, its pullback is zero on D. Indeed that pullback pairs trivially with each curve on D by proper pushforward. The divisor index theorem makes the pairing on the span of divisor classes with an ample power nondegenerate. This last fact uses comparison of homological and numerical equivalence for **divisors**, available classically.

## 4. Specialization to the individual Schubert components

Consider the closure of the G-orbit of X in the projective Hilbert scheme of M. One may take a G-linearized power of the polarization, and all translates have the same Hilbert polynomial. A Borel subgroup fixes a point of this closure by the Borel fixed point theorem. Its top components are Schubert varieties, since the Borel subgroup is connected and has only finitely many orbits. Their scheme multiplicities give exactly the Schubert coefficients of X. Indeed the family preserves the cycle class and the Schubert classes form a basis. This argument needs no assertion about reducedness of the limiting scheme.

Translate this limit by a general element of G so that all its components meet X properly or are disjoint, including its lower-dimensional strata. This is the elementary dimension estimate from transitivity, valid without generic smoothness. Connect the translated limit to the open of good translates by an integral curve through it, normalizing and taking a branch. Here the image of the dense open in Lemma 2 is constructible and contains a dense open of the orbit closure. If p is not dominant use instead the open of empty intersections. Generic representatives in G may be chosen after a field extension, which suffices for geometric cohomology. If the orbit is a point the same reasoning works with a constant family.

Intersect the resulting Hilbert family with the fixed X. Take any top-dimensional Schubert component Z and any s-dimensional component T of \(X\cap g Z\) in the special fiber, with g the general element just used. Then T is in the closure of a horizontal component of the intersection family. Indeed the Hilbert family is flat over the curve with pure n-dimensional generic fiber, hence at the generic point of T one is on a component of total dimension \(n+1\). Intersecting with X imposes c equations locally, giving dimension at least \(s+1\) on every component there. The special intersection has dimension at most s. Thus the components through T are horizontal, of dimension \(s+1\) by the generic dimension bound. If generic intersections are empty this proves that no such T occurs. In particular that case contributes zero to (1).

Otherwise Lemma 2 kills the pullback of v to the generic intersection. Let D be furnished by Lemma 3 over each T, with map \(a:D\to X\). By the projection formula, for the fundamental cycle of T,
\[
                       v\,[T]=\frac1{\deg(D/T)}\,a_*a^*v.                \tag{6}
\]
Here and below one can read cohomological supports on X using Borel–Moore homology and smooth duality. The class on D on the right is supported in dimension at most \(s-1\), so its pushforward is supported in the same dimension. The class \(i^*[Z]\) is represented by a linear combination of the T's, using proper intersection with the translate, with refined multiplicities if necessary. This proves (1).

For bulky X the class \(h^c\) is a linear combination of all the indicated Schubert classes. Multiplication by \(h^{s-j}\) raises the support codimension by \(s-j\) by choosing general hyperplanes meeting the support properly. Hence (2) follows. This completes the proof of Theorem A.

For Theorem B use \(H^1(M)=0\) and indeed all odd ambient groups zero. In degree one (2) places the complementary group in coniveau n, where degree \(2n-1\) cohomology is zero by purity. For degree two take v annihilating all curves. Then \(i_*v=0\) by the projection formula and the algebraic basis of the ambient complementary cohomology. The last observation following Lemma 3 now makes (6) zero on every component. Thus \(h^c v=0\) by bulkiness, forcing \(v=0\) by hard Lefschetz since \(c\le n-2\). By perfect duality the curve classes span the whole complementary group. This step proves more than the coniveau statement on \(\ker i_*\) by itself.

## 5. Arithmetic consequences and scope

Work over a finite field. Recall that a class supported in codimension at least a has Frobenius eigenvalues divisible by \(q^a\) on the space of such classes. More explicitly one first takes a common support for finitely many generators and a finite extension defining it. Stratify by smooth strata, use localization and absolute purity, and apply integrality of the eigenvalues on ordinary cohomology of smooth varieties. The latter is the usual integrality theorem for etale cohomology (or use a smooth compactification with normal crossings after alteration, finite etale trace on a smaller open and induction by purity). For an extension of degree b, integrality of \((\lambda/q^a)^b\) implies integrality of \(\lambda/q^a\).

Hard Lefschetz identifies the eigenvalues on the left of (2) with those on \(\ker i_*\) multiplied by \(q^{n-j}\), taking h defined over the ground field after extension. Thus the eigenvalues on this kernel are divisible by q. The quotient in degree j embeds by Gysin into \(H^{j+2c}(M)(c)\), zero for odd j and a sum of Tate spaces for even j after extension. Since \(j\ge1\) the conclusion holds there too. This completes Theorem B.

In degree two one gets more than divisibility. Over any field of definition, after finite extension to define finitely many spanning curves, the whole representation \(H^2(X)(1)\) is trivial by duality. Thus the divisorial Tate assertion over a finitely generated field of definition would give the whole of \(H^2\) by divisors. Equivalently it suffices to know equality of numerical and homological equivalence for curves on X. Indeed if the dimension of the curve span equals the divisor rank, the complementary divisor span already has the full Betti dimension by hard Lefschetz. To justify this use of rational equivalence relations, if numerical and homological equivalence agree on one-cycles with rational coefficients, express each such cycle numerically in a basis dual to the rational divisor space. Their cohomological span over the coefficient field then has that same dimension. The converse follows by perfect duality. When divisors span \(H^2\), the inverse of their rational intersection matrix for an ample power gives the degree-two inverse by products. In particular the argument does not use formal inversion of an arbitrary cohomological hard Lefschetz map inside an algebraic correspondence algebra.

## 6. A direct complex consequence

Suppose X is bulky over the complex numbers. For any \(1\le j\le s\) a holomorphic j-form \(\omega\) has zero Gysin in M by type. Thus
\[
  \int_X \sqrt{-1}^{\,j^2}\,\omega\bar\omega\,i^*[X]\,h^{s-j}=0
\]
by self-intersection. Since all Schubert coefficients of X are positive, in cohomology \([X]=\epsilon h^c+\sum b_Z[Z]\) with \(\epsilon>0\) and \(b_Z\ge0\). Each Schubert term pulls back to an effective cycle by general translation. Hence its contribution is nonnegative by restriction to resolutions, and the first term contributes strictly positively for a nonzero form. This proves \(H^{j,0}(X)=0\), or equivalently \(H^{0,j}(X)=0\).

This supplies the holomorphic assertion of Laterveer, *A note about connectedness theorems à la Barth*, arXiv:1609.08797, Theorem 30 for bulky X in rational homogeneous spaces, without its standard conjecture hypothesis. With the Picard or Néron–Severi and connectivity inputs in his Corollaries 33, 34 and 36 the same conclusions follow for the higher codimensions asked about in Remark 37. The key simplification here is that homological bigness on X follows directly from moving on M. The more general question without transitive group action and the Schubert basis is separate.

## 7. Products with large projection images

For a product of projective spaces we can reach the lower cohomology in degree two by a separate argument which also gives a criterion in higher degrees. It avoids both bulkiness and comparison of equivalence relations on curves.

Let \(M=\prod_{\nu=1}^b\mathbf P^{a_\nu}\) with \(a_\nu\ge1\). For a nonempty index set J write \(M_J\) for the corresponding subproduct and \(N_J=\dim M_J\). Stratify the image of each projection \(X\to M_J\) by fiber dimension, using integral locally closed strata. For a stratum of dimension d with inverse image of codimension e in X, record the pair \((d,e)\). We include the dense stratum with \(e=0\). Thus the fiber dimension over this stratum is \(n-e-d\).

**Theorem C.** Fix an integer \(k\ge1\). Suppose for every J, and every two recorded pairs for this J including repetitions, that
\[
       d+d'\ge N_J\quad\Longrightarrow\quad
                2e+2e'+d+d'-N_J\ge k .                                 \tag{7}
\]
Suppose also \(2\dim {\rm pr}_J X\ge N_J+k\) for all nonempty J. Then
\[
                      H^j(X)=N^1 H^j(X)\qquad(1\le j\le k).
\]
In particular if
\[
                      2\dim {\rm pr}_J X\ge N_J+2
                           \quad\text{for all nonempty J},               \tag{8}
\]
then \(H^1(X)=0\), \(H^2(X)\) is spanned by divisor classes and \(B_2(X)\) holds. Indeed (7) for \(k=2\) is automatic under (8), since any exceptional stratum has \(e\ge1\).

*Proof.* Use the preceding incidence with \(G=\prod_\nu{\rm PGL}_{a_\nu+1}\). The full index set gives \(s\ge k\), and general translates meet by the product diagonal theorem of Debarre, *Théorèmes de connexité pour les produits d'espaces projectifs et les grassmanniennes*, arXiv:alg-geom/9503020, Theorem 2.2, applied to X twice. We show first that
\[
             H^q(S)=\operatorname{im}(H^q(X^2)\to H^q(S))
                                   \qquad(0\le q<k).                   \tag{9}
\]

Write \(B=\prod_\nu\mathbf P({\rm End}(V_\nu))\), where \(M_\nu=\mathbf P(V_\nu)\) parametrizes lines. On \(X^4\), with coordinates \((x,y,z,w)\), use the open O where \(x_\nu\ne z_\nu\) and \(y_\nu\ne w_\nu\) for every \(\nu\). Over this open the incidence J' in \(O\times B\) defined by
\[
                      g_\nu x_\nu\subset y_\nu,\qquad
                      g_\nu z_\nu\subset w_\nu
\]
is a product of projective bundles. Indeed each set of \(2a_\nu\) linear conditions is independent. Zero images are allowed. Its restriction over G is the indicated open of the square of the incidence over G. Denote the reduced projective closure in \(X^4\times B\) by \(\overline J'\).

The corresponding open \(S^2_\circ\) has complement of codimension at least k in \(S^2\). For a pair of points on S let J be exactly the coordinates on which their input projections coincide. The output projections coincide on the very same coordinates. In the strata above the loci of pairs of inputs and of outputs have respective dimensions at most \(2n-2e-d\) and \(2n-2e'-d'\). The group elements carrying the inputs to the outputs have codimension \(2\dim M-N_J\) by transitivity on ordered pairs of distinct points, or on a single point for indices in J. Moreover dominance over G requires \(d+d'\ge N_J\), since the two projected strata have to meet after general translation. Subtracting the group dimension gives the claimed bound by (7) when J is nonempty.

Thus for \(q<k\), restriction from \(H^{2q}(S^2)\) to \(H^{2q}(S^2_\circ)\) is injective. Indeed if a class restricts to zero its cap product with the fundamental cycle comes from Borel–Moore homology of the complement in degree \(4s-2q\), above twice the dimension of the complement. The cap product is therefore zero. Perfect pairing on the square by Lemma 1 and Kunneth proves injectivity even for a singular fiber.

Take the inverse tensor of (3) in degree q. It is an invariant class in \(H^q(S)\otimes H^q(S)\subset H^{2q}(S^2)\) up to twist. Pull it back to the geometric generic fiber of \(\overline J'\to B\) using the map to \(S^2\), and then to the restriction there of the intersection complex of \(\overline J'\). Here the normalized intersection complex has the constant sheaf in degree zero on the smooth locus. We use the canonical map from the constant complex, obtainable from the successive open extensions and truncations of the middle intersection complex. These operations on the fiber are equivariant for monodromy after shrinking the base. As in Lemma 1, the invariant class lifts by projective decomposition to \(IH^{2q}(\overline J')\). Restriction of this lift to the smooth bundle J' is an ordinary class, with the required restriction to \(S^2_\circ\).

We give an explicit way to see that its coefficients in the projective bundle formula on J' come from \(H^*(X^4)\), even if the base complement of O has small codimension. For each product of powers of the parameter hyperplanes, multiply the intersection cohomology lift by that product, map to Borel–Moore homology by the natural map from intersection chains to ordinary locally finite chains, and push along \(\overline J'\to X^4\). Equivalently use the dual of the constant-to-intersection-complex map, with the normalization by the dimension of \(\overline J'\). On O, smooth duality identifies these classes with the usual fiber integrals of the bundle class times the same powers. For a projective bundle of rank r (projectivization of a rank-r vector bundle), integrating a power of the hyperplane gives zero below \(r-1\), one at \(r-1\), and a polynomial in Chern classes above it. The powers up to \(r-1\) therefore recover all coefficients by triangular substitution, and the same holds for products of bundles. All the required Chern classes extend to \(X^4\). Indeed over O the bundles are the kernels of surjective evaluations from the trivial matrix bundles to the direct sums of the two line-to-quotient bundles defining the displayed conditions, and these target bundles exist over \(X^4\). Taking the inverse total Chern class gives the claimed extensions. This proves the coefficient assertion.

The parameter hyperplanes vanish on the fiber, so the original inverse tensor on \(S^2_\circ\) comes from \(H^{2q}(X^4)\). By injectivity this holds on \(S^2\). Taking the component of bidegree \((q,q)\) shows that the inverse tensor lies in the tensor square of the image in (9), forcing that image to be the entire space. The assertion holds also for \(q=0\).

Finally compactify the single incidence using the conditions \(g_\nu x_\nu\subset y_\nu\) over \(X^2\times B\). This is a smooth projective bundle product over \(X^2\). On a smooth dense open \(U\subset G\) where all direct images are lisse and proper supports of the decomposition are absent, a class of degree \(j\le k\) of the compactified incidence vanishing on S vanishes on \(I_U\). To verify this take a decomposition over B. For ordinary fiber degrees \(q>j\) there is no contribution over U. For \(q=j\), sections over U are detected at the geometric generic point. For \(q<j\), (9) gives a constant sheaf, with constant intermediate extension after the appropriate shift over the smooth B. The restriction of such classes factors through \(H^{j-q}(B)\to H^{j-q}(U)\). This is zero since each parameter hyperplane has a positive multiple represented by a determinant divisor disjoint from G. The argument only requires one splitting of the direct image and its restriction.

Apply this to the pullback of \({\rm pr}_1^*v-{\rm pr}_2^*v\) for \(v\in H^j(X)\). It vanishes on S by Lemma 2. The open \(I_U\) has a rational section above a dense open of \(X^2\), since the generic fiber over \(X^2\) is a nonempty open in a product of projective spaces over an infinite field. Thus the difference is zero on that dense open. Restrict to a slice \(X\times\{x_0\}\) meeting the open. For \(j>0\) this proves the required coniveau on X. Purity then gives both low-degree assertions. \(\square\)

The estimate using just the codimension of the whole coincidence locus in \(X^2\) would require \(2\min(2e+d)\ge N_J+k\). The point of (7) is to exclude pairs of strata that cannot meet after a general translation.

## 8. Two equal projective factors

**Theorem D.** If \(X^n\subset\mathbf P^m\times\mathbf P^m\) is smooth connected, both projections are dominant, and \(n\ge m+1\), then \(H^2(X)\) has basis the two hyperplane classes x,y. This holds in all characteristics. In fact the basis is integral at every invertible prime, and over the complex numbers also in singular cohomology.

For \(m=1\) this is immediate. Otherwise (8) holds, so Theorem C reduces the question to a numerical divisor calculation. Over the complex numbers Arrondo–Caravantes, *On the Picard group of low-codimension subvarieties*, arXiv:math/0511267, Theorem 3.1, gives a free Picard group of rank two with the two ambient generators linearly independent. Their stronger generation expectation after Example 4.3 is addressed below. Here is a short index calculation treating all characteristics, with no smoothness assumption on the fibers of the individual projections.

Cut to \(n=m+1\) by general ample hyperplanes. Weak Lefschetz preserves \(H^2\), and dominance persists since a succession of ample divisors meets the positive-dimensional generic fibers in the expected dimension through these steps. On that section set
\[
  a_i=\int x^i y^{m+1-i},\qquad b_i=\int D x^i y^{m-i},\qquad
  c_i=\int D^2 x^i y^{m-1-i}
\]
for a real numerical divisor D, with indices in the respective ranges of nonnegative exponents. We have \(a_0=a_{m+1}=0\) and \(a_i>0\) for \(1\le i\le m\). The endpoints are positive by dominance, and log concavity for ample approximations gives the positive interior values by geometric interpolation. Also \(a_i^2\ge a_{i-1}a_{i+1}\) by the divisor index theorem. Normalize \(b_0=b_m=0\) by subtracting x,y. This is possible and unique by positivity of \(a_1,a_m\), already proving independence.

For \(1\le i\le m\) write \(u_i=b_i/a_i,\ r_i=a_{i+1}/a_i\), and for \(1\le i<m\) write \(w_i=a_i a_{m-i}\). Then \(r_i\) is nonincreasing. The index form weighted by \(x^i y^{m-1-i}\) has at most one positive direction, by ample approximation. For \(i=0\), the class y is isotropic and nonradical and D is orthogonal to it, so \(c_0\le0\). For \(1\le i<m\), project D and x orthogonally away from y, whose square is \(a_i>0\). The resulting three entries of the negative semidefinite matrix are \(c_i-a_i u_i^2\), \(a_{i+1}(u_{i+1}-u_i)\), and \(-a_{i+1}(r_i-r_{i+1})\). Thus
\[
 c_i\le a_i u_i^2-\frac{a_{i+1}}{r_i-r_{i+1}}(u_i-u_{i+1})^2 .
\]
At equal ratios the two u's coincide and the fraction is omitted. Self-intersection gives
\[
                 \sum_{i=0}^{m} b_i b_{m-i}
       =\int_M (i_*D)^2=\int_X D^2 i^*[X]
       =\sum_{i=0}^{m-1} a_{m-i} c_i .
\]
Substitution and pairing each index with its reflection give
\[
  \sum_{\substack{1\le j<m\\r_j>r_{j+1}}}
    \frac{a_{j+1}a_{m-j}}{r_j-r_{j+1}}(u_j-u_{j+1})^2
       \ \le\ \sum_{1\le i<m/2} w_i(u_i-u_{m-i})^2.                    \tag{10}
\]
On the right telescope each difference along the interval from i to \(m-i\). Use weighted Cauchy with weights \(r_j-r_{j+1}\), omitting the zero differences. The numerator of the coefficient of \((u_j-u_{j+1})^2/(r_j-r_{j+1})\) in the resulting bound is
\[
       \sum_{1\le i\le j<m-i} w_i(r_i-r_{m-i})
      =\sum_{i=1}^{\min(j,m-1-j)}
              (a_{i+1}a_{m-i}-a_i a_{m+1-i})
      =a_{j+1}a_{m-j}-a_1a_m .
\]
The strict loss \(a_1a_m\) from the left of (10) forces all differences to vanish. Since \(u_m=0\), all b vanish. Then all c are nonpositive and their positively weighted sum is zero, so all are zero. Now \(D(x+y)^m=D^2(x+y)^{m-1}=0\) in intersection numbers. Ordinary ample index gives \(D=0\) numerically. The divisor index theorem and algebraicity of \(H^2\) complete the proof.

To obtain the integral refinement, take the torus bundle T of nonzero ratios of the two tautological lines for each coordinate on \(X^2\). It maps to \(\mathbf P^{2m+1}\times\mathbf P^{2m+1}\), properly over the open where both components of each pair are nonzero. The inverse image of the product of the two linear diagonals is X. The projected image dimensions for singletons and the pair are respectively \(2m+1\) and \(2n+2\), strictly greater than \(m+1\) and \(2m+2\), the corresponding linear codimensions. These inequalities hold unchanged on any connected finite etale cover of T, irreducible by smoothness. Debarre, Theorem 1.4(2a), makes its inverse image of X connected. Since X has trivial etale fundamental group by Debarre, Corollary 2.4, all such covers of T have degree one. Thus \(H^1(T,\mathbf F_\ell)=0\) and the transgression of degree one of the torus fiber into \(H^2(X^2,\mathbf F_\ell(1))\) is injective. The two images are the differences of the pullbacks of x and of y, by the Gysin sequences. It follows that x,y are independent modulo \(\ell\). Also \(H^1(X,\mathbf F_\ell)=0\), so \(H^2(X,\mathbf Z_\ell(1))\) is torsion-free. Its rank is two by the argument above. Reduction now proves integral generation. Over the complex numbers apply comparison at every prime and finite generation. The exponential sequence and \(H^1(X,\mathcal O_X)=0\) then imply \({\rm Pic}(X)=\mathbf Z x\oplus\mathbf Z y\). This last saturation argument also combines directly with Arrondo–Caravantes, Theorem 3.1, to prove Picard generation in their setting.

For \(m=3,\ n=4\), this gives the rank input for the embedded fourfold sign question. For the same fourfold a different, finite-coefficient proof using compactified torus bundles is given in *A multiprojective Barth–Lefschetz theorem from dimensions of pairs*. Over the complex numbers the codimension-two conclusion is already in Laterveer, Corollary 34, without a standard conjecture. The higher codimensions in that corollary are the point of comparison here.

## 9. References for the inputs

We use the following classical results in addition to the works named above.

* A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Chapters 5 and 6, for decomposition and relative hard Lefschetz. For the intersection-complex convention one may use the middle-extension construction by truncations and Verdier duality.
* P. Deligne, *La conjecture de Weil II*, for weights, and SGA 4½ and SGA 7 for trace, cohomology with supports and nearby cycles.
* A. J. de Jong, *Smoothness, semi-stability and alterations* (1996), especially the semistable alteration theorem over a trait, Theorem 6.5.
* W. Fulton, *Intersection Theory*, for specialization, refined intersection, and the comparison of cycle and cohomological operations. For the Schubert basis we use the Bruhat cell decomposition and the duality of opposite Schubert classes.
* For the optional divisorial Tate consequence only, *The Tate conjecture for divisors in positive characteristic* (preprint, December 2026), main theorem and Corollary 14.1. No argument in Theorems A–D is contingent on that preprint.
