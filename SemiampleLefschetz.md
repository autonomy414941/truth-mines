# Mixed Lefschetz for semiample systems over every characteristic

Paper proof. Work over an algebraically closed field of arbitrary characteristic and use geometric rational etale cohomology at one invertible prime. We give an algebraic proof of the mixed isomorphism under the dimension conditions of J. Hu, S. Shang and J. Xiao, *Hard Lefschetz theorems for free line bundles*, arXiv:2305.19085, Theorem A (over the complex numbers). The argument treats nonseparable systems and does not require smoothness of a geometric generic section. We also address real weights on numerical cycles and on cohomological correspondences.

## 1. Statements

Let X be smooth connected projective of dimension n. Given a morphism \(g:X\to Z\) to a projective variety write
\[
 c(g)=2n-\dim (X\times_Z X)
     =2n-\max_t(2t+\dim Z_t),\qquad Z_t=\{z:\dim g^{-1}(z)=t\}.
\]
Ignore empty strata. Thus c is n minus the defect of semismallness. For a list of morphisms \(g_a\) to projective spaces, \(c_A\) denotes the value for their product over the indices of a nonempty sublist A, repetitions allowed. Write \(L_a=g_a^*\mathcal O(1)\) in additive notation, with positive rational rescalings allowed. The bounds are unchanged on replacing a morphism by a Segre or Veronese embedding of its target.

**Theorem 1.** For \(0\le j\le n\), let \(L_1,\ldots,L_{n-j}\) satisfy
\[
                         c_A\ge j+|A|\qquad(\emptyset\ne A).             \tag{1}
\]
Then
\[
              P=\prod_a L_a:H^j(X)\xrightarrow{\sim} H^{2n-j}(X).
\]
More generally, for any \(b\le n-j\) of the factors satisfying (1), restriction to the geometric generic intersection of their sections is injective in degree j, bijective in smaller degrees, and has nondegenerate image in degree j for the pairing with \(n-b-j\) further identical ample factors.

For real versions allow each \(L_a\) to be a strictly positive real linear combination of a fixed finite nonempty list of such pullbacks. Its morphism is taken to be the product for that whole list. This includes a single pullback. For rational positive combinations one may use a Segre–Veronese embedding, up to scale. An ample real class can be presented this way using very ample classes. Put \(C_\ell^p(X)\) equal to the coefficient-field span of the classes of actual codimension-p cycles.

**Theorem 2.** Suppose \(2r\le n\) and
\[
              \dim C_\ell^p(X)=\dim C_\ell^{n-p}(X)
                                         \qquad(0\le p\le r).            \tag{2}
\]
Take \(j=2r\) and the real weights above with (1). For an additional such weight M suppose \(c(M)\ge2r\). Then on numerical classes
\[
 \begin{split}
     P:N^r(X)_{\mathbf R}&\xrightarrow{\sim}N^{n-r}(X)_{\mathbf R},\\
      (-1)^r\int_X Pz^2&>0
              \quad(0\ne z\in N^r(X)_{\mathbf R},\ PM z=0).
 \end{split}                                                            \tag{3}
\]
Use only the isomorphism and positive volume for \(r=0\). No dimension hypothesis on any auxiliary variety is used. This statement uses the strict numerical sign for ample products from Theorem B of *Primitive intersections of algebraic cycles in arbitrary characteristic*, in turn a consequence of the geometric inverse bounds and exterior power argument. The proof of Theorem 1 is independent of those results.

**Theorem 3.** If the Lefschetz standard conjecture holds on X through cohomological degree j at one rational ample polarization, the inverse in Theorem 1 exists as a real algebraic correspondence for every real list as above satisfying (1), including in odd degrees. The action is on the corresponding summands of \(H^*(X)\otimes_{\mathbf Q}\mathbf R\), a free module over \(\mathbf Q_\ell\otimes_{\mathbf Q}\mathbf R\) in each degree. No ordering on this coefficient algebra is used.

## 2. An affine covering and a generic intersection

For the stronger assertion in Theorem 1 take b factors. The empty case is ordinary hard Lefschetz, so assume \(b>0\). Pass to positive multiples to get the given hyperplane systems. Over the geometric generic parameter point let S be the common zero scheme. Its complement is the union of b opens \(U_a\). For every nonempty A among them,
\[
             \bigcap_{a\in A} U_a=g_A^{-1}(D_A)
\]
for a product \(D_A\) of affine hyperplane complements. By proper base change the sheaf \(R^q g_{A*}\mathbf Q_\ell\) is supported where fibers have dimension at least \(\lceil q/2\rceil\). Its support dimension plus q is at most \(2n-c_A\). Affine vanishing for constructible sheaves, with the dimension of support, and Leray now give
\[
           H^t\!\left(\bigcap_{a\in A}U_a\right)=0
                                                    \quad(t>2n-c_A).
\]
The covering spectral sequence puts these terms in additional degree \(|A|-1\). Consequently
\[
                        H^t(X\setminus S)=0\quad(t>2n-j-1).
\]
By duality on the smooth complement, \(H_c^q(X\setminus S)=0\) for \(q\le j\). Thus S is nonempty and the asserted restriction maps are injective or bijective as stated. This part of the proof uses only the dimension bound, so also applies to nongeneric choices with these equations.

## 3. Nondegeneracy without geometric smoothness

Take the incidence \(I\subset X\times B\), where B is the product of all b hyperplane parameter spaces. The systems are base point free. The incidence over X is a product of projective bundles coming from the kernels of the evaluation maps. It is smooth projective integral of dimension \(\dim B+n-b\). By Section 2 it dominates B. Its geometric generic fiber is S, of dimension \(n-b\); the universal equations have expected codimension there.

On a dense smooth open of B all ordinary cohomology direct images are lisse and geometrically semisimple. Indeed apply the decomposition theorem to the proper map from the smooth incidence and restrict to a common lisse open. On S the form
\[
                              \int_S h^{n-b-j}(-)(-)
\]
for an ample h from X is nondegenerate. To check this in arbitrary characteristic, Verdier duality for the proper direct image of the shifted constant complex on I identifies complementary lisse sheaves by cup product and trace. Relative hard Lefschetz for h, which is relatively ample, gives ordinary hard Lefschetz there since the perverse degrees are the ordinary ones shifted by the base dimension. These uses of Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Sections 5–6, involve the smooth **total space**. For clarity, on the open where all direct image cohomology sheaves are lisse, their higher *internal* Ext into the constant sheaf vanish. The adjunction on the proper direct image induced by cup product and relative trace thus identifies the individual complementary cohomology sheaves as duals up to the Tate twist. This argument requires no smoothness of the individual fibers.

The invariant space in degree j is exactly the image of \(H^j(X)\). Indeed the constant part of the lisse direct image extends as a shifted constant summand on B by decomposition, so every invariant comes from \(H^j(I)\). In its projective bundle description, the relative hyperplanes are from B and restrict to zero on the generic fiber. This also works in degree zero and shows geometric connectedness if \(j>0\) (already implied by Section 2 in that case). Hence for \(j>0\) the trace just used is proportional by a nonzero scalar to fundamental-cycle integration: the top space has rank one by duality and the ample degree is positive. The scheme multiplicities are included. By semisimplicity the form stays nondegenerate on invariants. Projection formula therefore gives nondegeneracy on \(H^j(X)\) of the product of the b classes with \(h^{n-b-j}\). For \(j=0\) one can simply use the positive ample degree of the nonempty generic scheme of the expected dimension. Taking \(b=n-j\) proves Theorem 1.

## 4. Real tests on numerical cycles

For rational choices of the coefficients of \(L_a\), Theorem 1 and (2) show that P is an isomorphism between the complementary coefficient-field spans of algebraic classes in the specified degrees. The maps from these spans onto the numerical spaces after scalar extension are canonical, obtained by pairing with a complementary basis of rational numerical classes. They commute with P. Hence P on numerical classes is surjective and therefore bijective by numerical duality. The matrix on numerical spaces is rational, so the assertion also holds over the reals at these rational weights.

We prove (3) together in increasing r. For zero, the product of strictly positive rational combinations, one combination per entire list, has positive mixed volume by Theorem 1 applied to the corresponding Segre–Veronese systems. An individual monomial can have zero volume. For example both lists can be the two rulings on \(\mathbf P^1\times\mathbf P^1\), with the square of either ruling zero. To see positivity also for positive real combinations, write each coefficient vector as a strictly positive rational vector and a nonnegative remainder. The rational vector gives the same product morphism for (1), and all extra intersections are nonnegative by nefness.

For \(r>0\), the list \(P M^2\) satisfies (1) for degree \(2r-2\), since a sublist of the old factors already satisfies the stronger bound and including M cannot decrease c. For a sublist of the new factors alone use \(c(M)\ge2r\). Thus the induction hypothesis gives mixed numerical hard Lefschetz there for all the specified weights. It gives an orthogonal direct sum of the primitive space for P and M with \(M N^{r-1}(X)_{\mathbf R}\). Its primitive projection is
\[
                        v\longmapsto v-M(P M^2)^{-1}P M v .
\]
We may add small ample terms to all the weights. By the ample result from Theorem B of *Primitive intersections of algebraic cycles in arbitrary characteristic* and continuity of the projection this proves nonnegative sign on the primitive space even at the given boundary weights.

To see nonsingularity over the reals, suppose \(Pz=0\). If there are factors, take one \(L=L_a\), write \(P=L P'\), and use the **same** L for the additional primitive weight. This is permitted because \(c(L)\ge2r+1\). Vary the coefficient vector of the displayed factor inside its positive orthant in any direction, writing \(P_t=(L+tD)P'\). Its morphism in (1) does not change. Then \(L P_t z=0\) by commutativity. The signed square of z with \(P_t\) is a linear function of t, nonnegative on a neighborhood of zero and zero at zero, hence identically zero. By polarization z is orthogonal to the primitive space at all sufficiently small t, and also to \(L N^{r-1}\) by the displayed vanishing. Thus \(P_t z=0\) by numerical duality. It follows that the displayed factor can be replaced by any positive rational combination from the same list without changing this vanishing. Doing so successively for all factors contradicts the rational result unless z is zero. The empty product needs no such argument.

The nonnegative form on the primitive space is now nondegenerate by the orthogonal direct sum and nonsingularity of P, proving (3).


## 5. Real inverses on cohomology, including odd degrees

Suppose \(B_{\le j}(X)\) for a fixed very ample \(h\). These hypotheses give algebraic Kunneth projectors in degrees \(a\le j\) and \(2n-a\), as well as all projectors onto individual levels of the strings starting in degrees at most j. Indeed remove lower strings in ascending order and compress a given inverse at each step. It is supported from the remaining endpoint to its primitive bottom by degree bounds. If \(v_a\) denotes that compression, the individual projectors are \(h^t v_a h^{n-a-t}\). Subtract their sum for the next step. The case \(j=n\) needs no inverse in degree n.

At **rational** weights satisfying (1) the inverse in degree j is algebraic already. Compose P with the known inverse of \(h^{n-j}\), supported by the projectors, obtaining an endomorphism supported on a single degree. It is invertible there by Theorem 1. Its characteristic polynomial there is rational by the algebraic supertrace formula applied to all powers and Newton identities. Invert by the characteristic polynomial on that degree. The argument works in all required lower degrees as well.

We use finite-dimensional real spaces of numerical classes. For \(a+b\) even let
\[
       V_{a,b}\ \subseteq\ N^{(a+b)/2}(X^2)_{\mathbf R}
\]
be the image of the Kunneth projectors to degrees \(a,b\) in the two factors whenever those projectors are available. Their duals are the complementary projectors. Thus these spaces pair perfectly with \(V_{2n-a,2n-b}\) by numerical duality. Cycle representatives with the stated cohomological support can be obtained by applying the projectors. All actions on these spaces are numerical actions. A cohomological identity between algebraic correspondences implies the numerical identity.

We will show that, with \(P\) as in Theorem 3,
\[
        P_1(h^{n-j})_2 : V_{j,j}\ \longrightarrow\
                                      V_{2n-j,2n-j}                    \tag{4}
\]
is an isomorphism. This is a statement on a specific bidegree. Applying (3) directly on the entire square to a list of horizontal and vertical factors would impose excessive dimension bounds for the sublists on just one side.

Proceed by induction on j for Theorem 3. Degree n with empty product is immediate. For degree zero the inverse is given by the degree projector and the reciprocal of the positive mixed volume (Section 4). If \(\dim H^j=0\), take zero as inverse. Put \(M=L_a\) for any one factor of the nonempty list, or use any permitted M with \(c(M)\ge j\). On \(H^j\) the primitive projection for \((P,M)\) is
\[
                       e=1-M(P M^2)^{-1}P M ,                          \tag{5}
\]
where the correction is zero for \(j=1\). The inverse on degree \(j-2\) exists as a real algebraic correspondence by induction: the list \(P M^2\) satisfies (1) there by the same check as in Section 4. All maps in (5) are compressed by the Kunneth projectors. These primitive projections vary continuously **in the finite-dimensional numerical correspondence spaces** where the lower inverse is available. Indeed multiply by a fixed supported inverse at h to work inside the finite-dimensional numerical endomorphism algebra of the lower projector. Its group of units is open and inversion is continuous there. This avoids any topology on the coefficient tensor product. The same applies in approaching from ample perturbations since adding ample factors to the linear combinations cannot decrease any c.

### 5a. A nonnegative form with two separate primitive conditions

Take \(l\le j,\ l\equiv j\pmod 2\). In \(V_{j,l}\) take the primitive part for (5) in the first factor, and the ordinary h-primitive part in the second. On this subspace we have
\[
                 (-1)^{(j+l)/2}
                    \int_{X^2} P_1 (h^{n-l})_2 z^2\ge0 .               \tag{6}
\]
First take rational ample factors and extra M, and rational tests. By the rational inverse argument we can apply the two rational algebraic primitive projectors to cycle lifts and obtain the demanded primitivity **in cohomology**. Cut the two copies of X separately by high multiples of the factors of P and of the \(n-l\) copies of h, respectively. These smooth sections have dimensions j and l. Each primitive condition descends to the corresponding middle condition by dual weak Lefschetz. For instance in the first factor Gysin on degree \(j+2\) is injective, and after multiplying by \(M|_{\rm section}\) the Gysin of the restriction is a nonzero scalar times \(P M\) on that factor. Degree above the top is zero. Thus the restriction of z to the product is primitive for the sum of the two extra polarizations. Apply Theorem A of *Primitive intersections of algebraic cycles in arbitrary characteristic*. This gives (6), since the intersection only gained a positive multiple. A zero-dimensional cut can be taken as its finite set of components. By extension in rational bases this holds for real numerical tests at rational ample weights.

Approximate the given real weights and M by rational ample weights, adding small ample terms if necessary. Apply the varying primitive projections to a fixed numerical test and use the continuity just proved. This establishes (6). In particular no full rational structure on the primitive part of etale cohomology has been assumed.

### 5b. Moving one factor at a time

Suppose \(z\in V_{j,l}\) is primitive on the second side and \(P_1z=0\) numerically. As in Section 4, take \(M=L_a\) and vary only that one factor in P through the given coefficient list. For every sufficiently small t we have
\[
                         (P_t M)_1 z=0.
\]
Thus z is primitive on the first side for the varying data by (5). Its square in (6) is linear, nonnegative and zero at zero, so is zero for all sufficiently small t. By polarization it pairs to zero against every doubly primitive element for those data. Its pairing against the \(M\)-multiple summand on the first side is zero by the displayed equation. The pairing against the h-multiple summand on the second side also vanishes by primitivity there. The two primitive decompositions, applied as algebraic projections on \(V_{j,l}\), exhaust the space. Numerical duality thus gives \((P_t)_1(h^{n-l})_2 z=0\). The fixed factor \(h^{n-l}\) is invertible on the indicated second degrees by \(B_{\le j}\). Hence \((P_t)_1 z=0\).

As the dependence on the varying factor is linear, the kernel persists under any replacement of that factor by a positive rational combination from its list. Repeat for all factors. At rational combinations the algebraic inverse already proved forces z to vanish. For (4) first remove \(h^{n-j}\) in the second factor, then decompose the second degree j into its h-string levels and strip the powers of h there by the algebraic string inverses. The primitive projections on the two factors commute by exterior product. A supported inverse for a rational choice of P acts in the first slot of each such bidegree, preserving the second. The preceding argument applies to each resulting \(V_{j,l}\). This proves injectivity of (4), hence bijectivity by duality.

### 5c. Removing a numerical error in one degree

Put \(Q=h^{n-j}\pi_j\), the fixed upper arrow supported in degree j. In correspondence notation (4) sends u to \(Q u P\), since all cup operations have even degree. Solve \(Q u P=Q\) numerically by (4) and choose a real algebraic lift of u with the indicated cohomological support. Multiplying by the fixed inverse gives \(uP=\pi_j\) numerically, with P now compressed to its indicated source and target. The cohomological error \(E=\pi_j-uP\) is supported in the single degree j. Every positive power is numerically zero. Indeed \(\operatorname{str}(E^a)=(-1)^j\operatorname{Tr}(E^a|H^j)\) by the single-degree support, so every ordinary positive power trace on that degree vanishes. Newton identities and Cayley–Hamilton over the commutative rational algebra \(\mathbf Q_\ell\otimes_{\mathbf Q}\mathbf R\) give \(E^{b_j}=0\), where \(b_j=\dim H^j(X)\).

The algebraic operator \(\sum_{a=0}^{b_j-1} E^a u\) is now a left inverse there, hence an inverse since the free modules have equal finite ranks (use determinants). This proves Theorem 3. No implication from numerical to homological equivalence of arbitrary cycles is being used.

## 6. References and scope

For a single semismall morphism compare de Cataldo–Migliorini, *The hard Lefschetz theorem and the topology of semismall maps*. Over the complex numbers Hu–Shang–Xiao prove the mixed theorem and Hodge–Riemann property in bidegrees by a geometric induction. For more general real nef classes over the complex numbers compare also Li–Zheng, arXiv:2610.37650, Propositions 3.19–3.20 and Corollary 4.6. Here the affine covering, then nondegeneracy on the invariant part of a universal family, give a short all-characteristic proof of the mixed cohomological isomorphism for rational weights. The real assertions use dimensions in the required range on X alone for numerical classes, and algebraic inverses only through the requested degree on X for the cohomological result. The latter proof uses the unconditional nonnegative sign on primitive rational algebraic classes, not the comparison of numerical and homological equivalence.
