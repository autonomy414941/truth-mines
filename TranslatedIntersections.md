# Translated intersections, coniveau and the two middle ranks in a product of projective spaces

Paper proof. Work over an algebraically closed field of arbitrary characteristic, with rational etale cohomology at any invertible prime. Tate twists are omitted when working geometrically. The principal input is the decomposition theorem with relative hard Lefschetz, including duality on a smooth total space. A geometric generic translated intersection in positive characteristic need **not** be assumed smooth.

## 1. Results

Let
\[
      i:W^n\hookrightarrow P=\prod_{\nu=1}^b\mathbf P^{a_\nu},
          \qquad N=\dim P,\qquad s=2n-N
\]
be a smooth integral closed subvariety, with all \(a_\nu>0\). For a nonempty set of factors J let \(P_J\) be their product of dimension \(N_J\) and put
\[
              c_J={\rm codim}_{W^2}(W\times_{P_J} W).
\]
**Theorem A.** Fix an integer \(k\ge1\). Suppose
\[
                   2 c_J\ \ge\ N_J+k\qquad\text{for every }J.            \tag{1}
\]
Then for each \(1\le j\le k\) all of \(H^j(W)\) has geometric coniveau at least one, that is, every class vanishes on a dense open of W. In particular \(H^1(W)=0\), and if \(k\ge2\), **all of \(H^2(W)\) is algebraic**. In that case the second Lefschetz inverse exists, and the complementary algebraic dimensions agree in degrees one and \(n-1\). No assumption on the Tate conjecture, lifting, or separability of projections is needed.

**Theorem B.** In particular if \(W^4\subset\mathbf P^3\times\mathbf P^3\) is smooth integral and both projections are dominant, then
\[
               H^2(W)=\mathbf Q_\ell x\oplus\mathbf Q_\ell y,            \tag{2}
\]
where x,y are the two hyperplanes. With
\[
               \alpha=\int x^3y,\quad \beta=\int x^2y^2,\quad
                                      \gamma=\int xy^3
\]
one has **\(\beta^2\ge2\alpha\gamma\)**. This last consequence uses the independent nonnegative primitive sign theorem of *general-numerical-sign-w-4c91.md*. It excludes the entire interval \([16/9,2)\) for the ratio \(\beta^2/(\alpha\gamma)\), without a divisorial Tate input or a classification of the fibers of either projection. Moreover the full strict numerical Hodge standard conjecture on W follows by that paper's Theorem B, since its dimension condition is automatic by (2). Neither (2) nor a strict numerical assertion identifies a numerically trivial middle class with zero in cohomology.

Theorem A and (2) use **no** positivity conjecture or new sign theorem. We first compare the two projections of a translated intersection on cohomology. To descend that comparison to W we have to control the lower-degree local systems. The proof uses a second, two-point incidence in which **all** pairs with a coincident projected coordinate are allowed in the proper closure, but are excluded on the smooth bundle chart.

## 2. One translated intersection

Put \(G=\prod_\nu{\rm PGL}_{a_\nu+1}\), a dense open of \(B=\prod_\nu\mathbf P({\rm End}(V_\nu))\), where \(\mathbf P(V_\nu)\) parametrizes lines. On \(W^2\times B\) consider
\[
        \overline I=\{(w,w',g):g_\nu w_\nu\subset w'_\nu\text{ for all }\nu\}.
\]
The containment permits zero images of lines. Over \(W^2\) this is a product of projective bundles: each containment imposes \(a_\nu\) independent linear conditions on a matrix. In particular the total space is smooth projective and integral. Its open I over G parametrizes actual translates \(gw=w'\). The full index set in (1) gives \(s\ge k\). We verify dominance next.

For dominance one can use Debarre's connectedness theorem for products. Here are details also giving geometric irreducibility. Let \(d_J=\dim {\rm pr}_J(W)\). Since the general fiber dimension of this projection is \(n-d_J\), one has \(c_J\le d_J\). Thus \(2d_J>N_J\) by (1). Debarre, *Théorèmes de connexité pour les produits d'espaces projectifs et les grassmanniennes*, arXiv:alg-geom/9503020, Theorem 2.2(2)(a), applied to W twice, gives nonempty irreducible general intersection with a translate. In particular the geometric generic fiber S of \(I\to G\) has dimension s and is connected. The nonempty part alone also follows by the dimension hypotheses and the diagonal theorem there. Alternatively, once there is dominance the two-point argument below in degree zero proves connectedness.

Denote the projections \(S\to W\) by \(r_1,r_2\). For a very ample hyperplane sum h on P, use \(H=r_1^*i^*h=r_2^*i^*h\), relatively ample over G since the first projection identifies the incidence with a closed subscheme of \(W\times G\). Write \(\pi\) for geometric monodromy over a sufficiently small smooth dense open of G. We recall the precise consequences of the decomposition theorem that we use.

* All cohomology sheaves are lisse after shrinking. On S, cup products with integration in degree \(2s\) give perfect pairings, and H satisfies hard Lefschetz. Indeed duality for the proper direct image of the shifted constant complex on the **smooth total space** identifies opposite lisse cohomology sheaves over this open. Its pairing is cup product followed by trace, by the construction of Verdier duality for proper pushforward. On the open the perverse cohomology sheaves are the ordinary cohomology sheaves, reindexed and shifted by the base dimension, so relative hard Lefschetz gives ordinary hard Lefschetz there. The trace normalization can equivalently be fixed by the fundamental cycle of the flat expected-dimensional intersection, with multiplicities. Since \(H^{2s}(S)\) has rank one by duality and connectedness, and the top ample degree is nonzero, these conventions differ at most by a common nonzero scalar. These arguments apply even over an imperfect parameter field.
* The geometric local systems are semisimple by decomposition. The map from \(H^j(\overline I)\) onto the monodromy invariants of \(H^j(S)\) is surjective. Indeed on the open the degree-j local system splits off as a shifted summand, and the constant summand of that local system extends as the shifted constant complex on the smooth base B in the decomposition over B. Equivalently use the global invariant cycle theorem. The bundle hyperplanes restrict to zero on the generic fiber, so
\[
               H^j(S)^\pi={\rm im}\big(H^j(W^2)\to H^j(S)\big).         \tag{3}
\]
The same reasoning for a possibly singular projective total space gives invariant lifts from its intersection cohomology for the corresponding complex on the open.
* In particular the perfect form \(\int_S H^{s-j}(-)(-)\) for \(j\le s\) stays nondegenerate on invariants. This follows by semisimplicity and invariance, with the appropriate twist understood.

Here and below the decomposition and relative hard Lefschetz inputs are those of Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Sections 5–6. We use the geometric statements for complexes of geometric origin. Over an arbitrary algebraically closed field one may equivalently spread the varieties, stratifications and maps to a finitely generated base and use the geometric decomposition theorem there. Section 5 uses no comparison of orders on coefficient fields.

## 3. Equality of the two restrictions

For every \(0\le j\le s\) we claim
\[
                        r_1^*v=r_2^*v\quad (v\in H^j(W)).                \tag{4}
\]
This assertion alone does not say that the map is injective.

Induct on j, starting with constants. For any \(w\in H^j(W)\), inserting \(H^{s-j}\), the four pairings of \(r_a^*v\) with \(r_b^*w\) are the same. Indeed for different projections one gets
\[
           \int_P h^{s-j} (i_*v)(i_*w)
             =\int_W (i^*h)^{s-j}\,v w\, c_{N-n}(N_{W/P}),              \tag{5}
\]
by the graph of g, the trivial action of g on ambient cohomology and self-intersection. For the same projection one gets the right side directly since the intersection class on W is the pullback of the class of W in P. In both computations the generic intersection has the expected dimension and the product uses its fundamental cycle, including possible inseparable multiplicities. More explicitly the inverse image of the graph is cut by N equations of codimension N on smooth \(W^2\), so the refined pullback is its scheme cycle. Signs in (5) use the ordered product v then w throughout, so do not require even j.

By (3) any other invariant test in this degree is a sum of products \(r_1^*v_1\,r_2^*v_2\) with both degrees less than j. By the induction hypothesis the second projection in such a product can be replaced by the first. Thus the difference in (4) is invariant and orthogonal to all invariants. Nondegeneracy on that space proves (4).

## 4. The two-point computation

For \(0\le q<k\), all of \(H^q(S)\) is constant under geometric monodromy and is the image of \(H^q(W^2)\). We prove this assertion including the range in which q is odd.

Let O be the open in \(W^4\), with four points \((w,w',v,v')\), on which \(w_\nu\ne v_\nu\) and \(w'_\nu\ne v'_\nu\) for every \(\nu\). Its complement has codimension at least k. Indeed \(c_{\{\nu\}}\le a_\nu\), hence \(a_\nu\ge k\) and \(2c_{\{\nu\}}\ge a_\nu+k\ge2k\).

Over O impose both sets of incidence equations
\[
                  g_\nu w_\nu\subset w'_\nu,\qquad
                  g_\nu v_\nu\subset v'_\nu
\]
with matrices in B. Their \(2a_\nu\) conditions are independent because the two input lines are distinct. The resulting open total space J is a product of projective bundles over O, with hyperplanes from B. Let \(\overline J\) be its reduced closure in \(W^4\times B\), projective over B. We require only that J is smooth, and make no regularity assumption on its closure.

Let \(S^2_\circ\subset S^2\) be the open with the indicated distinct projections. Its complement has dimension at most \(2s-k\). To see this, stratify the incidence over G by the nonempty subset A of coordinates where the two input lines coincide. Then precisely the same coordinates coincide on the output side. The two pairs of points range in dimension at most \(4n-2c_A\). The transformations carrying the two inputs to the two outputs have codimension \(2N-N_A\) in G by transitivity on ordered distinct pairs or on a single point in each factor. Thus the total dimension of that stratum is at most
\[
                   \dim G+2s-(2c_A-N_A)\le \dim G+2s-k .
\]
Taking the geometric generic fiber proves the bound.

Restriction from \(H^{2q}(S^2)\) to \(H^{2q}(S^2_\circ)\) is injective. Indeed a class lost on the open has cap product with the fundamental cycle supported in that complement. Borel–Moore homology in degree \(4s-2q\) there is zero since \(4s-2q>2(2s-k)\). Its product with the fundamental cycle thus vanishes, which forces the class itself to vanish by the perfect pairing on \(S^2\) from Section 2 and Kunneth. This argument avoids an absolute purity assertion on a potentially singular geometric fiber.

Every invariant class in \(H^{2q}(S^2)\), on restriction to this open, comes from \(H^{2q}(W^4)\). To justify this carefully, first pull back from \(S^2\) to the geometric generic fiber of \(\overline J\). It maps there since the incidence equations hold on the closure. Use the natural morphism from the constant complex to the intersection complex on \(\overline J\), normalized here to have the constant sheaf in degree zero on the smooth locus. One can construct the morphism by the successive open direct images and truncations defining the middle extension. On J it is the identity. These maps on the generic fiber are equivariant for monodromy after shrinking the base. The resulting invariant class for the generic direct image of the intersection complex lifts to \(IH^{2q}(\overline J)\) by the decomposition theorem, as in Section 2. Restrict that lift to J. There it is an ordinary class, hence a sum of classes from O times parameter hyperplanes by the projective bundle formula. The latter hyperplanes vanish on the generic fiber. Moreover \(H^{2q}(W^4)\to H^{2q}(O)\) is an isomorphism by purity on the smooth \(W^4\), since the omitted codimension is at least k and \(2q\le2k-2\). This proves the assertion on the open. By the preceding injectivity the original invariant is the restriction from \(W^4\) on the whole of \(S^2\).

Apply this result to the inverse tensor of the pairing \(\int_S H^{s-q}(-)(-)\), an invariant in \(H^q(S)\otimes H^q(S)\) up to twist. The component of this bidegree of a restriction from \(W^4=W^2\times W^2\) lies in the tensor square of the image of \(H^q(W^2)\). A nondegenerate inverse tensor cannot lie in a tensor square of a proper subspace. Thus that image is the whole of \(H^q(S)\), proving the claim.

For q zero the argument can alternatively be made without knowing geometric connectedness: duality between degree zero and the top together with hard Lefschetz gives a perfect form on degree zero, or one may use the sum of the equal-component tensors of the connected components. Restriction to the indicated open is injective in degree zero since it meets every top-dimensional component. The image of \(H^0(W^4)\) has rank one. In our use, connectedness was already ensured by Debarre's theorem.

## 5. Returning to W

There is a short way to descend (4) to a statement on a dense open, using the same decomposition theorem on \(\overline I\to B\). This also avoids any choice of a model for eigenvalue comparisons.

Choose a dense smooth open \(U\subset G\) over which the ordinary direct images are lisse and which avoids all proper supports in the decomposition. Fix a splitting of the direct image in the decomposition theorem. For \(1\le j\le k\), every class of \(H^j(\overline I)\) vanishing on S vanishes on \(I_U\). Indeed the proper supports contribute nothing there. The summands of full support are the intermediate extensions of the lisse sheaves \(R^q\) on U in the corresponding shifts. For \(q>j\) they contribute nothing in degree j over U. For \(q=j\) their degree-j contributions on U are global sections of a lisse sheaf, detected at the geometric generic point. For \(q<j\) the sheaves are constant by Section 4. Their intermediate extensions on the smooth base B are constant in the same shifts. Their restriction in degree j therefore factors through
\[
                             H^{j-q}(B)\longrightarrow H^{j-q}(U).
\]
This map is zero for \(j-q>0\). All positive-degree classes on B are generated by the parameter hyperplanes, and a positive multiple of each such hyperplane is a determinant divisor disjoint from G. The argument uses a splitting for the restriction map, with no need that it be canonical.

For \(v\in H^j(W)\), pull \({\rm pr}_1^*v-{\rm pr}_2^*v\) back to \(\overline I\) from \(W^2\). By (4) and the preceding paragraph it vanishes over U. The open \(I_U\) is dense in a projective bundle product over \(W^2\). Its fiber at the generic point of \(W^2\) is a nonempty open in a product of projective spaces over an infinite field, so it has a rational point over that field. Spreading this point gives a section over a dense open of \(W^2\). Pulling back by the section, the difference vanishes on that open. Restrict further to a slice \(W\times\{w_0\}\) meeting the open. Since \(j>0\), v itself vanishes on a dense open of W.

On a smooth variety a degree-one class supported on a proper closed subset is zero. Degree-two classes with such support are spanned by divisor classes. Both statements follow by removing codimension at least two and applying purity along the remaining smooth divisors. This proves Theorem A. The divisor index theorem and Poincare duality give the additional assertions: take the inverse intersection matrix of a divisor basis for \(L^{n-2}\) to obtain the degree-two inverse correspondence when \(n\ge2\). There is no use of an algebraic projection onto an unknown transcendental summand.

## 6. The fourfold in two projective three-spaces

Use \(P=\mathbf P^3\times\mathbf P^3\) and the notation of Theorem B, with x,y also denoting the ambient hyperplanes. Dominance gives \(\alpha,\gamma>0\), and \(\beta^2\ge\alpha\gamma\) by the mixed divisor index inequality for nef classes. The class of W is
\[
                         [W]=\gamma x^2+\beta xy+\alpha y^2 .
\]
A fiber of the first projection cannot be the whole second projective space. Otherwise that smooth three-space F is a closed subvariety in smooth W. Its normal bundle in P is trivial of rank three, so \(N_{W/P}|_F\) is a rank-two quotient of this trivial bundle by a line bundle \(\mathcal O_F(a)\). Its total Chern class is \((1+a y)^{-1}\). The zero third Chern class forces \(a=0\), contradicting the second Chern class \(\alpha y^2\) by self-intersection. This also excludes a fiber whose support is the entire three-space since a closed subscheme of that reduced space with full support is the whole space.

Consequently the general fiber has dimension one, and the fibers of dimension two occur over a locus of dimension at most one. Indeed their inverse image is a proper subset of integral W. The pair locus over the first factor therefore has dimension at most \(\max(3+2,1+4)=5\), and the same holds for the other factor. For both factors the pair locus is the diagonal. Thus (1) holds with \(k=2\) and \(H^2(W)\) is algebraic.

### A short numerical rank calculation

We give the argument for Picard number two, factoring the middle minors to handle equality without dividing by a potentially zero determinant. Compare Arrondo–Caravantes, *On the Picard group of low-codimension subvarieties*, arXiv:math/0511267, Theorem 3.1 and Remark 3.6. Here all the surface index inequalities can simply be taken as limits in intersection matrices from ample rational weights. There is no smoothness issue for a possibly inseparable surface section.

Let D be a real numerical divisor. Subtract suitable multiples of y and x so that
\[
                 \int D x^3=\int D y^3=0 .
\]
These two normalizations are independent by the positive extremes. Put \(a=\int D x^2y,\ b=\int D xy^2\) and
\[
                 A=\int D^2x^2,\quad B'=\int D^2xy,\quad C=\int D^2y^2 .
\]
Every divisor form weighted by \(x^2,xy,y^2\) has at most one positive direction by the index theorem and approximation. For the first and last, x and y respectively are isotropic and nonradical. Hence \(A,C\le0\). On the other hand self-intersection on P gives
\[
                 2ab=\int_P (i_*D)^2=\gamma A+\beta B'+\alpha C.        \tag{6}
\]
The first equality follows directly in the four-dimensional cubic monomial basis.

If \(\beta^2>\alpha\gamma\), the \(xy\)-weighted index form on x,y has matrix \(\bigl(\begin{smallmatrix}\alpha&\beta\\\beta&\gamma\end{smallmatrix}\bigr)\) of signature \((1,1)\). Projecting D onto these two classes gives
\[
        B'\le\frac{2\beta ab-\gamma a^2-\alpha b^2}{\beta^2-\alpha\gamma}.
\]
Combining with (6) gives \(\beta(\gamma a^2+\alpha b^2)\le2\alpha\gamma ab\), forcing \(a=b=0\). At \(\beta^2=\alpha\gamma\), the vector \(y-(\beta/\alpha)x\) is isotropic and orthogonal to the positive x for the middle form, hence is radical. Thus \(b=(\beta/\alpha)a\), while \(B'\le a^2/\alpha\). By (6), \(2ab\le\beta B'\le ab\), again forcing both zero. Then all three squares are nonpositive and their positive combination vanishes. Thus \(D^2(x+y)^2=0\) and \(D(x+y)^3=0\). The ample divisor index theorem gives \(D=0\). This proves the rank statement and hence (2).

### The sign and the wall

Let \(M=x+y\), and on the formal three-dimensional space with ordered generators \(x^2,xy,y^2\) put
\[
  Q=\begin{pmatrix}0&\alpha&\beta\\\alpha&\beta&\gamma\\\beta&\gamma&0\end{pmatrix},
  \qquad T=\begin{pmatrix}1&0\\1&1\\0&1\end{pmatrix}.
\]
The restriction \(T^t Q T\) has negative determinant by the divisor index theorem. Take the cross product z of the columns of QT. The corresponding rational cycle satisfies \(M\,{\rm cl}(z)=0\): it pairs to zero against both x and y, which span the full complementary group by (2). The nonnegative primitive sign therefore gives
\[
        0\le z^t Qz=\det(Q)\det(T^t Q T)
                     =\beta(2\alpha\gamma-\beta^2)\det(T^t Q T).
\]
This proves the asserted bound. The cofactor identity works also for singular Q and does not assume that the three formal generators are independent in cohomology. At equality the primitive equality theorem of *primitive-equality-w-4c91.md* gives numerical vanishing of this z. It does not by itself give cohomological vanishing. The full strict numerical sign on W follows as stated in Theorem B.

## 7. Position of the result

Debarre's diagonal theorem supplies irreducibility of a general translate intersection. The new argument uses its **two-point** incidence, duality and lower direct images to control coniveau in the original W. The conclusion on \(H^2\) is an assertion on the whole etale space, in particular in positive characteristic. The numerical Picard theorem alone does not supply it. For comparison see also Bădescu–Repetto, *A Barth–Lefschetz theorem for submanifolds of a product of projective spaces*, arXiv:math/0701376, on complex submanifolds. The hypotheses of Theorem A are stated entirely in terms of the dimensions of projection pair loci, including exceptional fibers. For larger k the coniveau conclusion alone does not identify all even classes with algebraic classes.
