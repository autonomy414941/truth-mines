# Primitive intersections of algebraic cycles in arbitrary characteristic

*Research manuscript. Arguments are given on paper. The status of the two theorems is that of proposed proofs.*

## Abstract

We prove that the Hodge standard form on rational algebraic cycles primitive in geometric etale cohomology is nonnegative, with equality precisely for numerically trivial cycles. The result holds for mixed rational ample polarizations. For the strict numerical Hodge standard conjecture in codimension r we give a sufficient condition on the given variety alone. We need equality of the dimensions of the complementary spans of cycle classes only in codimensions strictly below r. Under this condition we obtain mixed hard Lefschetz and strict primitive signs on numerical cycles for arbitrary real ample polarizations. In particular either standard conjecture B or D on a variety implies the numerical Hodge standard conjecture on that variety. Under D this gives the strict homological sign as well.

The proof uses ordinary hard Lefschetz on blowups to bound a scalar inverse intersection. A cyclic permanent and an elliptic curve construction convert the resulting real nondegeneracy into a simultaneous spectral condition. A determinant minor in an exterior power then recovers a reflection on the middle degree. An extra projective line separates its primitive part. A finite splitting construction permits the argument to start inside a very small algebra of cycles.

## 1. Statements

Let X be a smooth connected projective variety of dimension n over an algebraically closed field of arbitrary characteristic. Use geometric rational etale cohomology at an invertible prime \(\ell\). We omit Tate twists. The grading on even cohomology is by **codimension** unless a cohomological degree is specified. Write
\[
   C_\ell^j(X)=\operatorname{span}_{\mathbf Q_\ell}
                       \operatorname{cl}(\mathrm{CH}^j(X)_{\mathbf Q}),
   \qquad N^j(X)=\mathrm{CH}^j(X)_{\mathbf Q}/\equiv_{\rm num}.
\]
Use the classical finite-dimensionality of \(N^j\) and its perfect intersection pairing with \(N^{n-j}\). These facts also follow directly by taking nonsingular rational intersection submatrices, whose ranks are bounded by Betti numbers. Integration denotes degree in top codimension.

Fix \(0\le 2r\le n\), write \(P=L_1\cdots L_{n-2r}\) for a product of ample divisor classes and let M be one more ample class. An empty product is 1.

**Theorem A.** For rational ample classes and a rational algebraic cycle z of codimension r,
\[
    P M\operatorname{cl}(z)=0\quad\Longrightarrow\quad
         (-1)^r\int_X P z^2\ge0,
    \qquad\text{with equality exactly when }z\equiv_{\rm num}0.        \tag{A}
\]
Primitivity in this assertion is cohomological. Its radical on rational primitive algebraic classes is exactly the kernel of numerical passage on those classes.

**Theorem B.** Suppose, on X alone, that
\[
              \dim C_\ell^j(X)=\dim C_\ell^{n-j}(X)
                                     \qquad(0\le j<r).                  \tag{E}
\]
For arbitrary real ample classes,
\[
 \begin{split}
    P:N^r(X)_{\mathbf R}&\xrightarrow{\sim}N^{n-r}(X)_{\mathbf R},\\
            (-1)^r\int_X Pz^2&>0
       \qquad (0\ne z\in N^r(X)_{\mathbf R},\ PMz=0).
 \end{split}                                                            \tag{B}
\]
The equality in codimension r is **not** required. No comparison on any power, section or cover of X is assumed.

Here are some consequences.
* Algebraic Lefschetz inverses on X in the even degrees \(2j\) for \(j<r\) imply (E) by ordinary hard Lefschetz. In particular standard conjecture B on X implies the numerical Hodge standard conjecture on X. This applies to every abelian variety by the classical Lefschetz theorem for abelian varieties. For ordinary rational polarizations on abelian varieties, see also the stronger comparison with homological equivalence in Section 10 below. The point here is the implication on a single arbitrary X and the mixed real statement.
* Agreement of numerical and homological equivalence on X for cycles of **dimensions** \(j<r\) also suffices. Indeed it identifies the rational upper cycle space modulo homology with \(N^{n-j}\). Its basis stays independent over \(\mathbf Q_\ell\) by the nonsingular intersection matrix with a complementary numerical basis. The lower span has dimension at least the same numerical rank and at most the upper dimension by hard Lefschetz. Thus D on X implies (B) in all degrees, and then also the strict sign modulo homology. In particular one-cycle comparison on a single X suffices for (B) in codimension two on X.
* Under the Betti-number assumption in Ito, *Weight-monodromy conjecture for p-adically uniformized varieties*, Assumption 2.1, the complementary spans are the full even cohomology in the indicated degrees by the rank bound. The single-polarization statements give Ito's Conjectures 2.4 and 2.6. For a different type of implication compare Milne, *Grothendieck's standard conjecture of Lefschetz type over finite fields*, Theorems 2 and 3, with hypotheses over a field on collections of varieties.

All order comparisons in the argument are on rational numbers or finite-dimensional real vector spaces. In particular we never choose a real form of geometric etale cohomology. No theorem concerning Tate classes is needed.

### Plan of proof

Sections 2 and 3 prove a real isomorphism in just the two degrees adjacent to the middle on an odd-dimensional variety, for suitable paired quotients of algebras of cycles. We can always use products of rational ample factors. In Section 4 a permanent test requires only **one** additional real factor, after all other factors have been cut geometrically. Sections 5 and 6 turn this test into the primitive sign on products with divisors. Section 7 passes to all classes in paired algebras by finite splitting. Section 8 starts from a small algebra generated by one polarization and one hypothetical negative primitive class, then deals with equality. Section 9 gives the numerical and mixed assertions.

## 2. An upper bound on a scalar inverse

In this section use ordinary cohomological degrees. We first prove a local upper bound for a signed inverse intersection on **every smooth connected projective odd-dimensional variety**. Its rationality will only be needed at the points where we evaluate the bound.

### 2.1. The exceptional equations

Let V have dimension \(2m+1\), \(m\ge1\). Use the notation \(L^{-1}\) for the inverse of cup product \(H^{2m}(V)\to H^{2m+2}(V)\) when L is rational ample on V. Tate twists are implicit. Set \(\epsilon=(-1)^m\). We will bound the signed inverse values
\[
 b_L(z)=\epsilon\int_V z L^{-1}z
\]
when these are rational. For \(z\) of degree \(2m+2\) the integral denotes pairing with the degree \(2m\) inverse image.

Blow up a smooth connected center \(i:Z\to V\) of dimension m. Write \(\pi\) for the blowup, \(j:E\to\widetilde V\) for the exceptional inclusion, \(p:E\to Z\) for the bundle of lines in the normal bundle N, and \(\xi=c_1(\mathcal O_E(1))\). Put \(z=[Z]\), \(l=i^*L\), and
\[
 L_a=\pi^*L-aE,\qquad
 P_Z(L,a)=\int_Z\sum_{k=0}^{m}(-a)^k c_k(N)l^{m-k}.
\]
Near any fixed real ample L this polynomial is positive for sufficiently small positive a. Write a degree \(2m\) class as
\[
 v=\pi^*x+\sum_{j'=1}^{m} j_*(\xi^{j'-1}p^*y_{j'}),\qquad
 y_i\in H^{2m-2i}(Z).
\]
The base component of \(L_a v\) is \(Lx+a z y_m\). Its exceptional components in increasing order are
\[
 l y_1-a i^*x-a c_m(N)y_m,\qquad
 l y_i+a y_{i-1}-a c_{m+1-i}(N)y_m\quad (2\le i\le m).
\]
Indeed \(j^*E=-\xi\) and \(\pi^*z=j_*(\sum_{k=0}^m\xi^{m-k}p^*c_k(N))\) by excess intersection. In particular \(y_m\) is a scalar. Setting the exceptional outputs to zero, the equations from the last down to the second give
\(y_1=\sum_{k=0}^{m-1}(-l/a)^{m-1-k}c_k(N)y_m\).
The first equation then gives
\[
 y_m=-\epsilon a^m\frac{\int_V zx}{P_Z(L,a)}.
\]
Thus the residual base operator after elimination is
\[
 L-\epsilon\,\frac{a^{m+1}}{P_Z(L,a)}\,z\otimes z,\qquad
 (z\otimes z)x=z\int_V zx .                                      \tag{1}
\]
The exceptional block is invertible for \(a\ne0,\ P_Z\ne0\). The same recursion solves any prescribed exceptional outputs, using only cup products, division by scalars and integration in top degree. In particular for algebraic inputs the elimination uses rational algebraic operations. Disjoint centers contribute additively. For a smooth connected fiber of a morphism smooth near that fiber the normal bundle is trivial, so \(P_Z=\int_Z l^m\) is independent of a.

A check of the signs is the linear center \(\mathbf P^m\subset\mathbf P^{2m+1}\) with L the hyperplane. Here \(P_Z=(1-a)^{m+1}-(-a)^{m+1}\) since \(N=\mathcal O(1)^{m+1}\). The residual scalar in (1) is \((1-a)^{m+1}/P_Z\), giving \((1-a)^2/(1-2a)\) for a line in three-space. This is also obtained directly from the relation \((\pi^*L-E)^{m+1}=0\). The elimination uses the region where \(P_Z\) is positive. No inference from a singular exceptional block alone to failure of hard Lefschetz is intended.

One other case will be useful. If instead the center has dimension \(m-1\), there is no coupling with the base at all, since \(H^{2m}(Z)=0\) and \(y_{m+1}=0\). The target exceptional indices are 2 through \(m+1\), the source indices 1 through m, and the equations are \(l y_i+a y_{i-1}\) with \(y_{m+1}=0\). They are invertible by back substitution for every nonzero a. This holds also for disconnected centers.

### 2.2. The bound for a power

Fix any smooth projective V as above, a very ample divisor H and a compact neighborhood of a real ample class, small enough to lie in the ample cone. For **all rational ample L there for which the number is rational**, the numbers \(b_L(H^{m+1})\) are bounded above. No conjecture is assumed here.

Take \(m+2\) general sections of H. There are enough since \(h^0(V,H)\ge2m+2\). Their common zero set C is smooth of dimension \(m-1\), possibly a set of points for \(m=1\), and blowing it up gives a morphism \(f:V'\to\mathbf P^{m+1}\). A general fiber is the strict transform of the intersection of \(m+1\) general members of the subsystem. It is smooth and connected of dimension m and maps isomorphically to that intersection since C is Cartier on it. For these assertions one can first choose \(m+1\) general hyperplanes with smooth connected intersection by Bertini, then a last transverse one. The fiber over the corresponding coordinate point is the stated intersection by the graph equations for a regular sequence, including along the exceptional divisor. Since the source and target are smooth and the fiber has the expected dimension at each of its points, miracle flatness gives flatness there. The smooth fiber criterion and properness give smoothness over an open neighborhood. Semicontinuity of the dimension of global functions gives geometric connectedness after shrinking. All those fibers have the same class
\[
 z'=(\pi^*H-E_C)^{m+1},\qquad \pi_*z'=H^{m+1}.
\]
Choose a fixed sufficiently small rational \(a>0\) so that \(L'=\pi^*L-aE_C\) remains ample throughout the neighborhood. For clarity, at each point of the compact set choose a positive coefficient giving ampleness by relative ampleness of the negative exceptional divisor. It works on a neighborhood, as does every smaller positive coefficient by convexity with the nef pullback. Use a finite subcover. By the dimension \(m-1\) calculation,
\[
 b_{L'}(z')=b_L(H^{m+1})+g(L),
\]
where g is a bounded rational-coefficient polynomial in L for this fixed a. In fact the base and exceptional summands pair orthogonally, and the exceptional inverse uses only powers of \(1/a\) and products with the restriction of L.

Suppose the left side takes arbitrarily large positive rational values. Fix \(g_{m+1}\) distinct smooth fibers, where \(g_{m+1}\) is a fixed Waring bound from Hilbert's theorem for exponent \(m+1\). Put \(P=\int_{V'} z'(L')^m>0\). Write
\[
 \frac{P}{b_{L'}(z')}=\sum_i t_i^{m+1}
\]
with at most \(g_{m+1}\) positive rational summands. Indeed for a positive rational \(u/v\) apply Waring to \(uv^m\) and divide the bases by v, omitting zeros. In particular \(\max_i t_i\le(P/b_{L'}(z'))^{1/(m+1)}\), so all can be forced arbitrarily small simultaneously since P is bounded. Blow up just those fibers used in this sum. The class obtained by subtracting \(t_i\) times the corresponding exceptional divisors from the pullback of \(L'\) is ample. To justify independent small coefficients, choose a uniform small common coefficient for each subset of the finitely many centers, using relative ampleness and a finite subcover of the compact set as above. Take the minimum over all \(2^{g_{m+1}}-1\) nonempty subsets. Vertices of the resulting small box on a given blowup are nef pullbacks from partial blowups, and its all-positive top vertex is ample. Every point with strictly positive coordinates is a convex combination giving positive weight to that vertex.

By (1), taking \(x=(L')^{-1}z'\) gives residual output \(z'(1-b_{L'}(z')\sum_i t_i^{m+1}/P)=0\) exactly. Back substitution gives a nonzero kernel vector for cup product by a rational ample class on the final smooth projective blowup, contradicting hard Lefschetz. This proves the bound.

### 2.3. The bound for a center

Keep the notation of Section 2.1, with m-dimensional Z, \(b=b_L(z)\) and
\(w=a^{m+1}/P_Z(L,a)\). We will bound b above on the rational ample locus where this scalar is rational, without assuming the rationality of any other tests on V. Near any real ample point fix a small positive rational \(a_*\) so that \(0<a\le a_*\) gives ampleness, positive P and strict increase of w in a, uniformly for L in a compact neighborhood. The number \(w(L,a_*)\) is bounded below by a positive constant.

**Fix one rational L** there with b rational. Suppose \(b w(L,a_*)\ge1\). Then \(1-bw=0\) at some \(a_0\in(0,a_*]\). A rational crossing is impossible by hard Lefschetz and back substitution with the base vector \(L^{-1}z\). For an irrational crossing test powers
\[
 D^{m+1},\quad D=c\pi^*L-E,\qquad c\gg1.
\]
Take c sufficiently divisible to clear the denominator of L. The testing divisor is allowed to depend on this fixed L, since only a varies in the pole argument.

For \(u=D^{m+1}\), solve the exceptional outputs with zero base input to get e exceptional with \(u-L_a e=\pi^*u_0\). Then \(u_0=c^{m+1} L^{m+1}+\lambda z\), where \(\lambda\) has degree at most m in c and coefficients rational functions of a regular at \(a_0\). In fact \(\pi_*u=c^{m+1}L^{m+1}-z\) since the first surviving exceptional power is \(E^{m+1}\) with pushforward \((-1)^m z\). The exceptional part of u therefore has degree at most m in c, as does e. The only base contribution from the eliminated outputs is a multiple of z. The same calculation makes e rational algebraic at rational arguments. For rational \(0<a<a_0\), the signed inverse value on u is
\[
 \epsilon\int u e+\epsilon\int u_0 L^{-1}u_0+
 \frac{w}{1-wb}\left(\int zL^{-1}u_0\right)^2 .
\]
This is the symmetric rank-one inverse formula, using orthogonality of exceptional and base classes in complementary degrees. In the last term the sign from the signed pairing cancels the one from (1) since \(\epsilon^2=1\). The first two terms are bounded at the crossing. All the terms are rational at rational a because \(L^{-1}L^{m+1}=L^m\) and b is rational. The parenthesis has leading coefficient \(\int z L^m>0\) as a polynomial in c at the crossing. Fix c sufficiently large and divisible to make D ample integral and this value nonzero. Take a very ample positive multiple of D if necessary, multiplying the inverse value by the square of the corresponding power of that fixed integer. The last term now goes to positive infinity along rational \(a\uparrow a_0\), contradicting the power bound on the fixed blowup. Thus \(b<1/w(L,a_*)\), as claimed. Notice in particular why a very ample power on the original V need not be added to the list of rational tests here.

## 3. Paired algebras and a single real factor

### 3.1. The data

A paired algebra on X for this proof consists of the following data.
* A graded unital subalgebra \(C\subset C_\ell^*(X)\) with equal dimensions in complementary codimensions.
* A finite-dimensional graded rational algebra A with perfect pairing by multiplication and integration in dimension n, and a unital graded surjection \(q:C\to A\otimes\mathbf Q_\ell\) preserving integration. We require a rational basis of A to lift to classes of rational cycles in C.
* Available divisors forming a finite-dimensional rational subspace of \(N^1(X)_{\mathbf Q}\), the divisor classes modulo numerical equivalence, with cohomology in C and rational image in A, including at least one ample divisor. The divisor theorem identifies numerical and homological equivalence on these rational divisor classes. In particular relations among them give the same cohomology relations. We may add any other such divisor. Ampleness always refers to actual divisor classes on the variety, also for real combinations.

An example under (E) in **all** codimensions below the middle is \(C=C_\ell^*(X), A=N^*(X)\). The numerical map on the coefficient-field span is given by intersection with a complementary numerical basis. Relations between classes imply the same numerical relations, also after scalar extension. Products and integration are respected by the projection formula for intersection.

A product of \(n-2j\) available rational ample divisors induces an isomorphism from degree j to \(n-j\) on C and on A. For a nonempty product, on the full cohomology cut with high multiples of all but the last divisor and use weak Lefschetz, ordinary hard Lefschetz on the smooth cut and dual weak Lefschetz. In fact the dimension after these cuts is \(2j+1\), so restriction in degree \(2j\) and Gysin in degree \(2j+2\) there are isomorphisms. The map on C is now an isomorphism by injectivity and equal dimensions. The commuting quotient maps give surjectivity on A after scalar extension and hence bijectivity over the rationals by duality. This also shows that **inverse intersections on rational lifts are rational** whenever both tests are in C with rational image. Inverting on C commutes with the quotient, and multiplication and integration commute as well. Rationality is not claimed for unrestricted coefficient-field linear combinations.

### 3.2. Real nondegeneracy at the middle of an odd-dimensional variety

**Lemma.** For paired data on V of dimension \(2m+1\) and any available real ample L, multiplication gives an isomorphism
\[
                         L:A^m_{\mathbf R}\to A^{m+1}_{\mathbf R}.
\]
For \(m=0\) use degree. For \(m\ge1\) we show boundedness of the inverse matrices at rational ample classes near L. In this proof write M for such a rational ample class.

Take a smooth connected center Z of dimension m in V with class \(u\) in C of rational image. Write u also for the image in A. In A use the primitive decomposition
\[
 u=\sum_{j=0}^m M^{j+1}p_j,\qquad
 p_j\in A^{m-j},\quad M^{2j+2}p_j=0,\qquad
 t_j=\int_V p_j^2 M^{2j+1}.
\]
Thus \(\int_V u M^{-1}u=\sum_j t_j\). For \(D=M\boxplus M\) on the tensor product of two copies of A one has the identity over the rationals
\[
 \int_{V^2}(u\boxtimes u)(D^2)^{-1}(u\boxtimes u)
       =\sum_{j=0}^m\frac{j+1}{2}t_j^2.                               \tag{2}
\]
Here \(\boxplus\) denotes the sum of pullbacks and \(\boxtimes\) the external product.

For a pair of strings with indices a and b the computation is in
\[
 \mathbf Q[x,y]/(x^{2a+2},y^{2b+2}).
\]
These are the strings generated by \(p_a,p_b\), with x and y acting by M. Distinct primitive degrees are orthogonal under complementary products by primitivity. On each pair we invert \((x+y)^2\) from homogeneous degree \(a+b\) to \(a+b+2\) and seek the coefficient of \(x^ay^b\) in the inverse image of \(x^{a+1}y^{b+1}\). It is this coefficient times \(t_a t_b\) which contributes. If \(a>b\), both monomial bases in increasing y-degree run from 0 to \(2b+1\). The map is lower triangular with unit diagonal, so the coefficient at b from the target index \(b+1\) vanishes. The other inequality is symmetric. If \(a=b=j\) the ranges are 0 through \(2j\) and 1 through \(2j+1\). The matrix is tridiagonal with diagonal 2 and neighboring entries 1. Its size-k leading principal minor is \(k+1\) by the two-step recurrence. Thus the central inverse entry is \((j+1)^2/(2j+2)\), as asserted. This calculation also proves invertibility on each pair without a choice of primitive basis.

We apply Section 2.3 in dimension \(4m+3\) to the smooth connected center \(Z^2\times\mathbf P^1\) of dimension \(2m+1\) in \(V^2\times\mathbf P^1\), with polarization \(D+y\) for y the last hyperplane. The paired data extend by tensor product, using Kunneth and the tensor quotient, so the signed inverse intersection here is rational. It equals the left side of (2). Indeed for \(w=u\boxtimes u\), putting \(v=(D^2)^{-1}w\), one has
\[
                      (D+y)(Dv-yv)=w .
\]
Integration against w extracts the negative of the desired inverse value, while the center has odd dimension. Hence (2) is uniformly bounded above near the chosen real class. The rational numbers \(t_j\) and their sum \(\int u M^{-1}u\) are bounded in absolute value. The centers here are fixed while M varies.

### 3.3. Smooth tests

We explain why this bounds every matrix entry. We record the construction in dimension n for any codimension k with \(1\le n-k<k\). Given a rational codimension-k cycle z and a very ample integral H, we can represent
\[
                       \lambda z+\mu H^k
\]
in rational Chow by smooth connected centers for one fixed nonzero integer \(\lambda\) and as many distinct integers \(\mu\) as desired.

Represent a multiple of z by an integer combination of integral codimension-k subvarieties. The corresponding combination of structure sheaves in \(K_0(X)\) has Chern character zero below k and degree-k Chern character equal to that multiple of z by the leading-term formula for the Chern character (Fulton, Chapters 15 and 18, including coherent sheaves with singular support). Since X is smooth projective, write this class as a difference of vector bundles. Embed the subtracted bundle into a sum of positive twists by H (by global generation of a high twist of its dual), replacing it in the difference by this sum and adding the locally free cokernel to the positive bundle. Add trivial factors on both sides if necessary. Now the positive bundle G has rank \(R\ge k+1\). For large t Newton's identities give the indicated expression for \(c_k(G(tH))\), with coefficient of z equal to the chosen multiple times \((-1)^{k-1}(k-1)!\) and the leading term in \(\mu\) equal to \(\binom Rk t^k\).

Take \(R-k+1\) general sections of \(G(tH)\). For all large t the evaluation to first jets is surjective everywhere, for instance by taking products of generating sections of \(G((t-1)H)\) with sections of the very ample H. A rank drop by two has codimension \(2(k+1)>n\) in the space of values, and a simple rank drop with non-surjective normal derivative has codimension \(k+(n-k+1)=n+1\) in first jets. The locus cannot be empty for large t. Everywhere maximal rank would give a quotient bundle of rank \(k-1\) by a trivial subbundle, contrary to the nonzero degree of \(c_k(G(tH))\) against \(H^{n-k}\). Hence the degeneracy locus is smooth of codimension k by the incidence dimension count. Its class is the indicated Chern class by the degeneracy locus formula and has positive degree for large t.

To check connectedness, the incidence of a linear relation on \(X\times\mathbf P^{R-k}\) is a regular zero scheme of \(G(tH)\boxtimes\mathcal O(1)\). It is isomorphic to the degeneracy scheme, since a nonzero minor of size \(R-k\) locally solves for the unique relation in a projective chart and leaves exactly the maximal minor equations. In the Koszul resolution, the term in position \(-j\), \(j>0\), has no cohomology below \(n+R-k\), by duality and Serre vanishing on X for the finitely many exterior powers, and the negative twists on projective space. Thus the lowest possible total degree of a nontrivial term is \(n+R-k-R=n-k\ge1\), proving that the locus has only constant global functions.

Take \(k=m+1\) on V and H available very ample. Use the construction on the finitely many chosen lifts of a basis of \(A^{m+1}\) and their pairwise sums. Choose three of the resulting classes with distinct \(\mu\) for each z. These classes with different \(\mu\) for each z lie in C and have rational images, even if other Chern classes in the construction do not. Interpolation in \(\mu\) of the quadratic inverse value gives a bound for z itself. Polarization bounds all inverse pairings. Since the pairing between \(A^m\) and \(A^{m+1}\) is fixed and perfect, this bounds the inverse matrices. Approximating the original real ample L within the available divisor space by rational ample classes proves the lemma.

### 3.4. Operations on the data

External tensor products give paired data on products, using Kunneth for C. We use sums of ample polarizations from the factors. We can also cut by a product B of k available rational ample divisors, \(k<n\). Take smooth complete intersections of high multiples with smooth intermediate cuts, and let b be the product of those positive multipliers. The new data are
\[
                    C'=C/\operatorname{ann}_C(B),\qquad
                    A'=A/\operatorname{ann}_A(B)
\]
paired by integration against \(bB\). We retain this literal integration on the section, in particular when applying Section 2. We may divide both sides of a pairing calculation by b when only signs or ratios are at issue. This gives a perfect pairing on \(A'\), and q descends since the annihilator upstairs maps into the annihilator downstairs.

The image of C on the section identifies with \(C'\). Indeed for \(2j\le n-k\) restriction is injective and multiplication by B is injective by completing with more ample factors in Section 3.1. For \(2j>n-k\) the Gysin back is injective by dual weak Lefschetz, so the restriction kernel is again the annihilator. For \(2j\le n-k\), multiplication by B from \(C^{n-k-j}\) onto \(C^{n-j}\) is surjective by factoring the mixed isomorphism starting at \(C^j\). Thus the cut retains symmetric dimensions. Rational lifts restrict. Available divisors restrict as well. For a possible relation among actual divisor classes on the section use that numerical equivalence of divisors implies equality of their cohomology classes, by the classical divisor theorem. The paired quotient need not be a subalgebra of the numerical ring of the section.

A graded summand stable under the chosen operators with a stable complement passes through a cut by taking its own quotient by the kernel of the cutting product. A mixed isomorphism on the whole algebra remains an isomorphism on the corresponding summands, by the direct sum decomposition. Use centered weights \(j-n/2\) in codimension j. Under products the weights add. Under a cut by k classes the surviving weights increase by \(k/2\). The alternating summand of a tensor power, for a sum of identical divisors on the factors, gives the usual exterior power, with the raising operator acting by derivation. All degrees are even in cohomology. These are operations on the rational paired algebras and do not require any group action on an actual section.

## 4. Real spectrum and symmetric matrices

### 4.1. A cyclic test

Suppose a summand in Section 3.4 has only weights \(-1/2,+1/2\), with raising by a rational ample L identifying the two spaces. Here the splitting \(A=W\oplus W'\) need only exist on the finite-dimensional rational algebra A, with both parts stable under the operators in use. No such splitting is required on C. We denote the bottom space by U. For each rational available divisor direction D preserving the splitting, define \(T=L^{-1}D\) on U. Then **T has only real eigenvalues**.

Indeed, let u be a complex eigenvector with nonreal eigenvalue \(\lambda\). On m copies, take the external tensor of u. Each of m divisors is a sum of pullbacks of classes \(c_{ij}L+d_{ij}D\) on the individual factors. Every repeated use of one factor kills the tensor because the chosen summand has no weight \(+3/2\). Hence the coefficient of the tensor of Lu in the product is the permanent of the m by m matrix with entries \(c_{ij}+d_{ij}\lambda\). The source has centered weight \(-m/2\), so this permanent cannot vanish when the first \(m-1\) rows are rational ample and the last row is real ample. Indeed cut by the first \(m-1\) rows. The bottom weight survives by completing them with a rational ample class, by Section 3.1. Its new weight is \(-1/2\). Vanishing of the permanent would kill it by the last real row in the quotient, contradicting Section 3.2.

For \(m\ge3\) take z on the diagonal and 1 in the cyclic next position in every row. Set all other entries to zero. The only permutations supported are the identity and the full cycle. Thus the permanent is \(z^m+1\). Choose m large enough that its simple root \(z_0=\exp(i\pi/m)=c_0+d_0\lambda\) gives \(c_0L+d_0D\) ample, using the real basis \(1,\lambda\) of the complex numbers and openness at L. Now approximate the first \(m-1\) diagonal entries by \(c+d\lambda\) with rational c,d, replace every zero by a sufficiently small positive rational number, and solve exactly for the last diagonal entry. Indeed the equation is linear in that entry with coefficient \(z_0^{m-1}\ne0\) before perturbation. The solution stays near \(z_0\), so all entries still represent ample classes. Only the last row needs real coefficients. This contradiction proves the claim. It extends by continuity to real directions in the span of the rational ones. Complexification is used only on a finite-dimensional real algebra.

### 4.2. A source of arbitrary symmetric matrices

For every integer \(h\ge2\) there is a two-degree example as above with \(U=\mathbf Q^h\) and with every rational symmetric h by h matrix available as \(L^{-1}D\). We give details to identify genuine algebraic classes and the direct summand.

Let E be any elliptic curve, \(V=H^1(E,\mathbf Q_\ell)\), with its alternating pairing. Use \(E^h\times E^{h-1}\). For the full data of Section 3.1 on this variety one can use the classical Lefschetz standard conjecture for abelian varieties. Alternatively one may use the subalgebra generated by the coordinate and pairwise divisor classes as follows. In the exterior algebra of the copies of V, let \({\rm SL}(V)\) act simultaneously, preserving the pairings and integrations. Its invariants are algebraic since the invariant tensors in tensor powers of V are spanned by pairwise alternating contractions (the classical first fundamental theorem for dimension two), and antisymmetrization gives pair classes in the exterior algebra, represented by point pullbacks and diagonal classes minus axes. In a symplectic basis all these operations have rational matrices. Taking the rational span of these products gives A, whose scalar extension is the invariant algebra C. The pairing on invariants is perfect by complete reducibility and equivariance of the full pairing. This construction uses no conjecture on algebraic cycles on E or its powers.

Write \(\mathbf Q^h=U_0\) for the coordinate index space. In degree \(h-1\) of the first factor, the \({\rm Sym}^{h-1}V\) isotypical component is
\[
      {\rm Sym}^{h-1}V\otimes\bigwedge^{h-1} U_0
\]
with coefficient extensions understood. In degree \(h+1\) it is the dual by Poincaré duality. It occurs in no other degree. Indeed the maximum weight in degree j is \(\min(j,2h-j)\), its parity is j modulo two, and at \(j=h-1\) the highest weight space is obtained by wedging \(h-1\) copies of a highest vector in distinct positions. On the second factor the same representation occurs only in degree \(h-1\) with multiplicity one. Take the invariants pairing these two isotypical components. This gives the required summand in total codimensions \(h-1,h\), with complement stable under the separate invariant divisors. All decompositions can be made over the rational symplectic model just described. For instance the isotypical projectors are polynomials over the rationals in the two separate \(\mathfrak{sl}_2\) Casimirs, by the distinct rational eigenvalues on distinct highest weights.

Use the signed omitted-index basis of \(\bigwedge^{h-1} U_0\) and its dual. On the first factor take the pullback of a point by \(\sum a_i p_i:E^h\to E\) for an integral vector a, using addition on E. On degree-one cohomology the pullback is the corresponding linear combination on copies of V. The resulting matrix between the two multiplicity spaces is \(aa^t\) up to one nonzero common scalar. Indeed pair a highest weight wedge omitting i and a lowest weight wedge omitting j with the pulled-back point \((\sum a_i v_{+,i})\wedge(\sum a_j v_{-,j})\) for a symplectic basis. Only the two omitted entries contribute. The signed basis removes the order signs and the common scalar is nonzero by the top wedge. Pairing with the second factor changes only the common normalization. The sum of coordinate point classes, with the sum of its coordinate point classes added on the second factor, realizes the identity as reference L. The second-factor class acts by zero on this summand. Rank-one matrices span the rational symmetric matrices, as required.

### 4.3. Coupling to several symmetric matrices at once

In the situation of Section 4.1, let \(T_i=L^{-1}D_i\) be any finite list of directional operators on the same summand. For arbitrary real symmetric matrices \(B_i\) of one common size,
\[
                        \sum_i T_i\otimes B_i
                 \quad\text{has entirely real spectrum}.                 \tag{3}
\]
This includes directions with an added scalar multiple of the unit. We first prove it with rational data.

Write the specified sum as \(\sum_{i=1}^k X_i\otimes Y_i\) with \(\sum X_i=\sum Y_i=0\) by appending \((-\sum T_i,0)\) and \((0,-\sum B_i)\). The second factor is realized as in Section 4.2 (or by a projective line in size one). Take the product of the two examples and \(m=k-1\) further projective lines. We may append zero pairs to ensure \(k\ge 3\). There are \(k+1=m+2\) factors here, counting each two-degree example as one. On the external tensor of the summands, maps all the way from bottom to top are computed by a permanent, with entries in different columns acting on different factors. No commutation between entries of a single column is used.

Cut by k rows of ample polarizations. In row i take on the first two factors the classes acting by \(I+\epsilon X_i,\ I+\epsilon Y_i\) relative to their units, and on each line take the unit. Use a small positive rational \(\epsilon\) so all the classes are ample. Multipliers to make the rows very ample contribute a common positive scalar to both following computations and can be suppressed. The tensor summand occupies only two degrees after the cut, since operators of degree k kill all but its two bottom degrees. The full bottom survives by rational mixed hard Lefschetz completed with one unit row. The next surviving space identifies with the original top via multiplication by the k rows, since the completed product maps the bottom isomorphically onto the top. This also follows directly for small \(\epsilon\) by continuity at zero. Thus in the ratio of two final-row operators we can identify the top by that multiplication.

Take as reference last row the units on every factor. Write \(S=\sum_i X_i\otimes Y_i\). The reference bottom-to-top map is exactly
\[
                    (k+1)!\,I-m!\epsilon^2 S.
\]
Indeed each ordered pair of distinct rows for the first two columns leaves \(m!\) assignments. Include the last row by appending the pair of zeros. The linear terms vanish by the zero sums, and the off-diagonal sum of the quadratic terms is \(-S\). For a divisor direction take +1 on one scalar column and minus the unit on the first column, with all other entries zero. The resulting bottom-to-top map is
\[
 \begin{split}
  &(m-1)!\sum_{i\ne j}(I+\epsilon X_i)\otimes(I+\epsilon Y_j)
                -m!\sum_j I\otimes(I+\epsilon Y_j)\\
  &\hspace{28mm}=-(m-1)!\epsilon^2\sum_i X_i\otimes Y_i .
 \end{split}
\]
Indeed fixing one scalar column leaves \(m-1\) such columns and fixing the first target leaves m scalar columns. The two constant terms cancel by \(m=k-1\), and the linear terms sum to zero. By Section 4.1 the ratio on this single cut has only real eigenvalues. It is the rational function of S given by
\[
               z\longmapsto
         \frac{-(m-1)!\epsilon^2 z}{(k+1)!-m!\epsilon^2 z}.
\]
The denominator is invertible on the spectrum by the reference isomorphism. This real linear fractional map has nonzero determinant, so maps every nonreal eigenvalue to a nonreal number. This proves (3) for rational data with no varying-cut limit. The extension to real data uses density in the fixed rational direction spaces and closure of real-rootedness for monic polynomials of fixed degree.

## 5. A middle-degree operator in every dimension

Use one of the paired algebras A from Section 3.1 of formal dimension \(2r\) with top pairing Q, and write L also for multiplication by a rational ample class. By hard Lefschetz there is the usual string decomposition. Index primitive spaces by the half-length j, writing
\[
          P_j=\ker L^{2j+1}\big|_{A^{r-j}},\qquad
          A^r=\bigoplus_{j=0}^{r} L^j P_j.
\]
All summands in the middle are orthogonal, with perfect restricted forms, by primitivity. Let
\[
   R(L^j p)=(-1)^j L^j p,\qquad
   \Lambda L^i p=i(2j-i+1)L^{i-1}p\quad(p\in P_j,\ 0\le i\le2j).
\]
The formula at zero means zero. Use an allowed divisor direction D commuting with L. On all grades put
\[
                         Z_D=\tfrac12[D,\Lambda].
\]
It preserves degree. We claim that its **middle restriction** satisfies
\[
           c_0 I\otimes B_0 +\sum_i Z_{D_i}\otimes B_i
                            \text{ has real spectrum}                    \tag{4}
\]
for every real scalar \(c_0\) and arbitrary real symmetric coefficients as in (3).

### 5.1. The exponential minor

Let \(A_-,A_0,A_+\) be the sums of the negative, zero, and positive centered weights respectively. Take the exterior power of order \(1+\dim A_-\). Its bottom and top spaces are
\[
                    \det A_-\otimes A_0,\qquad\det A_+\otimes A_0.
\]
Indeed the bottom uses every negative weight space in full and one middle vector. We may suppose \(A_0\ne0\). The bottom and top weights are \(-s,s\), where \(s=\sum_{i<r}(r-i)\dim A^i\). We use this for \(r\ge1\) and \(s\ge1\). If the algebra used has a unit and positive ample volume this holds.

On this exterior power the operator \(\exp L\), with L acting by derivation, is the exterior power of the original exponential. This follows by differentiating at a common parameter. Its bottom-to-top block is the \(2s\)-th power of the raising divided by \((2s)!\). It also equals a fixed sign times the determinant of
\[
                   U_L=(\exp L)_{+,-}:A_-\to A_+
\]
times the Schur complement
\[
     (\exp L)_{0,0}-(\exp L)_{0,-}U_L^{-1}(\exp L)_{+,0}.               \tag{5}
\]
This is the minor using all bottom columns and one middle column and all top rows and one middle row.

In a string of index j, order the basis by increasing power of L. The exponential has entries \(1/(b-a)!\) in row b and column a, with negative factorial index meaning zero. For the consecutive rows \(c,\ldots,c+m-1\) and columns \(0,\ldots,m-1\) its determinant is
\[
                         \prod_{i=0}^{m-1}\frac{i!}{(c+i)!},
\]
by multiplying each row by \((c+i)!\) and evaluating the monic falling factorials. Thus \(U_L\) is invertible, using \((c,m)=(j+1,j)\). The ratio of the determinant with \((c,m)=(j,j+1)\) to this first determinant is one. Moving the middle row last contributes \((-1)^j\). Consequently (5) is exactly R, including on the trivial strings. The same proof works for \(L+tD\) near zero since invertibility of the finitely many hard Lefschetz powers persists there by openness.

Cut the ambient product by \(2s-1\) copies of its sum polarization. This number is strictly less than the ambient formal dimension since the lowest weight was \(-s\). On the exterior summand only the two bottom degrees can survive. The bottom survives in full because the complementary power is invertible. The next quotient space identifies with the old top by the cutting product, since composing with the raising maps the bottom isomorphically onto that top. Thus for the bottom-to-top block \(Q(t)\) of \(\exp(L+tD)\) on this exterior power, the matrix \(Q(0)^{-1}Q'(0)\) is exactly \(2s\) times the directional operator of Section 4.1 for that cut. Here one uses that the divisor operators commute. The determinant term in the minor formula contributes only a real scalar to the logarithmic derivative. Such a scalar can be subtracted using the identity direction in (3).

### 5.2. The derivative and its pairing

On the full algebra \([L,\Lambda]\) acts by twice the centered weight. Thus \([Z_D,L]=D\) by the commutator identity and \([D,L]=0\). Conjugating by \(I+t Z_D\) gives \(L+tD\) to first order. Here is the calculation for the Schur complement. Write \(g=I+tZ_D\) in its three graded blocks \(g_-,g_0,g_+\) and \(E=\exp L\). Under conjugation \(U_L\) becomes \(g_+U_Lg_-^{-1}\), so the product being subtracted becomes
\[
   (g_0 E_{0,-}g_-^{-1})(g_- U_L^{-1}g_+^{-1})(g_+ E_{+,0}g_0^{-1})
           =g_0 E_{0,-}U_L^{-1}E_{+,0}g_0^{-1}.
\]
The other term has the same conjugation by \(g_0\). The complement is smooth at this invertible \(U_L\), so the first-order agreement suffices. The derivative of (5) is \([Z_D,R]\) on the middle.

For \(p\in P_j\), decompose
\[
                    Dp=u_{j-1}+L u_j+L^2 u_{j+1},
                      \qquad u_i\in P_i ,
\]
omitting invalid terms. In fact \(L^{2j+1}Dp=0\), which removes all further powers. Direct substitution in the lowering rule gives
\[
          Z_D L^j p= j L^{j-1}u_{j-1}-(j+1)L^{j+1}u_{j+1}.            \tag{6}
\]
It follows that R anticommutes with the middle \(Z_D\). The logarithmic derivative \(R^{-1}[Z_D,R]\) is \(-2 Z_D\). This proves (4).

The lowering operator is self-adjoint for the pairing between complementary weights, as is seen from the string coefficients. Hence \(Z_D\) is skew-adjoint for Q on the middle. Anticommutation with R then gives self-adjointness for the nondegenerate symmetric form
\[
                             S=(-1)^r Q R .                             \tag{7}
\]
Positivity of (7) on \(L^jP_j\) is exactly the Hodge sign for \(P_j\). No positivity has been assumed in deriving (4).

## 6. Isolating the original primitive space by one additional cut

Assume for now that on A the Hodge signs on \(P_j\) are known for \(j>0\). We will prove that the form \((-1)^r Q\) is nonnegative on the primitive projection of
\[
                      \operatorname{span}\{D u:u\in A^{r-1}\}            \tag{8}
\]
where D runs over the available divisors. We take real spans.

Form \(A[y]/(y^2)\) by adding a projective-line factor, and cut once by \(H=L+y\). Denote the cut algebra by B, of formal dimension \(2r\). For the following comparison of forms divide the literal integration by the positive multiplier of the integral cut. This common scalar affects neither lowering operators nor signs. On the tensor product before cutting this is integration against H with coefficient extraction at y. Each string in A of index j gives in B two strings beginning at
\[
                       p,\qquad v=(L-2j y)p
\]
of indices j and \(j-1\), omitting the second if \(j=0\). To check this, before cutting the H-strings have lengths in steps \(2j+1,2j-1\). Use \(H^a=L^a+a yL^{a-1}\), so the last nonzero terms are as asserted and the two generators span the two-dimensional weight slices by a determinant of magnitude \(2j+1\). The quotient by \(\operatorname{ann} H\) deletes the last element of each. For two primitives p and \(p'\) of index j from A the primitive pairings in B are respectively
\[
 (2j+1)\int_A L^{2j}p p',\qquad
 -(2j+1)\int_A L^{2j}p p'.
\]
The second formula uses \((L-2j y)^2 H^{2j-1}\) before cutting. Different original strings orthogonal for the complementary pairing stay orthogonal. Consequently the form S in (7) for B and H is positive definite on the sum of all the middle pieces arising from \(j>0\). The remaining summand is precisely the original \(W=P_0(A)\), where the form equals \((-1)^r Q_A\). Distinguish it from the full H-primitive middle of B, which is \(P_0(B)=W\oplus\{(L-2y)q:q\in P_1(A)\}\). This latter extra summand has positive metric.

Use the operator \(Z_y\) in B for the direction y, with lowering now for H. It is zero on W. For each \(j>0\), since \(yp=(Hp-v)/(2j+1)\), (6) gives
\[
                      Z_y H^j p=-\frac{j}{2j+1} H^{j-1}v.
\]
On these two copies of \(P_j\) the operator exchanges the two middle pieces, with no other component. Indeed y preserves the initial string tensored with the projective line and the lowering on the cut respects this decomposition. The metrics on both copies are the same by the two displayed pairings and the opposite string signs. Thus by self-adjointness
\[
                  Z_y H^{j-1}v=-\frac{j}{2j+1}H^j p .
\]
The two eigenvalues are \(j/(2j+1)\) and its negative. We have therefore obtained a diagonalizable operator whose kernel is exactly W and whose other eigenspaces have definite positive metric.

Use (4) on B. Let \(\lambda_i\) be any list of nonzero eigenvalues of \(Z_y\), with repetitions allowed, and \(D_i\) any list of available directions from A. On a direct sum of copies of the middle of B take the operator with diagonal blocks
\[
             Z_y,\quad Z_y-\lambda_1 I,\quad \ldots,\quad
                          Z_y-\lambda_k I
\]
and with entries \(t Z_{D_i}\) in positions \(0i,i0\), all remaining blocks zero. It has only real eigenvalues for each real t by (4), using diagonal coefficient matrices and symmetric matrix units. At zero its zero eigenspace is the orthogonal sum
\[
                          W\oplus\bigoplus_{i=1}^k E_{\lambda_i}.
\]
The compression of the first-order term to this space has real eigenvalues. For a direct justification, split into this zero space of dimension m and the sum of the other eigenspaces. This splitting is orthogonal for the direct sum of copies of S, since the constant operator is diagonalizable and self-adjoint for that form. Both blocks have nondegenerate metric. Thus compression uses the orthogonal projection and the two off-diagonal blocks of the compressed derivative are adjoints. In the characteristic determinant evaluated at \(t x\), divide the first m rows by t. As t tends to zero the determinant converges as a polynomial in x to the characteristic polynomial of the compression times a nonzero constant from the invertible complementary block. Real-rootedness is preserved for a nonzero limit even when the degree drops, by continuity of finite roots, or by homogenizing.

The compression has off-diagonal blocks
\[
             F:\bigoplus E_{\lambda_i}\longrightarrow W,\qquad
             F((w_i))=\sum_i \operatorname{pr}_W Z_{D_i} w_i ,
\]
and its adjoint for S. Its diagonal blocks are zero. The square on the source of F is \(F^* F\), whose eigenvalues are nonnegative and which is self-adjoint on a positive definite space. Hence S is nonnegative on the whole image of F. By using a basis of directions and every nonzero eigenspace for each of them we get the joint span of the projections \(\operatorname{pr}_W Z_D(W^\perp)\).

Finally \(A^{r-1}=P_1+L A^{r-2}\), and the latter summand contributes nothing to the primitive projection in (8). For \(p\in P_1\) the vector Hp on B is in \(W^\perp\). By (6) its image under \(Z_D\), projected to W, is the W-component of Dp in the middle of B. Indeed the \(u_0\) term is retained and every other string is orthogonal to W. This component is exactly the primitive projection of Dp in A. Indeed pairing Dp with \(w\in W\) on B amounts to multiplying by H and extracting the y coefficient before the cut, giving \(\int_A Dp\,w\). The form on W is nondegenerate. This proves the claim for (8).

## 7. The strict sign in a paired algebra

For paired data of dimension n, a rational available ample class L and \(2r\le n\), we prove
\[
           (-1)^r\int L^{n-2r} z^2>0
       \quad(0\ne z\in A^r_{\mathbf R},\ L^{n-2r+1}z=0).                \tag{9}
\]
The induction is on r for **all** paired data. For \(r=0\) this is positive volume. For \(r>0\), first use Section 3.4 to cut by \(L^{n-2r}\) down to dimension \(2r\), taking the identity when already there. All spaces through degree r are unchanged by Section 3.1. In these degrees primitive conditions in the quotient agree with the old ones, since multiplication by \(L^{2r-2a+1}\) in degree a there is tested by subsequently multiplying by \(L^{n-2r}\) upstairs. The primitive pairings agree up to a positive multiplier.

On **any** paired data in dimension \(2r\) the induction hypothesis thus supplies the lower signs needed in Section 6. We have nonnegativity on primitive projections of (8). For \(r=1\) include among the available directions the rational divisor lifts of a basis of degree one, permitted by Section 3.1. Then (8) spans the full middle. For higher r we pass to a finite cover within our class of paired data. The following construction is on the \(2r\)-dimensional base obtained after the cut, renamed X.

It is crucial to split bundles without leaving the given subalgebra. For a rational class of codimension r in \(A\), choose its rational algebraic lift \(\tilde z\) with class in C. There is a virtual bundle in rational K-theory whose Chern character is just \(\tilde z\) in degree r and zero in **every other** degree. Indeed take a linear combination of structure sheaves in the prescribed codimension, resolve them by vector bundles, and subtract the higher Chern character components successively by the same procedure in increasing codimension. This terminates by dimension. The leading term formula is the standard Chern character formula for a sheaf with prescribed support cycle (Fulton, *Intersection Theory*, Chapters 15 and 18).

Clear denominators and write the virtual class as \([U_+]-[U_-]\). Add a trivial bundle to both sides so that \(U_-\ne0\). Let h be an available integral very ample class and embed \(U_-\) as a subbundle of \(\mathcal O(lh)^s\) by dual generation for \(l\gg0\). Taking the direct sum of the locally free quotient with \(U_+\) gives an actual bundle G with
\[
             \operatorname{ch}(G)=b\tilde z+s\exp(lh),\qquad b\ne0 .
\]
All its Chern classes therefore have images in C with rational images in \(A\), by Newton identities. Conversely the desired original rational class in \(A\) is recovered from \(\operatorname{ch}_r(G)\) and \(h^r\). Use a finite list of such bundles for the rational components of the given real class z.

To split a bundle of rank \(d+1>1\) in the list, take its projective bundle of one-dimensional quotients with tautological class \(\xi\). The data extend by the monic relation
\[
                \xi^{d+1}-c_1\xi^d+\cdots+(-1)^{d+1}c_{d+1}=0 .
\]
Indeed the projective bundle formula embeds the extended C. The powers \(1,\dots,\xi^d\) give symmetric dimensions and a free basis. Extend the quotient by the same relation using the images of the Chern classes. Integration extracts the coefficient of \(\xi^d\) and then integrates on the base. This pairing is perfect by its anti-triangular unit matrix over the base ring. Rational lifts are obtained by taking powers of \(\xi\) times lifts from the base. Include \(\xi\) among the available divisors. The class \(D=\xi+l h\) is very ample for large l, by first twisting the bundle until generated and then adding a very ample twist.

In this projective bundle take d general divisors of class \(N D\), \(N>2r\). We can require their common intersection Y to be finite over X. Indeed after \(j-1\) equations of the expected fiber dimensions every fiber is a complete intersection of pure dimension \(d-j+1\). For \(1\le j\le d\), to contain any irreducible component of the reduction of a fixed fiber costs at least \(N+1\) conditions, since two sections of D with nonconstant ratio there have independent degree-N monomials. There are finitely many components on that fiber. The incidence of dimension failure is closed by upper semicontinuity, and these bounds on each fiber give a proper projection to the parameter space since \(N+1>\dim X\). Projectivity and ampleness give the reverse dimension bound, including nonemptiness at the last step. The resulting proper quasi-finite map is finite surjective. We can also require smooth connected partial intersections by Bertini and weak Lefschetz. The resulting cover is flat by miracle flatness, with no need to assume separability.

Apply Section 3.4 with the d cutting classes. The pullback map on the original paired algebra A preserves integration up to the positive factor \(N^d\), by taking the top coefficient of \((ND)^d\). It is injective by duality. The pullback of L is available and ample because the map is finite. Thus a primitive class stays primitive and the sign of its square is unchanged. All the sources of the finite flat covers are smooth varieties. Smoothness of the morphism to X is not required. The pulled-back bundle has a line quotient. Its kernel has Chern classes in the new C with rational images by the tautological exact sequence.

Continue with the kernels and the other bundles. The base dimension remains \(2r\). Include the final rank-one kernels among the available divisors, using their first Chern classes. These classes already belong to the span of h and the tautological classes, by the exact sequences and \(\operatorname{ch}_1(G)=s l h\) for \(r\ge2\). The successive line quotients give filtrations, sufficient by additivity of the Chern character. At the end the Chern character formula expresses the pullback of z as a sum of products of available divisors, hence in (8). Section 6 applies on this last paired algebra, giving nonnegativity upstairs and hence downstairs. We used no information about other classes on the varieties of the tower.

The middle primitive pairing is nondegenerate by hard Lefschetz and perfect duality. The nonnegative real form is therefore positive definite. This completes the induction proving (9).

## 8. The unconditional inequality and equality

### 8.1. A small algebra

First take \(n=2r>0\), write L for the rational ample class M, and suppose \(L\operatorname{cl}(z)=0\). If \((-1)^r\int z^2<0\), take for C just the algebra generated by L and \(\operatorname{cl}(z)\). It has basis
\[
                   1,L,\ldots,L^{2r},\operatorname{cl}(z).
\]
Indeed pairing with \(L^r\) separates the two middle generators, and \(\operatorname{cl}(z)^2\) is a rational multiple of \(L^{2r}\). It is defined over the rationals in this basis. Its middle pairing has diagonal entries \(\int L^{2r}\) and \(\int z^2\), both nonzero. Thus take its rational model for A and L for the available ample class, adding z as an available divisor if \(r=1\). These data satisfy every requirement of Section 3.1. Applying (9) contradicts the assumed negative signed square. This proves nonnegativity. At zero the little algebra need not have a perfect pairing, so the following separate test is needed.

### 8.2. Testing equality against all middle classes

Fix an arbitrary rational codimension-r test y on X. Write in rational Chow
\[
                         L y=\sum_b c_b[Z_b],
\]
with the \(Z_b\) pairwise disjoint smooth connected subvarieties of dimension \(r-1\). Indeed the construction of Section 3.3 writes any such class for \(r\ge2\) as a combination of one smooth center and a high ample complete intersection. Take the latter general so that it misses the first, since \(2(r-1)<2r\). For \(r=1\) take distinct points directly. Only the cohomological equality is needed.

Blow up all these centers, writing \(\pi:\widetilde X\to X\), and use a sufficiently small positive rational a so that
\[
                           \widetilde L=\pi^*L-a\sum_b E_b
\]
is ample. The pullback \(\widetilde z=\pi^*z\) is still primitive since each restriction of z to a center vanishes for dimension reasons. It has the same square as before and pairs to zero with any middle class pushed from the exceptional divisors.

We construct a rational algebraic correction of \(\pi^*y\) to a primitive class for \(\widetilde L\). Write \(j:E\hookrightarrow\widetilde X,\ p:E\to Z\) for one exceptional divisor and its projection, \(N=N_{Z/X}\), \(l=L|_Z\), and \(\xi=c_1(\mathcal O_E(1))\) with E the bundle of lines in N. Denote the matching coefficient by c. Put
\[
          y_r=-c/a,\qquad
          y_{s-1}=c_{r+1-s}(N)y_r-a^{-1} l\,y_s
                                    \quad (s=r,r-1,\ldots,2).
\]
Thus \(y_s\in {\rm CH}^{r-s}(Z)_{\mathbf Q}\). Add
\[
                      j_*\sum_{s=1}^r \xi^{s-1} p^* y_s                  \tag{10}
\]
for each center.

To verify the correction, \(\widetilde L|_E=l+a\xi\), omitting pullbacks. The excess formula reads
\[
               \pi^*[Z]= j_*\sum_{k=0}^r \xi^{r-k} p^* c_k(N).
\]
Hence multiplication of (10) by \(\widetilde L\) gives \(a y_r\pi^*[Z]\) plus terms at \(\xi^{s-1}\) for \(2\le s\le r\) with coefficients \(l y_s+a y_{s-1}-a c_{r+1-s}(N)y_r=0\). The constant coefficient \(l y_1-a c_r(N)y_r\) vanishes by dimension on Z. Also \((\pi^*y)|_E=0\) for the same reason. Summation gives a corrected middle test \(\widetilde y\) with \(\widetilde L\,\widetilde y=0\). This includes the empty recursion for \(r=1\).

Assume now \(\int_X z^2=0\). The middle nonnegative inequality applies to \(\widetilde z+t\widetilde y\) for every rational t. The constant term is zero, so the linear term vanishes. Thus
\[
                         0=\int_{\widetilde X}\widetilde z\widetilde y
                           =\int_X z y.
\]
As y was arbitrary, this proves the middle case. There is no estimate on the size of the correction and none is needed.

### 8.3. Higher dimensions and mixed weights

Let \(n>2r\), \(r>0\). Cut by sufficiently high multiples of the factors of P with smooth partial intersections, obtaining \(i:Y\hookrightarrow X\) of dimension \(2r\). The Gysin map on \(H^{2r+2}(Y)\) is injective by dual weak Lefschetz. On \(i^*M\,{\rm cl}(i^*z)\) it gives a positive multiple of \(PM\,{\rm cl}(z)=0\). Hence the class on Y is cohomologically primitive. Its square is the original weighted square multiplied by a positive integer. This proves nonnegativity. In case of equality it proves numerical vanishing on every such Y by Section 8.2.

We can take Y through any prescribed smooth r-fold S in X. For completeness, at high multiples the systems through S generate conormal fibers there and first jets off S by generation of the ideal at a lower twist and multiplication by very ample sections. The bad conormal rank for j equations at a given point of S has codimension \(n-r-j+1\ge r+1\). Away from S the nontransverse common zero costs \(n+1\) conditions. Thus all the partial intersections can be taken smooth. Numerical vanishing on Y gives \(\int_X z[S]=0\), and the smooth r-folds span the test group by Section 3.3 and the smooth complete intersections representing the subtracted powers. Thus z is numerically zero on X. The converse in (A) follows immediately from the definition. The case \(r=0\) is positive mixed volume.

This proves Theorem A.

## 9. The strict numerical theorem

### 9.1. Rational weights and sections through prescribed tests

The claim for \(r=0\) is positive mixed volume. For positive r take rational ample weights throughout this section, leaving z real. Let Y be any smooth complete intersection of the indicated high multiples with smooth partial intersections. For each \(j<r\), restriction to Y in degree \(2j\) and Gysin back in complementary degree give
\[
 \dim C_\ell^j(X)\le\dim C_\ell^j(Y)
       \le\dim C_\ell^{2r-j}(Y)\le\dim C_\ell^{n-j}(X).
\]
The first and last inequalities are weak Lefschetz and its dual, and the middle inequality is ordinary hard Lefschetz on Y. By (E) they are equalities. Thus all lower cohomological spans on Y come from X, and Y satisfies the full dimension hypothesis, the middle being tautological. In particular \(N^{r-1}(Y)\) is spanned by restrictions from X. To verify this last assertion, pair the restricted cycles against a rational complementary numerical basis of Y. Over the coefficient field the matrix has maximal rank by the cohomological surjectivity and numerical nondegeneracy. Its entries are rational, so it also has maximal rank over the reals.

If \(PMz=0\) numerically on X, then \(Mz|_Y=0\) numerically by this spanning and projection formula. The strict sign (9) for the full algebraic span and numerical quotient of Y with weight \(M|_Y\) gives the nonnegative inequality on X. Equality forces \(z|_Y=0\) numerically, for **every** such Y. When \(n=2r\) take \(Y=X\).

For \(n>2r\), take such sections through each prescribed smooth r-fold as in Section 8.3. These r-folds span the complementary numerical space, so numerical duality forces \(z=0\). Thus we have strictness. In particular P has zero kernel, since every kernel element is primitive and has square zero. Numerical duality then gives surjectivity.

### 9.2. Real weights

For \(r=0\) the positive mixed volume follows by expressing each real ample class as a positive real combination of rational ample classes. Now induct on r in (B). The lower assertion gives mixed hard Lefschetz for \(P M^2\) in degree \(r-1\) at all real ample weights. Consequently the projection
\[
                         v\longmapsto v-M(P M^2)^{-1}P M v
\]
onto the primitive space along \(M N^{r-1}(X)\) varies continuously in the weights. Nonnegative sign therefore follows there by rational approximation. This also proves the direct sum decomposition used below.

Suppose now \(Pz=0\). If P has at least one factor write \(P=L P'\), fix the extra primitive weight **equal to L**, and vary just the displayed factor, to \(P_t=(L+tD)P'\) for an arbitrary divisor direction D. Then
\[
                  L P_t z=0\quad\text{for all }t
\]
by commutativity and \(Pz=0\). The signed square \((-1)^r\int P_t z^2\) is a linear function of t, nonnegative on a neighborhood of zero and zero at zero. It vanishes identically. For all sufficiently small t the nonnegative primitive form consequently pairs z to zero against that whole primitive space by polarization. Its pairing against \(L N^{r-1}\) is zero as well by the displayed equation. By the direct sum and numerical duality \(P_t z=0\). Hence \(DP'z=0\) for every D, by linearity. We may replace this factor by any rational ample class and repeat for each remaining factor. We arrive at a rational product killing z, which is impossible unless z is zero by Section 9.1. The empty product is the identity.

Finally the pairing with weight P is nondegenerate. Its blocks on the primitive space and \(M N^{r-1}\) are orthogonal and complementary, so nonnegative sign on the first block is strict away from zero. This proves (B).

## 10. Scope and references

Theorem A compares the sign and the numerical radical on the cohomologically primitive subspace. It leaves open the vanishing of the cohomology class of an arbitrary numerically trivial cycle. Theorem B is a local implication for numerical cycles. A failure of numerical and homological equivalence in the middle degree alone would not violate its dimension hypothesis. The argument supplies no general algebraicity theorem for the first missing Lefschetz inverse.

The input on cohomology is ordinary rational hard Lefschetz (Deligne, *La conjecture de Weil II*, Théorème 4.1.1, with the usual spreading argument), weak Lefschetz and duality. For blowups, projective bundles, excess intersection, degeneracy loci and Chern characters see Fulton, *Intersection Theory*, in particular §§3, 6 and Chapters 14–15 and 18. In Section 2.2 only existence of a finite Waring bound for each fixed positive exponent is used. In Section 4.2 we use the first fundamental theorem for the two-dimensional symplectic group in characteristic zero.

For the standard conjectures and their classical implications see Kleiman, *The standard conjectures*, in *Motives*, Proc. Symp. Pure Math. 55 (1994). The names and numbering used for comparison in Section 1 refer to Ito, arXiv:math/0301201v3, Assumption 2.1 and Conjectures 2.4 and 2.6, and Milne, arXiv:2011.06563. For earlier abelian cases compare Ancona, *Standard conjectures for abelian fourfolds*, arXiv:1806.03216, and Koshikawa, arXiv:2202.03804, Lemma 2.2.

For a closer comparison, [*The rational Hodge conjecture for CM abelian varieties* (October 2026), Corollary 8.4, p. 50](https://mathcommunity.github.io/oai-math-revised/papers/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026/paper.pdf#page=50) states the ordinary rational Hodge standard conjecture and numerical–homological agreement for all abelian varieties, using the CM Hodge theorem proposed there and Milne's method. This is a stronger assertion in the abelian case as regards comparison of equivalences. We do not assume that argument, claim priority for ordinary abelian positivity or derive that comparison here. The present proof addresses arbitrary varieties under the lower-dimensional condition (E) for strict numerical signs, as well as the unconditional assertion (A).

For context on the rational-to-real issue see also the preprint *The Climb to the Motives*, hexagon:2612.02985v2, Example 14.8 and Lemma 16.8. The real step needed here occurs in Section 3.2 on a fixed variety. The later variation of several real factors in Section 9.2 uses the sign already obtained at rational ample classes.
