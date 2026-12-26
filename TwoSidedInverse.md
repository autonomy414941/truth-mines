# A two-sided estimate for inverse Lefschetz intersections

Paper proof in arbitrary characteristic. The arguments for the main results require neither the divisorial Tate conjecture nor a common lift. The key inputs are Deligne's hard Lefschetz theorem for rational ample classes (Weil II, 4.1.1), the projective bundle, blowup and Chern class formulas (Fulton, Intersection Theory, Chapters 3, 6, 14–15), very ample Bertini over an algebraically closed field, and Hilbert's theorem on Waring's problem. We use rational or real order only on scalars known to lie in these fields.

Work over an algebraically closed field of any characteristic. Use geometric etale cohomology over \(\mathbf Q_\ell\) at a fixed invertible prime, suppressing Tate twists where harmless. All varieties below are smooth connected projective. On X of dimension n fix \(r\ge0,\ d=n-2r>0\). For a rational algebraic cycle z of dimension r and a rational ample class L write
\[
 b_j(L,z)=\int_X (L^jz)\,(L^{d+2j})^{-1}(L^jz),\qquad 0\le j\le r.
\]
The inverse is on full cohomology, not on cycles. There is no sign in this notation.

**Theorem 1.** On a compact subset of the real ample cone, fix a smooth connected r-dimensional subvariety with class z. Then all \(b_j(L,z)\) are bounded in **absolute value** on the rational ample L for which all these scalars are rational. For an arbitrary rational cycle z the conclusion holds on rational ample L for which **every entry** of the two-by-two Gram matrix on \(z,H^{n-r}\) is rational for every j, with H a fixed very ample divisor. In other words, rationality here refers to both diagonal entries and the cross pairing.

**Theorem 2.** For \(0\le 2r\le n\) put \(C_\ell^j(X)=\operatorname{span}_{\mathbf Q_\ell}\operatorname{cl}(\operatorname{CH}^j(X)_{\mathbf Q})\). If
\[
 \dim C_\ell^j(X)=\dim C_\ell^{n-j}(X)\qquad (0\le j\le r),
\]
then hard Lefschetz holds on real numerical classes up to codimension r at every real ample polarization. This dimension hypothesis is equivalent to surjectivity on the indicated spans for just one rational ample class. It is automatic under D and does not require a hypothesis on equivalences on any power of X.

**Theorem 3.** B at one rational polarization implies inverse Lefschetz correspondences for every real ample polarization on full cohomology, without a semisimplicity or Hodge sign hypothesis.

**Corollary (Ito's real hard Lefschetz conjecture).** This proves T. Ito, *Weight-monodromy conjecture for p-adically uniformized varieties*, arXiv:math/0301201v3, Conjecture 2.4, with precisely his Assumption 2.1. In that statement odd Betti numbers vanish, and every even Betti number is the corresponding numerical rank. Ito's Lemma 2.3 identifies numerical classes tensored with \(\mathbf Q_\ell\) with the entire even cohomology. Indeed the rank of the rational intersection matrix bounds the algebraic span from below, and the ambient Betti number bounds it from above. Thus the dimension criterion of Theorem 2 holds in all degrees by Poincaré duality. Ito's real cohomology is exactly the real numerical space in the even degrees and zero in the odd ones. Theorem 2 gives precisely the asserted real isomorphisms, including for disconnected pure-dimensional varieties by taking direct sums (the Betti versus rank inequalities must be equalities separately). His Remark 2.8 on polarization change for Conjecture 2.6 is also addressed: once the primitive signs hold at any one ample class they hold at every real ample class by continuous nondegenerate primitive splitting on the convex ample cone. The first signs in Conjecture 2.6 are not proved here.

## 1a. Middle odd blowup calculation

Let V have dimension \(2m+1\), \(m\ge1\). Use the notation \(L^{-1}\) for the inverse of cup product \(H^{2m}(V)\to H^{2m+2}(V)\) when L is rational ample. Tate twists are implicit. Set \(\epsilon=(-1)^m\). We will bound the signed inverse values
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
The exceptional block is invertible for \(a\ne0,\ P_Z\ne0\): the same recursion solves any prescribed exceptional outputs, using only cup products, division by scalars and integration in top degree. In particular for algebraic inputs the elimination uses rational algebraic operations. Disjoint centers contribute additively. For a fiber of a smooth morphism near that fiber the normal bundle is trivial, so \(P_Z=\int_Z l^m\) is independent of a.

One other case will be useful. If instead the center has dimension \(m-1\), there is no coupling with the base at all, since \(H^{2m}(Z)=0\) and \(y_{m+1}=0\). The target exceptional indices are 2 through \(m+1\), the source indices 1 through m, and the equations are \(l y_i+a y_{i-1}\) with \(y_{m+1}=0\). They are invertible by back substitution for every nonzero a. This holds also for disconnected centers.

## 1b. An unconditional one-sided bound for powers

Fix any smooth projective V as above, a very ample divisor H and a compact neighborhood of a real ample class, small enough to lie in the ample cone. For **all rational ample L there for which the number is rational**, the numbers \(b_L(H^{m+1})\) are bounded above. No conjecture is assumed here.

Take \(m+2\) general sections of H. Their common zero set C is smooth of dimension \(m-1\), and blowing it up gives a morphism \(f:V'\to\mathbf P^{m+1}\). A general fiber is the strict transform of the intersection of \(m+1\) general members of the subsystem. It is smooth and connected of dimension m and maps isomorphically to that intersection since C is Cartier on it. For these assertions one can first choose \(m+1\) general hyperplanes with smooth connected intersection by Bertini, then a last transverse one. The fiber over the corresponding coordinate point is the stated intersection by the graph equations for a regular sequence, including along the exceptional divisor. Since the source and target are smooth and the fiber has the expected dimension at each of its points, miracle flatness gives flatness there. The smooth fiber criterion and properness give smoothness over an open neighborhood. Semicontinuity of the dimension of global functions gives geometric connectedness after shrinking. All those fibers have the same class
\[
 z'=(\pi^*H-E_C)^{m+1},\qquad \pi_*z'=H^{m+1}.
\]
Choose a fixed sufficiently small rational \(a>0\) so that \(L'=\pi^*L-aE_C\) remains ample throughout the neighborhood. Such uniform choices below follow by compactness, relative ampleness of the negative exceptional divisor and convexity. By the dimension \(m-1\) calculation,
\[
 b_{L'}(z')=b_L(H^{m+1})+g(L),
\]
where g is a bounded rational-coefficient polynomial in L for this fixed a. In fact the base and exceptional summands pair orthogonally, and the exceptional inverse uses only powers of \(1/a\) and products with the restriction of L.

Suppose the left side takes arbitrarily large positive rational values. Fix \(g_{m+1}\) distinct smooth fibers, where \(g_{m+1}\) is a Waring bound for exponent \(m+1\). Put \(P=\int_{V'} z'(L')^m>0\). Write
\[
 \frac{P}{b_{L'}(z')}=\sum_i t_i^{m+1}
\]
with at most \(g_{m+1}\) positive rational summands. Indeed for a positive rational \(u/v\) apply Waring to \(uv^m\) and divide the bases by v, omitting zeros. In particular \(\max_i t_i\le(P/b_{L'}(z'))^{1/(m+1)}\), so all can be forced arbitrarily small simultaneously since P is bounded. Blow up just those fibers used in this sum. The class obtained by subtracting \(t_i\) times the corresponding exceptional divisors from the pullback of \(L'\) is ample. To justify independent small coefficients, choose a uniform small common coefficient for each subset of the finitely many centers. Vertices of the resulting small box on a given blowup are nef pullbacks from partial blowups, and its all-positive top vertex is ample. Every point with strictly positive coordinates is a convex combination giving positive weight to that vertex.

By (1), taking \(x=(L')^{-1}z'\) gives residual output \(z'(1-b_{L'}(z')\sum_i t_i^{m+1}/P)=0\) exactly. Back substitution gives a nonzero kernel vector for cup product by a rational ample class on the final smooth projective blowup, contradicting hard Lefschetz. This proves the bound.

## 1c. A pole argument for any smooth connected center

Keep the notation of Section 1a, with m-dimensional Z, \(b=b_L(z)\) and
\(w=a^{m+1}/P_Z(L,a)\). We will bound b above on the rational ample locus where this scalar is rational, without assuming the rationality of any other tests on V. Near any real ample point fix a small positive rational \(a_*\) so that \(0<a\le a_*\) gives ampleness, positive P and strict increase of w in a, uniformly for L in a compact neighborhood. The number \(w(L,a_*)\) is bounded below by a positive constant.

**Fix one rational L** there with b rational. Suppose \(b w(L,a_*)\ge1\). Then \(1-bw=0\) at some \(a_0\in(0,a_*]\). A rational crossing is impossible by hard Lefschetz and back substitution with the base vector \(L^{-1}z\). For an irrational crossing test powers
\[
 D^{m+1},\quad D=c\pi^*L-E,\qquad c\gg1\text{ sufficiently divisible to clear the denominator of }L.
\]
The testing divisor is allowed to depend on this fixed L, since only a varies in the pole argument.

For \(u=D^{m+1}\), solve the exceptional outputs with zero base input to get e exceptional with \(u-L_a e=\pi^*u_0\). Then \(u_0=c^{m+1} L^{m+1}+\lambda z\), where \(\lambda\) has degree at most m in c and coefficients rational functions of a regular at \(a_0\). This follows from the blowup formula, since the only base contribution from the eliminated outputs is a multiple of z. The same calculation makes e rational algebraic at rational arguments. For rational \(0<a<a_0\), the signed inverse value on u is
\[
 \epsilon\int u e+\epsilon\int u_0 L^{-1}u_0+
 \frac{w}{1-wb}\left(\int zL^{-1}u_0\right)^2 .
\]
This is the symmetric rank-one inverse formula, using orthogonality of exceptional and base classes in complementary degrees. The first two terms are bounded at the crossing. All the terms are rational at rational a because \(L^{-1}L^{m+1}=L^m\) and b is rational. The parenthesis has leading coefficient \(\int z L^m>0\) as a polynomial in c at the crossing. Fix c sufficiently large and divisible to make D ample integral and this value nonzero. Take a very ample positive multiple of D if necessary, multiplying the inverse value by the square of the corresponding power of that fixed integer. The last term now goes to positive infinity along rational \(a\uparrow a_0\), contradicting the power bound on the fixed blowup. Thus \(b<1/w(L,a_*)\), as claimed. Notice in particular why a very ample power on the original V need not be added to the list of rational tests here.

## 2. Reduction to a single cup product

For arbitrary d put \(h=d-1\), \(V=X\times\mathbf P^h\), \(M=L+y\) with y the projective hyperplane, and \(m=r+h\). For the pullback of z the inverse image under M is
\[
 \sum_{i=0}^{h}(-L)^{h-i} x\,y^i,\qquad x=(-1)^h(L^d)^{-1}z.
\]
This follows by telescoping. Hence its signed inverse value is \((-1)^r b_0(L,z)\). For a smooth connected z the product center is smooth connected, giving an upper bound on this number by Section 1 (degree on a curve is immediate).

## 3. The square gives an exact sum of squares

First work on an odd-dimensional V as in Section 1, writing M for the ample polarization and u for the smooth center class. Use the primitive decomposition
\[
 u=\sum_{j=0}^m M^{j+1}p_j,\qquad
 p_j\in H^{2m-2j}(V),\quad M^{2j+2}p_j=0,\qquad
 t_j=\int_V p_j^2 M^{2j+1}.
\]
Thus \(\int_V u M^{-1}u=\sum_j t_j\). For \(D=M\boxplus M\) on \(V^2\) one has the identity over the coefficient field
\[
 \int_{V^2}(u\boxtimes u)(D^2)^{-1}(u\boxtimes u)
       =\sum_{j=0}^m\frac{j+1}{2}t_j^2.                               \tag{6}
\]
Here \(\boxplus\) denotes the sum of pullbacks and \(\boxtimes\) the external product.

For a pair of strings with indices a and b the computation is in
\[
 \mathbf Q[x,y]/(x^{2a+2},y^{2b+2}).
\]
These are the strings generated by \(p_a,p_b\), with x and y acting by M. Distinct primitive degrees are orthogonal under complementary products by primitivity. On each pair we invert \((x+y)^2\) from homogeneous degree \(a+b\) to \(a+b+2\) and seek the coefficient of \(x^ay^b\) in the inverse image of \(x^{a+1}y^{b+1}\). It is this coefficient times \(t_a t_b\) which contributes. If \(a>b\), both monomial bases in increasing y-degree run from 0 to \(2b+1\). The map is lower triangular with unit diagonal, so the coefficient at b from the target index \(b+1\) vanishes. The other inequality is symmetric. If \(a=b=j\) the ranges are 0 through \(2j\) and 1 through \(2j+1\). The matrix is tridiagonal with diagonal 2 and neighboring entries 1. Its size-k leading principal minor is \(k+1\) by the two-step recurrence. Thus the central inverse entry is \((j+1)^2/(2j+2)\), as asserted. This calculation also proves invertibility on each pair without a choice of primitive basis.

The product center is smooth connected of dimension \(2m\) on the \((4m+2)\)-fold \(V^2\). By Section 2 applied with exponent 2, the left side of (6) is bounded **above** where rational. Its sign in that reduction is positive since the dimension of the product center is even. Consequently all the \(t_j\) are bounded in absolute value wherever they are rational simultaneously. No order is taken on nonrational scalars.

Return to X and \(z\) from Theorem 1. Write
\[
 z=\sum_{a=0}^r L^{d+a}v_a,\qquad L^{d+2a+1}v_a=0,\qquad
 s_a=\int_X v_a^2 L^{d+2a}.
\]
By orthogonality \(b_j=\sum_{a\ge j}s_a\). Indeed multiplying z by \(L^j\) kills the earlier strings and inverting \(L^{d+2j}\) in the remaining ones replaces \(L^{d+a}\) by \(L^{a-j}\). All \(s_a\) are therefore rational under the hypothesis.

On \(V=X\times\mathbf P^{d-1}\) as in Section 2 put \(u=z\boxtimes1\). All the \(t_j\) in (6) are fixed rational linear combinations of the \(s_a\). To see this, for each a decompose the monomial \(x^{d+a}\) under multiplication by \(x+y\) in
\[
 \mathbf Q[x,y]/(x^{d+2a+1},y^{d}).
\]
The Lefschetz decomposition in this algebra is rational by the tensor string rule, or by hard Lefschetz on the product of projective spaces and rational linear algebra. Top coefficient extraction multiplies the answer by \(s_a\). Different a contribute orthogonally. The longest string has length in steps \(2d+2a-1\), giving index \(j=d+a-1\) on V, with nonzero coefficient in the induced linear combination. Indeed its projection is onto the power \((x+y)^{d+a}\), with multiplier
\[
 \frac{[x^{d+2a}y^{d-1}]\,x^{d+a}(x+y)^{d+a-1}}
      {[x^{d+2a}y^{d-1}]\,(x+y)^{2d+2a-1}}>0.
\]
The resulting coefficient of \(s_a\) in \(t_{d+a-1}\) is the square of this multiplier times the denominator, explicitly \(\binom{d+a-1}{a}^2/\binom{2d+2a-1}{d-1}>0\). Shorter strings give smaller indices. Thus the linear transformation has a triangular submatrix with nonzero diagonal. Boundedness of all \(t_j\) by (6) implies boundedness of all \(s_a\) and hence of all \(b_j\). The case of dimension one is immediate from degree.

For arbitrary z one can assume \(r\ge1\), the case \(r=0\) being immediate. One can realize the classes
\(\lambda z+\mu H^{n-r}\)
by smooth connected centers for fixed nonzero rational \(\lambda\) and unboundedly many distinct rational \(\mu\). To check this, put \(k=n-r\). Represent a multiple of z by an integer combination of integral codimension-k subvarieties. The corresponding combination of structure sheaves in \(K_0(X)\) has Chern character zero below k and degree-k Chern character equal to that multiple of z by the leading-term formula for the Chern character. Since X is smooth projective, write this class as a difference of vector bundles. Embed the subtracted bundle into a sum of positive twists by H (by global generation of a high twist of its dual), replacing it in the difference by this sum and adding the locally free cokernel to the positive bundle. Add trivial factors on both sides if necessary. Now the positive bundle G has rank \(R\ge k\). For large t Newton's identities give the indicated expression for \(c_k(G(tH))\), with coefficient of z equal to the chosen multiple times \((-1)^{k-1}(k-1)!\) and the leading term in \(\mu\) equal to \(\binom Rk t^k\).

Take \(R-k+1\) general sections of \(G(tH)\). For all large t the evaluation to first jets is surjective everywhere, for instance by taking products of generating sections of \(G((t-1)H)\) with sections of the very ample H. A rank drop by two has codimension \(2(k+1)>n\) in the space of values, and a simple rank drop with non-surjective normal derivative has codimension \(k+(n-k+1)=n+1\) in first jets. Hence the degeneracy locus is smooth of codimension k by the incidence dimension count. Its class is the indicated Chern class by the degeneracy locus formula and has positive degree for large t.

To check connectedness, the incidence of a linear relation on \(X\times\mathbf P^{R-k}\) is a regular zero scheme of \(G(tH)\boxtimes\mathcal O(1)\). It is isomorphic to the degeneracy scheme, since a nonzero minor of size \(R-k\) locally solves for the unique relation in a projective chart and leaves exactly the maximal minor equations. In the Koszul resolution, the term in position \(-j\), \(j>0\), has no cohomology below \(n+R-k\), by duality and Serre vanishing on X for the finitely many exterior powers, and the negative twists on projective space. This includes the point case. Thus the lowest possible total degree of a nontrivial term is \(n+R-k-R=r\ge1\), proving that the locus has only constant global functions. Connectedness is needed to keep the centers in the specified span. Now interpolate the quadratic inverse values at three different \(\mu\)'s. All tails are rational on this list by hypothesis. This proves Theorem 1.

## 4. Numerical hard Lefschetz from dimensions

The \(\mathbf Q_\ell\)-span of algebraic cohomology in degree \(2j\) maps onto \(N^j(X)_{\mathbf Q}\otimes\mathbf Q_\ell\) by pairing with complementary rational cycles. This is well defined by finite-dimensional perfect numerical duality (Kleiman's finiteness theorem for numerical equivalence, or directly the rank bound on rational intersection matrices by the Betti number) and compatibility of the cycle map with products. The maps commute with multiplication by rational divisors. Under the dimension hypothesis in Theorem 2, every complementary power up to r is a bijection on the spans for every rational ample L, by full hard Lefschetz and equality of dimensions. Its numerical quotient is surjective, hence bijective, with a rational inverse. For any rational cycle z as above, every inverse in \(b_j\) lands in the algebraic span, so its numerical image is precisely the rational numerical inverse. All the scalar intersections in Theorem 1, including its mixed tests, are therefore rational.

Choose complementary dual rational numerical bases. The matrix of \(b_0(L,-)\) in the dimension-r basis is the inverse of the matrix of \(\int_X xyL^d\) in the codimension-r basis. Theorem 1 applied to the basis and pairwise sums bounds its entries locally uniformly at rational L. A continuous finite-dimensional matrix cannot tend to a singular matrix along a sequence with bounded inverses. Real hard Lefschetz on these numerical classes follows by density, in every degree up to r. This proves Theorem 2. In particular this does not require algebraic inverses with rational coefficients on actual classes. Under D the real form on numerical classes is the one on actual rational cycle classes extended to real scalars. The primitive signs propagate from any initial polarization by the continuous primitive splitting.

For fivefolds and \(r=2\) the only additional dimension equality beyond divisors versus one-cycles is that of the algebraic spans in \(H^4\) and \(H^6\). Even **without** this equality, if D for one-cycles is available and a smooth surface class z is fixed, the only rationality question in the bound is \(b_0\) itself: \(Lz\) is a one-cycle, so \(b_1\) is rational by the degree-one case and \(b_2\) by degree. The degree-one input follows from the classical Lefschetz theorems in characteristic zero and in positive characteristic from the recent preprint *The Tate conjecture for divisors in positive characteristic* (19 December 2026, Main Theorem), whose proof has not been independently checked here. Indeed after descent to a finitely generated field the inverse of a one-cycle by a complementary Lefschetz power is invariant with its divisor twist, hence in the span of divisors. This does not prove D for surfaces on a fivefold.

## 5. Full cohomology under B

Let X have dimension n and satisfy B at one rational ample class. We use its standard consequences that the cohomological Künneth projectors are algebraic, B holds at all rational ample classes, and B holds on the square with sum polarization. For example the polarization change follows by normalizing the new complementary power on a pure summand by a fixed inverse. Its characteristic polynomial is rational by traces of powers, using the algebraic Künneth projectors. Rational hard Lefschetz and Cayley–Hamilton then give an algebraic inverse. The product follows by adding the algebraic lowering operators and using the tensor rule for strings. These are the usual Lefschetz standard conjecture implications of Kleiman.

Thus on the square the dimension hypothesis of Theorem 2 holds in all degrees, since inverse correspondences preserve algebraic spans. The following argument avoids semisimplicity and treats even and odd cohomology simultaneously. Use correspondences acting by pullback from the first factor and pushforward to the second. Multiplication of a class on the square by \(L\boxplus L\) represents the sum of right and left composition by L, of even degree.

For rational ample L let \(B_i(L)\in N^i(X^2)\) denote the numerical class of the inverse to \(L^{n-i}\) on \(H^i\), projected to act only from \(H^{2n-i}\) to \(H^i\). Write \(d=n-i\), and for \(0\le i<n\) put
\[
 P_i=\pi_i-L B_{i-2} L^{d+1},\qquad T_i=B_i-L B_{i-2}L,
\]
with a negative-index term zero. These equalities can first be read in homological correspondences. The first is the primitive projector and the second is \(P_i B_i\), the primitive part of the inverse. We have \(L^{d+1}T_i=T_i L^{d+1}=0\). The first follows by primitivity, the second because \(T_i\) kills \(L^{d+1}H^{i-2}\), also directly from its formula. Hence
\[
 (L\boxplus L)^{2d}T_i=\binom{2d}{d}L^d T_i L^d
                    =\binom{2d}{d} (p_2^* L)^d\!\cdot P_i .                           \tag{7}
\]
Here \(p_2\) is the second projection. This identity holds numerically. The operator on the left is invertible from \(N^i(X^2)\) to \(N^{2n-i}(X^2)\) for every real ample L by Theorem 2. Therefore (7) and \(B_i=T_i+L B_{i-2} L\) extend \(B_i\) continuously to every real ample L by induction on i. By density the two inverse identities survive numerically, with the Künneth projectors on the appropriate sides. For \(i=n\) there is nothing to prove.

Finally lift a real numerical inverse to a real linear combination of rational cycles between the same projectors. The errors in both inverse identities are numerically zero endomorphisms supported on single pure cohomological degrees. All positive powers of such an error have zero trace on its one degree by the correspondence trace formula, since the alternating trace differs from this trace by only a sign. This holds by multilinearity in \(\mathbf Q_\ell\otimes_{\mathbf Q}\mathbf R\), not just after one complex specialization. The rational homological correspondence space embeds into the cohomological Hom space by Künneth and Poincaré duality. This stays injective after tensoring over \(\mathbf Q\) with \(\mathbf R\) by flatness. Thus Newton identities and Cayley–Hamilton over this commutative ring make both errors nilpotent. Finite geometric series correct them to an actual inverse with real algebraic coefficients. This proves Theorem 3, including after specialization via any field embedding of \(\mathbf Q_\ell\) into \(\mathbf C\). No Hodge sign hypothesis, common lift, or D is used here.

## Comparison

Classical polarization independence for B and the implication from algebraic Lefschetz on the square go back to Kleiman (see Theorem 4-1 in his account of the standard conjectures). They address rational ample classes. For real variation compare hexagon:2612.02985v2, Example 14.8 and Lemma 16.8, where a rational-to-real obstruction is illustrated and a lifted segment is treated. Koshikawa, arXiv:2202.03804, Lemma 2.2 treats the abelian case with exotic classes only in the middle degree. Li–Zheng, arXiv:2610.37650, work with polarized Hodge–Lefschetz structures. Here we exclude irrational poles under the stated scalar rationality conditions by the square identity and the rational blowup bound. Under B the numerical inverse then lifts over the full tensor coefficient ring. We assume neither a first Hodge standard sign nor a lift. Supplying a first algebraic inverse and proving the first primitive signs remain open.
