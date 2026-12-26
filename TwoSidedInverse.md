# A two-sided estimate for inverse Lefschetz intersections

Paper proof. This note supersedes the one-sided method for applications under a dimension condition and gives a shorter proof of real hard Lefschetz under B. We use only Sections 1–2 of RationalBlowupPropagation.md, in particular its unconditional Waring bound for a fixed very ample power. No divisorial Tate input is used in the proof of the estimate.

Work over an algebraically closed field of any characteristic. Use geometric etale cohomology over \(\mathbf Q_\ell\) at a fixed invertible prime, suppressing Tate twists where harmless. All varieties below are smooth connected projective. On X of dimension n fix \(r\ge0,\ d=n-2r>0\). For a rational algebraic cycle z of dimension r and a rational ample class L write
\[
 b_j(L,z)=\int_X (L^jz)\,(L^{d+2j})^{-1}(L^jz),\qquad 0\le j\le r.
\]
The inverse is on full cohomology, not on cycles. There is no sign in this notation.

**Theorem 1.** On a compact subset of the real ample cone, fix a smooth connected r-dimensional subvariety with class z. Then all \(b_j(L,z)\) are bounded in **absolute value** on the rational ample L for which all these scalars are rational. For \(j>0\) the same argument uses the fixed product constructions below. For an arbitrary rational cycle z the conclusion holds if the bilinear versions on the pair \(z,H^{n-r}\) are rational for every j, with H a fixed very ample divisor.

**Theorem 2.** Put \(C_\ell^j(X)=\operatorname{span}_{\mathbf Q_\ell}\operatorname{cl}(\operatorname{CH}^j(X)_{\mathbf Q})\). If
\[
 \dim C_\ell^j(X)=\dim C_\ell^{n-j}(X)\qquad (0\le j\le r),
\]
then hard Lefschetz holds on real numerical classes up to codimension r at every real ample polarization. This dimension hypothesis is equivalent to surjectivity on the indicated spans for just one rational ample class. It is automatic under D and does not require a hypothesis on equivalences on any power of X.

**Theorem 3.** B at one rational polarization implies inverse Lefschetz correspondences for every real ample polarization on full cohomology, as in the earlier RealLefschetz.md, now without a motivic semisimplicity argument or an odd-degree sign computation.

## 1. A scalar blowup trick

For \(V^{2m+1}\), \(m\ge1\), let z be the class of a smooth connected m-dimensional center Z. Write \(\epsilon=(-1)^m\), \(b=\epsilon\int zL^{-1}z\). We first show that b is locally bounded above at rational ample L where b is rational. There are no other rationality requirements.

Blow up Z with exceptional divisor E. For \(L_a=\pi^*L-aE\), eliminating the exceptional block of cup product in degree \(2m\) gives the rank-one update
\[
 L-\epsilon w z\otimes z,\qquad
 w=\frac{a^{m+1}}{P(L,a)},\qquad
 P(L,a)=\int_Z\sum_{j=0}^m(-a)^j c_j(N_{Z/V})L^{m-j}.
\]
See Section 1 of the preceding blowup note for the calculation. Near any real ample point fix a small positive rational \(a_*\) so that \(0<a\le a_*\) gives ampleness, positive P and strict increase of w in a, uniformly for L in a compact neighborhood. The number \(w(L,a_*)\) is bounded below by a positive constant.

**Fix one rational L** there with b rational. Suppose \(b w(L,a_*)\ge1\). Then \(1-bw=0\) at some \(a_0\in(0,a_*]\). A rational crossing is impossible by hard Lefschetz and back substitution with the base vector \(L^{-1}z\). For an irrational crossing test powers
\[
 D^{m+1},\quad D=c\pi^*L-E,\qquad c\gg1.
\]
The testing divisor is allowed to depend on this fixed L, since only a varies in the pole argument.

For \(u=D^{m+1}\), solve the exceptional outputs with zero base input to get e exceptional with \(u-L_a e=\pi^*u_0\). Then \(u_0=c^{m+1} L^{m+1}+\lambda z\), where \(\lambda\) has degree at most m in c and coefficients rational functions of a regular at \(a_0\). This follows from the blowup formula, since the only base contribution from the eliminated outputs is a multiple of z. The same calculation makes e rational algebraic at rational arguments. For rational \(0<a<a_0\), the signed inverse value on u is
\[
 \epsilon\int u e+\epsilon\int u_0 L^{-1}u_0+
 \frac{w}{1-wb}\left(\int zL^{-1}u_0\right)^2 .
\]
This is the symmetric rank-one inverse formula, using orthogonality of exceptional and base classes in complementary degrees. The first two terms are bounded at the crossing. All the terms are rational at rational a because \(L^{-1}L^{m+1}=L^m\) and b is rational. The parenthesis has leading coefficient \(\int z L^m>0\) as a polynomial in c at the crossing. Fix c sufficiently large and divisible to make D very ample and this value nonzero. The last term now goes to positive infinity along rational \(a\uparrow a_0\), contradicting the power bound on the fixed blowup. Thus \(b<1/w(L,a_*)\), as claimed. Notice in particular why a very ample power on the original V need not be added to the list of rational tests here.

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
The resulting top pairing coefficient is the square of this multiplier times the denominator. Shorter strings give smaller indices. Thus the linear transformation has a triangular submatrix with nonzero diagonal. Boundedness of all \(t_j\) by (6) implies boundedness of all \(s_a\) and hence of all \(b_j\). The case of dimension one is immediate from degree.

For arbitrary z one can assume \(r\ge1\), the case \(r=0\) being immediate. As in Section 1 of RealLefschetz.md one can realize the classes
\(\lambda z+\mu H^{n-r}\)
by smooth connected centers for fixed nonzero rational \(\lambda\) and unboundedly many distinct rational \(\mu\). More explicitly, represent an integral multiple of the cycle by the sum of the classes of its structure sheaves in \(K_0\), with integral signs. Its Chern character starts in degree \(n-r\) with that multiple of z. Realize it as a bundle minus a sum of twists by H by embedding the subtracted bundle into such a sum and adding its cokernel. Add trivial factors to ensure rank at least \(n-r\). Upon high twist by H, Newton's formula gives the indicated Chern class with constant nonzero coefficient of z and a polynomial in the twist of positive leading coefficient multiplying \(H^{n-r}\). The general rank-drop loci are smooth by the first jet dimension count \(2(n-r+1)>n\) for double drops and \(n+1>n\) for nontransverse simple drops. For connectedness apply the Koszul resolution on the product with the space of linear relations on the sections. By Serre vanishing, duality and the negative twists on projective space the nontrivial terms contribute only in total degrees at least r, exactly as in the companion note. Now interpolate the quadratic inverse values at three different \(\mu\)'s. All tails are rational on this list by hypothesis. This proves Theorem 1.

## 4. Numerical hard Lefschetz from dimensions

The \(\mathbf Q_\ell\)-span of algebraic cohomology in degree \(2j\) maps onto \(N^j(X)_{\mathbf Q}\otimes\mathbf Q_\ell\) by pairing with complementary rational cycles. This is well defined by finite-dimensional perfect numerical duality and compatibility of the cycle map with products. The maps commute with multiplication by rational divisors. Under the dimension hypothesis in Theorem 2, every complementary power up to r is a bijection on the spans for every rational ample L, by full hard Lefschetz and equality of dimensions. Its numerical quotient is surjective, hence bijective, with a rational inverse. For any rational cycle z as above, every inverse in \(b_j\) lands in the algebraic span, so its numerical image is precisely the rational numerical inverse. All the scalar intersections in Theorem 1, including its mixed tests, are therefore rational.

Choose complementary dual rational numerical bases. The matrix of \(b_0(L,-)\) in the dimension-r basis is the inverse of the matrix of \(\int_X xyL^d\) in the codimension-r basis. Theorem 1 applied to the basis and pairwise sums bounds its entries locally uniformly at rational L. A continuous finite-dimensional matrix cannot tend to a singular matrix along a sequence with bounded inverses. Real hard Lefschetz on these numerical classes follows by density, in every degree up to r. This proves Theorem 2. In particular this does not require algebraic inverses with rational coefficients on actual classes. Under D the real form on numerical classes is the one on actual rational cycle classes extended to real scalars. The primitive signs propagate from any initial polarization by the continuous primitive splitting.

For fivefolds and \(r=2\) the only additional dimension equality beyond divisors versus one-cycles is that of the algebraic spans in \(H^4\) and \(H^6\). Even **without** this equality, if D for one-cycles is available and a smooth surface class z is fixed, the only rationality question in the bound is \(b_0\) itself: \(Lz\) is a one-cycle, so \(b_1\) is rational by the degree-one case and \(b_2\) by degree. This is not a proof of D for surfaces on a fivefold.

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
                    =\binom{2d}{d} L^d P_i .                           \tag{7}
\]
This identity holds numerically. The operator on the left is invertible from \(N^i(X^2)\) to \(N^{2n-i}(X^2)\) for every real ample L by Theorem 2. Therefore (7) and \(B_i=T_i+L B_{i-2} L\) extend \(B_i\) continuously to every real ample L by induction on i. By density the two inverse identities survive numerically, with the Künneth projectors on the appropriate sides. For \(i=n\) there is nothing to prove.

Finally lift a real numerical inverse to a real linear combination of rational cycles between the same projectors. The errors in both inverse identities are numerically zero endomorphisms supported on single pure cohomological degrees. All positive powers of such an error have zero trace on its one degree by the correspondence trace formula, since the alternating trace differs from this trace by only a sign. This holds by multilinearity in \(\mathbf Q_\ell\otimes_{\mathbf Q}\mathbf R\), not just after one complex specialization. Thus Newton identities and Cayley–Hamilton over this commutative ring make both errors nilpotent. Finite geometric series correct them to an actual inverse with real algebraic coefficients. This proves Theorem 3, including after specialization via any field embedding of \(\mathbf Q_\ell\) into \(\mathbf C\). No Hodge sign hypothesis, common lift, or D is used here.

## Comparison

The one-sided estimate and a propagation theorem under D are in the preceding blowup note. The present square identity strengthens that estimate to an absolute bound with a rationality condition on the listed scalars only. It also removes all assumptions on equivalences from the elementary dimension criterion and avoids a trace-sign argument on moving numerical summands. The main unresolved issues are supplying the first algebraic inverses in general and establishing the first Hodge standard signs.
