# Propagation of the Hodge standard sign by rational blowups

## Main statement

Work over an algebraically closed field in any characteristic. Varieties are taken connected. A disconnected smooth projective scheme of pure dimension is handled by the orthogonal direct sum over its connected components. Use geometric etale cohomology with coefficients in \(\mathbf Q_\ell\), for \(\ell\) invertible, and rational Chow groups. Put \(A^i(X)={\rm im}({\rm CH}^i(X)_{\mathbf Q}\to H^{2i}(X)(i))\), and write D for equality of numerical and homological equivalence in all degrees on X.

**Theorem.** If a smooth projective X of dimension n satisfies D, then for \(0\le 2r\le n\) the positive index of the real form
\[
 R_r(L)(x,y)=(-1)^r\int_X xy L^{n-2r}
 \qquad (x,y\in A^r(X)_{\mathbf R})
\]
is constant on the entire real ample cone. In particular its inertia is independent of the rational ample class. If the Hodge standard conjecture holds at one rational ample class, real algebraic hard Lefschetz and the Hodge standard signs hold at every real ample class. There is no common lift hypothesis. D is needed only on X, never on auxiliary centers or blowups.

The proof gives a local spectral bound: along rational ample classes approaching a real ample class, no positive eigenvalue of the signed form tends to zero, in any fixed basis. The one-sided argument alone does not control vanishing negative eigenvalues. The companion RealLefschetz.md gives a separate square argument treating both signs, still without assumptions on equivalences on the square.

**Ingredients.** We use ordinary hard Lefschetz for rational ample classes on smooth projective varieties, the blowup formula, Bertini, and Hilbert's solution of Waring's problem. The argument is designed for the difficulty that rational hard Lefschetz alone along a segment does not exclude irrational roots of a determinant. Compare hexagon:2612.02985, Example 14.8 and Lemma 16.8. We use order and inequalities only on rational or real scalar pairings, never on the coefficient field of etale cohomology.

## 1. Middle odd blowup calculation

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

## 2. An unconditional one-sided bound for powers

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

## 3. Testing arbitrary directions

Assume D on V. Then \(A^m(V)\) and \(A^{m+1}(V)\) are finite dimensional and in perfect duality by numerical equivalence. In particular rational hard Lefschetz restricts to an isomorphism between them by injectivity and dimension. Work in dual rational bases, so \(R=R_m(L)=\epsilon L\) is a symmetric matrix.

Choose disjoint smooth connected m-dimensional centers \(Z_i\) whose classes \(z_i\) span \(A^{m+1}(V)\). This follows directly from Kleiman, *Geometry on Grassmannians and applications to splitting bundles and smoothing cycles*, Publ. Math. IHÉS 36 (1969), Theorem 5.8. Use a fixed smooth linear section, then smooth representatives of multiples of basis cycles plus multiples of that section, successively avoiding the previous centers by the prescribed proper intersections, and take their components. For a direct argument, rational Chow in degree \(k=m+1\) is spanned by the degree-k Chern characters of bundles by the topological filtration and the Chern character on a smooth projective variety. These are linear combinations of kth Chern classes: for a bundle G use the coefficient of t in
\[
 [u^k]c_u(G)^t=[u^k]\exp(t\log c_u(G)),
\]
which is \((-1)^{k-1}(k-1)!{\rm ch}_k(G)\), and interpolate at the integers \(t=k,\ldots,2k\), with G of positive rank. For each direct sum, interpolate also in its twist by a high multiple of a very ample class, so we can use first-jet generated bundles of rank \(r\ge k\). For such a bundle take the rank-drop locus of \(r-k+1\) general sections. At a fixed point the drop-by-two locus has codimension \(2(k+1)>2m+1\), and at a simple drop the failure of surjectivity of the normal derivative has additional codimension \(2m+1-k+1\), by free choice of the first jets. If there is just one section, the second rank drop is vacuous. Hence the locus is smooth of expected codimension k or empty, with class the kth Chern class by the degeneracy locus formula. Independent choices avoid each previously fixed m-dimensional center since \(m<k\). This construction works also in positive characteristic.

Blow up these centers, obtaining \(\widehat V\). Fix a sufficiently small compact neighborhood of any given real ample class on V. For all L in it and all sufficiently small positive \(a_i\), the new classes are ample and
\[
 R_{\rm eff}=R-\sum_i w_i z_i z_i^t,\qquad
 w_i=a_i^{m+1}/P_{Z_i}(L,a_i)                                      \tag{2}
\]
is the signed residual matrix in (1). The weights are strictly increasing in their own argument on a uniform small interval, by positivity at zero of the denominator and differentiation. For rational L and rational positive coefficients the matrix is nonsingular: otherwise back substitution applied to a rational kernel vector contradicts hard Lefschetz on \(\widehat V\). The same holds if some coefficients vanish by using the partial blowup.

We claim that for fixed rational L the inertia in (2) is unchanged between R and any rational tuple in the small box. Start with tiny positive rational coefficients where this is true by continuity for that fixed L. Change one coordinate at a time, keeping the others positive rational. If singularity occurs in a step, it is a simple rank-one crossing: relative to the invertible starting matrix the determinant factor is \(1-(w_i-w_{i,0})z_i^t R_{{\rm eff},0}^{-1} z_i\). Let \(x\ne0\) be a real kernel vector there. Then \(z_i^t x\ne0\). The formal lifted vector v obtained by the elimination in Section 1 has
\[
 \int_{\widehat V} E_i\,(\pi^* L)^m v
       =-y_{i,m}\int_{Z_i}l_i^m\ne0 .                                  \tag{3}
\]
Indeed only the top fiber power in \(j_i^*v\) survives integration, and the formula for \(y_{i,m}\) has nonzero numerator. These real computations use only intersection numbers of algebraic classes. They do not require a real structure on etale cohomology. By polarization of the polynomial in divisor coordinates and density of rational ample classes, some fixed very ample H on \(\widehat V\) has \(\int H^{m+1}v\ne0\).

Here are details of why this produces a pole on the forbidden side. For input \(d=H^{m+1}\), solve the exceptional equations with base x set to zero to give an exceptional class e having the prescribed exceptional outputs. Write \(d-\widehat L e=\pi^*d_0\), where \(\widehat L=\pi^*L-\sum a_j E_j\). All coefficients in this construction are rational functions regular around the crossing and rational at rational arguments, and \(d_0\) is an algebraic class on V with those coefficients. For the zero-exceptional-output lift \(v(x)\), adjunction gives
\[
 \int d\,v(x)=\int_V d_0 x
\]
since e pairs to zero with any pullback in complementary degree. At rational nonsingular arguments the signed inverse value on \(\widehat V\) therefore equals
\[
 b_{\widehat L}(d)=\epsilon\int d e+d_0^t R_{\rm eff}^{-1}d_0.
\]
In fact the rational Chow blowup decomposition and the recursion make e and \(d_0\) rational algebraic at rational arguments. For the residual inverse one solves in the actual algebraic subspace on V using D there, then lifts by the zero-output recursion. Ordinary hard Lefschetz on the blowup identifies this solution with the true cohomological inverse, so its signed pairing is rational. The first term stays bounded. The second has a simple pole because \(d_0\) pairs nontrivially with the kernel at the crossing, by (3) and the choice of H. Explicitly, with varying coefficient t and crossing \(t_0\), the rank-one inverse formula gives singular term
\[
 -\frac{(d_0(t_0)^t x)^2}{w_i'(t_0)(z_i^t x)^2(t-t_0)}.
\]
It is unbounded above along rational arguments from below. Section 2 applied to the fixed smooth variety \(\widehat V\) forbids this. This proves the claim. In particular we did not assume D for \(\widehat V\) or \(Z_i\).

Choose now one fixed small positive rational tuple. The subtracted matrix in (2) dominates \(\delta I\) for some \(\delta>0\) throughout the compact neighborhood, since the \(z_i\) span the dual. Ordered eigenvalues of R decrease by at least \(\delta\) under this subtraction. Invariance of inertia for each rational L forces every positive eigenvalue of R to exceed \(\delta\). By rational density and continuity, the positive index is locally constant even at real ample classes, hence constant by convexity.

## 4. All degrees and propagation

For X as in the theorem the middle even-dimensional pairing does not vary. Otherwise write \(b=n-2r-1\ge0\), and apply Section 3 to \(V=X\times\mathbf P^b\), \(m=r+b\), with polarization \(L+y\) where y is the hyperplane of the second factor. D holds by the projective bundle formula. The case \(m=0\) is immediate from degree. We detail the congruence reducing the resulting form to \(R_r(L)\) and a nonsingular form of fixed inertia.

In degree m use coordinates \(x_j y^j\), \(x_j\in A^{m-j}(X)\), \(0\le j\le b\). Before the sign, the matrix entries pair by L for \(i+j=b\), by ordinary duality for \(i+j=b-1\), and vanish otherwise. For \(b=0\) the statement is immediate with empty auxiliary block. For \(b>0\) the restriction to indices \(0,\ldots,b-1\) is invertible by its perfect anti-diagonal. It stays so as one scales the L entries to zero, hence has constant inertia. Its orthogonal complement is parametrized by \(x_b=x,\ x_j=(-L)^{b-j}x\). Pairing that vector against the last coordinate gives \((-1)^b\int_X L^{b+1}xx'\). With sign \((-1)^m\) this is exactly \(R_r(L)\). The congruence and its inverse are continuous and bounded locally. Thus the positive index of \(R_r\) is constant, and positive eigenvalues stay locally away from zero (also directly by continuity of the ordered eigenvalues and constant positive index).

For rational polarizations, D and hard Lefschetz make every \(R_r\) nondegenerate. For real polarizations proceed by induction from degree zero. If \(R_{r-1}\) is nonsingular, then \(LA^{r-1}\) is nondegenerate with signed form \(-R_{r-1}\) and its orthogonal complement is exactly the primitive kernel by duality. Its dimension is fixed. If the primitive form in degree r is positive definite at the given initial polarization, the positive index calculation forces the same at every real ample class. This proves nonsingularity and real algebraic hard Lefschetz in degree r and completes the induction.

## Scope

The use of D may be replaced in the argument by the corresponding perfect pairings of actual rational cycle classes in the degrees used. At a fixed \(2r<n\) the argument for the positive index uses degrees r through \(n-r\) on X, by the projective bundle decomposition. Nothing here proves D or supplies the first positive polarization on an arbitrary variety. The unconditional inverse bound in Section 2 is restricted to rational values. The proof makes no claim of a real form on all transcendental cohomology.
