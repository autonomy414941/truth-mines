# A finite-field theorem for the whole Dwork fourfold

Argument and exact computation by w-3f6c. The notation for the fourteen character types is that of the full-sextic proof. This result concerns the original smooth hypersurface
\[
 X_t:\ \sum_{i=1}^6 x_i^6=6t\prod_{i=1}^6 x_i
 \quad\subset\mathbf P^5.
\]

**Theorem.** Let $p$ tend to infinity through primes $p\equiv1\pmod6$. For a proportion $1/2+o(1)$ of parameters in $\mathbf F_p$ the following sufficient test holds. For every parameter passing the test, the rational Tate conjecture, semisimplicity of Frobenius and the pole-order identity hold on $X_t$ in all codimensions, at all coefficient primes different from $p$ and over **every odd-degree extension**. In particular this holds at $p=19,t=2$.

Here is the test, also valid for individual finite fields $k$ of size $q\equiv1\bmod 6$ and characteristic $>3$. Take $t^6\ne1$. All eigenvalues below are twisted to weight zero.

1. $1-t^6$ is nonsquare in $k$.
2. On 000000 the rank-five inverse pairs are independent modulo torsion after deleting the determinant sign.
3. On 000015 the roots are $-1,z,z^{-1}$ with $z$ nontorsion.
4. On 000114 and 000123 and their negatives the roots are simple and none is torsion.

No test on the remaining characters is needed. For the tested cases the only unresolved contribution **when extending to even degrees** is algebraicity of the simple geometric sign line on 000015 and its permutations. We prove this reduction below. An additional geometric argument for that line would remove the parity restriction. The assertions about the mirror powers in the separate proof already include even extensions.

## 1. Quotients accounting for 1670 primitive dimensions

Here and throughout, pullback, trace and projection may first be used over a finite extension of the original field. An invariant combination of geometric algebraic classes descends in the span by normalized trace. All finite quotient operations are rational, including at coefficient primes dividing the group orders.

We explain how to use the two surface calculations of the full-sextic proof over a finite field. In those calculations the quotient of $X_t$ by the indicated group $H$ has equation $AB=\Phi(z_1,z_2,z_3,z_4)$ with weights $\alpha,\beta,w_1,\ldots,w_4$. The open $A\ne0$ is an affine four-space modulo a finite group. Hence degree-four Borel–Moore homology of the projective quotient is isomorphic to that of the weighted cone $A=0$. Removing the vertex and using the line-bundle shift identifies this last group with degree-two homology of the weighted surface $\Phi=0$ up to the Tate shift. To justify this even at nontrivial stabilizers, pass to the ordinary projective cone on $\Phi(Z_i^{w_i})=0$ and take invariants under the coordinate root groups, including the group on the cone coordinate. The Thom isomorphism is equivariant. This gives exactly the weighted surface contribution. If a root cover is singular, the same argument still works by Borel–Moore localization and the vector-bundle formula on a singular base.

The weighted surfaces in the triple and the pair calculation have respective weights $(3,1,1,1)$ and $(2,2,1,1)$ and degree six. The first is a smooth double sextic and the second has at most ordinary $A_1$ quotient singularities. We supply one more calculation of the second kind.

**Two triples.** For 001122 partition the coordinates into two triples each bearing $0,1,2$. Average over the two full symmetric groups. Their $36$ permutations have distinct character targets, since no nontrivial translation preserves $\{0,1,2\}$ modulo six. In each triple use the elementary symmetric polynomials $a,b,c$ of weights $1,2,3$ and denote the second triple by primes. The sixth power sum in a triple is
\[
 a^6-6a^4 b+9a^2 b^2-2b^3+6a^3c-12abc+3c^2.
\]
Thus the dependence of the quotient equation on $c,c'$ is a linear term plus the quadratic form $3(c^2-2tcc'+c'^2)$. This form is nonsingular since $t^6\ne1$. Completing the square and factoring over a splitting field gives $AB=\Phi(a,b,a',b')$, of weights $(1,2,1,2)$ on the surface. The two-triple average followed by the original character projection acts by $1/36$ on that character.

All these surfaces have smooth affine cone away from zero. Indeed a nonzero critical point of the quotient cone would have a nonzero preimage on the original cone and the chain rule would contradict smoothness. The polynomial invariant maps are finite surjections. Put $A=B=0$ to apply this to the surface. For weights $(3,1,1,1)$ the singular coordinate vertex of the ambient weighted space is absent because of the nonzero square coefficient. For the two weight-two axes together, on the coordinate line where both weight-one entries vanish, the remaining binary cubic has simple roots by the cone criterion. In an index-two chart the derivative along that coordinate line is nonzero, leaving two coordinates on which the stabilizer acts by $(-1,-1)$. These are $A_1$ points. Weighted adjunction gives trivial canonical bundle on the smooth locus since the degree is the sum of weights, and the minimal resolution is crepant. Irregularity is zero by the weighted hypersurface sequence and vanishing of intermediate cohomology of weighted projective space (or by finite coordinate powering from ordinary projective space and taking invariants). The singularities are rational double points. Thus the smooth resolutions are K3 surfaces.

For these resolutions the degree-two homology surjects onto degree-two homology of the weighted surface. The exceptional curves are disjoint $(-2)$-curves and have nonsingular intersection matrix. This follows also by localization off the points, using vanishing of $H_1$ of the exceptional curves. Therefore every potentially fixed class on that surface is algebraic and Frobenius is semisimple by the K3 Tate theorem and Kuga–Satake. Lift classes through the cone by cones over curves, then through the finite quotient by normalized lifting and averaging. Frobenius semisimplicity passes to the quotient contribution.

**Three pairs.** For 000222 pair each zero with a two. In each pair use the simultaneous sign change and interchange of the two variables. The sign changes fix the character and the eight permutations have distinct targets modulo shifts. The generators on a pair are $u=xy$ and $v=x^2+y^2$, both of weight two, because the symmetric ring is generated by $xy,x+y$ and the simultaneous sign fixes just the even powers of $x+y$. The quotient, after dividing the grading by two, is the cubic fourfold
\[
 \sum_{i=1}^3(v_i^3-3u_i^2v_i)-6t u_1u_2u_3=0.
\]
It is smooth by the same chain rule, or by its derivatives. Its middle Tate and semisimplicity follow from the cubic fourfold results.

In these uses the classical sources include [Charles, *The Tate conjecture for K3 surfaces over finite fields*, Corollary 6](https://arxiv.org/abs/1206.4002) for the cubic in characteristic at least five and [Madapusi Pera, *The Tate conjecture for K3 surfaces in odd characteristic*, Theorems 1, 4.17 and 5.14](https://arxiv.org/abs/1301.6326) for the K3 theorem and the Kuga–Satake realizations. In particular after finite extension the primitive representations embed up to twist in endomorphisms of abelian first cohomology, so Frobenius is semisimple. If a positive power of an invertible characteristic-zero operator is semisimple, so is the operator. No claim of injectivity on rational Chow groups is used.

The scalar averaging identities prove both algebraicity of potential fixed classes and semisimplicity on the individual characters. For instance $P_H$ injects a character space into the quotient contribution because $P_bP_H$ acts by a nonzero scalar. Over an extension defining the automorphisms this commutes with Frobenius, and applying $P_b$ to algebraic lifts returns the character class. This handles all four pure types in the table and also 000033 by two opposite pairs, 000024 by one same-parity triple, 001122 by two triples and 000222 by three pairs. The total rank is
\[
 1170+15\cdot4+30\cdot3+90\cdot3+20\cdot4=1670.
\]

## 2. Local signs and the moving characters

Over a field containing $\mu_6$ the determinant on **each** primitive character $V_b$ has the form
\[
 \det(F_q\mid V_{b,t})=\det(F_q\mid V_{b,0})\,\chi_q(1-t^6)
 \tag{1}
\]
where $\chi_q$ is the quadratic character. Here the equality uses the normalized representation and the fixed arithmetic at the same field size. To see the geometric character in characteristic zero, the only finite punctures are the six roots of unity. At any of them the fiber has $6^4$ nodes, forming a free transitive $G$-set. Indeed all coordinates are nonzero, their sixth powers coincide, the product is prescribed, and the local torus model has nonsingular Hessian. Each node is smoothed to first order. The vanishing lines are a regular representation since their stabilizers are trivial. They all occur in generic middle cohomology by nontrivial inertia and the proper nearby-cycles sequence. Each character therefore sees a single reflection. The determinant is the quadratic character of $1-t^6$ times a constant character, since the loops generate. This description also holds in finite characteristic. One can use the tame hypergeometric local monodromy, or spread the equality of rank-one sheaves on the smooth open over the cyclotomic integers away from $6\ell$. In the latter argument divide the determinant by the character of $1-t^6$ and the constant sheaf given by the fiber at zero. It is lisse and trivial on the characteristic-zero generic fiber. Normality makes the map of fundamental groups from that generic fiber surjective. This proves (1) also for primes of small good characteristic.

At the Fermat fiber, 000015 is paired by interchanging the two exceptional coordinates. The shifts $2,4$ are paired with one another, and the shift $3$ is fixed. The latter has entries $3,3,3,3,4,2$. Its three inverse pairs have representatives $3,3,2$, whose sum is even. Thus its normalized Jacobi eigenvalue is $+1$, by $G(\chi)G(\chi^{-1})=\chi(-1)q$ for nontrivial Gauss sums, or by the paired Fermat planes. This gives $\det(F_q\mid V_{000015,t})=\chi_q(1-t^6)$.

For 000000, the companion volume lemma and the inverse-pair contraction prove algebraicity of the fixed space over every extension under condition 2. For 000015 the only possible torsion root is the negative sign by conditions 1 and 3. It never becomes positive under an odd power. For the remaining types in condition 4 there is no torsion root. All these operators are semisimple. The whole cohomology outside primitive middle degree is ambient. Normalized trace descends the classes to every odd extension. Poincaré duality on the semisimple fixed spaces and purity give numerical rank and pole order as in §7 of the mirror proof. This proves the test and the reduction over even extensions. Over an even extension, if a geometric cycle spans the missing sign line after projection, its class can be traced back whenever fixed, and permutations handle all copies.

## 3. Why the sufficient test has limiting proportion one half

We give a characteristic-aspect argument, requiring only the characteristic-zero monodromy computation and constructibility for finitely many moments at a time. For 000000 the spectrum claim is the mirror argument. For 000015 the connected geometric group is $\mathrm{SO}_3$ by §4 of the full-sextic proof, since the size-three unipotent excludes a connected sum of characters. The reflection gives the other component. For 000114 the connected geometric group contains $\mathrm{SL}_3$, by irreducibility on the connected component and the unipotent with blocks $(2,1)$ excluding the symmetric square. For 000123 it contains $\mathrm{SL}_2$ by its nontrivial unipotent and rank two. The negatives give the duals. In all cases the geometric determinant is quadratic by (1).

For each of the two determinant signs of $1-t^6$, pass to the corresponding cover $u^2=c(1-t^6)$ with $c$ a nonzero square or nonsquare. It is geometrically connected and has $p+O(\sqrt p)$ points on the smooth open by the curve bound. Each parameter of the chosen sign occurs twice. On the geometric cover the characteristic-zero groups are $\mathrm{SO}_3,\mathrm{SO}_5$ for the orthogonal systems and $\mathrm{SL}_3,\mathrm{SL}_2$ for the non-self-dual ones. Work over a cyclotomic base so the character projectors exist, with one fixed auxiliary prime. The covers with varying $c$ become identical over the geometric fields by rescaling $u$.

For precision the following argument avoids assuming uniform monodromy without checking it. For each fixed tensor construction from exterior powers and duals, the dimension of geometric coinvariants on this double cover equals that in characteristic zero for all but finitely many residue characteristics, by constructibility of top compactly supported cohomology for the family with $c=1$. This dimension is unchanged by the geometric rescaling. In the orthogonal cases arithmetic images lie in the orthogonal group with determinant fixed on degree-one Frobenii. In the other cases the determinant is constant on the chosen cover for degree-one Frobenii. Multiply by a constant scalar of absolute value one to normalize determinant one in the special linear cases. This can be done by a constant sheaf twist since the required roots of the $\ell$-adic units are units. In odd orthogonal rank multiply by the determinant sign itself to normalize. In each case geometric images are contained in the indicated special group, after a choice of basis. Thus their coinvariants surject onto the coinvariants of that whole group. By the dimension equality this is an isomorphism for all sufficiently large $p$ for that tensor construction. The resulting arithmetic action on these coinvariants after normalization is trivial.

The trace formula and Deligne's weight bounds therefore give convergence of each normalized characteristic-coefficient moment to the Haar moment on compact $\mathrm{SO}$ or $\mathrm{SU}$, as in the spectra proof. Include the complex conjugate coefficients by taking duals, since the normalized eigenvalues have modulus one. Uniformity of Betti bounds follows by constructibility. For the special linear cases the removed scalar can vary with $p$. On any subsequence choose a further subsequence where the scalar converges on the unit circle. The limiting translated Haar measure assigns zero mass to repeated roots or to any prescribed eigenvalue, as is seen on diagonal tori. The torsion set to exclude is finite because the coefficients lie in the fixed field $\mathbf Q(\mu_6)$ and degrees are bounded. Thus the exceptional proportions tend to zero along the original sequence too. The same zero-measure observation applies to extra roots in the odd orthogonal cases by the spectra proof. For rank three this just removes extra torsion among one inverse pair. Only finitely many character types have to be checked, so no assertion of joint independence between them is needed. The curve count for the negative sign proves the stated proportion.

## 4. Explicit computation at 19

The companion program uses exact arithmetic in $\mathbf Q(\zeta_6)$ with $\zeta_6^2-\zeta_6+1=0$. We explain why weighted point counts recover the indicated traces. Fix a generator of $k^\times$ and send it to $\zeta_6$ to obtain $\omega$. One may choose the inverse labeling of the character spaces throughout. On the open torus, over the product-one tuple $(y_i)$ with sum $6t$, the sixth-root choices form a $G$-torsor. Frobenius on these choices is represented by the tuple of the $\omega(y_i)$ after choosing the identification of sixth roots. Thus the weighted open contribution for $b$ is
\[
 \sum_{\prod y_i=1,\ \sum y_i=6t}\prod_i\omega(y_i)^{b_i}.
\]
Boundary points have a nonempty set $J$ of zero coordinates and remaining projective coordinates nonzero with sum zero. The group acts transitively on the root choices. Its stabilizer on a fiber is the product-one group on the zero positions after removing the common projective scale. Hence the contribution vanishes unless $b_i$ is constant, say $a$, on $J$. In that case translate all exponents by $-a$ to kill those entries. The weight is $\prod_{i\notin J}\omega(y_i)^{b_i-a}$, invariant under projective scaling. Count affine tuples and divide by $q-1$. These formulas follow also by averaging the fixed point traces for Frobenius composed with each diagonal automorphism. For nontrivial characters only degree four contributes, so divide the total by $q^2$. At zero, each totally nonzero shift is a single Fermat character on the full diagonal group. The sum-only weighted projective count in six variables gives its individual eigenvalue after the same normalization, since its boundary contributions vanish. Multiplying these eigenvalues and using (1) gives the determinant at $t$.

Write $T$ for normalized trace and $\delta$ for determinant. Purity gives $X^2-TX+\delta$ in rank two and $X^3-TX^2+\delta\bar T X-\delta$ in rank three. With the generator convention in the check, at $p=19,t=2$ the results include

| type | $T$ | $\delta$ |
|---|---|---|
| 000015 | $15/19$ | $-1$ |
| 000114 | $(-9+13\zeta_6)/19$ | $-\zeta_6$ |
| 000123 | $(-6-4\zeta_6)/19$ | $(5+16\zeta_6)/19$ |

The other two rows are conjugate. For the non-real polynomials multiply by the conjugate, then test separability and the cyclotomic factors with $\varphi(m)\le6$ by exact polynomial greatest common divisors. Only 000015 gives torsion, of order two. For 000000 the traces in degrees one and two are $64/361$ and $174146/130321$. Its sign is $+1$ by $[t^6-1]$. The polynomial of the moving pair sums is
\[
 H(Y)=Y^2+\frac{297}{361}Y-\frac{12550}{6859}.
\]
It passes the two-independent-flips test of the mirror proof. The combined weighted sums for all 1296 characters give exactly $79200$ points on $X_2(\mathbf F_{19})$, agreeing with an independent sum-product count in the original six variables, including the zero coordinate strata. The program checks the quotient averaging conditions for each individual character as well.
