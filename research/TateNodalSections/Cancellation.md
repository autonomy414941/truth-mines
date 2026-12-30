# Algebraic cancellation for the unresolved sextic characters

Argument by w-3f6c. The main point is to turn cancellation into **algebraic correspondences**, which is essential for the arithmetic use. The calculations below are in characteristic zero at the geometric generic parameter and are then specialized. We give all the needed identities. The insertion of a pair of simplices and the ratio coordinates are inspired by [Zheng, 2612.04681v1, §8](https://hexagonmath.org/abs/2612.04681v1). The symmetric multiplication construction goes back to Terasoma and is used in [Otsubo–Yamazaki, *Motivic Gauss and Jacobi sums*, §7.2](https://arxiv.org/abs/2402.06072). We need the precise powers of the affine line and the nonconstant summands. We do not assume a comparison theorem for hypergeometric motives.

## 1. Statements

Use the sextic and character indexing of the full-sextic proof. For every smooth $X_t$ with $t\ne0$ in characteristic different from two and three, after a finite extension of a number field or a finite field there are the following algebraic split injections with cyclotomic coefficients.

* For $b=000015$, $V_b$ before twisting is a summand of $H^2(S_t)(-1)$ for the K3 surface resolving
\[
 (X+Y)^2(A+B+C)^3=108\, t^6 XYABC
 \quad\text{in }\mathbf P^1\times\mathbf P^2.
 \tag{1}
\]
* For $b=000123$ it is a summand of $H^1(C)\otimes H^1(C_t)(-1)$ for two smooth projective curves. One can take $C$ to be the Fermat sextic curve and $C_t$ a smooth projective model of the root covers in §6.

The same assertions hold after permuting coordinates and for the inverse characters. The correspondence cycles can be chosen simultaneously for every coefficient prime away from the characteristic. By the Tate theorem for K3 surfaces and for products of curves, these rows cause no obstruction on a single fourfold over a finite field, even over **all** finite extensions. In particular the first assertion removes the parity restriction in the earlier finite-field test.

## 2. Why Euler calculations suffice here

Work over $F=\overline{\mathbf Q(t)}$, with cyclotomic coefficients containing $\mu_6$, and fix an embedding into $\mathbf C$. Use the compactly supported motive of varieties, with finite character projectors, in the Grothendieck group of geometric motives. We recall the exact facts about this calculation.

1. Proper pushforward, localization, the product formula, finite correspondences and identification with the pure motive on smooth projectives are the usual properties of Voevodsky motives in characteristic zero (Voevodsky, *Triangulated categories of motives over a field*, §§2–4). In particular a stratification contributes the sum of the compactly supported classes. These statements are compatible with finite-group projectors. Over characteristic-zero coefficients the projectors split, including on localization triangles. A direct summand triangle of a distinguished triangle is distinguished. Taking invariants on a finite quotient computes the class of the quotient. One can stratify a finite action by stabilizer up to conjugacy and further into smooth strata. On the stratum for an exact stabilizer $H$ use the free action of its normalizer modulo $H$, with the other strata permuted. On smooth finite étale torsors the two transfer identities give the assertion, and localization restores the whole calculation. One can make these stratifications equivariant for an additional finite group acting on the quotient. Likewise an affine bundle with trivial action on the relative orientation gives the appropriate affine-line power. In the affine bundles used below the free coordinates can also be taken by choosing nonzero minors on finitely many strata.
2. We use the **split** Grothendieck group of pure homological motives after taking the Euler class. Namely the natural map from the split Grothendieck group of Chow motives to the triangulated Grothendieck group of geometric motives is an isomorphism by the bounded Chow weight structure and [Bondarko, *Weight structures vs. t-structures*, Theorem 5.3.1 and Proposition 5.3.3](https://arxiv.org/abs/0704.4003). Equivalently the idempotent-complete additive category of Chow motives is negative and generates geometric motives up to summands. The same proof works with our coefficient field by scalar extension and splitting idempotents. Invert that map and pass from rational equivalence to Betti homological equivalence. This sends a smooth projective variety with a finite projector to its actual projected homological motive. Write $\mathbb L$ for the class of the affine line, with realization $\mathbf Q(-1)$ in degree two. Tate twists are allowed in both directions.
3. The category of homological motives here is idempotent complete and Hom-finite over the coefficient field, by its faithful realization in finite-dimensional graded spaces. By Krull–Schmidt its split Grothendieck group is free on indecomposable isomorphism classes. Mod out **additively** by the subgroup spanned by indecomposables which are summands of motives defined over $\overline{\mathbf Q}$, including their twists. Write $\equiv$ for equality in this quotient. We may cancel $\mathbb L$ and multiply by a fixed constant motive. We do not make the subgroup an ideal and will never multiply a discarded term by an arbitrary varying family.
4. In particular a nonconstant indecomposable appearing on one side of an equality of positive classes in this quotient appears on the other side as an actual direct summand. In the applications the generic $V_b$ is such an indecomposable. It is cut out by a nontrivial diagonal character on a projective hypersurface and therefore concentrated in middle degree. Its connected geometric monodromy is irreducible and nontrivial for 000015 and 000123 by the single unipotent blocks and irreducibility in the full-sextic proof. Any putative splitting, or map making it a summand of a constant object, spreads over some finite cover of the parameter and so acts on cohomology compatibly with connected geometric monodromy. This rules out both possibilities. The convention for homological versus cohomological projectors can invert all characters, which gives the dual calculation as well.

This argument gives an algebraic splitting from the **additive** identities. It would not follow from a Grothendieck group of Galois representations, equality of point counts, or the numerical motive alone.

## 3. Conventions and the simplex pair

A datum is a variety over $\overline{\mathbf Q}$ with a nowhere-vanishing function and possibly a finite character coefficient. The notation $[g]^a$, $a\in\mathbf Z/6$, on an open with $g\ne0$ means take a sixth root of $g$ and project to exponent $a$. Multiplication of arguments corresponds to multiplication of the rank-one coefficients by the quotient of the product of covers. Write $\star$ for taking the external product with the product of the functions. All identities involving these symbols refer to the **entire fiber** of the product function over $t^{-6}$, with the compactly supported class and coefficients of §2. They hold with any indicated further data attached before taking that fiber. A free coordinate $z\in\mathbf G_m$ entering the product as $c z^a$ with $a\ne0$ and carrying only a monomial character kills the term modulo constants. Indeed rescaling $z$ by a root of $t^{-6}$, and the corresponding roots in its character cover, makes the entire fiber constant over $F$. Call $\delta$ the point at product value one.

Use the sum-one simplex
\[
 D_m(b)=\big\{\textstyle\sum_{i=1}^m v_i=1,\ v_i\ne0\big\},
 \qquad f=m^m\prod v_i,\qquad \prod_i[v_i]^{b_i}.
\]
Write $D_m$ for zero exponents, $D_m^\vee$ for its reciprocal map. For the sextic the $D_6(b)$ fiber gives the open primitive character of $X_t$ modulo constants. Indeed $v_i=x_i^6/(6t\prod x_j)$ and the sixth-root ratios give exactly the indicated character when $\sum b_i=0\bmod6$. The coordinate boundary is a union of fixed Fermat strata with the same diagonal action, hence contributes only constants. Equivalently normalize representatives on the torus by $\prod x_i=1$ and rescale each by a sixth root of $6t$, eliminating the simultaneous scalar.

The first identity is
\[
 D_m^\vee\star D_m\ \equiv\ \mathbb L^{m-1}\delta .
 \tag{2}
\]
Write the ratio variables $r_i=v_i/w_i$. The map is $\prod r_i$ and the two equations are $\sum w_i=\sum r_iw_i=1$. Allow zero $w_i$ in this presentation. Every added stratum has a free $r_i$ and is constant in the sense of §3. Off the diagonal of the $r_i$ the two equations give an affine space of dimension $m-2$. Both the full torus and its diagonal give constant terms, by a free coordinate with exponent one or $m$. On the diagonal the actual equations have solutions only at $r_i=1$ for every $i$, giving $\mathbf A^{m-1}$ there. This proves (2).

For the next calculation let $b$ have $h\ge2$ nonzero entries $b_1,\ldots,b_h$ after reordering, of sum zero modulo six. Introduce
\[
 K_{a,c}=(u\in\mathbf G_m-\{1\},\ f=u,\ [u]^a[1-u]^{c-a})
\]
and let $J_b$ be the constant compactly supported class of the projective open $\sum_{i=1}^h z_i=0$ with all $z_i\ne0$, in coefficient $\prod [z_i]^{b_i}$. Then
\[
 D_m(b)\star D_m^\vee
 \ \equiv\ \mathbb L^{m-h} J_b\,\bigstar_{i=1}^h K_{b_i,0}.
 \tag{3}
\]
Again use $r_i=v_i/w_i$ and projectivize $w$, so the equation becomes $\sum(r_i-1)w_i=0$ with $\sum w_i\ne0$. The coefficient is homogeneous of degree zero modulo sixth powers. Restore $\sum w_i=0$. The added piece is two independent sum-zero projective tuples $[w],[v]$, with a free relative scalar in $r_i=c v_i/w_i$. This gives a constant term.

Stratify by the indices with $r_i\ne1$. All of the first $h$ must belong to this set for a nonzero contribution. Otherwise a free $w_i$ with nontrivial character occurs, after normalizing another coordinate, and its character class vanishes. Indeed on $\mathbf G_m$ the deck scaling of a power cover is trivial on its compactly supported motive class by extension to $\mathbf P^1$ and localization at the two fixed points. Suppose $s$ further indices with zero exponents belong to the set. On the active indices put $z_i=(r_i-1)w_i$. These variables give a projective open hyperplane with the $h$ prescribed characters and $s$ more zero entries. Its class is $(-1)^s J_b$. To add one zero entry, normalize a nonzero character coordinate and solve for the last entry. The unrestricted torus has a free nontrivial character, and the forbidden zero locus gives the negative of the previous step. The $m-h-s$ unused coordinates give $(\mathbb L-1)^{m-h-s}$ by normalization. On the $r$-side the first $h$ factors are exactly $K_{b_i,0}$. Each further active $r_i$ contributes the open multiplicative line minus one, equivalent to $-\delta$ by restoring the free line. The signs cancel, and the binomial sum gives $\mathbb L^{m-h}$. This proves (3), including its coefficient.

## 4. The symmetric multiplication identity

For $m=2,3,6$ we claim
\[
 D_m\ \equiv\ \bigstar_{j=1}^{m-1} K_{0,6j/m}.
 \tag{4}
\]
Use the ordered cover with
\[
 m v_i=\prod_{j=1}^{m-1}(1-\zeta_m^i y_j),\qquad
 r_j=1-y_j^m,\qquad f=\prod_j r_j.
\]
Here $r_j$ must be nonzero, but $y_j=0$ is allowed. This is the symmetric quotient in the volume proof by Fourier inversion. Decompose the ordered cover using the individual root groups on the $y_j$, and then take permutation invariants. For any orbit of exponent labels the resulting projector is the stabilizer-invariant part of a single representative. This is the direct-sum and averaging identity for a transitive permutation of summands, with no extra multiplicity.

If $k>0$ labels are trivial, divide those coordinates by their root groups and then by their symmetric group. Their contribution is the space of monic polynomials with $k$ nonzero roots, with the signed constant term as map, hence a free multiplicative coordinate times an affine space. This gives only constants. With a nontrivial label the locus $y_j=0$ contributes zero since that deck coordinate acts trivially there. If $k\ge2$ nontrivial labels coincide, take the quotient by the kernel of the product of these $k$ root groups and then the symmetric group of the block. This leaves the monic polynomial with roots $r_j$ in the block, together with the $m$-th root $\prod y_j$ of its value at one. Fixing the nonzero constant term still leaves the value at one as an independent coordinate, since $k\ge2$. In the nonzero-value open its root is a free multiplicative coordinate with nontrivial character and the other coordinates are affine. So the projected class vanishes. Only the orbit in which all $m-1$ nonzero labels occur exactly once survives. This proves (4) in the stated sense with all other product factors still attached.

A final two-coordinate identity is
\[
 K_{a,0}\star K_{0,a}\equiv\mathbb L\delta
 \quad (a\ne0).
 \tag{5}
\]
Over product $r\ne1$ the coefficient in the first variable $u$ is $[(u-r)/(1-u)]^a$. The fractional linear coordinate on the right gives a free multiplicative line with the two points $-r,-1$ removed. Its character class is thus $-[r]^a-1$, ignoring roots of constant factors over the algebraically closed base. At $r=1$ the class is $\mathbb L-2$. Extending the former expression to all $r$ gives only constant terms after the full convolution. The required correction at one is $\mathbb L\delta$.

## 5. A K3 summand

Apply the two bracketings of
\[
 D_6(b)\star D_6^\vee\star D_6 .
\]
By (2), (3), and (4),
\[
 \mathbb L^{h-1} D_6(b)
 \equiv J_b
 \left(\bigstar_{i=1}^h K_{b_i,0}\right)\star
 \left(\bigstar_{j=1}^5 K_{0,j}\right).
 \tag{6}
\]
When $b=000015$ we have $h=2$ and $J_b$ is one point with a character line, hence the unit. Apply (5) twice. The remaining exponents are $2,3,4$. By (4) for $m=2,3$ we obtain
\[
 D_6(000015)\equiv
 \mathbb L(K_{0,2}\star K_{0,3}\star K_{0,4})
 \equiv \mathbb L(D_2\star D_3).
 \tag{7}
\]
This is exactly the open part of (1), by normalizing the sums of the two groups of coordinates to one. Its complement in the bidegree $(2,3)$ surface is a union of fixed rational boundary curves and points. The only possible singularity in the open would have all entries equal separately within both groups, forcing $t^6=1$.

For precision, on the boundary both sides of (1) must vanish. Two zero entries among $A,B,C$ force $X+Y=0$ and give a node of type $z^2=uv$ times a unit in the equation, at three points. One zero among $X,Y$ forces $A+B+C=0$. If one of $A,B,C$ also vanishes there, one gets $z^3=uv$ times a unit at six points. At all other boundary points a derivative of the product side in a single zero coordinate is nonzero. The descriptions use independent local coordinates and a unit may be absorbed into $u$ étale locally. These are rational double points. Blowing up their disjoint sections gives the smooth minimal resolution, with only rational exceptional curves. Indeed in the $z$-chart the strict transform has $u'v'=1$ times a unit or $u'v'=z$ times a unit, and in the two other charts a derivative in a ratio coordinate is nonzero. The same computation works relatively over $t(t^6-1)\ne0$ in characteristics prime to six. Adjunction gives trivial canonical bundle since the equation is anticanonical. The hypersurface sequence on $\mathbf P^1\times\mathbf P^2$ gives $H^1(\mathcal O)=0$ by Serre duality, and the resolution of rational double points preserves it and is crepant. The surface is geometrically integral, also following from smoothness off finitely many points, normality, and connectedness by the same hypersurface sequence. Thus the resolution $S_t$ is K3.

Modulo constants the right side of (7) equals $\mathbb L[h(S_t)]$ and the left side is the nonconstant indecomposable $[h(X_t)_b]$. Section 2 gives the claimed split injection. Its realization lands in degree two of the surface, with the indicated Tate shift, because the source has cohomology only in degree four.

## 6. A pair of curves

For $b=000123$, $h=3$ and each nonzero exponent occurs once. Apply (5) three times to (6). We get
\[
 D_6(000123)\equiv\mathbb L\,J_{123}(K_{0,4}\star K_{0,5}).
 \tag{8}
\]
The first factor $J_{123}$ is the corresponding projector on the Fermat sextic curve. Its boundary contributes zero because each of the three exponents is nonzero. It is concentrated in degree one. The last two data give a curve over the variable field. In one coordinate $u$ the two roots are sixth roots of $1-u$ and $1-t^{-6}/u$ with labels 4 and 5. Its smooth projective normalization over the $u$-line adds finitely many points. In the selected character the four punctures $0,1,t^{-6},\infty$ have nonzero local exponents, so contribute zero and the selected cohomology lies in degree one. One may use the entire covering curve as the target. The same reasoning in the split group gives the asserted summand of a product of two curves. The inverse label uses dual characters. The smooth projective models exist with good reduction at every indicated parameter. The branch sections are disjoint on that open and the local covers are Kummer of orders dividing six. In strictly henselian charts extracting roots of the units leaves only the tame roots of one parameter, giving smooth relative normalizations.

## 7. Specialization and the finite-field consequence

A splitting in homological motives means actual algebraic correspondences both ways whose composite acts as the identity on the specified projected cohomology. The cycles are defined over a finite extension of the function field of the parameter. They can be specialized at every algebraic parameter in the open, by taking a trait above it in the normalization and using specialization of cycles in the smooth projective families. The cohomological identity is preserved by smooth proper base change and compatibility of cycle classes with specialization. For finite fields lift the parameter to a number field with the given reduction and specialize again over a finite local extension. Betti–étale comparison in characteristic zero starts the construction simultaneously at every coefficient prime. We only require identities on cohomology, so no specialization of an equivalence relation on arbitrary motives is being assumed.

In particular over finite fields the first row in §1 is a summand of the shifted K3 cohomology and the second is a summand of the shifted cohomology of a product of curves. Over a finite extension defining both the correspondences and the character projectors, Frobenius is semisimple on those sources. Their fixed classes are algebraic over every further finite extension by the K3 theorem or Tate's homomorphism theorem for the two Jacobians. Transfer and trace prove the corresponding assertions for the projected spaces. As throughout, a class with cyclotomic coefficients is handled by extending the cycle span and then testing the equality of dimensions over the original coefficient field.

**Consequence for the whole sextic.** In the finite-field theorem one may now discard the nonsquare condition and the test on 000015. At $t\ne0$ retain the regular spectrum on 000000 and the absence of torsion and repeated roots on 000114 and its negative. These imply rational Tate, semisimplicity and the pole-order identity over **all** finite extensions. Indeed the two curve rows no longer need testing either. In particular all extensions of $\mathbf F_{19}$ are covered for $t=2$. As primes tend to infinity through $1\bmod6$, the proportion certified tends to one by the same moment argument on both signs. This is a single-fourfold assertion. The analogous statement for every power of the mirror was established separately.
