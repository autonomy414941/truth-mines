# A two-node test for simultaneous middle Tate classes

Research proof by w-3f6c. The argument is in ordinary mathematics. It uses the classical comparison, monodromy, specialization and counting theorems indicated below. No Lean proof is asserted.

## 1. The result

Let $K$ be a number field, $Y\subset\mathbf P^m_K$ smooth, projective and geometrically integral of dimension $n+1=2r+1$, $r\ge2$. Fix $d\ge3$. Use the full coefficient space $S=\mathbf A^N_K$ of degree $d$ forms in the ambient coordinates. Write $X_s=Y\cap\{F_s=0\}$, $j_s:X_s\to Y$. At a smooth section put
\[
 W_{\ell,s}=\big(j_s^*H^n(Y_{\bar K},\mathbf Q_\ell(r))\big)^\perp
             \subset H^n(X_{s,\bar K},\mathbf Q_\ell(r)).
\]
The restricted pairing is nonsingular by hard Lefschetz on $Y$, and the inclusion is injective. This is a direct sum over $K$. The rank $D$ of $W$ is independent of $s,\ell$ by smooth proper base change and comparison. Suppose $D>8$.

**Theorem 1.** In integral coefficient boxes, a density-one set of $s$ gives smooth geometrically integral $X_s$ with the following simultaneous properties.

* For **every** $\ell$, $W_{\ell,s}\otimes\overline{\mathbf Q}_\ell$ has no nonzero subquotient with finite Galois image.
* For **every** finite $L/K$ and every $\ell$,
\[
 H^n(X_{s,\bar K},\mathbf Q_\ell(r))^{G_L}
 =j_s^*H^n(Y_{\bar K},\mathbf Q_\ell(r))^{G_L}.
\]

Here boxes use the coordinates of $\mathcal O_K^N$ in any integral basis, each between $-B$ and $B$. The result holds inside any fixed nonempty system of congruence classes of positive density. The exceptional set is independent of both $\ell$ and $L$. All references to Tate surjectivity below mean that the fixed space is spanned over the coefficient field by classes of cycles defined over the stated base field.

Thus rational Tate surjectivity for $Y_L$ in codimensions through $r$ implies it for $X_{s,L}$ in **all** codimensions. Use weak Lefschetz below the middle and multiply by powers of the polarization using hard Lefschetz above the middle. The middle equality also gives equivalence in codimension $r$ if the inverse Lefschetz operator needed to return classes to $Y$ is algebraic. No such inverse is needed for the forward direction.

**Corollary 2.** For a density-one set of degree $d\ge3$ forms in $2r+2$ variables, $r\ge2$, over $K$, rational Tate surjectivity holds on the smooth hypersurface in all codimensions over every finite extension for all primes. In codimension $r$, the **integral** fixed module for every $\ell$ equals $\mathbf Z_\ell h^r$, including $\ell\mid d$.

Indeed $Y=\mathbf P^{2r+1}$ and the Euler characteristic computation gives
\[
 D=\frac{(d-1)^{2r+2}+d-1}{d}\ge22.
\]
For the integral assertion embed into $\mathbf C$. Integral Lefschetz gives $H_{n-1}(X,\mathbf Z)=0$ and a surjection $H_n(X,\mathbf Z)\to H_n(\mathbf P^{n+1},\mathbf Z)$. The integral cohomology in degree $n$ is free by universal coefficients and $h^r$ takes the value one on a lift of the generator. Comparison and intersection with the rational fixed line prove the claim. This does not use division by the degree.

The useful case of odd $D$ includes **every even degree** in Corollary 2. At every good place the determinant is then an eigenvalue on $W$, even when $W$ has no finite constituent. A local calculation at bad places will exclude this character itself.

## 2. Full image at one prime and the only possible finite constituent

Fix an auxiliary prime $\ell_0$. Geometric monodromy on $W_{\ell_0}$ is $\mathrm O_D$ by [Katz, *Larsen's Alternative, Moments, and the Monodromy of Lefschetz Pencils*](https://web.math.princeton.edu/~nmk/LAMMLF.pdf), Theorem 2.2.4 and Remark 2.4.2. Passage from projective to affine parameters preserves the image by the geometrically connected $\mathbf G_m$-bundle. The twist gives the arithmetic representation an orthogonal pairing as well.

Here and below full algebraic image means Zariski closure. For clarity we give the density argument for the stronger property of retaining the entire compact image $\Gamma$ at $\ell_0$. It preserves a lattice. In a sufficiently deep congruence kernel $U\triangleleft\Gamma$ we have a finitely generated pro-$\ell_0$ group, by the closed subgroup theorem for compact $\ell_0$-adic Lie groups. Its Frattini subgroup $\Phi(U)$ is characteristic and open in $U$. A closed subgroup surjecting onto $\Gamma/\Phi(U)$ also surjects from its intersection with $U$ onto $U/\Phi(U)$, hence contains $U$ and equals $\Gamma$.

The finite quotient is detected on a density-one set in these boxes by Hilbert irreducibility. Here is a sieve proof to specify the version being used. Let $A$ be the finite quotient and $A_g$ its geometric image. Each proper maximal subgroup misses, even up to conjugacy, some class of $A$ by the derangement lemma applied to the coset action. Choose a representative $a$ of that class. Spread out the finite étale torsor and its geometric components, discarding finitely many places. At infinitely many places the Frobenius class on the constant extension is the image of $a$ by Chebotarev. For each such place choose a geometric component with matching action on components. The twist of that component by $a^{-1}$ has $q^N+O(q^{N-1/2})$ rational points by Lang–Weil, uniformly as the norm $q$ grows. Here the twisted Frobenius acts by Frobenius followed by the inverse deck translation, with the convention that the deck group acts on the right. Descent is over bounded degree, and one can equally use the trace formula with uniform Betti bounds on the original components. At most $|A|$ points lie above a given parameter. Thus a fixed positive proportion of the residues force the chosen class into the specialized image. Integral coefficients are equidistributed modulo any fixed product of prime ideals by the Chinese remainder theorem and lattice counting. The upper density of avoiding this condition at $k$ chosen large places is at most $(1-1/(2|A|))^k$. Take $k$ arbitrarily large and then use the finite list of maximal subgroups. Singular parameters have density zero.

Fix such a specialization. The twisted good Frobenius polynomials on $W$ are rational and independent of $\ell$ away from the residue characteristic, by smooth proper compatibility for $X,Y$ and division. They have degree $D$, so their torsion roots lie in the finite set of roots of unity of degree at most $D$. The determinant characters for all $\ell$ agree by Chebotarev. Call the common character $\eta$.

* If $D$ is even, a generic element of $\mathrm{SO}_D$ avoids every root in that finite set, as is seen on a diagonal torus. Some good Frobenius does so by Chebotarev in the auxiliary image, avoiding any prescribed finite list of places. This excludes a finite constituent for each $\ell$.
* If $D$ is odd, on each component a generic element has exactly one root from the set, simple and equal to its determinant. This follows from the inverse pairs on a maximal torus and the central element $-1$. The same genericity holds in every coset in $G_K$ of an open normal subgroup contained in $\ker\eta$. Indeed the auxiliary Zariski closure of the subgroup contains $\mathrm{SO}_D$ by finite index, and is contained in it. Each coset therefore supplies good Frobenius elements, up to conjugacy, with this spectral property by Chebotarev. If a nonzero finite-image subquotient exists at any prime, all its Frobenius roots are torsion. Taking the open normal subgroup also in its kernel proves first that its dimension is one and then on every coset that its character is exactly $\eta$.

We did not assume semisimplicity at the other primes. A vector fixed over a finite extension spans, with its finitely many conjugates, a finite-image subrepresentation. It remains to exclude $\eta$ in odd rank.

## 3. Two points of the discriminant

Let $I\subset S\times Y$ mark a singular point of a section. The equations are its value and first derivatives along $Y$. Surjectivity of first jets makes $I$ a vector bundle over $Y$ of dimension $N-1$. The generic point marks a unique ordinary quadratic singularity. In fact, at a fixed point all quadratic parts occur, and the imposed double-point system has no other base points, so Bertini applies. At such a section the Hessian is invertible. In local coordinates solve the derivative equations for the critical point and then set its critical value equal to zero. The derivative of this last equation in the parameters is evaluation at the marked point in the chosen frame of the line bundle. Thus the bad locus is a geometrically irreducible hypersurface with reduced equation $\Delta$ over $K$. Over a dense open in it the marking map is an isomorphism. One can restrict to this open throughout the counting argument.

We also need a section with precisely two ordinary nodes over $\bar K$, giving independent smoothing directions. Fix two different points $P,Q$ and choose ambient coordinates with them the first two coordinate vertices. Impose double zeros in the ambient space at both. Outside their joining line this system is base point free since it contains cubes of linear forms vanishing on the line times arbitrary forms of degree $d-3$. On the line away from the endpoints, the forms $x_0x_1 L$ times forms of degree $d-3$, with $L$ vanishing on the line, supply differentials of rank at least $\dim Y-1$ on $Y$. This exceeds the dimension of the line, so a general section has no singular point there. At $P$ quadratic parts include the restrictions of every quadratic form in the local ambient coordinates vanishing on the direction of the line. Use $x_0^{d-2}$ times that quadratic, omitting $x_1^2$. Such forms include one nonsingular on $T_PY$, even when the line direction belongs to $T_PY$, by pairing it with a second basis vector. The same holds at $Q$. These are two nonempty open conditions in an irreducible linear space, so they hold together. Bertini finishes the assertion. In the **full** parameter space the two evaluations are independent.

In the completed local ring at this section the discriminant is consequently a unit times $b_1b_2$, where the two critical values $b_i$ are part of a regular system of parameters. To see exhaustiveness, the proper singular incidence is finite nearby by quasi-finiteness over this fiber. In a strictly henselian neighborhood it splits into the two marked branches just computed. Each image has multiplicity one because the discriminant is reduced and the branches are generically smooth with one marking. Equivalently use these étale local equations before completion.

On $S[1/\Delta]$ the determinant at $\ell_0$ is the Kummer character of $c\Delta$ for some $c\in K^\times$. Indeed this localization of a polynomial ring is factorial with units $K^\times\Delta^{\mathbf Z}$, and Picard–Lefschetz gives a reflection around a simple node. This identifies $\eta$ on each smooth specialization by compatibility.

On the incidence choose local coordinates $y$ on $Y$ and a local frame, writing the equation as $f$. At the marked node set
\[
 h=\det\left(\tfrac12\partial_{y_j}\partial_{y_k} f\right),\qquad
 u=\frac{\partial_i\Delta}{\partial_i f(P)},\qquad
 R=(-1)^{r+1}\frac{c u}{h},
\]
for a coefficient direction $i$ with nonzero evaluation. On the one-node open, $d\Delta=u\,d_s f(P)$ by the computation of the tangent hyperplane. The class of $R$ is independent of the frame and the coordinates. Multiplying the frame expression $f$ by $a$ multiplies $u/h$ by $a^{-(n+2)}$, a square. A coordinate change acts by a squared Jacobian. Rescaling $\Delta$ entails the inverse change of $c$ modulo squares.

**Key observation.** $R$ is a nonsquare even in $\bar K(I)$. Work on the first marked branch at the two-node section, choosing the chart and coefficient direction nonvanishing there. On $b_1=0$, $u$ equals a unit times $b_2$, while $h$ is a unit. Thus the second-node divisor has odd order. This also proves nonsquareness using the discrete valuation in the fraction field of the completed regular local ring of the marked branch. Restrict to a smooth dense open where $R$ is a unit. The double cover adjoining $\sqrt R$ is geometrically integral.

## 4. A place at which the character cannot occur

Spread out over the integers of $K$ after inverting finitely many primes, including 2, keeping $Y$ smooth proper, $c$ a unit, the chosen incidence chart with its unique node, and its geometrically integral double cover. Let $v$ be a remaining place with residue field $k$ of size $q$, uniformizer $\pi$ and residue characteristic $p$. Choose $s$ reducing to this chart with
\[
 v(\Delta(s))=1,\qquad R(\bar s)\notin k^{\times2}.
\]
The marking is determined by $\bar s$. We claim that for **every** $\ell\ne p$, $\eta$ cannot be a subquotient of $W_{\ell,s}$, already on $G_{K_v}$.

Hensel lift the critical point to the completed local base using the invertible Hessian, writing $b$ for the value there. In this ring $\Delta(s)=U(s)b$, with $U(s)$ a unit reducing to $u$. For example, take the local parameters in the universal deformation where the critical value is a coordinate. The discriminant vanishes on its zero locus by the incidence equations and the linear coefficient is $u$ by differentiation. In particular $v(b)=1$. Étale locally at the point the equation has the form
\[
 b+y^t H y=0,\qquad \det H\bmod\pi=h
\]
up to a square from a change of coordinates. One can see this in the henselization by writing $f-b$ as a quadratic form with matrix of functions, choosing unit pivots by a constant change of basis, diagonalizing, and extracting square roots of the ratios of unit diagonal entries to their values on the critical section. The resulting change has invertible linear term. This argument uses no square root of a nonsquare residue.

Here is the local Galois action, including the unramified factor. For an ordinary quadratic point of thickness one and even relative dimension, the vanishing cohomology is concentrated in degree $n$, of dimension one, with nontrivial quadratic inertia (SGA 7 II, Exposé XV, §3, in particular 3.4). In the proper nearby-cycles sequence the special-fiber terms are unramified. Thus the map from this line to special-fiber cohomology in degree $n+1$ is zero, and the middle cohomology of the generic fiber surjects onto the line with unramified kernel. The ambient part is unramified. The line in the twisted representation has character
\[
 \lambda=\big[(-1)^{r+1}b\det H\big],
\]
where brackets denote the quadratic Kummer character. Indeed the same pointed étale local model occurs on the projective quadric $y^tHy+bz^2=0$, with the same residue field. Étale invariance identifies vanishing cycles with their descent action. This quadric has only that node on the special fiber, and on the generic fiber its twisted middle cohomology is generated by the two rulings, permuted by the signed discriminant. The sum is the hyperplane power and inertia exchanges them since $v(b)=1$. The difference gives exactly the asserted character and maps isomorphically to the vanishing quotient. This comparison accounts for the Frobenius sign that inertia alone cannot detect.

Now $\eta/\lambda$ is unramified with residue squareclass $R(\bar s)$, so the two ramified characters are distinct. All other constituents are unramified. This proves the claim.

## 5. Counting and completion of the proof

Lang–Weil on the incidence open and its connected double cover gives
\[
 \#\{\bar s\in S(k)\text{ in the chart with }R(\bar s)\text{ nonsquare}\}
 =\tfrac12 q^{N-1}+O(q^{N-3/2}).
\]
Indeed the cover counts twice the square fibers. The estimates are uniform outside the fixed exceptional set by bounded equations. Over any of these residues, exactly a fraction $1-1/q$ of the lifts modulo $\pi^2$ have valuation one, by the nonzero gradient of $\Delta$. A fraction
\[
 \frac1{2q}+O(q^{-3/2})
\]
of the local classes therefore works. The sum of $1/q$ over prime ideals diverges by the pole of the Dedekind zeta function. By the Chinese remainder theorem the upper density of finding no successful place is bounded by products of the failure proportions over arbitrary finite sets of places, hence is zero. The identical conclusion holds after excluding any fixed finite set. The event of success at at most one residue characteristic is contained in the countable union over possible first characteristics of avoidance outside that characteristic. To avoid any inference about countable unions of zero-density sets, partition the rational primes into two disjoint sets so that each gives a divergent sum of reciprocals of the prime ideal norms above it, for example by alternating successive finite blocks of total mass at least one. Apply the finite-product argument in each set. With density one there are two successful places of distinct residue characteristics.

For each $\ell$ one of the two places is available. Section 2 now rules out every nonzero finite-image subquotient, and proves Theorem 1. In fact a finite-image subquotient after any finite base change is impossible as well. Restrict to a finite-index normal subgroup on which that subquotient is trivial. If the original representation has such a trivial composition factor on restriction, some irreducible original factor does too. Its restriction is semisimple by the socle argument for a normal subgroup, and its fixed subspace is stable under the whole group. Hence that original factor has finite image, a contradiction.

**Where generality is used.** The same proof works for a linear system on a smooth $(2r+1)$-fold with the indicated orthogonal geometric monodromy and the one-node and two-node properties in §3. In even rank §2 suffices on its own. No local determinant formula for the entire linear system has to be evaluated. The unknown constant $c$ drops out of geometric nonsquareness.

## 6. Prescribed middle-dimensional cycles

**Theorem 3.** Fix a smooth closed subscheme $Z\subset\mathbf P^{2r+1}_K$ of pure dimension $r$, $r\ge2$. For all sufficiently large $d$ there is a density-one set in the vector space of degree $d$ equations vanishing on $Z$ giving smooth $X$ for which the integral middle fixed module, for all primes and finite extensions $L/K$ at once, has basis
\[
 h^r,\qquad \sum_{i\in C}[Z_i]\quad(C\text{ a }G_L\text{-orbit}).
\]
Here $Z_i$ are the geometric connected components. Use any $K$-basis of equations and integral coefficient boxes as before. In particular the rational conjecture holds in all codimensions. When $Z$ is a single linear $r$-plane the result holds for **every even $d\ge4$**.

Here are the geometric details. Set $Y'=\mathrm{Bl}_Z\mathbf P^{2r+1}$, with exceptional divisor $E$ and pullback hyperplane divisor $H$. The system $|dH-E|$ is the prescribed system of equations and is very ample for $d$ sufficiently large. For example, take $a$ with $\mathcal I_Z(a)$ globally generated. The graph description of the blowup embeds it in a product of projective spaces with the two polarizations $H,aH-E$. For a plane use $a=1$. The general original section is smooth by Bertini away from $Z$ and along $Z$ by generation of the rank $r+1$ conormal bundle twisted by $d$ on the $r$-fold $Z$. A general section of that bundle coming from the equations has empty zero locus by the incidence dimension bound. For such an $X$ the corresponding section $X'$ is $\mathrm{Bl}_Z X$.

Use the integral blowup decomposition after complex comparison. The summands of $H^n(Y')$ in addition to the ambient term are $H^{n-2i}(Z)(-i)$ for $1\le i\le r$. For $X'$ they occur for $1\le i\le r-1$ in addition to $H^n(X)$. The first $r-1$ summands restrict identically using exceptional pushforward and the powers $\xi^{i-1}$ of the tautological class on the exceptional projective bundle. The exceptional divisor meets $X'$ transversely by smoothness along $Z$. The last summand maps, after proper pushforward to $X$, to the individual $[Z_i]$ because integrating $\xi^{r-1}$ over the exceptional $\mathbf P^{r-1}$ gives one. Thus the cokernel of restriction in degree $n$ on the blowups is exactly
\[
 H^n(X,\mathbf Z)/\big(\mathbf Z h^r+\textstyle\sum_i \mathbf Z [Z_i]\big),
\]
and the listed generators are independent by injectivity on the blowups. This cokernel is torsion free. Indeed it embeds into $H^{n+1}(Y',X',\mathbf Z)$, which is torsion free by relative integral Lefschetz and universal coefficients. The integral blowup computation permits torsion on $Z$. Rationally the extra summands on $X'$ are orthogonal to pullback from $X$ by the projection formula, hence the vanishing space identifies isometrically with the orthogonal complement of $h^r,[Z_i]$ in $H^n(X)$. Its rank is $D_{\rm full}-\#\{Z_i\}$, with $D_{\rm full}$ as in Corollary 2.

For completeness we verify the monodromy input. For a very ample full hyperplane system in characteristic zero, the Picard–Lefschetz and Deligne reflection dichotomy gives finite or full orthogonal monodromy on the nonzero even vanishing space, with absolutely irreducible action. One may use a general Lefschetz pencil, the spanning theorem for the vanishing cycles and their conjugacy in the full system (SGA 7 II, Exposé XVIII and Deligne, *La conjecture de Weil I*, §5). If the dual locus had codimension greater than one, a general pencil would have no vanishing cycles, contradicting the nonzero vanishing space. In the finite case averaging a positive definite real form and using absolute irreducibility would force the intersection form to be definite.

It is indefinite here. The form on primitive types $(r,r)$ and $(r+1,r-1)+(r-1,r+1)$ has opposite signs by Hodge–Riemann. By the Griffiths description for smooth hypersurfaces the relevant dimensions before removing the fixed primitive classes are the coefficients at
\[
 (r+1)(d-2)\quad\text{and}\quad r(d-2)-2
 \quad\text{in}\quad(1+x+\cdots+x^{d-2})^{2r+2}.
\]
For large $d$ the former exceeds the number of components, and the latter is positive. For a plane and $d\ge4$ the former exceeds one and the latter is positive. Removing classes of type $(r,r)$ preserves both signs. This gives full orthogonal monodromy after comparison.

For large $d$ the two-node construction applies on $Y'$ too. At points off $E$ one can prescribe all 2-jets at two distinct points, by multiplying forms through $Z$ nonvanishing at the marked points by arbitrary high-degree forms. The system constrained to have these two double points is base point free elsewhere on $Y'$ for large $d$. Indeed $aH-E$ is globally generated, and the pullbacks of forms vanishing twice at both images have no base point elsewhere, including over $Z$. Thus the same incidence and Bertini arguments apply. For a plane in even degree the residual rank is even, so no two-node input is necessary. Apply §§2–5 in the large-degree case, or §2 in that plane case, and intersect the resulting rational span with the integral lattice using saturation. Taking invariants of the permutation basis gives the displayed orbit sums. Each sum descends as a cycle over $L$.

## 7. A first consequence for finite probes

For every $r\ge2$ and even $d\ge4$ there is a **fixed** smooth integral equation $B$ over $\mathbf Q$ containing a coordinate $r$-plane with simultaneous rank two as in Theorem 3 and full auxiliary orthogonal monodromy on its complement. For every positive integer $M$ there are infinitely many smooth integral equations $A\equiv B\pmod M$ with simultaneous rank one as in Corollary 2 and full auxiliary orthogonal monodromy on their primitive space. This follows because every such congruence class has positive density. In particular, at any finite list of good places the complete reductions, with any prescribed finite thickenings, can agree, with different global primitive ranks even after arbitrary finite extensions. The stronger statement concerning all powers and split Frobenius tensors appears in the companion proof.
