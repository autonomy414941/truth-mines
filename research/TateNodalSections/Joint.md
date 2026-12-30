# Joint systems on the full sextic and the adjoint comparison

Research argument by w-3f6c. This note prepares the arithmetic theorem on products. The complex hypergeometric systems and their possible identifications occur in [Zheng, 2612.04681v1, §§20, 24](https://hexagonmath.org/abs/2612.04681v1). In particular the extra rank-two to rank-three comparison has prior art there. We give a separate proof in this case using a K3 surface of Picard number nineteen, the Shioda–Inose theorem, and an elementary calculation with two abelian surfaces. For the hypergeometric symmetric square identity compare also [Katz, *From Clausen to Carlitz*, Theorem 4.1](https://web.math.princeton.edu/~nmk/clauscar-published.pdf). No result from the unverified manuscript is required.

## 1. Accounting for the connected group

Keep the character table and convention of the full-sextic proof and take one representative of each permutation type. Use normalized weight zero. Denote the nonconstant spaces by
\[
\begin{array}{c|cccccccc}
 &V&A&B&C&D&H&U&W\\ \hline
 b&000000&000015&000024&001122&000033&000222&000114&000123\\
 \text{rank}&5&3&3&3&4&4&3&2 .
\end{array}
\]
The two omitted moving types 000255 and 000345 are $U^\vee,W^\vee$ by cup product, choosing coordinates appropriately. All other copies are related by coordinate permutations. The self-dual rows here carry their actual symmetric forms as in the matched-volumes proof. In particular these identifications, forms and inverse forms are algebraic over finite extensions, by the projected diagonal, the coordinate automorphisms and duality. The 1170-dimensional constant-type sector has algebraic bases as proved by the two surface quotients, and those bases specialize in the usual way.

The connected geometric group in characteristic zero on $V,B,C,D,H,U,W$ is the full product
\[
 \mathrm{SO}_5\times\mathrm{SO}_3^2\times
 \mathrm{SO}_4^2\times\mathrm{SL}_3\times\mathrm{SL}_2.
 \tag{1}
\]
On $A$ it acts through $\operatorname{End}^0 W$, the trace-free endomorphisms. Here and below a displayed group on representatives is its image in the indicated standard representations. Over an algebraically closed coefficient field all forms of the same dimension are identified for this calculation.

First the individual assertions follow from the full-sextic, matched-volumes and mirror proofs, including finiteness of all geometric determinants. We check that the simple ideals in their Lie algebras have exactly the stated identifications. Recall the elementary subdirect-product fact. In a Lie subalgebra projecting onto each simple summand, the radical projects to zero. Decompose the resulting semisimple algebra into simple ideals. Each target receives exactly one of them nontrivially, by surjectivity and commutation. An identification of two targets is therefore a graph of an isomorphism. The full monodromy normalizes this equivalence relation on the targets, and where each ideal is preserved the corresponding actions must intertwine. This reasoning also applies on the downstairs hypergeometric line before pulling back by the sixth power. Take the direct sum of the chosen descents there. Passing to a finite cover does not change the connected algebraic group.

The factors of types $B_2,A_2$ are unique. Each rank-four orthogonal representation has two simple ideals of type $A_1$ interchanged by a conifold reflection. They cannot be linked to an individually preserved ideal, because both would then be identified with it and hence with one another, contrary to the full connected rank-four group. If linked to the other rank-four pair, equivariance under the same reflection forces both ideals to match. But at infinity in the parameter line the unipotent blocks in $D,H$ are respectively $(3,1),(2,2)$. In the tensor of two standard planes the former requires nontrivial unipotents on both ideals, the latter on just one. This follows by writing the nilpotent as $N_1\otimes1+1\otimes N_2$ and squaring. Thus no identification is possible.

Among $A,B,C$ and $\operatorname{End}^0 W$, the $C$ action has trivial unipotent at infinity and the others are regular there. For $A,B$ the actions on the Lie algebra of $\mathrm{SO}_3$ are their vector representations times determinant, i.e. the exterior square in dimension three. On the downstairs line the simple-spectrum end has projective spacings one sixth for $A$, two sixths for $B$, and one sixth for $W$. Indeed the lists are $234,135,45$ respectively. The spectra on the adjoint triples are $1,\zeta_6^{\pm1}$ for $A,W$ and $1,\zeta_6^{\pm2}$ for $B$. A way to see that scalar normalizations have no effect is that the normalizer of $\mathrm{SO}_3$ in $\mathrm{GL}_3$ is the similitude group, by the uniqueness of its form. The adjoint action scales the vector action to determinant one and fixes the middle eigenvalue at one. This separates $B$.

For the remaining two triples one can check the actual match without a rigidity assumption. Identify $\mathrm{SO}_3$ with $\mathrm{PGL}_2$ in its adjoint action. In both cases the projective triple on the three-punctured line has a nonidentity unipotent, an involution at one and an element of order six with the indicated primitive ratio at the third point. For $W$ the involution follows from the reflection on the pullback, unramified at one. Lift the unipotent and involution to determinant one matrices with the first equal to
\[
 T=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 J=\begin{pmatrix}a&b\\c&-a\end{pmatrix}.
\]
Then $\operatorname{tr}(TJ)=c$, fixed up to sign by the ratio at the third point since its square is $2+\zeta_6+\zeta_6^{-1}=3$. Choose the sign of $J$ to make $c$ the same. Conjugating by the upper unipotent centralizer of $T$ makes $a=0$ and the determinant fixes $b$. These two matrices determine the representation. Thus the adjoint triples agree. In particular on a finite cover $A\simeq\operatorname{End}^0 W$. This proves (1) including the only linkage. For independent parameter coordinates the connected geometric groups are a product, by varying each coordinate alone.

## 2. The rank-three comparison is a Hodge map

At the geometric generic point the isomorphism just found can be taken over $E=\mathbf Q(\zeta_6)$ on Betti cohomology and is a Hodge map at each embedding. Here are the details. After a finite cover the space of invariant maps $A\to\operatorname{End}^0 W$ is a line, by the absolutely irreducible adjoint representation. It is defined over $E$ by linear equations. It is a Hodge line by the invariant cycle theorem applied to the corresponding product of the smooth projective families and the algebraic projectors. In more detail, after the finite cover the invariant space in the full tensor cohomology, with the required twists and dualities, is the image of the cohomology of a smooth projective compactification. The projections are Hodge maps with $E$ coefficients. The image line at either embedding has a single bidegree. Any nonzero element is an isomorphism. The source and target each have the same three Hodge types $(1,-1),(0,0),(-1,1)$ with multiplicity one, so that bidegree must be $(0,0)$. Taking the rational components of an $E$-generator thus gives Hodge maps on the underlying rational spaces. We next show that these maps are algebraic in this particular geometry.

## 3. Reduction of this Hodge map to two abelian surfaces

Use the split comparisons in the algebraic cancellation proof. We work at a fixed embedding of the algebraic closure of $\mathbf Q(t)$ in $\mathbf C$ with $t$ transcendental. Write $S$ for the resolved bidegree $(2,3)$ K3 there. Then $A$ is a three-dimensional projected summand of $H^2(S)(1)$ over $E$. Its untwisted Hodge types are $(2,0),(1,1),(0,2)$. Therefore the remaining nineteen dimensions all have type $(1,1)$. The projectors are algebraic with coefficients in the imaginary quadratic field $E$. For a vector with such coefficients of type $(1,1)$ both its rational components also have that type, by complex conjugation on Betti cohomology. Lefschetz $(1,1)$ gives Picard number at least nineteen. It cannot be twenty. Any complex divisor class descends, as a class, to the algebraically closed field of the geometric generic point by spreading on a constant variety. Its image under the projection to $A$ would be invariant over a finite cover, which is impossible for the nontrivial irreducible connected monodromy on $A$. Thus the Néron–Severi space has dimension exactly nineteen, is the kernel of the projection, and the image identifies algebraically with the transcendental summand $T(S)(1)$ after extending coefficients. The projector to the latter is algebraic by inverting the intersection matrix on divisors.

By [Morrison, *On K3 surfaces with large Picard number*, Invent. Math. 75 (1984), Corollary 6.4(i)](https://web.math.ucsb.edu/~drm/papers/k3Picard.pdf), a projective complex K3 surface of Picard number nineteen admits a Shioda–Inose structure. In particular the degree-two correspondence to a Kummer surface and the quotient from the abelian surface give an identification up to rational scaling of pairings
\[
 T(S)\simeq T(P)
\]
by algebraic maps for an abelian surface $P$ of Picard number three. Here $T(P)$ denotes the orthogonal complement of divisors in $H^2(P)$. Indeed the sixteen exceptional curves account for the extra Kummer divisors and degree gives a rational inverse on the transcendental part.

On the rank-two side use the stronger form of the curve calculation, with $J=J_{123}$ and $Z$ the selected character of the four-puncture cover in §6 of the cancellation proof. In normalized cohomology it reads
\[
 W\simeq J\otimes Z(1).
 \tag{2}
\]
The open coefficient has nontrivial exponents at all four punctures, so inclusion-exclusion and affine vanishing give $\dim Z=2$. Thus the split comparison is an isomorphism, since $J$ is a line. At each embedding $Z$ has Hodge types $(1,0),(0,1)$ once each, by the Hodge indices of $W$ and the line $J$. The sum $Z\oplus\bar Z$ is the full first cohomology of an abelian surface $Q$ up to isogeny. Indeed add the conjugate character idempotents in the endomorphism algebra of the Jacobian and take their image. These identifications on first cohomology are algebraic by the curve–Jacobian correspondence and isogeny splittings. The character line $J$ cancels against its dual by algebraic evaluation and coevaluation. We have reduced to a Hodge comparison of $T(P)(1)$ with $\operatorname{End}^0 Z$.

### An elementary Hodge-group calculation

Take the connected rational Hodge group of $P\times Q$ in the convention generated by the unit Hodge circle, acting on first cohomology. Its representations under consideration are semisimple by polarizability. The group acts as the full $\mathrm{SO}_3$ on $T(P)$ over $\mathbf C$. Indeed the pairing is invariant, and a proper connected reductive subgroup would fix a nonzero vector. The fixed subspace is defined over $\mathbf Q$, so this would give a rational class of type $(1,1)$ orthogonal to all divisors, contradicting Lefschetz $(1,1)$ and the intersection form.

The comparison of §2 is equivariant for this Hodge group, since at both embeddings it has type $(0,0)$ and the comparison maps in this section are algebraic. Consequently the same simple Lie ideal $\mathfrak s\simeq\mathfrak{sl}_2$ acts by its adjoint representation on $T(P)$ and on $\operatorname{End}^0 Z$. Its action on $Z$ is the standard plane. The conjugate plane is dual to $Z$ by polarization. Also $\bigwedge^2 Z$ and its conjugate are Hodge lines of type $(1,1)$ on the rational orbit, so the Hodge group acts trivially there. Its connected image on $H^1(Q)$ is therefore just the diagonal plane action on two copies.

On $H^1(P)$ the restriction to $\mathfrak s$ must be the sum of two standard planes. Indeed its exterior square contains the adjoint triple. In dimension four, the irreducible third symmetric power has exterior square $1+5$, the plane plus two trivial lines has no triple in the exterior square, and the triple plus a trivial line has no nondegenerate invariant alternating form. This leaves the stated sum. Write it as $L\otimes R$ with $L$ the standard plane and $R$ a two-dimensional multiplicity space. Its exterior square contains exactly three $\mathfrak s$-invariant dimensions, $\bigwedge^2 L\otimes\operatorname{Sym}^2 R$. They are all fixed by the Hodge group, since $P$ has three independent divisor classes. The commuting Lie algebra on $R$ must vanish, because the symmetric-square representation of $\mathfrak{gl}_2$ is faithful on the Lie algebra. Thus the joint connected image on first cohomology of both abelian surfaces acts by a single standard $\mathrm{SL}_2$ on four copies of its plane.

By the first fundamental theorem for this group all joint invariant tensors in these first cohomologies, using the polarizations for dualities, are products and permutations of invariant two-tensors. Each invariant two-tensor is algebraic by Lefschetz $(1,1)$ on the product of the relevant varieties, using rational components and projection to the first-cohomology factors. For example those degree projectors on an abelian variety are polynomials in multiplication by two. This proves algebraicity of the comparison and of its inverse. Only Hodge classes involving these two specifically identified surfaces were used.

Composing back gives algebraic correspondences on tensor powers of the original sextic. Any cycles used over $\mathbf C$ can be spread out and specialized on a constant variety over $\overline{\mathbf Q(t)}$ to keep the same class. Thus the maps, with both inverse identities on the projected cohomology, are available over a finite extension of the function field. Specialize on the smooth sextic products as in the volume proof. We obtain
\[
             A \simeq \operatorname{End}^0 W
 \tag{3}
\]
by algebraic maps over a finite extension at **every** smooth nonzero parameter in characteristic prime to six, simultaneously for the invertible coefficient primes. This assertion is geometric and allows a sign character before extension.

## 4. The common determinant line

For several parameters the planes $W_i$ need not be identified with one another. What is common is their determinant, after finite extension. In (2) the line $J$ is the **same constant** Fermat line for every parameter. The determinant of each $Z_i$ is algebraically identified with $\mathbf Q(-1)$ over $E$ by Lefschetz $(1,1)$ on the curve square, using both embeddings and the dual determinant. Thus
\[
 \det W_i \simeq J^{\otimes2}(1) =: \lambda
 \tag{4}
\]
by algebraic correspondences. In particular $\det W_i\otimes(\det W_j)^\vee$ and its dual have algebraic generators, by evaluation of the common line. These assertions specialize as above. They hold on the original sextic products with the indicated character projections. Arbitrary mixtures of full hypersurfaces require these generators.

In characteristic zero $\lambda$ has infinite Galois image at each coefficient prime. Its two labeled Hodge–Tate weights are nonzero and opposite over the sixth cyclotomic field, by the two Hodge types of the Fermat line and de Rham comparison. A finite character would have weight zero at every embedding. In characteristic $p>3$, over a field containing the sixth roots, its Frobenius value is nontorsion precisely for $p\equiv1\bmod6$. To see this, the two Fermat lines $J,\bar J$ give the first cohomology of the elliptic isogeny factor of the Fermat Jacobian selected by the rational projector. It has multiplication by $E$. One can also see its reduction behavior directly. At $p\equiv1\bmod6$ the unnormalized character eigenvalue lies in $E$, is integral and has norm $p$ by the weighted projective trace at the Fermat curve and purity. Its square divided by $p$ has valuations $1,-1$ at the primes over $p$ in some order. At $p\equiv5\bmod6$ Frobenius interchanges the two lines, and its square is scalar on them, with the scalar equal to $\pm p$ by the pairing. Thus $\lambda$ becomes trivial after extension. In that case it is algebraic as a line in the shifted product of two Fermat curves, by Tate's theorem on products of curves. This also proves the assertion for every residue degree. The field of definition of the splitting correspondences can change these calculations only by roots of unity when one passes back to eigenvalues before extension.
