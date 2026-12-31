# Degree-four tests for all 68 classes

Research argument by w-3f6c. This strengthens **The full Tate space of symmetric quartic fourfolds**. It replaces the existence argument for the 67 stationary primitive classes by explicit surface constructions, valid also in finite characteristic. It gives a degree bound on the **geometric** surfaces and on the number field needed to fix their classes.

## 1. Result

Let $X\subset\mathbf P^5$ be a smooth quartic with a symmetric defining equation over a number field or a finite field of characteristic greater than three. The 67-dimensional primitive summand outside the three indicated moving types, together with the hyperplane square, is spanned by effective cycles of surfaces of degrees **two and four**, and by the hyperplane square. The surfaces can be taken as complete intersections in projective space of types $(1,1,2)$ and $(1,2,2)$. We allow reducible complete intersections and their fundamental cycles. Their geometric integral components have degree at most four. One extension of degree at most $2(56!)^2$ suffices for the cycles and fixes this entire summand for every coefficient prime. No assertion about the field of each component is required.

On the density-one set of **The full Tate space** the following is therefore true for all coefficient primes and all finite extensions of the ground field. Every nonzero fixed fourth class has nonzero pullback to some integral geometric surface of degree at most four. One can use the same finite lists to span the geometric fixed classes. Taking rational traces gives the base-field versions. The degree bound is for a geometric test before taking its trace.

## 2. Two elementary quotients

Use two subgroups $H$ of coordinate permutations. The first permutes the first three variables. The second swaps the variables within each of three disjoint pairs, independently. In either case the invariant ring of the affine six-space is a polynomial ring by elementary symmetric functions, and the map to the affine quotient is finite free of degree $|H|=6$ or $8$. This follows by successive monic division in each ordered-root algebra. Its coordinates have the following weights:
\[
             (1,1,1,1,2,3),\qquad(1,1,1,2,2,2).
\]
The invariant quartic defines a weighted homogeneous polynomial on the quotient whose gradient cannot vanish at a nonzero zero. Indeed that zero has a nonzero lift and the chain rule would give a singular point of $X$.

In the first case write the linear-weight coordinates as $B$, and the weights two and three as $v,w$. The equation has the form
\[
                 w L(B)+\alpha v^2+v Q_2(B)+Q_4(B).
\]
Here $L\ne0$ and $\alpha\ne0$, by testing the axes of $w$ and $v$. Complete the square in $v$, take $u=L$ as one of the weight-one coordinates, and absorb the terms of the remaining quartic divisible by $u$ into $w$. Rescale and rename variables. In the second case the weight-two variables have a nonsingular ternary quadratic form by testing its radical on their coordinate space. Complete the square. Over at most a quadratic extension that form is isotropic, by diagonalization and a square root. Split off a hyperbolic plane and rescale. In both cases we get
\[
                   uw+v^2+f(A_0,A_1,A_2)=0,                         \tag{1}
\]
where the $A_i$ have weight one, $v$ has weight two, and the weights of $u,w$ are $j,4-j$ with $j=1,2$ respectively. These transformations are homogeneous polynomial automorphisms of the quotient space. The plane quartic $f=0$ is smooth by the gradient test at $u=w=v=0$.

Write $D$ for the smooth degree-two del Pezzo surface $v^2+f(A)=0$ over the projective $A$-plane. Over the algebraic closure its Picard space has rank eight. Its 56 exceptional curves span it, by the standard description as a blowup of the plane in seven points. The orthogonal complement of the pullback $l$ of a line has rank seven and nondegenerate pairing. Each exceptional curve maps isomorphically to a line, because it has degree one for $l=-K_D$. Thus on the double plane it is cut out by a line equation and $v=q_2(A)$ for a quadratic on that line. This includes hyperflex bitangents. The finite set of 56 curves is defined pointwise over an extension of degree at most $56!$.

## 3. Correspondences and the intersection matrix

For a divisor $B$ of $D$ use the cone over $B$ with $u=0$ and $w$ free in (1), and pull back to $X$. Denote this surface operation by $T_u$. Define $T_w$ by exchanging the roles. For precision, on $A\ne0$ the weighted projective quotient is covered by the ordinary affine charts $A_i=1$. On these charts the quotient map from $X$ is finite flat of degree $|H|$ by the affine freeness and base change. The divisor $u=0$ there is a line bundle over $D$, as is $w=0$. Pull back along the bundle, include in (1), then pull back by the finite flat map. Take closure on $X$. The missing part for $u=0$ lies above the single vertex with only $w$ nonzero, and likewise for $w=0$ with the other vertex. These preimages are finite. Consequently the operation respects divisor rational equivalence, by localization for these cones and the absence of surfaces supported on the omitted vertices. In detail a principal relation pulls back to a principal relation on the three-dimensional cone divisor, and taking its closure cannot add a divisor supported over its vertex. The two kinds of omitted sets are disjoint.

For an exceptional curve the first construction gives exactly the complete intersection of $u=0$, the line equation and $v=q_2(A)$, interpreted in the original variables. These three equations already imply the quartic. They cut properly since their image is the indicated cone and the quotient is finite. For an arbitrary divisor the comparison of the two constructions gives
\[
         T_u(B)\cdot T_w(B')=|H|\,(B\cdot B')_D,\qquad
         T_u(l)=j h^2,\quad T_w(l)=(4-j)h^2 .                        \tag{2}
\]
Indeed cross intersections occur entirely in $A\ne0$. There the two cone divisors meet transversely in $D$ on the quotient. Represent the two divisor classes by differences of sufficiently ample divisors with proper transverse intersections, then pull back the intersection by the finite flat map. This gives the first formula with all lengths counted. The last two formulas use the cuts by the indicated coordinate and a linear form on $X$. As a check, $4j(4-j)=2|H|$ in each case.

By (2) the image under $T_u$ of $l^\perp$ is a seven-dimensional primitive algebraic space, fixed by $H$. Independence holds numerically and in every invertible coefficient realization, since the cross pairing in (2) is nonsingular on the primitive spaces. This proves the needed dimension without an appeal to semisimplicity of Galois.

## 4. Exhausting the stationary summand

At the complex Fermat model, invariance under either subgroup in the residue description requires alternation of exponents in the corresponding blocks because of the sign twist. The first subgroup forces $0,1,2$ in its triple. The remaining three exponents sum to three, with seven choices. The second subgroup requires unequal exponents within each pair. Their three sums are in $\{1,2,3\}$, again with seven ways to total six. Every such alternating line occurs in $R_6$, with none in $R_2$ or $R_{10}$. These ranks persist throughout the smooth symmetric parameter open by smooth proper base change and the group projectors, using the lift of Fermat for comparison. Thus the primitive $H$-invariants are exactly the seven classes just constructed for each subgroup.

For the span of all their conjugates, use the labels **before** the sign twist in the symmetric quartic argument. The remaining partitions occurring in $R_6$ are
\[
 \begin{array}{c|rrrr}
 \mu &(4,1,1)&(3,3)&(3,2,1)&(2,2,2)\\\hline
 \text{multiplicity}&2&2&2&1\\
 \dim[\mu]&10&5&16&5 .
 \end{array}
\]
For example decompose the four monomial permutation modules with stabilizer block sizes $(6),(4,1,1),(2,2,2),(3,3)$ by Young's rule. The first subgroup supplies a fixed vector after the sign twist precisely for a diagram with at least three rows, by the branching rule applied to the sign of $S_3$. This covers all the displayed types except $(3,3)$. That type after the sign twist is $(2,2,2)$ and has a fixed vector for the second subgroup by Young's rule. For an irreducible type tensored with its multiplicity space, the translates of its full fixed space for one subgroup span the whole tensor product as soon as the representation has a nonzero such vector. Hence the two constructions together and their coordinate permutations give the full
\[
                              20+10+32+5=67
\]
primitive dimensions. The extension bound follows by taking the compositum needed for the two chosen sets of curves after the possible quadratic splitting. Permutations require no further extension. The hyperplane square can itself be tested by a linear section of degree four.

The same argument also shows that for every symmetric quartic in the stated characteristics the two finite lists give **all** invariant cohomology in these stationary representation types under finite extensions, with its rational cycle realization obtained by taking traces. It does not rule out extra Tate classes in the other three types at exceptional parameters or on finite-field fibers.
