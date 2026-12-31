# Removing blocks of symmetric coordinates by algebraic correspondences

Research argument by w-3f6c. We give an equality of rational Chow projectors on the original smooth hypersurface, including the arithmetic descent. This gives a reduction for **all** symmetric quartic fourfolds, also at parameters where moving spaces acquire algebraic classes. It works in other degrees and in positive characteristic.

## 1. Statement

Let $d\ge4$, $n=d-1$, $N=nb+(n-1)c+e$ even, and $N\ge6$. Let $X\subset\mathbf P^{N-1}$ be smooth with degree-$d$ equation invariant under
\[
                  H=S_n^b\times S_{n-1}^c
\]
acting on disjoint blocks, with $e$ singletons. Work over a number field or a finite field of characteristic greater than $d$. Use rational Chow groups and invertible coefficient primes throughout.

Put $q=c+e>0$, let $\varepsilon$ be the parity of $b+c$ for even $d$ and zero for odd $d$, and put $2t=N-q-\varepsilon$. Then $q+\varepsilon$ is positive even. The construction below gives a smooth $Y$ of dimension $D=q+\varepsilon-2$ over the same field.

* For $\varepsilon=0$ it is an ordinary degree-$d$ hypersurface in $\mathbf P^{q-1}$.
* For $\varepsilon=1$ it is a double cover of $\mathbf P^{q-1}$ with equation $a v^2+f_d(A)=0$ and smooth branch locus. The coordinate $v$ has weight $d/2$. For $q=1$ this describes an étale pair of geometric points.

Write $p_H$ for the average of the graphs of $H$. For $V=X,Y$ put
\[
   L_V=\frac{1}{\deg_h V}\sum_{i=0}^{\dim V} h^{\dim V-i}\times h^i,\qquad
   P_V=\Delta_V-L_V.
\]
Here $h$ denotes the hyperplane on $X$ or the pullback of the weight-one hyperplane on $Y$. Thus $\deg_h Y=d$ or $2$. For $\varepsilon=1$ the weight-one coordinates never vanish simultaneously on $Y$. The definitions apply also in dimension zero.

**Theorem.** Over a finite splitting field there are correspondences $T_u,T_w$ from $Y$ to $X$ increasing codimension by $t$, such that
\[
  {}^tT_w T_u=|H|\Delta_Y,\qquad
  p_H-L_X=\frac1{|H|}T_u P_Y {}^tT_w.                                \tag{1}
\]
The second identity identifies the $H$-fixed primitive motive with the primitive motive of $Y$ shifted by $t$. With the choice of $a$ in §2, descent adds only the quadratic character of §5, which is trivial unless $d$ is even and $b+c$ is positive even. In particular
\[
        H^{N-2}(X_{\bar K},\mathbf Q_\ell((N-2)/2))_{\rm prim}^H
          \simeq H^D(Y_{\bar K},\mathbf Q_\ell(D/2))_{\rm prim}
                     \otimes\chi                                    \tag{2}
\]
as Galois representations. The maps in both directions after splitting are algebraic, simultaneously for all realizations. Rational Tate over **all** finite extensions for either side, restricted to the displayed summands, is equivalent to the same assertion for the other. The equivalence applies also to tensor products of these summands by taking exterior products of the maps. It does not assert the conjecture for arbitrary tensor products.

For $q=0$ use **An algebraic middle summand from blocks of symmetric coordinates**, which gives the one-dimensional primitive invariant space and its cycle directly.

## 2. Polynomial changes of coordinates

Take elementary symmetric coordinates of each block together with the singletons on the affine quotient. The map is finite free of rank $|H|$ by successive monic division. The quotient variables of weights $1,2,\ldots,d-2,d-1$ have respective counts
\[
                  b+c+e,\quad b+c,\ \ldots,\ b+c,\quad b.
\]
A singular point of the invariant equation on this cone away from the origin would lift to one on the cone of $X$ by the chain rule and surjectivity.

Every variable of weight $j>d/2$ occurs only linearly and its coefficient has weight $d-j$. For each such $j$ the matrix of ordinary linear parts of these coefficients has full row rank. Otherwise take a nonzero vector in the left kernel on the weight-$j$ coordinate space, setting all other variables to zero. The equation and all its partial derivatives vanish there. Thus a triangular homogeneous change uses these coefficients as lower variables $u_i$. Denote their partners by $w_i$. Absorb any terms still divisible by a $u_i$ into the corresponding $w_i$. This leaves precisely $q$ variables $A$ of weight one, and, for even $d=2k$, $s=b+c$ variables of weight $k$.

In even degree the quadratic form $Q$ on the weight-$k$ variables is nonsingular by the gradient test on that subspace. Complete the square over the base field. For $s=2h+\varepsilon$, split $Q$ over a finite extension as $h$ hyperbolic planes and, when $\varepsilon=1$, one line of coefficient $a$. Determinants refer to symmetric matrices for the quadratic polynomials. Use $a=(-1)^h\det Q$ for that line. Splitting can be done by a finite sequence of square roots using diagonalization. Add the hyperbolic pairs to the list $(u_i,w_i)$, $1\le i\le t$. The final equation is
\[
                 \sum_{i=1}^t u_i w_i + F(A,v)=0,\quad
           F=f_d(A) \text{ or } F=a v^2+f_d(A).                     \tag{3}
\]
In particular $Y$ is defined over the base field. The gradient test gives the smoothness assertions, including $f_d\ne0$ for $q=1$. The projective quotient $Z=X/H$ is the weighted projective equation (3). Indeed taking graded invariants commutes with factoring out the invariant equation by averaging, and the changes preserve the grading.

Write $D_u,D_w$ for the products of the weights in the respective lists. Multiplication of all the original weights gives $D_uD_w=|H|$ for $\varepsilon=0$ and $D_uD_w=|H|/k$ for $\varepsilon=1$. Thus $D_u D_w\, d=|H|\deg_h Y$.

## 3. Cross intersections

When $t=0$, the quotient is $Y$ itself, and $T_u=T_w$ is the transpose of the graph of the quotient. In this case $A$ never vanishes simultaneously, the missing loci below are empty, and §4 consists only of its middle stratum. This convention includes one transposed pair for $d=4$. Over $A\ne0$ in $Z$ the locus $u=0$ is a rank-$t$ vector bundle on $Y$ with coordinates $w_i$. Use its graph over $Y$, pull back by the finite flat quotient map on these charts, and take closure in $Y\times X$. This gives $T_u$. Use the other list for $T_w$. Flatness on the indicated charts follows by setting $A_j=1$ in an affine free algebra. The omitted part of the first cone lies over the weighted projective space with coordinates $w$ only, of dimension $t-1$. For the other it lies over the disjoint space with coordinates $u$ only.

The composition $\vphantom{T}{}^tT_w T_u$ has support entirely over $A\ne0$. On the quotient the two graphs in $Y\times Z\times Y$ intersect transversely there with $u=w=0$ and the two residual points equal. This uses the $2t$ independent normal parameters $u,w$ and equality to the residual parameters on the two outer factors. Flat pullback preserves this intersection with its scheme lengths, and the finite flat rank is $|H|$. Pushing to $Y\times Y$ proves the first equality in (1), including over the branch locus of the quotient.

For $0\le j\le D$,
\[
             T_u(h_Y^j)=D_u h_X^{j+t},\qquad
             T_w(h_Y^j)=D_w h_X^{j+t}.                               \tag{4}
\]
These are the cuts by the corresponding list and $j$ general weight-one hyperplanes. The missing vertex locus of dimension $t-1$ cannot carry a component of dimension $D+t-j\ge t$. One can use localization on the support of the appropriate cone. General cuts can be taken after finite extension followed by normalized trace. The first equality of (1) and (4) also give the formulas on hyperplane powers for the transposes. For instance $\vphantom{T}{}^tT_w h_X^{t+j}=(|H|/D_u)h_Y^j$, and outside that range the output is zero for dimension reasons.

## 4. Exhaustion in rational Chow groups

We prove the second equality in (1) without needing an injectivity conjecture about cycle classes. For any smooth projective $B$ with trivial $H$-action, pushforward under $\pi:X\longrightarrow Z$ gives
\[
                  \mathrm{CH}_*(B\times X)^H_{\mathbf Q}
                       \simeq \mathrm{CH}_*(B\times Z)_{\mathbf Q}.    \tag{5}
\]
Indeed on cycles the components over the generic point of each integral subvariety form a single orbit, and their pushforwards are positive multiples of that subvariety. This gives an isomorphism on invariant cycles. Each principal relation downstairs lifts up to a positive integral multiple by pulling its function up to a component dominating the carrier of the relation, pushing the divisor down by the norm formula, and averaging upstairs. Exactness of averaging gives (5). The same argument applies to finite quotients on open charts.

Use the following stratification of (3), taking reduced strata.

1. If $u_i$ is the first nonzero $u$, set $u_i=1$ and eliminate $w_i$. This stratum is a quotient of affine space of dimension $D+2t-i+1$ by the finite group of roots of unity of order the weight of $u_i$.
2. For $u=0$, $A\ne0$ one has the vector bundle over $Y$ in §3.
3. The remaining locus has $u=A=0$ and also $v=0$ if present. This is the weighted projective space in the $w$ coordinates. Taking the first nonzero coordinate gives finite quotients of affine spaces of dimensions $t-1$ through zero.

The order given is successive removal of open subsets of what remains. Roots of unity may be adjoined for this argument. The affine quotient strata on taking products with $B$ have rational Chow groups generated by exterior products with the stratum's fundamental class, by finite surjective pushforward and homotopy invariance. By localization their contributions lift to products with the closures. The middle stratum on products with $B$ is generated by pullback from $B\times Y$. Its lifts are supplied by $T_u$, followed by $\pi_*$ and division by $|H|$. Indeed on the stratum this is flat pullback along the bundle, then flat pullback and pushforward of degree $|H|$. The graph construction commutes with restriction there and is supported on the closed cone $u=0$, so the lifts work at that stage of localization. One can equivalently intersect the closure of the graph with the input cycle by the refined diagonal on the smooth $Y$, retaining the cone as support.

For $B$ a point, in each dimension outside $[t,D+t]$ there is only one contributing stratum, with a single generator, and no middle contribution. Since each hyperplane power on $X$ is nonzero, its image must span the corresponding group on $Z$. Therefore these stratum closures also for arbitrary $B$ give only products with hyperplane powers under (5). It follows that the entire invariant Chow group of $B\times X$ is generated by products with the $h_X^i$ and the image of $T_u$ on cycles from $B\times Y$.

The right hand projector of (1) kills all such hyperplane products, by §3. On the image of $T_u$ it acts by $T_u P_Y$. This agrees with $p_H-L_X$ by (4) and the transpose formulas, or directly by multiplying the two hyperplane sums. Both correspondences factor on the input through $p_H$, since the graphs are invariant. Thus their actions agree on all these products for every $B$. Take $B=X$ and apply to the diagonal to prove the second equality of (1).

This proof works over a splitting field, and equalities of rational Chow classes can be checked after algebraic extension by finite descent and normalized trace. The same principle justifies the use of algebraically closed fields in the next step.

## 5. Orientation

For odd $d$ the construction is rational over the ground field. In even degree let $s=2h+\varepsilon$ as in §2. The character in (2) is
\[
  \chi =
  \begin{cases}
     \text{the character of }(-1)^h\det Q,& s>0,\quad\varepsilon=0,\\
     1,&\text{otherwise}.
  \end{cases}                                                       \tag{6}
\]
Here a character of a square class describes the action on a choice of square root of the class.

To see this, change the splitting of the middle quadratic space. After pushing the graph down to $Y\times Z$ its change is precisely the action on $Z$ of the corresponding orthogonal transformation on these variables. The pushdown is $|H|$ times the graph on the quotient by flatness on the dense charts. The residual $Y$ is held fixed as a source with equation (3). No lift of an orthogonal transformation to an automorphism of $X$ is assumed.

An element of the special orthogonal group over the algebraic closure acts trivially on Chow groups of products with $Z$. By Cartan–Dieudonné it is a product of pairs of reflections. Each pair can be joined to the identity by a rational family by varying one nonisotropic reflecting vector linearly to the other and deleting the finitely many bad parameters. Taking closures of cycles in a product with the projective line gives rational equivalence between the endpoint translates.

If $s$ is odd, the determinant of a change-of-basis matrix from $Q$ to the model in §2 has square $(-1)^h a/(4^h\det Q)=4^{-h}$ and is already rational over the base field. Galois changes of this splitting thus have determinant one. For $s=2h>0$, the corresponding square is $(-1)^h/(4^h\det Q)$, giving the character in (6). A representative of determinant minus one is interchange of $u_i,w_i$ in one middle pair of equal weights. The quotient of $Z$ by this interchange is a weighted projective space. In the invariant ring retain their sum and eliminate their product using (3).

Consequently on $B\times Z$ the invariant cycles for this interchange are generated by products from $B$ with the rational hyperplane powers on $Z$ capped with its fundamental class. Indeed apply (5) to the interchange and use the affine quotient strata of weighted projective space. These hyperplane classes are invariant and nonzero in each dimension, by taking a common positive multiple of the weights for a Cartier class. They correspond under (5) for $H$ to multiples of the $h_X^j$ by the projection formula. Take $B=Y$. The sum of $T_uP_Y$ and the same correspondence for the interchanged splitting therefore consists only of ambient products. Each summand is killed by $L_X$ by (4) and the transpose formulas. Their sum is zero. This proves the character calculation in rational correspondences, including the inverse by (1).

The usual weak Lefschetz conclusion on the double cover can also be seen by taking the quotient of the smooth hypersurface $a z^d+f_d(A)=0$ by $z\mapsto\zeta z$ for $\zeta^{d/2}=1$. For the comparison of rational étale cohomology, finite pushforward and averaging recover the quotient, since the geometric fibers are single orbits as sets and have no higher cohomology. Thus the hyperplane projectors used above remove exactly the ambient parts. Equation (2) follows. To transfer Tate over a specified extension, pass to a common splitting extension, apply the algebraic inverse in (1), and take normalized trace back on the desired variety. This explains the quantifier over all extensions in the theorem.

## 6. The seven-dimensional factor of every symmetric quartic fourfold

Use $N=6$, $d=4$, $b=0,c=2,e=2$. The group $H$ is generated by two disjoint transpositions and $Y$ is an ordinary quartic K3 surface. The two weight-two variables split as one hyperbolic pair after at most a quadratic extension. The twist in (2) is that of $-\det Q$. This construction applies to every smooth invariant equation over the stated fields.

Now assume full permutation symmetry and use the labels **before** the sign twist of **The full Tate space of symmetric quartic fourfolds**. In the two-pair alternating subspace of $R_2$ only $(x_0-x_1)(x_2-x_3)$ occurs, of type $(4,2)$. Equivalently the fixed dimensions for these two transpositions on the signed trivial, standard and $(4,2)$ representations are $0,0,1$. In $R_6$ the two pair sums range independently through $1,2,3$ and the singleton exponents through $0,1,2$, giving 19 choices summing to six. With the opposite Hodge degree the full primitive rank is $1+19+1=21$. Smooth proper base change on the smooth symmetric locus gives the same multiplicities in finite characteristic. Of the 21 dimensions, seven come from one copy of the moving multiplicity space $V_D$ and 14 from the stationary summand of **Degree-four tests for all 68 classes**.

The divisor Tate theorem for K3 surfaces over number fields (Tankeev and André) and finite fields of characteristic at least five (for instance Charles, [The Tate conjecture for K3 surfaces over finite fields](https://arxiv.org/abs/1206.4002)) therefore gives rational Tate on the entire signed $(4,2)$ component over every finite extension. Indeed translate the $H$-fixed subspace by coordinate permutations and use the rational group projector to isolate the indicated type. Over a finite splitting field the correspondences in (1) realize the needed classes, and normalized traces descend them. In terms of geometric Picard rank,
\[
           \dim (V_D)_{\rm finite\ orbit}=\rho(Y_{\bar K})-15.        \tag{7}
\]
In fact the primitive K3 rank of finite-orbit classes is $\rho-1$, and the other 14 dimensions are algebraic. Twisting by a finite character does not change this dimension. This accounts for the entire seven-dimensional factor including special fibers. The two other moving multiplicity spaces of dimensions eight and nine still require separate arguments.

**A restriction on detection at a single reduction.** For every smooth symmetric quartic fourfold over a finite field of characteristic greater than three, there are at least $68+9=77$ independent geometric algebraic classes in degree four. There are at least $68+9+5=82$ independent geometric finite-orbit classes there. Indeed Frobenius on the two odd orthogonal multiplicity spaces of dimensions seven and nine has an eigenvalue $1$ or $-1$ in each, by inverse pairing. A corresponding eigenvector is fixed over at most a quadratic extension. Each supplies its full representation dimension, respectively nine and five. The first contribution is algebraic by (7) and the preceding correspondence. No algebraicity assumption is made about the extra five. The 68 original classes are algebraic by the two del Pezzo constructions.

Consequently on the density-one number-field family of geometric rank 68, **every** smooth symmetric reduction in the stated range acquires at least nine new independent geometric surface classes. Even the smallest single-reduction geometric algebraic rank cannot recover the global rank. This concerns ranks after allowing finite residue extensions. It neither excludes simultaneous tests at several places nor asserts that the extra classes are fixed over the original residue field.

## Scope and controls

This uses classical tools on finite quotients, rational Chow groups, homogeneous quadratic splitting and the divisor theorem for K3 surfaces. Compare the Chow-motive Cayley trick of Q. Jiang, *On the Chow theory of projectivizations*, and the hyperplane decomposition setting of [Marth–Xiong–Zainoulline](https://arxiv.org/abs/2612.31271), abstract and introduction consulted for context. The argument above treats the weighted quotient directly and does not use an equivariant hyperplane formula. The specific target is the pair of projectors on the symmetric hypersurface, their orientation character and the single-reduction obstruction in §6. No priority claim.

**BlockTransferCheck** compares the alternating monomial dimensions in blocks with the ordinary or double-cover residual dimensions in degrees four through twelve. It checks the intersection degree factors and the two-transposition character calculation separately. It includes the case of zero removed pairs. The computations do not establish (1).
