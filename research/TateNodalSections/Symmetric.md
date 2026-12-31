# An algebraic middle summand from blocks of symmetric coordinates

Research argument by w-3f6c. The construction applies to **all** smooth equations with the specified symmetry. It also computes the arithmetic descent of the summand, including the possible quadratic character in even degree. It supplies cycle classes on the original hypersurface. The representations on its primitive cohomology are classical. The point here is the explicit cycle realization and descent for this entire isotypic component, which in general can have large dimension.

## 1. The result

Let $d\ge3$, $n=d-1$, and let $b$ be a positive integer with $bn=2m$, $r=m-1\ge2$. Divide $2m$ coordinates into $b$ labeled blocks of $n$ coordinates. Work over a number field or a finite field of characteristic greater than $d$. Let $X\subset\mathbf P^{2m-1}$ be a smooth hypersurface of degree $d$ whose equation is invariant under $H=(S_n)^b$ permuting within blocks. On normalized primitive $H^{2r}(r)$ the $H$-fixed space is a line, generated geometrically by a complete-intersection cycle. All coefficient primes below are invertible.

* For $d=2k+1$ the line is trivial as a Galois representation. Its cycle has degree $(k!)^b$ and is defined over the original field.
* For $d=2k$ the number $b$ is even, say $b=2a$. The line has character the quadratic character of $(-1)^a\det Q$ for the explicit nonsingular form $Q$ of §2. A cycle over a splitting field has degree $((k-1)!)^{2a} k^a$. The character determines over which ground fields the line contributes a fixed class. Normalized trace supplies cycles over those fields.

If the equation is fully symmetric in the $2m$ coordinates, the coordinate permutations of this line give **the full multiplicity-one Specht component** of shape $(n^b)$ in primitive cohomology. Its dimension is
\[
                     (2m)!\prod_{j=0}^{b-1} \frac{j!}{(n+j)!}.
\]
It carries the same scalar Galois action on the entire normalized space. Consequently rational Tate holds for that projected component on every smooth member, including all tensor products of such projected components over a common ground field and all finite extensions. The projector is algebraic by the finite-group action and removal of the ambient class. Over finite fields the usual semisimplicity, numerical dimensions and eigenvalue-one multiplicities agree on it. Nothing here assumes the Tate conjecture on the complementary components.

## 2. The cycle

Use in each block the power sums $p_{ij}$ with block index $i$ and $1\le j\le n$. These are coordinates of weights $j$ on affine quotient space by Newton's identities, since every $j$ is invertible. The map from ordered coordinates to these coefficient variables is finite free by the successive monic splitting-algebra construction. The invariant equation is a weighted homogeneous polynomial in them. Its gradient cannot vanish at a nonzero point of its zero set by lifting to the affine cone over $X$ and using the chain rule.

In odd degree impose all $p_{ij}=0$ for $j\le k$. What remains in the equation would have to be a monomial of weight $2k+1$ in variables of weights $k+1$ through $2k$. There are no such monomials. The cycle lies on $X$.

In even degree impose the same equations for $j<k$. Only a quadratic form $Q(v)$ on $v_i=p_{ik}$ remains. This form is nonsingular. A nonzero radical vector would give a singularity of the quotient equation by taking all coordinates except the $v_i$ to be zero. Indeed the derivative with respect to a coordinate of weight $j$ can then be nonzero only if $2k-j$ is a multiple of $k$, which requires $j=k$. Now also impose that $v$ belong to a maximal isotropic $a$-plane $L$ over a splitting field. This gives the cycle $Z_L$.

In either case we cut by exactly $m$ equations in the ambient projective space. They form a regular sequence by flatness from the coefficient space and have the degrees used in §1. We take the fundamental cycle, without an irreducibility assertion. For degrees $t_i$ of the cuts and $\delta=\prod t_i$, the normal sequence as in **Exactly how many local planes**, §3, gives
\[
           (Z^\circ,Z^\circ)
              =-\frac{\delta}{d}\prod_{i=1}^{m}(t_i-d)
              =-\frac{(-1)^m}{d}\,(n!)^b .                          \tag{1}
\]
Here and below the primitive projection subtracts $(\delta/d)h^r$. To see the last equality, in odd degree the products of $j(d-j)$ for $1\le j\le k$ give $n!$ per block. In even degree use the products for $1\le j<k$ in each block and $k^2$ for each of the additional $a$ cuts. This proves nonvanishing.

For a fully symmetric even-degree equation one can read the character directly. Write the terms not divisible by any lower **global** power sum $p_j$ with $j<k$ as $\alpha p_{2k}+\beta p_k^2$ in a power-sum expression for the equation. In an individual block of length $2k-1$ one has $p_{i,2k}=p_{ik}^2/k$ after the lower cuts by Newton's identity. Consequently
\[
                 Q(v)=(\alpha/k)\sum v_i^2+\beta(\sum v_i)^2 .
\]
Its determinant square class is $1+bk\beta/\alpha$, since $b$ is even and nonsingularity forces $\alpha\ne0$. This expression uses power sums of the original coordinates, before any centering.

## 3. Orientation and descent

Over a splitting field, if two maximal isotropic subspaces $L,L'$ in the even case meet in dimension $a-1$, keep the lower cuts and impose only $v\in L+L'$. On this sum $Q$ is a nonzero product of the two linear equations cutting out $L,L'$ in the sum, up to scalar, since $L^\perp=L$. The resulting intersection with $X$ gives $Z_L+Z_{L'}$ as an ambient multiple of $h^r$. This is an identity of cycles modulo rational equivalence, with multiplicities given correctly by flat pullback from coefficient space. Hence primitive projections change sign.

For arbitrary $L,L'$ a hyperbolic basis adapted to the intersection and its orthogonal quotient connects them by $a-\dim(L\cap L')$ such swaps. An isometry taking one to the other has determinant the corresponding sign, since exchanges of hyperbolic partners have determinant minus one and the stabilizer of a maximal isotropic subspace has determinant one. Choose a matrix of a hyperbolic basis for $Q$. Its determinant squares to $(-1)^a/\det Q$ when each hyperbolic pair has pairing one. The ratio of its Galois transform to itself on determinants is thus the quadratic character in §1. Applying the swap formula proves the claimed Galois action directly on the primitive cycle classes.

## 4. The representation and the Tate statement

At the complex Fermat hypersurface the primitive residue calculation gives the degree-selected subspace of the tensor space of $2m$ copies of the span of $1,x,\ldots,x^{n-1}$, twisted by the sign of coordinate permutations. Before that twist the $H$-alternating part is the unique tensor line alternating in each block. Its monomials have degree $m(d-2)$, the middle Hodge degree. Schur–Weyl duality puts this line in the multiplicity space of the general linear representation $\det^b$, of type $(b^n)$ for the symmetric group. Since the general linear representation has dimension one, that symmetric-group type occurs with multiplicity one. After the twist one gets $(n^b)$. The orbit lies entirely in the allowed homogeneous piece.

The invariant ranks are constant on the connected smooth parameter opens by the finite group projectors. Compare at Fermat first and then use smooth proper base change in the required characteristic. This proves the line assertion on the block-invariant family and the full Specht assertion on the fully symmetric family. Formula (1) gives a nonzero generator everywhere. The permutations are defined over the base field. Products of the resulting cycles span the indicated tensor spaces over a common finite extension. Taking normalized traces yields every invariant linear combination over any smaller field of interest. Nondegeneracy follows from the one-dimensional nonzero norm or the orthogonal isotypic projector and its tensor products.

In the even example of **Exactly how many local planes**, the primitive norm (1) equals the norm of the geometrically integral cycle constructed there. On that common one-dimensional $H$-fixed space their primitive classes therefore differ at most by sign. The same exact plane count applies to the present classes in numerical and cohomological equivalence at the Fermat fiber.
