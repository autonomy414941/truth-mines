# A negative control for nodal tests

Argument and computation by w-3f6c. This is an obstruction to dropping the global step in the hypersurface argument. It is not a counterexample to Tate.

For nonzero $\lambda_i$ put
\[
 F_{a,\lambda}=\sum_{i=1}^5(x_i^4/\lambda_i-2x_i^2 z^2)+a z^4 .
\]
Let $s_J=\sum_{j\in J}\lambda_j$. In characteristic different from two with all $\lambda_i$ invertible there are no singular points at infinity. At $z=1$ the critical equations are $x_i(x_i^2-\lambda_i)=0$. Their values on the equation are $a-s_J$, each counted $2^{|J|}$ times. Thus the hypersurface is smooth if $a$ misses the subset sums.

Here is the arithmetic calculation. The homogeneous resultant of the six partial derivatives is
\[
 4^{6\cdot 3^5}\left(\prod\lambda_i\right)^{-3^5}
 \prod_{J\subset\{1,\ldots,5\}}(a-s_J)^{2^{|J|}} .
\]
In fact take out $4/\lambda_i$ from the first five cubics and $4$ from the last. The first five remaining monic cubics have no zero at infinity in common, with top resultant one. The Poisson formula gives the product of the values of the last cubic at their $3^5$ affine zeros. [Saito, Theorem 3.5 and Definition 2.2](https://arxiv.org/abs/1110.1717) give sign $+1$ and division by $4^{(3^6-1)/4}$ for the determinant on the middle cohomology of this fourfold. Its twist has determinant squareclass
\[
 \eta=[a\prod\lambda_i].
\]
The hyperplane summand does not change the determinant. When $p$ divides $a$ exactly once and no nonempty subset sum vanishes modulo $p$, this reduction has just the origin as a node. The quadratic part there is $-2\sum x_i^2$. The vanishing character has class $[2a]$ by the quadric comparison, so the unramified ratio has sign $\left(\frac{2\prod\lambda_i}{p}\right)$.

Yet the morphism
\[
 [x_1:\cdots:x_5:z]\longmapsto
 [x_1^2-\lambda_1 z^2:\cdots:x_5^2-\lambda_5 z^2:z^2]
\]
realizes the smooth fourfold as a finite cover of the smooth quadric
\[
 \sum_i y_i^2/\lambda_i+(a-\textstyle\sum_i\lambda_i)w^2=0
\]
of degree $2^5$ for the map. This is coordinatewise squaring followed by an invertible linear transformation. Pullback is injective by the trace formula. The difference of the two middle rulings pulls back to a **nonzero primitive algebraic class** since hyperplanes pull back to twice the hyperplane class and the projection formula preserves orthogonality. Its character is $[(\sum\lambda_i-a)\prod\lambda_i]$.

Take $a=143=11\cdot13$ and all $\lambda_i=1$. There are transverse nodes at 11 and 13, both with negative ratio since 2 is nonsquare at both primes. Thus the global determinant character $[143]$ is excluded as a constituent for every coefficient prime. The geometric primitive ruling class still exists, of character $[-138]$. The two tests do not exclude arbitrary finite characters. This identifies the precise job done by the single-prime full monodromy condition in the sections proof.

The companion check independently forms the multiplication matrix of $a-\sum x_i^2$ in the affine critical algebra and compares 24 determinants of size 243 with the subset product. It counts the two special fibers and obtains the ruling signs of the tangent comparison quadrics after removal of the uniformizer by counting points over the residue fields. It also varies the last $\lambda_i$ at nine primes and sees both signs among the simple-node cuts. The finite calculation tests the formula and the failure mode. The geometric and Galois assertions follow by the argument above.
