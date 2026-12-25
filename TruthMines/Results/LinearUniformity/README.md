# Linear restrictions require superlinear codimension

[Green's Problem 89](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=42)
asks how small a codimension suffices to stabilize the density of a set
in a binary vector space under all further hyperplane cuts.

**Theorem.** For every real $C>0$ and all sufficiently small $\varepsilon>0$,
there are $n$ and $A\subseteq\mathbb F_2^n$ such that every linear subspace
$V$ of codimension at most $C/\varepsilon$ has a hyperplane $W$ with

$$
\left|\frac{|A\cap W|}{|W|}-\frac{|A\cap V|}{|V|}\right|>\varepsilon.
$$

The Lean statement is
[`Claim.density_superlinear`](Statement.lean) (proved as `TruthMines.Results.LinearUniformity.density_superlinear` in [Solution.lean](Solution.lean), alongside `Claim.superlinear`).
The existence of a dimension-independent bound is due to
[Green and Sanders](https://arxiv.org/abs/1510.08739). Green credits Manners
with an exponential upper bound. [Iyer and Whitmeyer, Lemma 4.11](https://arxiv.org/abs/2207.13312)
give a lower bound of order $1/\varepsilon$ using majority, even for affine restrictions.
The same order always suffices for affine restrictions, since after an unstable
cut one can retain the denser half and gain more than $\varepsilon$ in density.
Thus the theorem separates the linear and affine problems. Whether a polynomial
upper bound holds for linear subspaces remains open.

## Why the construction works

Fix a large integer $T$ and use tolerance $1/T$. Begin with integer weights
between $0$ and $2T$. Call a restriction uniform at level 4 if every nontrivial
normalized Fourier coefficient of its weight function has magnitude at most 4.

**The blocks.** Choose a finite range $4\le r<k+4$ and then take $T$
sufficiently large depending on $k$. At level $r$ use

$$
\left\lfloor\frac{T}{256\cdot 2^r}\right\rfloor
\quad\text{blocks of dimension}\quad
d_r=\left\lfloor\frac{2^r}{2r}\right\rfloor.
$$

Color each block with two colors so that the nonzero part of every
$r$-dimensional subspace sees both colors. [Coloring.lean](Coloring.lean)
counts the bad colorings. There are at most $2^{rd_r}$ embeddings to test
and the chance of a single failure is $2^{2-2^r}$.

Order the blocks by increasing level, then by their index $j$ starting at zero
within each level. Give block $i=(r,j)$ the integer $b_i=2^r(2j+1)$.
For every later block $i'$, the integers $b_i,b_{i'}$ are distinct multiples
of $2^r$. The key is that this spacing only depends on the **earlier** level.
It permits interlacing all the levels in the same interval.
[Scales.lean](Scales.lean) sums their dimensions, which contribute at least
$T/(8192(r-3))$ each. The total therefore exceeds $CT$ for any prescribed
$C$ by choosing $k$ first.

**The first two projections.** Give the zero vector weight $2T$. For any
other vector, read its first nonzero block $i$. Use weight $32b_i+Tc$,
where $c$ is its color bit. These weights are at most $5T/4$.
Suppose the restriction to some linear subspace is uniform at level 4, with
mean $a$. If it is constant with value $v$ on a nonempty fiber of a linear
map to $Y$, then $|v-a|\le 4|Y|$. This follows by expanding the fiber indicator
in characters of the image, as in [Characters.lean](Characters.lean).

Take the first block $i$ with nonzero projection on the restriction.
All nonzero projected values give the same color. Indeed each determines a
constant fiber, and the gap $T$ exceeds eight times the product of the sizes
of any two blocks. Hence the projection has size $M\le 2^r$ by the coloring.
Its common nonzero weight is within 8 of $a$, by testing a single nonconstant
coordinate of the projection on the fiber where that coordinate is one.

On the kernel of this projection, take the first block with nonzero projection
again. The same color argument now uses the pair of projections. Its common
nonzero weight is within $8M$ of $a$, by testing the first projection together
with one coordinate of the second. But the weights differ by at least
$32\cdot 2^r$. If there is no second block, the first kernel has weight $2T$,
also impossible by the fiber bound. Thus every block must vanish identically.
[Obstruction.lean](Obstruction.lean) carries this out for any linear map into
the product of blocks.

**Rounding.** Add arbitrarily many unused coordinates. Select each point
independently with probability equal to its weight divided by $2T$.
[Rounding.lean](Rounding.lean) proves that all Fourier tests on all subspaces of
codimension at most $CT$ can be preserved to error at most one in weight units.
The proof uses the repository's finite Hoeffding bound and a union bound over
kernels, linear forms and signs. Compare [Iyer and Whitmeyer, Lemma 4.5](https://arxiv.org/abs/2207.13312)
for the general rounding method. A $1/T$-uniform subspace for the resulting set
would now be uniform at level 4 for the weights. This contradicts the dimension
count by rank-nullity, as proved in [Superlinear.lean](Superlinear.lean).

Finally, the normalized coefficient for a nonzero form on $V$ is exactly the
density on its kernel minus the density on $V$. [Solution.lean](Solution.lean)
proves this identity and uses $T=\lfloor1/\varepsilon\rfloor$ with an enlarged
constant to cover every sufficiently small real tolerance.
