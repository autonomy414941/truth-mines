# Stanley's inequality can fail for every positive power

For every integer $k\ge 0$ there is **one** nonzero proper monomial
ideal $I$ in a polynomial ring $S$ over $\mathbf F_2$ such that
for **all** $m\ge 1$,

$$
\operatorname{sdepth}(I^m)+k < \operatorname{depth}(I^m),
\qquad
\operatorname{sdepth}(S/I^m)+k < \operatorname{depth}(S/I^m).
$$

This answers [Seyed Fakhari's Question 1.1](https://arxiv.org/pdf/1808.03189#page=2)
negatively for both modules. The question concerns ordinary powers of a
fixed ideal. Tensor powers of a face ring use a growing set of variables.
Replacing powers by their integral closures also changes the problem,
as the [analytic spread bounds](../Results/AnalyticSpread/README.md) illustrate.

## Making both deficits occur together

Start with a constructible complex $K$ of rank $d$ for which every
interval partition has an upper endpoint of size $<d-(k+3)$.
[Deficit](../StanleyIdeal/Deficit.lean) supplies this by taking joins.
The [word ideal construction](../StanleyIdeal/README.md) replaces each
site by a block of copies, adding $c$ variables. Write $F(s)$ for the
set of blocks entirely contained in $s$. In the new variables $W$ the
squarefree monomial ideal $J$ contains the supports with $F(s)\notin K$
and all supersets of any word generator. Each generator contains all
copies except one designated copy per block. The construction certifies
depth at least $c+d$ for $J$ and forces a top of size $<c+d-(k+3)$ in
every interval partition of its supports.

The same bound on top sizes holds for the **complement**.
The [spare label](Spare.lean) is never designated, so all word generators
contain every spare copy. Fix all other copies to be present. Above this
fixed set the remaining standard supports form exactly $K$ on the spare
variables. Indeed $K$ is proper by its deficit, so at least one spare
copy must be missing from every lifted face. Intersect any partition
of the complement with this slice, then delete the fixed copies.
This partitions $K$ and drops top sizes by $c$. Applying
[squarefree restriction](../StanleyIdeal/Squarefree.lean) gives
[simultaneous upper bounds](Base.lean) for arbitrary finite Stanley
decompositions. Put $r+1=c+d$.

## Preserving the obstruction in all powers

Adjoin two variables $u,v$ and set $I=(u^2,v^2,uvJ)$.
The exponent family of an ordinary product is the sum of the two
exponent families. [Powers](Powers.lean) proves from this definition
that $x^z u^a v^b\in I^m$ precisely when

$$
\lfloor a/2\rfloor+\lfloor b/2\rfloor\ge m
\quad\text{or}\quad
(a+b\ge 2m\ \text{and}\ x^z\in J).
$$

Two mixed factors are already divisible by the product of the square
generators. The slice $(a,b)=(1,2m-1)$ recovers exactly $J$ for every
$m>0$. The monomial $uv$ itself is absent from $I$ although its square
is in $I^2$.

[Slice](Slice.lean) restricts any Stanley decomposition to this bidegree.
A surviving summand loses at most two free variables. Hence both modules
have some summand with fewer than $r-k$ free variables in every
decomposition. [Finite](Finite.lean) also constructs decompositions
by clamping all exponents at $2m$ and taking the fibers.

## Exact depth certificate

The main theorem [all_powers](Counterexample.lean) proves
[IdealDepth](Exact.lean) at $r+1$ and [QuotientDepth](Exact.lean) at
$r$ for every positive power. The field is $\mathbf F_2$ throughout
the Koszul calculation. The external algebraic input is the
[Koszul formula for depth, (iii) on page 2 of Nguyen](https://arxiv.org/pdf/1311.2572#page=2).
For $N=|W|+2$ variables, exactness at homological degrees above $N-h$
gives depth at least $h$.

Here is the dictionary for the matrices. Fix a multidegree with positive
supports $T\subseteq W$ and $E\subseteq\{u,v\}$. Subtract one on
these supports, leaving vectors $a_0,b_0$ supported there. The coordinate
$(s,y)$ for $s\subseteq T$, $y\subseteq E$ has monomial exponents
$(a_0+\mathbf1_s,b_0+\mathbf1_y)$ and exterior indices
$(T\setminus s,E\setminus y)$. For $j=|s|+|y|$ the homological degree
is $|T|+|E|-j$. The inequality checked is $j+N<|T|+|E|+h$.
The differential is the sum over single deletions from either $s$ or
$y$. For the ideal, cochains vanish off the permitted basis. For the
quotient, values on the ideal can be arbitrary since the differential
at a standard monomial uses only standard divisors.

* [Double](Double.lean) checks that the two-group differential squares
  to zero and preserves the ideal support.
* [Depth](Depth.lean) uses the power formula. At fixed new exponents
  the ideal slice is zero, the entire old ring, or $J$. Their strands
  are exact in the needed range by triviality, cone contraction or
  the old certificate.
* [Layers](Layers.lean) eliminates a cycle in increasing order of
  $|y|$. After earlier layers are zero, each current component is a
  cycle in the old variables. Subtract the differential of a primitive
  on this layer. Only higher layers can change.
* [Exact](Exact.lean) solves the quotient equations. The differential
  of a lifted quotient cycle is supported in the ideal. Subtract a
  primitive there, solve in the full simplex and restrict back.

Finally, the basis identification of [Decomposes](../Core/Combinatorics/StanleyDecomposition.lean)
is external. In the fine multigrading every nonzero homogeneous vector
is a scalar multiple of a basis monomial. The space generated by
$x^a$ over the free variables $Z$ consists of linear combinations of
all monomials with exponents $b\ge a$ equal to $a$ outside $Z$.
Containment ensures freeness and unique coverage gives the direct sum.
Lean checks these properties for all natural exponent vectors.
