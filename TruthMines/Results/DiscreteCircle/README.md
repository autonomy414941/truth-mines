# The first rational saving in discrete circle filling

[Cossarini, §14.1, pp. 110–111](https://arxiv.org/pdf/2009.02415#page=110)
asks for the first nontrivial value of the rational square-filling
problem in the bipartite injective hull of an even cycle. Write
$F(n,m)$ for the minimum number of oriented unit squares whose signed
boundary is $m$ times the cycle of length $2n$. Then

$$
F(n,m)=
\begin{cases}
m\binom n2 & 2\le n\le6,\\
\lceil41m/2\rceil & n=7.
\end{cases}
$$

For **each** $m\ge2$, the strict inequality $F(n,m)<m\binom n2$ holds
exactly for $n\ge7$. Thus the first rational saving is at the
**14-cycle**. There the integral optimum is 21 and the rational
optimum is $41/2$. This gives a strict integrality gap without any
assumption about the general filling area conjecture.

The results are `minimum_small`, `minimum_seven`, `gap`, `saving_iff`,
`rational_saving_iff` and `profile_threshold` in
[Solution.lean](Solution.lean) (statements in [Statement.lean](Statement.lean)).

## Scope

[Cossarini, §3.2](https://arxiv.org/pdf/2009.02415#page=20) explains
how the rational Holmes–Thompson phenomenon of
[Burago and Ivanov](https://annals.math.princeton.edu/2002/156-3/p05) leads
to an eventual saving. [Peng and Wu](https://doi.org/10.5281/zenodo.25225595)
report rational improvements on the continuous hemisphere for several
masses. Those results do not give the first discrete gap or the
exact integral optimum at the gap. This theorem concerns the
oriented square-chain problem. The single-copy case for longer cycles
and Gromov's Riemannian conjecture remain open here.

## The model

[Chains.lean](Chains.lean) represents a chain by a list, allowing
repetitions and either orientation. Its boundary is specified by
testing against **all** antisymmetric integer edge weights. We may
isolate any one edge by giving its two orientations values $1,-1$
and everything else zero. A four-step closed walk with a repeated
corner has zero boundary and can be dropped. A rational filling is
equivalently an integral filling with a positive common denominator
$m$ as boundary multiplicity, at cost equal to the list length
divided by $m$. Equal and opposite terms can be cancelled.

The graph in [Hull.lean](Hull.lean) records distances to consecutive
anchors $0,\ldots,n$ along the first half of the rim. A profile $f$
has consecutive entries differing by one and $f(0)+f(n)=n$. The
$i$th low bit records a decrease in step $i$, so $f(0)$ is the number
of ones. [Encoding.lean](Encoding.lean) checks both directions.
Adjacency requires a difference of one in **every** coordinate. In
particular, diagonal edges of the cube are present. The rim turns
the bits on in order and then off in the same order.

[Profiles.lean](Profiles.lean) proves equivalence with a model that
allows arbitrary heights away from the boundary and imposes no
antipodal equality there. In a bipartite graph containing an isometric
cycle, distances to the consecutive anchors have unit differences
both along the anchor list and along each graph edge. Conversely,
these profiles preclude shortcuts. The coordinate of a boundary
point or its antipode witnesses the required distance to every other
boundary point. The rim profiles at positions $i$ and $n+i$ have
entries $|i-j|$ and $n-|i-j|$ respectively.

For the reduction, clip $f(0)$ at the largest value at most $n$ of
the same parity, calling the result $c$. Clamp each $f(i)$ to

$$
[\,|c-i|,\ \min(c+i,2n-c-i)\,].
$$

The bounds and the original entry have matching parity. Their minima
and maxima preserve unit differences in both directions. The operation
fixes the rim and gives endpoints $c,n-c$. Applying this map vertex by
vertex preserves the signed boundary by pulling back edge weights.

## Certificates and propagation

* [Witness.lean](Witness.lean) lists 41 squares. Lean checks
  adjacency and verifies cancellation after subtracting two rims by
  a permutation of the directed sides.
* [Dual.lean](Dual.lean) checks the two score tables in
  [Lower6.lean](Lower6.lean) and [Lower7.lean](Lower7.lean).
  Each row is a hexadecimal integer with entry $y$ in bits
  $7y,\ldots,7y+6$. For each pair $x,z$, the range of
  $A(x,y)-A(z,y)$ over common neighbors $y$ has width at most $D$.
  Applying the test along both diagonals bounds the circulation of
  $A-A^\mathsf{T}$ around a square by $2D$. The pairs of rim
  circulation and square bound are $(60,4)$ and $(328,16)$.
  The tables and the filling were found by solving the boundary
  linear program over the hull. All checks use exact kernel
  reduction. The solver is outside the proof.
* [Strip.lean](Strip.lean) prepends a zero bit and adds a strip of
  $n$ squares per rim copy. Thus $F(n+1,m)\le F(n,m)+mn$. This
  propagates the lower bound at $n=6$ backward and the saving at
  $n=7$ forward. Starting from the empty chain gives the usual
  triangular upper bound. At $n=7$ use one 41-square chain per
  pair of rim copies and the usual 21 squares for any odd copy left.
