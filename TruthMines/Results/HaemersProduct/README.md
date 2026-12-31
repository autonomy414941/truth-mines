# Categorical products and the fractional Haemers bound

Let $h$ denote the complementary fractional Haemers bound over any
one field. For every nonempty finite graph $G$ and every $m\ge1$,

$$h(G\times K_m)=\min(h(G),m).$$

More generally, $h(G\times H)=\min(h(G),h(H))$ whenever $H$ contains
a clique reaching the smaller of the two bounds. The product here is
categorical, so adjacency requires edges in both factors.

## Why this case matters

[Zhu, Question 6.7](https://arxiv.org/abs/2502.16078) asks which
homomorphism-monotone invariants satisfy the product identity, with
special attention to spectral points. [Simonyi](https://arxiv.org/abs/1911.00944)
links failure for Shannon OR-capacity to failure for some spectral
point on the same pair.

[Zeiss, Theorem 1 and Corollary 4](https://arxiv.org/abs/2610.41977)
proves that a *single* spectral point fails the identity on products
with $K_m$ for every $m\ge7$. The construction uses interpolation
of bounds from different fields. The theorem here rules out every
individual field's fractional Haemers bound as a witness to any
complete-factor separation, at any size. In particular it applies
when $h(G)\ge m$ but $G$ has no $m$-clique. A clique in $G$ alone
can only certify a lower bound of $\min(\omega(G),m)$.

## Vertex-transitive factors

For **all nonempty finite vertex-transitive graphs** $G,H$, over every field,

$$h(G\times H)=\min(h(G),h(H)).$$

This is `transitive_product` in [Solution.lean](Solution.lean) (specified as `Claim.transitive_product` in [Statement.lean](Statement.lean), using [Transitive.lean](Transitive.lean)).
It treats Zhu's Question 6.7 on the full class for which
[Zhang](https://arxiv.org/abs/1007.0797) proved the product identity for
the fractional chromatic number via the independence ratio. The latter
is an upper bound on $h$ and cannot provide the required lower bound.
The proof below adapts the two directions of expansion in
[Zhu's independent-set argument](https://www.cs.bme.hu/~tothagi/research/ucir.pdf#page=3)
to arbitrary, possibly intersecting, vector spaces. It does not require
either graph to have a large clique. The identity for unrestricted
pairs remains open here.

For context, take $C_5$ and the cube of odd dimension $m\ge 7$ with
antipodal vertices identified. Both are vertex-transitive and triangle-free.
Both contain odd cycles, so both bounds exceed two by the odd-cycle
formula ([Csonka, Theorem 2](https://arxiv.org/abs/2507.09811) with
two base vertices). Nor does either graph map to the other.
An odd closed walk in the folded cube lifts to a walk between antipodes,
of length at least $m$. In the opposite direction a map to $C_5$
would give increments $\pm1$ on the ordinary cube. Their signed sum
around any square is zero since it is divisible by five. Hence their
integral along a path depends only on the endpoints, as bit flips can
be interchanged and repeated flips cancelled. The resulting integer
height changes by a constant under the antipodal involution, since
increments are unchanged. This constant must be zero, impossible for
vertices at odd distance. This illustration is separate from the Lean
proof of the general vertex-transitive result.

### Subspace expansion

Write $X_v,S_v$ for two spaces per vertex with $X_v\subseteq S_w$
on edges. Put $x_v=\dim X_v$, $s_v=\dim S_v$ and
$b_v=\dim(X_v\cap S_v)$. For $t\le h(G)$ we prove

$$ (t-2)\sum_v (x_v-b_v)\le \sum_v (s_v-x_v). $$

[Expansion.lean](Expansion.lean) sums over all images of one vertex
under automorphisms, with repetitions. Take the direct sum of the
arrangements over these automorphisms. Transitivity makes all three
dimensions constant, say $x,s,b$. Work over the algebraic closure.

* [Project.lean](Project.lean) intersects the entire arrangement with a
  common complement to the local intersections. Each pair becomes
  disjoint with dimensions $x-b,s-b$. It then takes the quotient by a common
  complement to the new local sums. Thus all those sums inject,
  and the ambient dimension becomes $x+s-2b$. At each vertex choose
  a basis of the first space and row functionals dual to this basis
  vanishing on the second space. This gives a representation with
  demand $x-b$. If this is zero the inequality follows from $s\ge b$.

The inequality follows by rearrangement and restriction of scalars
as in the complete-factor proof.

### The two directions

In an $(n,d)$-representation of $G\times H$, let $X$ be the column
space at a cell, $T$ its row kernel and $S$ the sum of column spaces
at its $G$-neighbors within the same $H$-label. Then $(X,S)$ satisfies
the incidence condition along $G$ and $(S,T)$ along $H$.
Since $X\cap T=0$, the intersections $X\cap S$ and $S\cap T$
are disjoint in $S$. Consequently

$$ (\dim X-\dim(X\cap S))+(\dim S-\dim(S\cap T))\ge d. $$

Apply expansion in both directions with $t=\min(h(G),h(H))$.
For $t\ge2$ the combined left side is at least $(t-2)d$ per cell
and the right sides telescope to $n-2d$. Thus $td\le n$.
[Fibres.lean](Fibres.lean) proves the local count and
[Transitive.lean](Transitive.lean) sums it, handles $t<2$ by the
edge bound and takes the infimum. Projection gives the reverse inequality.

## Proof for a complete factor

Theorems `complete_factor` and `clique_threshold` in
[Solution.lean](Solution.lean) (specified as `Claim.complete_factor` and
`Claim.clique_threshold` in [Statement.lean](Statement.lean) under
`TruthMines.Results.HaemersProduct`) use the factorized definition
`TruthMines.Core.Combinatorics.FractionalHaemers.bound` from [Bukh and Cox, Proposition 5](https://arxiv.org/abs/1802.00476)
applied to the complement. Each vertex of an $(n,d)$-representation
has $d$ columns in dimension $n$ and $d$ rows pairing to the
identity there and to zero across edges.

Take representations of $G$ and $G\times K_m$ of sizes $(b,a)$ and
$(n,d)$. Make $m$ parallel copies of the former and keep only
$k=\min(b,ma)$ columns and matching rows per vertex, in ambient
dimension $mb$. For each of the $m$ labels use an independent
change of basis on this auxiliary representation. Tensor it with
the product representation at that label. Concatenate all the
columns and stack all the rows in the same ambient space.

* Across an edge of $G$, different labels pair to zero in the
  product factors. Equal labels pair to zero in the auxiliary factors.
* At any one vertex, all $m$ auxiliary pairs can be aligned with
  disjoint coordinate blocks since $mk\le mb$. The pairing at this
  vertex is then nonsingular. Using adjugates to clear denominators
  gives a nonzero polynomial for each vertex. Their product has a
  nonzero evaluation over the algebraic closure, so one choice works
  simultaneously. Restriction of scalars from the finite extension
  generated by the entries preserves the resulting ratio.

This gives a representation of $G$ with ratio $mbn/(mkd)$. Thus for
$q=b/a$ and $t=h(G)$,

$$t\min(q,m)\le q\,(n/d).$$

Take $q\to t$, cancel $t\ge1$, and take the infimum over product
representations. The upper bounds are the two projections. Restricting
to a clique of the second factor proves the general statement.
