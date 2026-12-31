# The fractional Haemers bound of a generalized Mycielskian

For a nonempty finite simple graph $G$, any field $K$ and $m\ge1$, put
$t=\overline{\mathcal H}_f(G;K)$. Then

$$
\overline{\mathcal H}_f(M_m(G);K)
= t+\frac{1}{\sum_{i=0}^{m-1}(t-1)^i}.
$$

This proves [Csonka's conjecture, p. 6](https://arxiv.org/abs/2507.09811)
([journal version](https://doi.org/10.1109/TIT.2026.3716065)).
Theorem 1 there gives the upper bound. Theorem 2 and Corollary 3 give
equality when $t$ equals the clique number. The new lower bound works
without a clique of size $t$ or an assumption that $t$ is integral
or attained. In particular, the complementary fractional Haemers
bound belongs to the class of parameters determined under every
generalized Mycielski construction in
[Csonka and Simonyi, §4.3](https://arxiv.org/abs/2312.09224).
The question about *every* spectral point is separate.

## Definitions and theorem

The main Lean theorem is `TruthMines.Results.MycielskiHaemers.csonka` in
[Solution.lean](Solution.lean) (specified as `Claim.csonka` in
[Statement.lean](Statement.lean)). Its natural number argument $r=m-1$
allows every positive number of layers. The nonempty vertex assumption
ensures $t\ge1$. For the null graph the proposed denominator can vanish.

* [Core GraphConstructions](../../Core/Combinatorics/GraphConstructions.lean) defines `mycielski` with the numbering in
  Csonka's Definition 1 reversed. Layer 0 touches the apex. Layer $r$
  induces $G$. Between successive layers there are edges exactly for
  adjacent labels in $G$.
* `Rep` and `bound` in [Core Definitions](../../Core/Combinatorics/FractionalHaemers/Definitions.lean) use the factorized definition of
  [Bukh and Cox, Proposition 5](https://arxiv.org/abs/1802.00476)
  applied to the complement. Each vertex $v$ gets an $n\times d$
  matrix $X_v$ and a $d\times n$ matrix $Y_v$, with $Y_vX_v=I$
  and $Y_vX_w=0$ on edges. Take the infimum of $n/d$ over $d>0$.
  The column spaces give Csonka's subspaces. Conversely, one chooses
  bases in those subspaces and extends the coordinate maps to vanish
  on the span of the neighbors.

## Lower bound

Take representations of $G$ of size $(b,a)$ and of $M_m(G)$ of size
$(n,d)$. Set $q=b/a$. Partition an auxiliary space of dimension $S$
into $m$ blocks of sizes

$$
c_i=a^{r-i}(b-a)^i,\qquad S=\sum_{i=0}^r c_i.
$$

The goal is a representation of $G$ of size $(Sn-c_0d,Sd)$.

1. For $i<r$, use copies of the first representation on blocks $i$
   and $i+1$ together, with demand $c_i$. This fits because
   $c_i+c_{i+1}=q c_i$ and $a$ divides $c_i$. At the bottom use the
   identity on block $r$. Each pair of consecutive blocks gets its
   own change of basis.
2. At vertex $v$, tensor the auxiliary factors for layer $i$ with the
   second representation's factors at $(i,v)$. Concatenate over $i$.
   For an edge $vw$, all pairings vanish. Distant layers have
   disjoint auxiliary supports. Consecutive layers and the bottom
   against itself are covered by the Mycielskian. All remaining
   same-layer pairings vanish by the auxiliary copy of $G$.
3. At a fixed vertex one can choose each change of basis to move
   the local columns into block $i$ and make the rows the corresponding
   coordinate projections. This makes the full diagonal pairing
   nonsingular. Using the adjugate in place of the inverse scales
   each row block by a nonzero determinant and makes the test
   polynomial. Each vertex's determinant polynomial is therefore
   nonzero. Their product has a nonzero evaluation over the algebraic
   closure, giving a simultaneous choice. Normalize the resulting
   diagonal blocks.
4. Every row kills block 0 tensored with the apex columns. Only
   layer 0 touches this block, and it is adjacent to the apex.
   Delete those $c_0d$ common unused dimensions. Only finitely many
   algebraic entries occur. Restricting scalars from the finite
   extension they generate multiplies both dimensions by its degree.

Thus $t+c_0/S\le n/d$. The fraction $c_0/S$ is the reciprocal of
$\sum_{i=0}^{m-1}(q-1)^i$. Taking $q\to t$ and then the infimum of
$n/d$ proves the lower bound. The construction and the passage to
the infimum are checked in `Compression.lean`,
[Core FieldExtension](../../Core/Combinatorics/FractionalHaemers/FieldExtension.lean),
`Widths.lean`, `Series.lean` and `Lower.lean`.

## Upper bound

The remaining modules give a block form of Csonka's construction.
Count heights from the bottom, with the apex at height $m$. Use
$b c_j$ copies of the original ambient space for index $j$. Up to
height $j$ each copy uses the representation of the vertex label.
Above $j$ it alternates between empty and full, starting empty.
Another $a c_0$ copies are full at odd heights and empty at even
heights. This keeps the demand constant at $Sab$ by
$(b-a)c_j=a c_{j+1}$. The ambient dimension is $(Sb+a c_0)b$,
which gives $q+c_0/S$ before taking the limit.
