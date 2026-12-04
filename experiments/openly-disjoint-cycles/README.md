# Regular digraphs with few openly disjoint cycles through each vertex

Cycles through a common vertex `v` of a digraph are *openly disjoint* when any two of them share
only `v`. `c(D)` is the largest number of openly disjoint cycles through one vertex of `D`, and
`c_r` is the minimum of `c(D)` over all `r`-regular digraphs. Seymour asked in 2005 whether
`c_r = r`.

This folder defines `r`-regular digraphs `D(b, l)` with small `c` and proves three bounds.

- `c_10 ≤ 8`.
- `c_r ≤ 8 ⌈r/10⌉`, `c_r ≤ 21 ⌈r/27⌉` and `c_r ≤ 47 ⌈r/61⌉` for every `r`.
- `limsup c_r / r ≤ 3 − √5 = 0.7639…` as `r → ∞`.

The limit of `c_r / r` exists (Steiner, arXiv:2604.13700, Corollary 18). To determine it is
Problem 2 of that paper and Problem 1.5 of Chen, Wu and Chen (arXiv:2610.41372). The smallest
upper bound for the limit that we found in the literature is `5/6`, from `c_r ≤ 5 ⌈r/6⌉` in
arXiv:2610.41372 (October 2026). [Prior work](#prior-work) says how far the search went.

The proofs below were written by an AI model and read by other AI models. No person has checked
them. Lean checks `c_10 ≤ 8`, `c_r ≤ 8 ⌈r/10⌉` and `c_r ≤ 21 ⌈r/27⌉`. Lean does not check the
general statement about `D(b, l)`, the bound `47 ⌈r/61⌉` or the bound `3 − √5`. The general
statement and `47 ⌈r/61⌉` have a proof on paper and a computer check of all members up to
degree 70; the bound `3 − √5` has a proof on paper.

## Definitions

A digraph is finite, has at least one vertex, and has no loops and no parallel arcs. A pair of
opposite arcs `u → w`, `w → u` is allowed and is a cycle of length two. This is the convention of arXiv:2610.41372,
Section 1. A digraph is `r`-regular when every vertex has out-degree `r` and in-degree `r`.
A cycle is a directed cycle.

A *separator* at a vertex `v` is a set `S` of vertices with `v ∉ S` such that every cycle
through `v` contains a vertex of `S`. Write `s(D)` for the least `t` such that every vertex of
`D` has a separator with at most `t` vertices.

**Lemma 1.** `c(D) ≤ s(D)`.

*Proof.* Let `S` be a separator at `v`. Each cycle of an openly disjoint collection through `v`
contains a vertex of `S`. These vertices differ from `v`, so no two cycles of the collection
contain the same one. The collection has at most `|S|` cycles. ∎

Menger's theorem gives `c(D) = s(D)`. Nothing below uses it.

## Results

**Theorem 2.** Let `b ≥ 1` and `l ≥ max(2, 3b − 1)` be integers such that `2b` divides
`l(l+1) + b(b−1)`. Put

    r = (l(l+1) + b(b−1)) / (2b),    k = r − l,    p = ⌈l / (2b)⌉,    G = 2bp.

The digraph `D(b, l)` defined below has `4p(r + b)` vertices, is `r`-regular, and satisfies

    c(D(b, l)) ≤ s(D(b, l)) ≤ max(r − l + 2b, G).

**Proposition 3.** Let `D₀` be an `r₀`-regular digraph with `r₀ ≥ 1` and `s(D₀) ≤ t₀`. For every
`r ≥ 0` there is an `r`-regular digraph `D` with `s(D) ≤ t₀ ⌈r/r₀⌉`. Hence `c_r ≤ t₀ ⌈r/r₀⌉`.

**Corollary 4.** `c_10 ≤ 8`, `c_27 ≤ 21` and `c_61 ≤ 47`. For every `r`,

    c_r ≤ 8 ⌈r/10⌉,    c_r ≤ 21 ⌈r/27⌉,    c_r ≤ 47 ⌈r/61⌉.

*Proof.* `D(1, 4)` has degree 10 and bound `max(10 − 4 + 2, 4) = 8`. `D(3, 12)` has degree 27
and bound `max(27 − 12 + 6, 12) = 21`. `D(7, 28)` has degree 61 and bound
`max(61 − 28 + 14, 28) = 47`. Apply Proposition 3. ∎

**Theorem 5.** `limsup c_r / r ≤ 3 − √5` as `r → ∞`. No member of the family has
`max(r − l + 2b, G) / r ≤ 3 − √5`, so `3 − √5` is the best constant that Theorem 2 gives.

Theorem 2 and Proposition 3 together give a bound `t₀ ⌈r/r₀⌉` for every degree `r`, where
`D(b, l)` has degree `r₀` and bound `t₀`. The best of these is smaller than the earlier bounds
listed in [What the sources give](#what-the-sources-give) for
`r = 10, 11, 14, 15, 16, 19, 20, 21, 22, 23` and for every `r ≥ 25`.
`bounds_by_degree.py --max-degree 420` computes this for `r ≤ 420`; for `r > 216` it follows
from `8 ⌈r/10⌉ < 5r/6`. The table shows
some degrees for which a member of the family has exactly that degree.

| `r` | 10 | 11 | 15 | 16 | 21 | 23 | 27 | 44 | 61 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| bound from `D(b, l)` | 8 | 9 | 12 | 13 | 17 | 18 | 21 | 34 | 47 |
| `(b, l)` | (1, 4) | (2, 6) | (1, 5) | (3, 9) | (1, 6) | (3, 11) | (3, 12) | (5, 20) | (7, 28) |
| smallest earlier bound | 9 | 10 | 14 | 14 | 20 | 20 | 25 | 40 | 55 |

## The digraphs D(b, l)

Fix `b` and `l` as in Theorem 2.

**Vertices.** There are two stages `c ∈ {0, 1}`. Each stage has `2p` sides `q ∈ {0, …, 2p−1}`.
The partner `q'` of the side `q` is obtained by flipping the lowest bit of `q`, so the partners
are `0 ↔ 1`, `2 ↔ 3`, and so on. The side `(c, q)` consists of

    heads    K(c, q, h)   for h ∈ {0, …, k−1},
    a chain  L(c, q, i)   for i ∈ {1, …, l},
    joints   O(c, q, g)   for g ∈ {0, …, b−1}.

The joint `O(c, q, g)` has the index `bq + g ∈ {0, …, G−1}`. For `i ∈ {1, …, l}` put

    d_i = max(l − i + 1, b),    D_i = d_1 + … + d_{i−1},    X_i = (i−b−1)(i−b)/2.

**Arcs.** There are eight rules. In every rule `c` ranges over the stages, `q` over the sides,
and `q'` is the partner of `q`. A rule produces one arc for every choice of the indices that it
lists.

    A1  L(c,q,i) → L(c,q,j)              for 1 ≤ i ≤ l and i < j ≤ l − max(0, b − i)
    A2  L(c,q,i) → K(c,q,(X_i + e) mod k)    for b < i ≤ l and 0 ≤ e < i − b
    A3  L(c,q,i) → K(c,q',h)             for 1 ≤ i ≤ l and 0 ≤ h < k
    A4  L(c,q,i) → O(c,q,g)              for 1 ≤ i ≤ l and 0 ≤ g < b
    A5  K(c,q,h) → L(c,q,i)              for 0 ≤ h < k and 1 ≤ i ≤ l
    A6  K(c,q,h) → K(c,q',(h + e) mod k)     for 0 ≤ h < k and 1 ≤ e ≤ k − b
    A7  K(c,q,h) → O(c,q,g)              for 0 ≤ h < k and 0 ≤ g < b
    A8  J → L(c,q,i), where J is the joint of stage 1 − c with index (bq + n) mod G,
                                         for 1 ≤ i ≤ l and D_i ≤ n < D_i + d_i

There are no other arcs.

In words: the chain of a side is an acyclic digraph, and its vertices with `i > b` also point to
some heads of their side. Every head points to the whole chain of its side. Chain vertices and
heads point to heads of the partner side and to the joints of their side; in `D(1, 2)`, the only
member with `k = b`, rule A6 is empty and heads point to no head. Each joint points only to
chain vertices of the other stage.

`D(1, 3)` has degree 6 and 56 vertices. The family started from a block that a SAT solver found
for degree 6 with `β = 2` and `m = 12` (see
[Side results](#side-results-for-degrees-4-and-5)); `D(1, 4)` and then the general definition
were built by hand from its analysis. That block was not kept. `block-search-results.tsv` records
only that the instance is satisfiable.

## Proof of Theorem 2

### Three facts about the parameters

**(F1)** `2bk = (l−b)(l−b+1)`, and `k ≥ l − b ≥ b`.

`2bk = 2br − 2bl = l(l+1) + b(b−1) − 2bl = (l−b)² + (l−b)`. Since `l − b + 1 ≥ 2b`, this gives
`2bk ≥ 2b(l−b)`. Finally `l − b ≥ 2b − 1 ≥ b`.

**(F2)** `d_1 + … + d_l = br`, and `d_i ≤ l ≤ G` for every `i`.

`d_i = l − i + 1` for `i ≤ l − b + 1` and `d_i = b` for the `b − 1` larger values of `i`. So the
sum is `(b + (b+1) + … + l) + b(b−1) = (l(l+1) − b(b−1))/2 + b(b−1) = br`. Also
`G = 2b ⌈l/(2b)⌉ ≥ l`.

**(F3)** On each side, rule A2 gives every head exactly `b` arcs, and no arc twice.

`X_{b+1} = 0` and `X_{i+1} = X_i + (i − b)`. So when `i` runs from `b+1` to `l`, the arcs of A2
go to the heads `0, 1, 2, …` in cyclic order without a gap. Their number is
`1 + 2 + … + (l−b) = (l−b)(l−b+1)/2 = bk` by (F1), which is `b` rounds through the `k` heads.
One chain vertex sends `i − b ≤ l − b ≤ k` consecutive arcs, so it sends them to different heads.

### D(b, l) has no loops and no parallel arcs

Each rule fixes the kind of the tail, the kind of the head, and whether they lie on the same
side, on partner sides, or in different stages. These data differ between any two rules; A2 and
A3 differ in the side of the head. So two different rules never produce the same arc.

Within A1, A3, A4, A5 and A7 the arc determines the indices. Within A2 an arc is produced once
by (F3). Within A6 the number `e` runs through `k − b < k` consecutive values, so the heads
`(h + e) mod k` differ. Within A8, for a fixed chain vertex, `n` runs through `d_i ≤ G`
consecutive values by (F2), so the joints differ.

An arc of A1 has `i < j`, and an arc of A6 joins different sides. In the other rules the tail
and the head are of different kinds. So there is no loop.

### D(b, l) is r-regular

*Out-degree of a chain vertex* `L(c,q,i)`. A1 gives `l − max(i, b)` arcs, A2 gives
`max(i, b) − b`, A3 gives `k`, and A4 gives `b`. The sum is `l + k = r`.

*Out-degree of a head.* A5 gives `l` arcs, A6 gives `k − b`, and A7 gives `b`. The sum is `r`.

*In-degree of a head* `K(c,q,h)`. A2 gives `b` arcs by (F3). A3 gives `l` arcs, one from each
chain vertex of the partner side. A6 gives `k − b` arcs, from the partner heads `(h − e) mod k`
with `1 ≤ e ≤ k − b`. The sum is `r`.

*In-degree of a chain vertex* `L(c,q,j)`. A5 gives `k` arcs. In A1, `L(c,q,i)` with `i < j`
points to `L(c,q,j)` exactly when `i ≥ j − (l − b)`: for `i ≥ b` this holds because `j ≤ l`,
and for `i < b` it is the condition `j ≤ l − (b − i)`. So A1 gives `min(j − 1, l − b)` arcs. A8
gives `d_j = l − min(j − 1, l − b)` arcs. The sum is `k + l = r`.

*In-degree of a joint.* A4 gives `l` arcs and A7 gives `k`. The sum is `r`.

*Out-degree of a joint.* By (F2) the intervals `[D_i, D_i + d_i)` split `[0, br)`. So the arcs
of A8 into the side `(c, q)` come from the joints of stage `1 − c` with the indices
`(bq + n) mod G` for `0 ≤ n < br`, one arc for each `n`. Fix a joint of stage `1 − c` with
index `t`. Write `n = b·n₁ + n₀` with `0 ≤ n₀ < b` and `0 ≤ n₁ < r`. Since `b` divides `G = 2bp`,
the congruence `bq + n ≡ t (mod G)` holds exactly when `n₀ ≡ t (mod b)` and
`q + n₁ ≡ ⌊t/b⌋ (mod 2p)`. The first condition fixes `n₀`. For each of the `r` values of `n₁`,
exactly one of the `2p` sides `q` satisfies the second. So the joint sends `r` arcs.

### Every vertex has a small separator

Write `N(c, q)` for the set of heads and chain vertices of the side `(c, q)`, and `O(c, q)` for
the set of its joints. The rules give four facts.

- **(R1)** An arc that starts in `N(c, q)` ends in `N(c, q)`, in a head of the partner side, or
  in `O(c, q)`.
- **(R2)** An arc that starts in a joint of stage `c` ends in a chain vertex of stage `1 − c`.
- **(R3)** An arc that ends in `L(c, q, i)` starts in a head of the side `(c, q)`, in
  `L(c, q, j)` with `j < i`, or in a joint of stage `1 − c`.
- **(R4)** An arc that ends in the head `K(c, q, h)` starts in one of the `b` chain vertices of
  the side `(c, q)` that point to it by A2, or in `N(c, q')`.

**Chain vertex** `v = L(c, q, i)`. Let `S` consist of the heads of the side `(c, q)` and the
joints in `O(c, q) ∪ O(c, q')`. Then `|S| = k + 2b` and `v ∉ S`. Suppose that a cycle `C` through
`v` avoids `S`. Follow `C` backwards from `v`. By (R3), while the current vertex is a chain
vertex of the side `(c, q)`, the vertex before it on `C` is a chain vertex of that side with a
smaller index or a joint of stage `1 − c`, because the heads of the side lie in `S`. The index
cannot decrease forever, so `C` contains a joint `w` of stage `1 − c`. Put
`M = N(c, q) ∪ N(c, q')`. Then `v ∈ M` and `w ∉ M`, so `C` uses an arc that leaves `M`. By (R1)
such an arc ends in `O(c, q) ∪ O(c, q') ⊆ S`. This contradicts the choice of `C`.

**Head** `v = K(c, q, h)`. Let `S` consist of the `b` chain vertices of the side `(c, q)` that
point to `v` by A2, the heads of the partner side, and the joints in `O(c, q)`. Then
`|S| = k + 2b` and `v ∉ S`. Suppose that a cycle `C` through `v` avoids `S`. By (R1) every arc
that leaves `N(c, q)` ends in `S`, so `C` stays in `N(c, q)`. The arc of `C` that enters `v`
therefore starts in `N(c, q)`. By (R4) it starts in one of the `b` chain vertices in `S`. This
contradicts the choice of `C`.

**Joint** `v` of stage `c`. Let `S` be the set of all joints of stage `1 − c`. Then `|S| = G` and
`v ∉ S`. Let `C` be a cycle through `v`. By (R2) the vertex after `v` on `C` is a chain vertex of
stage `1 − c`. By (R1) an arc that starts in a head or a chain vertex of stage `1 − c` ends in a
vertex of stage `1 − c`. The cycle returns to `v`, which lies in stage `c`, so it passes through
a joint of stage `1 − c`, a vertex of `S`.

Every vertex has a separator with at most `max(k + 2b, G)` vertices, and `k + 2b = r − l + 2b`.
With Lemma 1 this proves Theorem 2. ∎

## Proof of Proposition 3

**Blow-up.** Let `D` be `r`-regular and `m ≥ 1`. The digraph `D[m]` has the vertices `(u, x)`
with `u` a vertex of `D` and `x ∈ {1, …, m}`, and an arc `(u, x) → (w, y)` whenever `u → w` in
`D`. It has no loops and no parallel arcs, and it is `rm`-regular. We show `s(D[m]) ≤ m·s(D)`.

Let `S` be a separator at `v` in `D`, and let `C` be a cycle through `(v, x)` in `D[m]`. The
first coordinates of the vertices of `C`, starting and ending at `(v, x)`, form a closed walk
`v = u_0 → u_1 → … → u_n = v` in `D`. Let `j ≥ 1` be the least index with `u_j = v`. Deleting
repetitions from the walk `u_1 → … → u_{j−1}` gives a path from `u_1` to `u_{j−1}` that avoids
`v`, and with `v` it forms a cycle through `v` in `D`. This cycle contains a vertex of `S`, so
some `u_a` with `0 < a < j` lies in `S`. The corresponding vertex of `C` lies in
`S × {1, …, m}`. This set does not contain `(v, x)` and has `m|S|` vertices, so it is a
separator at `(v, x)`.

**Deleting a perfect matching.** Let `D` be `R`-regular with `R ≥ 1`. Form the bipartite graph
with one copy `u⁺` and one copy `u⁻` of every vertex, and an edge `u⁺w⁻` for every arc `u → w`.
It is `R`-regular. A set `X` of vertices `u⁺` sends `R|X|` edges to its neighbourhood, and
each neighbour receives at most `R` of them, so the neighbourhood has at least `|X|` vertices.
By Hall's theorem the graph has a perfect matching. Deleting the arcs of the matching from `D`
leaves an `(R − 1)`-regular digraph on the same vertices. A separator at `v` in `D` is a
separator at `v` in every digraph obtained by deleting arcs, so `s` does not increase.

**Conclusion.** Put `m = ⌈r/r₀⌉`. For `r ≥ 1`, the digraph `D₀[m]` is `r₀m`-regular with
`s ≤ t₀m`. Deleting `r₀m − r` perfect matchings one after the other gives an `r`-regular digraph
with `s ≤ t₀m`. For `r = 0` a single vertex will do. Lemma 1 gives `c_r ≤ t₀ ⌈r/r₀⌉`. ∎

Steiner proves `c_{rb} ≤ b·c_r` (arXiv:2604.13700, Proposition 1) with the same blow-up and a
separator obtained from Menger's theorem, and uses `c_i ≤ c_j` for `i ≤ j`, which he calls easy
to see and attributes to Mader. The version here is stated for `s` so that it does not need
Menger's theorem.

## Proof of Theorem 5

Put `f(x) = (x² − 2x + 5) / (x² + 1) = 1 − 2(x − 2)/(x² + 1)`.

**Lemma 6.** Let `P > Q ≥ 1` be coprime integers with `x = P/Q ≥ 2 + √3`. There are infinitely
many `m ≥ 1` for which `(b, l) = (Qm, Pm)` satisfies the hypotheses of Theorem 2. For these,
the bound of Theorem 2 is `r − l + 2b`, and `(r − l + 2b)/r → f(x)` as `m → ∞`.

*Proof.* `l = xb ≥ 3b` and `l ≥ 3`. The divisibility condition reads
`2Qm | Pm(Pm + 1) + Qm(Qm − 1)`, that is

    2Q | (P² + Q²) m + (P − Q).

A common prime divisor of `P² + Q²` and `Q` would divide `P`, so `gcd(P² + Q², Q) = 1`. If `Q`
is even, then `P` is odd, `P² + Q²` is odd, and `P² + Q²` is invertible modulo `2Q`. If `Q` is
odd, the congruence modulo `Q` has a solution `m`, and modulo 2 it holds for every `m` when `P`
is odd and for every odd `m` when `P` is even; the two moduli are coprime. In both cases the
solutions form a residue class modulo `2Q` or modulo `Q`, which contains infinitely many `m`.

With `l = xb`,

    r = ((x² + 1) b + x − 1) / 2,    r − l + 2b = ((x² − 2x + 5) b + x − 1) / 2.

`G = 2b ⌈x/2⌉ < (x + 2) b`. The assumption `x ≥ 2 + √3` means `x² − 4x + 1 ≥ 0`, that is
`(x² − 2x + 5)/2 ≥ x + 2`. So `G < r − l + 2b`, and the bound of Theorem 2 is `r − l + 2b`. The
quotient `(r − l + 2b)/r` tends to `(x² − 2x + 5)/(x² + 1)` as `b = Qm → ∞`. ∎

*Proof of Theorem 5.* Let `D(b, l)` have degree `r₀` and bound `t₀`. Proposition 3 gives
`c_r ≤ t₀ ⌈r/r₀⌉ ≤ t₀ r/r₀ + t₀`, so `limsup c_r / r ≤ t₀/r₀`. With Lemma 6,
`limsup c_r / r ≤ f(x)` for every rational `x ≥ 2 + √3`. The function `f` is continuous and
`2 + √5 > 2 + √3`, so `limsup c_r / r ≤ f(2 + √5)`. Now `(2 + √5)² + 1 = 10 + 4√5` and
`2(2 + √5 − 2)/(10 + 4√5) = √5/(5 + 2√5) = √5 − 2`, so `f(2 + √5) = 3 − √5`.

For the second sentence, let `(b, l)` be as in Theorem 2 and put `x = l/b`. Then
`x ≥ 3 − 1/b ≥ 2`, with `x = 2` only for `(b, l) = (1, 2)`. For `D(1, 2)` the quotient is
`3/3 = 1 > 3 − √5`. Let `x > 2`. Then
`(r − l + 2b)/r = (f(x)·A + x − 1)/(A + x − 1)` with `A = (x² + 1) b > 0`. Since `f(x) < 1` and
`x − 1 > 0`, this quotient is larger than `f(x)`. The derivative of `(x − 2)/(x² + 1)` is
`(−x² + 4x + 1)/(x² + 1)²`. It is positive for `0 < x < 2 + √5` and negative for `x > 2 + √5`,
so `(x − 2)/(x² + 1)` is largest at `2 + √5`, and `f(x) ≥ f(2 + √5) = 3 − √5` for `x > 0`.
Hence `max(r − l + 2b, G)/r > 3 − √5`. ∎

The convergence is slow. The smallest quotient among the members of degree at most 70 is
`47/61 = 0.7705` for `D(7, 28)`; among those of degree at most 1000 it is `746/976 = 0.7643`.

## Verification

### Lean

`TruthMines/OpenlyDisjointCycles/` contains the formal part. The statements use a digraph as a
loopless relation on a finite nonempty type, a cycle through `v` as the list of its other
vertices, and `seymourNumber r` for `c_r`: the least `t` such that some finite nonempty
`r`-regular digraph has at most `t` openly disjoint cycles through each vertex.

| File | Content |
| --- | --- |
| `Defs.lean` | Digraphs, regularity, cycles through a vertex, separators, Lemma 1 |
| `Scaling.lean` | Blow-up and deletion of a perfect matching (Hall's theorem from Mathlib) |
| `Certificate.lean` | A computable check of neighbour sets and separators, and its soundness |
| `Witness10.lean`, `Witness27.lean` | The data for `D(1, 4)` and `D(3, 12)` |
| `Main.lean` | Proposition 3, the first two bounds of Corollary 4, and `c_r ≥ 1` for `r ≥ 1` |

The main statements are `exists_isRegular_cycleBound` (for every `r` there is a finite nonempty
`r`-regular digraph with at most `8 ⌈r/10⌉` openly disjoint cycles through each vertex), its
variant `exists_isRegular_cycleBound'` for `21 ⌈r/27⌉`, and `seymourNumber_ten_le`.

The vertex type must be nonempty. On the empty type every digraph is `r`-regular for every `r`
and has no cycle, so without that condition `seymourNumber r` would be 0. An earlier version of
`Main.lean` had this defect; two reviewing models found it. `seymourNumber_pos` now proves
`c_r ≥ 1` for `r ≥ 1`, from the fact that a nonempty finite digraph in which every vertex has an
in-neighbour contains a cycle.

In Lean a separator at `v` is given as a pair `(W, S)`: `W` contains `v` and no in-neighbour of
`v`, and every arc that leaves `W` ends in `S`. If `(W, S)` is such a pair, then `S ∖ {v}` is a
separator in the sense above. Conversely a separator `S` gives the pair `(W, S)` with `W` the set
of vertices that `v` reaches without passing through `S`. A certificate file has one row per
vertex with four bit masks: the out-neighbours, the in-neighbours, the set `W` and the set `S`.
`Certificate.check` computes the conditions, and the kernel evaluates it by `decide +kernel`. No
`native_decide` and no `sorry` occur, and the proofs depend only on `propext`,
`Classical.choice` and `Quot.sound`. On 4 December 2026 a clean build of
`TruthMines.OpenlyDisjointCycles.Main` with Lean 4.35.0 took 45 seconds and at most 5.1 GB of
memory, and `tools/verify_lean.py --compiled` passed for the six files with 62 declarations.

`write_lean_certificate.py B L NAME > File.lean` writes a certificate file. The two files in the
repository are its output for `1 4 witness10` and `3 12 witness27`; a unit test compares them
with a fresh output. Lean proves that the digraphs in these files are regular and have the separators. It
does not state that they are `D(1, 4)` and `D(3, 12)`; that link is the generator. The same
check for `D(7, 28)` with its 544 vertices needed more than 10 GB of memory and was stopped, so
that member is not in Lean.

### Python

Run every script with `python3 -E -B -O`.

| Script | What it checks |
| --- | --- |
| `verify_two_sided_digraphs.py` | For every admissible `(b, l)` up to a degree: no loop, no repeated arc, all degrees equal `r`, and the separator of every vertex meets every cycle through it. Up to a number of vertices it also computes `c(D)` by maximum flow. |
| `independent_check.py` | For eight members: no loop, no repeated arc, all degrees equal `r`, and `c(D)` by maximum flow is at most the bound. Another model wrote the program from `statement.md` alone. It does not use the separators. |
| `check_implementations_agree.py` | The two programs produce the same arcs, compared as multisets, and the same `c(D)` for the digraphs up to a number of vertices. |
| `bounds_by_degree.py` | The table of bounds by degree. Arithmetic only. |
| `write_lean_certificate.py` | Writes the Lean certificate of one member. |
| `block_search.py` | Writes the SAT instances of the side results below. |
| `test_two_sided_digraphs.py`, `test_block_search.py` | Unit tests, including cases where the checks must fail. |

Results of the runs, all with the scripts of commit 6668a49:

- `verify_two_sided_digraphs.py --max-degree 70 --exact-up-to 0` passes for all 56 admissible
  pairs with degree at most 70. The largest digraph, `D(1, 11)`, has 1608 vertices.
- `verify_two_sided_digraphs.py --max-degree 30 --exact-up-to 280` computes `c(D)` for the 16
  members with at most 280 vertices. In all 16 cases `c(D)` equals the bound of Theorem 2, so
  the bound is attained there.
- `independent_check.py` finds the claims true for its eight pairs, with `c(D)` equal to the
  bound in each.
- `check_implementations_agree.py` compares 26 digraphs of degree at most 40. The arc lists
  agree, and so do the values of `c(D)` for the digraphs with at most 160 vertices.

The first statement given to the other model was ambiguous about which indices each rule ranges
over, and the program written from it reported repeated arcs. `statement.md` is the corrected
statement; the program in this folder was written from it in a fresh run. Both files are kept
as they were, so `statement.md` does not say that a digraph has at least one vertex.

## What the sources give

The following statements were read in the sources named. Nothing else is taken from the
literature.

- Seymour's question and the definitions: arXiv:2604.13700 (Problem 1) and arXiv:2610.41372
  (Section 1).
- The answer is yes for `r ≤ 3` and no for `r ≥ 6`; the cases `r = 4, 5` are open:
  arXiv:2610.41372. That paper attributes `r ≥ 8` to Mader and proves `r = 6, 7`.
- `⌈3r/22⌉ ≤ c_r ≤ 7 ⌈r/8⌉`, `c_{rb} ≤ b·c_r`, and the existence of `lim c_r / r`:
  arXiv:2604.13700 (Theorem 3, Corollary 5, Proposition 1, Corollary 18).
- For every `k ≥ 2` there is a `2k²`-regular digraph with `c ≤ 2k² − k + 1`: Mader, as quoted in
  arXiv:2604.13700, Theorem 4. Mader's papers were not read.
- `⌈r/6⌉ ≤ c_r ≤ 5 ⌈r/6⌉`: arXiv:2610.41372.

"Earlier bound" in the table above means the smallest of `r − 1` (for `r ≥ 6`), `5 ⌈r/6⌉`,
`7 ⌈r/8⌉` and `(2k² − k + 1) ⌈r/(2k²)⌉` for `k ≥ 2`.

## Prior work

`prior-work.md` is the unedited report of `tools/check_prior_art.py` for this topic.
`literature-notes.md` lists what was read and what was not.

The search found no upper bound for `lim c_r / r` below `5/6` and no bound `c_10 ≤ 8`. This says
only that none was found in what was read. `literature-notes.md` lists it: statements of the two
arXiv papers, the verdict files and notes of the public repositories in the report, and only
the titles of the remaining items. The report keeps at most five results per query and venue.
Google Scholar, MathSciNet and zbMATH were not searched, and Mader's two papers on the problem
were not read.

## Limits

- The proofs of Theorem 2 and Theorem 5 are on paper. Lean covers the two members `D(1, 4)` and
  `D(3, 12)` and Proposition 3.
- No person has reviewed the proofs.
- The lower bound `c_r ≥ ⌈r/6⌉` of arXiv:2610.41372 is untouched. The limit lies between `1/6`
  and `3 − √5`.
- Seymour's question for `r = 4` and `r = 5` stays open. See the next section.
- The family is one shape of digraph. Nothing here shows that other shapes cannot do better
  than `3 − √5`.

## Side results for degrees 4 and 5

Before the family was found, a SAT search looked for one block of a digraph of this kind with
degree 4 or 5 and fewer than `r` openly disjoint cycles through each vertex. It found none.
`block_search.py` writes the instances, and `block-search-results.tsv` lists every instance of
the final run with its result. The solver ran on one core of a shared machine at low priority,
so the times are rough.

A block has `m` inner vertices and `β` joints. Its arcs go from inner vertices to inner vertices
and to joints. Every inner vertex has out-degree `r` and in-degree at most `r`, and every joint
has in-degree `r`. The test digraph adds an arc from every joint to every inner vertex whose
in-degree is below `r`. An instance asks for a block in which every inner vertex has a set of
at most `r − 1` other vertices that meets every cycle through it in the test digraph. With
`--sym` the number `m` is even and the block has an automorphism that maps the inner vertex `u`
to `u + m/2` modulo `m` and swaps the joints in pairs; when `β` is odd, one joint stays fixed. Other
symmetries are not covered. With `--free` a joint may have any in-degree from 1 to `r`, and with
`--target T` the sets have at most `T` vertices.

Kissat 4.0.4 reported the following instances unsatisfiable, each within its time limit.

| `r` | options | `β` | `m` |
| --- | --- | --- | --- |
| 5 | none | 1 | 6, 7 |
| 5 | none | 2 | 6, 7 |
| 5 | none | 4 | 8 |
| 5 | `--sym` | 2 | 8 |
| 5 | `--sym` | 4 | 8, 10 |
| 5 | `--sym --free` | 1 | 8 |
| 5 | `--sym --free` | 2 | 8 |
| 4 | `--sym` | 1 | 6, 8 |
| 4 | `--sym` | 2 | 6, 8 |
| 4 | `--sym` | 3 | 6, 8, 10 |
| 4 | `--free` | 1 | 6, 7 |
| 4 | `--sym --free` | 1 | 6, 8 |

The same run found blocks for degree 6 (`β = 2`, `m = 12`, with and without `--sym`), degree 7
(`β = 2`, `m = 14`, `--sym`) and degree 8 (`β = 2`, `m = 12`, `--sym`), so the instances can be
satisfied where digraphs are known. For degree 6 it found no block with `--sym`, `β = 2` and
`m = 8`, and none with `--sym --target 4`, `β = 2` and `m ∈ {8, 10}`.

These are statements about the listed blocks of one model, not about all 4-regular or 5-regular
digraphs. No proof of unsatisfiability was recorded or checked; the results rest on the solver's
answer and on the encoding, which `test_block_search.py` tests against blocks of `D(1, 3)` and
`D(1, 4)`. Larger instances were tried earlier and ran into the time limit. A time limit
reached proves nothing. The last row of the file shows it: the solver did not decide the
degree 10 instance with `--sym --target 8`, `β = 2` and `m = 20` within 900 seconds, although
the block of `D(1, 4)` satisfies it (`test_block_search.py` checks that).
