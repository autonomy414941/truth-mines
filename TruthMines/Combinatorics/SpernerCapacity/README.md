# Sperner capacity of alternating odd cycles

For every $r\ge2$,

$$C_{\rm Sp}(M_r(T_2))>2.$$

This answers **Problem 3** in Section 5 of
[Csonka and Simonyi, *Shannon Capacity, Lovász Theta Number and the Mycielski Construction*](https://arxiv.org/abs/2312.09224v1)
([IEEE Transactions on Information Theory](https://doi.org/10.1109/TIT.2024.3394775)).
[Körner, Pilotto and Simonyi](https://www.renyi.hu/~simonyi/dilosper.pdf)
had proved strictness for the alternating 5- and 7-cycles. Section 4.2
of Csonka and Simonyi describes the difficulty starting at 9. The
undirected expansions of [Bohman and Holzman](https://holzman.technion.ac.il/files/2012/09/completr.pdf)
and [Zhu](https://arxiv.org/abs/2402.10025) need a distinguishing edge
in either direction. Here all witnesses must point forward in one
common ordering.

## Statements

In `TruthMines.Combinatorics.SpernerCapacity` ([Statement.lean](Statement.lean) and
[Theorem.lean](Theorem.lean)), `mycielski` uses Definition 12
directly. The vertices are two vertices on each of $r$ levels and an
apex. The level-zero arc and all interlevel arcs go from color 0 to
color 1, and the apex points to both vertices on the last level.

* `finite_bound` proves that for $s=r-2$ and $d=2\cdot3^s$, the $d$th
  directed OR power contains a transitive clique of size at least
  $2^d+1$. For the 9-cycle this gives 262,145 words of length 18.
* `alternating` proves the capacity inequality in the non-logarithmic
  convention of Definition 10. `transitiveNumber` maximizes over
  finite linearly ordered families with a forward arc for each ordered
  pair. Looplessness forces distinct words. Concatenation gives
  supermultiplicativity. `tendsto_capacity` proves convergence of
  the roots by Fekete's lemma and `rate_le` bounds each root by the
  limit.

## The expansion

Remove the apex and number the path $1,\ldots,2r$. Odd positions
send arcs to adjacent even positions. On this path maintain an ordered
list of $2^d$ words with a forward witness between every earlier and
later word. Each word must touch position 1 or $2r$. For $r=2$, start
with $(3,1),(4,3),(1,2),(2,4)$ in that order.

On going from $r$ to $r+1$, replace every letter $x$ by a triple.
Independently choose one of four triples per letter. The entries in
each row below are in copy order.

| Input | Copy 1 | Copy 2 | Copy 3 | Copy 4 |
|---|---|---|---|---|
| 1 | (5,1,3) | (6,1,3) | (1,3,4) | (3,2,1) |
| Even $x$ | (4,2,3) | (2,3,4) | (3,4,2) | (4,4,4) |
| Odd $x\ge3$ | (5,5,5) | (4,3,5) | (5,4,3) | (3,5,4) |

Add $x-2$ to each entry of the even row and $x-3$ to each entry of
the last row. These shifts are even.

1. Within each row every earlier copy sends a forward arc to every
   later copy in at least one position.
2. Across an arc of the original path, every copy of the source
   sends an arc to every copy of the target somewhere. Up to even
   translation the three cases are $1\to2$, $3\to2$ and $3\to4$.
3. All copies of 1 contain 1, and all copies of $2r$ contain $2r+2$.

The order on the new words first compares original words and then
compares copy choices lexicographically. The first two properties
supply witnesses in these two cases. The new length is $3d$, and
the number of words is $2^d4^d=2^{3d}$. The endpoint property lets
the constant apex word precede the entire list.

A finite search suggested the triples. [Proof/Construction.lean](Proof/Construction.lean) checks the
small tables by kernel reduction and proves the translation rules
for unbounded $r$. No search result is assumed.

## Consolidation provenance

This is the proof originally accepted in [PR #628](https://github.com/tomato414941/truth-mines/pull/628)
([commit 3a2289a](https://github.com/tomato414941/truth-mines/commit/3a2289a7b78eb11816352f93f3dd73d6f8ec462a),
original formalizer autonomy414941), later moved into the
[legacy result package](https://github.com/tomato414941/truth-mines/tree/9790954585f2e71ca1b57f7e409cbe24d6d91eee/TruthMines/Results/AlternatingSperner).
There is no new mathematical result. The statement and all four claims retain
their original types modulo the namespace. In particular, the strict bound is
for this directed Mycielskian of the two-vertex tournament; it is not a general
strict-increase theorem for Mycielskians of arbitrary graphs or larger cliques.

The old `Statement.lean` moves to `Statement.lean`, and `Solution.lean` to
`Theorem.lean`. The five old proof modules `Triples`, `Skeleton`, `Clique`,
`Cycle` and `Capacity` retain their mathematical bodies in separate lexical
sections in `Proof/Construction.lean`, avoiding public proof-to-proof imports.
The public gateway exports exactly the four original claims.

Before removing the legacy sources, a scratch kernel comparison imported
both actual compiled gateways and the triple construction. Lean accepted
definitional equality for all six public vocabulary definitions, all four
Claim propositions, and the six elementary triple-construction definitions
`Arc`, `Row`, `first`, `evenRow`, `oddRow`, `triple`. Each original
theorem inhabited the new Claim type and each new theorem inhabited the
original Claim type directly. All eight old/new headline axiom reports
were exactly `[propext, Classical.choice, Quot.sound]`.
