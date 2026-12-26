# Strict Mycielski increase beyond finite attainment

[Lavi and Sason, Section 8, Question 2](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf#page=40)
ask about strict increase of capacity under the Mycielski construction
when the original capacity is unattained at every finite length. They
suggest testing their Section 5 families. We use the distinguishability
convention of the theorem they cite,
[Csonka and Simonyi, Theorem 1](https://arxiv.org/abs/2312.09224).
Thus $C(G)$ is the Shannon capacity of the complementary graph and $M$
acts on $G$. A disjoint union of confusability graphs becomes a complete
join in this convention.

## Results

In [Solution.lean](Solution.lean) (specified as `Claim.join_gain` in [Statement.lean](Statement.lean)), `join_gain` proves that for a finite
complete join of nonempty graphs $H_a$, if each $H_a$ has a length-$d$
OR code of size $v_a^d$, then

$$
C(M(G))>\sum_a v_a,\qquad G=\bigoplus_a H_a.
$$

In particular there is strict increase whenever the sum is $C(G)$.
Different attaining lengths in the components can be replaced by a
common multiple. The strict gap depends on $d$, the graph order, the
number of components and the rate. It does not go to zero as the
length needed to approach the sum grows.

* [Solution.lean](Solution.lean), `example_5_1` (`Claim.example_5_1` in [Statement.lean](Statement.lean)), checks all three
  claims for the complement of [Example 5.1](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf#page=26).
  Its capacity is $1+\sqrt5$, no positive power attains it and its
  Mycielskian has larger capacity. We use the existing pentagon matrix
  for the upper bound. An integer recurrence and the irrationality of
  $\sqrt5$ exclude attainment.
* The theorem applies to the whole polynomial family of
  [Theorem 5.6](https://www.aimspress.com/aimspress-data/math/2026/1/PDF/math-11-01-111.pdf#page=28).
  Here is how the literature supplies the inputs to `join_gain`.
  Expand the polynomial as a disjoint union of strong-product monomials,
  counting repeated terms separately. Each Kneser factor in the paper
  has an optimal one-letter code (a star). Each self-complementary
  factor has a two-letter code $(x,\sigma(x))$ given by a complementing
  isomorphism, with rate the square root of its order. Taking products
  gives a length-two code for every monomial at the product rate.
  Lavi and Sason give equality of capacity with the sum of these rates.
  Thus their family cannot give counterexamples. This application uses
  their evaluation of capacity externally. The Lean theorem takes
  arbitrary finite codes and proves the strict comparison with their
  sum directly.

The general case of Question 2 remains open. If the component rates
only approach capacity with unbounded $d$, these inequalities alone
need not give strictness at the limit.

## Why the gain survives long codes

The more general theorem `strict_of_local` (`Claim.strict_of_local` in
[Statement.lean](Statement.lean), proved in [Solution.lean](Solution.lean))
uses codes with the following property. Label letters so distinct labels
always distinguish. Within each fixed label pattern, partition the
positions into blocks of size at most $d$. Different projections on a
block must have a distinguishing pair inside it. Blocks can depend on
the entire pattern. The code need not factor across them. See `Local` in
[Statement.lean](Statement.lean).

Take $r=|V(G)|d|A|$ independent rows of one such code, where $A$ is
the label alphabet. Lift exactly one letter per column to the clone
layer. The only possible loss of an edge is at a position lifted in
both arrays. The modular checksum of Csonka and Simonyi works on a
clique. It needs extra care here, since two different letters in an
ordinary code column may be confusable.

1. For each column and each group of $|A|$ rows, the sum modulo
   $|A|$ of the label indices selects a candidate row. It is
   impossible for two such groups to differ only at the same
   selected row.
2. Within each set of $d$ groups choose one candidate per column
   so no two columns use a candidate in the same row and local block.
   Hall's condition holds by counting occurrences. Each column offers
   $d$ and each row-block pair receives at most $d$. Selection depends
   only on the label patterns ([Selection.lean](Selection.lean),
   [Route.lean](Route.lean)).
3. Each column now has $|V(G)|$ candidates. Use the checksum of their
   actual letters to choose the clone. Different label patterns retain
   a distinguishing pair by the first checksum. For equal patterns,
   a lost edge at a common clone requires a letter difference at
   another candidate by the second checksum. That candidate belongs
   to a block with no clone, so a distinguishing pair survives in
   that block ([Protection.lean](Protection.lean), [Tag.lean](Tag.lean)).
4. Every column now distinguishes from an all-apex column. Take $l$
   copies of the array and in each column independently insert one
   all-apex packet in any of $l+1$ locations. For initial code size $m$
   and length $n$, this gives

   $$
   (l+1)^n m^{rl}\text{ messages in } nr(l+1)\text{ positions.}
   $$

   With target rate $t$, fix $l>t^r$. This code beats $t$ as soon as
   $m^{1/n}$ is close enough to $t$ ([Insert.lean](Insert.lean),
   [Gain.lean](Gain.lean)).

For the join, take the component as label. In each pattern pack equal
labels into groups of $d$ and use a component code on each full group.
A final incomplete group uses a fixed word. This loses at most one
factor of $v_a^d$ per label over the entire pattern. Summing sizes
over all patterns therefore approaches the target sum while keeping
$d$ fixed ([Packing.lean](Packing.lean), [Payload.lean](Payload.lean),
[Join.lean](Join.lean)).
