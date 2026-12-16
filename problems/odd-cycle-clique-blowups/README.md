# Odd cycles of cliques and Hedetniemi's conjecture

Status: open

## Target

Tardif's question in Zhu, [Question 6.5](https://arxiv.org/abs/2502.16078).
For each d ≥ 2, can J = C_{2d+1}[K_m] have both χ(J) > n and χ(K_n^J) > n?

## Central gap

Write n = 2m+k. Previously 0 < dk < m was at issue, by the clique bound
and χ(J)=2m+⌈m/d⌉. The new necessary condition is

    m/(2d−1) < k < m/d.

The last-step argument below also handles m=(2d−1)k−1 when dk<m.
For d=2 the first remaining pair after this refinement is m=7, k=3,
hence n=17.
A vertex of K_n^J assigns a word of length m to each row of the cycle.
Two vertices are adjacent exactly if equal entries across them never
occur at adjacent positions in J.

## Ruled out

- **Lean.** Theorem `tardif` excludes every k>0 with (2d−1)k ≤ m.
  The general theorem `blowup_bound` works for any base on p ≥ 2
  vertices in a connected ordering, whenever (p−2)k ≤ m and χ(J)>n.
- **Argument.** A rule certifying a color solely by its support through
  one common family of sets with pairwise cross-adjacency cannot work
  when k>0 and n≥2d+1. Assign each row its own color, forcing one whole
  row into the family. Properly color its three-row closed neighborhood
  with 2m colors, and use one extra color everywhere else. No support
  inside the neighborhood contains an edge, as required by self-pairing.
  The extra support has no cross-edge to the original row.

## Progress

Call a row clean if injective and disjoint from all adjacent rows.
Otherwise some label there is unavailable on that row to every
neighboring assignment. Process two adjacent rows as one clique,
coloring failures by such a label. On the clean survivors a choice
of any of the 2m positions gives a color. For neighboring assignments
equality of colors forces equality of positions.

At each subsequent row compress its palette from 2m+k to m+k by
deleting the labels on an earlier clean neighbor, replacing the last
palette label with the deleted one each time. Adjacent words avoid both
deleted labels, so equality still lifts to equality before compression.
Color failures, then reuse the m positions on the clean subgraph and
keep all colors outside the compressed palette. This costs just k
colors per additional row. All surviving rows cannot be clean since
that gives an n-coloring of J.

## Last-step refinement (argument only)

In fact the sweep can save one more color at the very last step.
Assume dk<m and m=(2d−1)k−1. At the last step, rows 0,...,2d−1 are clean.
Their odd-indexed rows lose at most k labels per two-step move,
so rows 1 and 2d−1 share at least m−(d−1)k > 0 labels. For each
survivor choose any such common label b. It avoids row 0 both locally
and across edges, by row 1. Every label on row 2d avoids b both
locally and across edges, by row 2d−1. Consequently one can compress
row 2d against row 0 and the single extra position b together. These
m+1 positions are injective and compatible across edges. This leaves
m+k−1 colors, exactly the budget 2m−(2d−2)k. The previous step has
k more colors and can use ordinary compression. This excludes the
previous first residual instance d=2, m=5, k=2. This observation is
outside the formal theorem.

## Next

The last step is the bottleneck. If the preceding 2d rows are clean,
their endpoints have at most (d−1)k labels in common, by moving in
steps of two along this path. The final row avoids both endpoints,
so has at most dk distinct labels. Can one compress against both
endpoints at once while preserving agreement across edges? The endpoint
labels in common can have different positions in their respective rows.
Deleting one row may destroy injectivity of the second. For d=2,
k=3, m=7 one needs two extra positions. The common-label method can
supply one per disjoint block of (d−1)k+1 indices of row 1, but here
that would require 8 indices. Seek a way to share the spare index
without losing compatibility.

## Branch / PR

[Ready PR #644](https://github.com/tomato414941/truth-mines/pull/644),
branch `odd-cycle-clique-blowups`. Six Lean modules in `CycleBlowup`.
Scoped build, compiled proof and axiom checks, and static checks passed.
