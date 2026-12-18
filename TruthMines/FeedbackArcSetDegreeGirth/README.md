# Feedback arc sets in oriented graphs of bounded degree and girth

## Problem

Gutin, Nielsen, Yeo and Zhou, *Feedback Arc Sets and Feedback Arc Set Decompositions in Weighted
and Unweighted Oriented Graphs* ([arXiv:2501.06935](https://arxiv.org/abs/2501.06935), v3 of
19 Dec 2025), define `fas(Δ, g)` as the supremum of `fas(D) / a(D)`. The supremum runs over
oriented graphs `D` with maximum total degree `Δ(D) ≤ Δ` and directed girth `g(D) ≥ g`. Here
`fas(D)` is the minimum size of a feedback arc set and `a(D)` is the number of arcs.

Their **Problem 3** asks: for `Δ ∈ {3, 4, 5}`, what is the least integer `g ≥ 3` with
`fas(Δ, g) > 1/g`? For `Δ = 4` and `Δ = 5` they note that this `g` lies in `{4, …, 8}`. It is at
least 4 because `fas(4, 3) = fas(5, 3) = 1/3` (Hanauer–Brandenburg–Auer; Gutin–Lei–Yeo–Zhou). It
is at most 8 because of their girth-8 subcubic example.

## Result (Lean)

`Basic.lean` exhibits the oriented graph `D₉` on `Fin 9`, with out-neighbourhoods:

| vertex | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| out-neighbours | 5, 7 | 0, 7 | 1, 3 | 6, 8 | 2, 8 | 2, 6 | 1, 4 | 3, 4 | 0, 5 |

It proves the following:

- `D₉` is an oriented graph (no loops, no digons). Every vertex has in-degree 2 and out-degree 2,
  so `Δ(D₉) = 4`. It has 18 arcs.
- `D₉` has directed girth at least 4 (`d9_girth`) and has a directed 4-cycle (`d9_has_fourCycle`).
- Every feedback arc set of `D₉` has at least 5 arcs (`five_le_card_of_isFeedbackArcSet`).
- An explicit 5-arc feedback arc set exists (`d9_fiveArc_isFeedbackArcSet`), so `fas(D₉) = 5`.

The headline theorem is `exists_orgraph_degree_four_girth_four_fas_gt_quarter`.

**Consequence.** `fas(4, 4) ≥ 5/18 > 1/4`, and hence `fas(5, 4) ≥ 5/18 > 1/4`. Together with
`fas(4, 3) = fas(5, 3) = 1/3`, which is cited from the literature and not formalized here, the
least `g` in Problem 3 is `g = 4` for both `Δ = 4` and `Δ = 5`. Problem 3 for `Δ = 3`, where the
answer is 7 or 8, is untouched.

**Proof idea.** `D₉` has exactly nine directed 4-cycles, and every arc lies on exactly two of
them. A feedback arc set meets all nine cycles, so it has at least `9/2` arcs. Since a feedback
arc set has a whole number of arcs, it has at least `⌈9/2⌉ = 5 > 18/4` arcs. The fractional
directed-cycle packing number of `D₉` is exactly `9/2 = a(D₉)/4`. The strict inequality therefore
comes from rounding up.

## Computational remarks (not formalized)

Exhaustive search over oriented graphs with `Δ ≤ 4` and directed girth `≥ 4` found:

- On at most 8 vertices, no such graph has `fas > a/4`.
- On 9 vertices, the only examples are labelled copies of `D₉`, so `D₉` has the minimum possible
  order. The search covered every orientation with the girth constraint of every biconnected
  graph with minimum degree 2.
- Local search also found such graphs on 10, 12 and 14 vertices, with ratios 5/19, 6/23 and 7/27.

The uniform-cost bound also gives `fasd(D₉) ≤ ⌊18/5⌋ = 3 < 4`, a second witness for
`fasd(4, 4) = 3`. That equality was established by Wu–Peng (Zenodo 10.5281/zenodo.25068156,
December 2026) using a `K_{4,4}` orientation.
