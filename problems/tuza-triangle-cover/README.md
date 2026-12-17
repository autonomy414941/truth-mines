# Tuza's triangle packing and covering conjecture

Status: open

**Target.** For every finite simple undirected graph G, show that the minimum size τ of an edge set meeting all triangles is at most twice the maximum size ν of a family of pairwise edge-disjoint triangles. This is the unrestricted integral problem posed by Tuza in 1981. Equality is possible on K₄.

**Prior art (source checks).** [Vuong, December 8](https://arxiv.org/abs/2612.12882) proves 8/3 for simple graphs. [Shi's unrefereed manuscript](https://github.com/shiruilin2026/tuza-conjecture) reports 3462/1411, with the author's note that independent verification is needed. The starting constructions optimize disjoint single triangles and two-page books and compare multiple covers. [PR 470](https://github.com/tomato414941/truth-mines/pull/470) established 8/3 for weighted Fano-free binary geometries. Do not treat 8/3 as a simple-graph record.

**Plan (argument to test).** Aim at the full flagship conjecture. Explore exchange inequalities between a maximum packing and the complement of an optimal cover. In particular exploit the structure of paths through a removed edge in the maximum triangle-free subgraph and switches preserving its size. Compare this with the book-based obstructions. Avoid special graph restrictions.
