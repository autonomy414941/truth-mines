# Berge's Maximum Theorem, Kakutani–Fan–Glicksberg Fixed-Point Theorem, Debreu–Glicksberg–Fan Theorem, and Nash's Equilibrium Existence Theorem

This package formalizes the core topological and fixed-point foundations of
non-cooperative game theory and mathematical economics:

1. **Closed Graph Theorems and Finite Products for Correspondences**
   (`Correspondence.lean`): both directions of the closed graph characterization
   for upper hemicontinuous correspondences, intersection of a compact-valued
   upper hemicontinuous correspondence with a closed graph, the finite-product
   generalized tube lemma (Wallace's theorem), and finite Cartesian products of
   compact-valued upper hemicontinuous correspondences.
2. **Berge's Maximum Theorem** (`Correspondence.lean`): continuity of the
   optimal value function and upper hemicontinuity (with nonempty compact
   values) of the argmax correspondence for continuous payoffs on hemicontinuous
   nonempty compact-valued constraint correspondences in arbitrary topological
   spaces.
3. **Kakutani–Fan–Glicksberg Fixed-Point Theorem** (`Kakutani.lean`): existence
   of a fixed point `x ∈ F x` for any upper hemicontinuous (or closed-graph)
   correspondence with nonempty closed convex values mapping a nonempty compact
   convex subset `K` of any real normed space (completeness not required) into
   itself.
4. **Debreu–Glicksberg–Fan Theorem and Nash's Equilibrium Existence Theorem**
   (`Nash.lean`): existence of a Nash equilibrium for finite-player
   strategic-form games with nonempty compact convex strategy spaces in real
   normed spaces and continuous unilaterally quasiconcave (in particular,
   concave) payoffs, together with Nash's 1950/1951 mixed-strategy equilibrium
   existence theorem and its pure-strategy deviation characterization for all
   finite games.

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 and `TruthMines/Core/` without
duplicating existing definitions or theorems:

- **Mathlib `UpperHemicontinuousOn` and `LowerHemicontinuousOn`**
  (`Mathlib.Topology.Semicontinuity.Hemicontinuity`): reused directly throughout
  rather than introducing a parallel hemicontinuity predicate.
- **Mathlib `generalized_tube_lemma`** (`Mathlib.Topology.Compactness.Compact`):
  reused to prove the closed-graph intersection theorem, the finite-product tube
  lemma, and Berge's Maximum Theorem in arbitrary topological spaces without
  Hausdorff or metrizability assumptions.
- **Mathlib `QuasiconcaveOn` and `ConcaveOn.quasiconcaveOn`**
  (`Mathlib.Analysis.Convex.Quasiconvex`): reused directly for unilateral payoff
  quasiconcavity in `debreu_glicksberg_fan`.
- **Mathlib `Convexity.StdSimplex`**
  (`Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex`): reused
  directly (using the non-deprecated `Convexity.StdSimplex` API) to represent
  mixed strategies in `MixedProfile`, `expectedPayoff`,
  `IsMixedNashEquilibrium`, and `nash_equilibrium_exists`.
- **`TruthMines.Core.Topology.SchauderFixedPoint.schauder_fixed_point_of_compact_convex`**:
  reused directly inside `kakutani_fan_glicksberg` via partition-of-unity
  continuous approximate selections on finite $\varepsilon$-nets (neither
  Brouwer's nor Schauder's fixed-point theorem is re-proved here).

Mathlib v4.35.0 includes `UpperHemicontinuousOn`/`LowerHemicontinuousOn` (along
with pointwise sequential lemmas `UpperHemicontinuousAt.mem_of_tendsto` and
`UpperHemicontinuousAt.of_sequences`) and Sion's minimax theorem
(`Mathlib.Topology.Sion`), but does not contain the general closed-graph
characterization of upper hemicontinuity, finite products
of upper hemicontinuous correspondences, Berge's Maximum Theorem, the
Kakutani–Fan–Glicksberg fixed-point theorem, the Debreu–Glicksberg–Fan theorem,
or Nash's equilibrium existence theorem.

## Modules

| Module | Contents |
|---|---|
| `Correspondence.lean` | Closed graph theorems (Aliprantis & Border Thms. 17.10, 17.11, 17.25), continuous post-composition, finite-product tube lemma (`generalized_tube_lemma_pi`), finite products of compact-valued upper hemicontinuous correspondences (Thm. 17.28), `optimalValue`, `argmaxCorrespondence`, and Berge's Maximum Theorem (`berge_maximum_theorem`, Thm. 17.31). |
| `Kakutani.lean` | Kakutani–Fan–Glicksberg fixed-point theorem in arbitrary real normed spaces (`kakutani_fan_glicksberg`) via $\varepsilon$-net partition-of-unity approximate selections and `schauder_fixed_point_of_compact_convex`, plus the closed-graph formulations (`kakutani_fixed_point_of_isClosed_graph_subtype`, `kakutani_fixed_point_of_isClosed_graph`). |
| `Nash.lean` | Strategic-form games (`IsNashEquilibrium`, `bestResponse`), the Debreu–Glicksberg–Fan theorem (`debreu_glicksberg_fan`, `debreu_glicksberg_fan_concave`), finite mixed-strategy games (`MixedProfile`, `expectedPayoff`, `IsMixedNashEquilibrium`), the pure-strategy deviation characterization (`isMixedNashEquilibrium_iff_forall_pure`), and Nash's equilibrium existence theorem (`nash_equilibrium_exists`). |

## Key Declarations

| Declaration | Module | Reference | Summary |
|---|---|---|---|
| `isClosed_graph_of_upperHemicontinuousOn`, `isClosed_graph_of_upperHemicontinuousOn_compact` | `Correspondence` | Aliprantis & Border Thm. 17.10 | Upper hemicontinuous correspondence with closed values into a regular space (or compact values into a Hausdorff space) on a closed set has closed graph. |
| `upperHemicontinuousOn_inter_isClosed_graph` | `Correspondence` | Aliprantis & Border Thm. 17.25 | Intersection of a compact-valued upper hemicontinuous correspondence with a closed-graph relation is upper hemicontinuous. |
| `upperHemicontinuousOn_of_isClosed_graph_subtype`, `upperHemicontinuousOn_of_isClosed_graph` | `Correspondence` | Aliprantis & Border Thm. 17.11 | Correspondence with closed graph taking values in a fixed compact set is upper hemicontinuous. |
| `upperHemicontinuousOn_image`, `upperHemicontinuousOn_prod`, `generalized_tube_lemma_pi`, `upperHemicontinuousOn_pi` | `Correspondence` | Aliprantis & Border Thm. 17.28 | Continuous images and finite Cartesian products of compact-valued upper hemicontinuous correspondences are upper hemicontinuous. |
| `optimalValue`, `argmaxCorrespondence`, `berge_maximum_theorem` | `Correspondence` | Berge (1959) Ch. VI §3; Aliprantis & Border Thm. 17.31; Border Ch. 12 | Continuity of `optimalValue u Φ` and upper hemicontinuity with nonempty compact values of `argmaxCorrespondence u Φ`. |
| `kakutani_fan_glicksberg` | `Kakutani` | Kakutani (1941); Bohnenblust–Karlin (1950); Fan (1952); Glicksberg (1952); Aliprantis & Border Cor. 17.55 | Upper hemicontinuous correspondence with nonempty closed convex values mapping a nonempty compact convex set in any real normed space into itself has a fixed point. |
| `kakutani_fixed_point_of_isClosed_graph_subtype`, `kakutani_fixed_point_of_isClosed_graph` | `Kakutani` | Kakutani (1941); Border Ch. 15 | Closed-graph formulations of the Kakutani–Fan–Glicksberg fixed-point theorem. |
| `IsNashEquilibrium`, `bestResponse`, `debreu_glicksberg_fan`, `debreu_glicksberg_fan_concave` | `Nash` | Debreu (1952); Fan (1952); Glicksberg (1952); Border Ch. 19 | Existence of a Nash equilibrium for finite-player strategic-form games with nonempty compact convex strategy sets in real normed spaces and continuous unilaterally quasiconcave (or concave) payoffs. |
| `MixedProfile`, `expectedPayoff`, `IsMixedNashEquilibrium`, `expectedPayoff_update_eq_sum_pure`, `isMixedNashEquilibrium_iff_forall_pure` | `Nash` | Nash (1950, 1951); Border Ch. 19 | Mixed strategies via `Convexity.StdSimplex`, expected payoff multilinearity, and equivalence between mixed and pure unilateral deviation conditions. |
| `nash_equilibrium_exists` | `Nash` | Nash (1950, 1951) | Every finite strategic-form game with finitely many players and finite nonempty pure strategy sets admits a mixed-strategy Nash equilibrium. |

## License

All files in this package are released under the MIT license
(`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/`
imports (all external imports are standard Mathlib modules plus pure-MIT
`TruthMines/Core/Topology/SchauderFixedPoint/`).

## References

- S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J.
  8 (1941), 457–459.
- H. F. Bohnenblust and S. Karlin, *On a theorem of Ville*, in Contributions to
  the Theory of Games I, Ann. of Math. Stud. 24 (1950), 155–160.
- J. F. Nash, *Equilibrium points in n-person games*, Proc. Natl. Acad. Sci.
  USA 36 (1950), 48–49.
- J. F. Nash, *Non-cooperative games*, Ann. of Math. (2) 54 (1951), 286–295.
- G. Debreu, *A social equilibrium existence theorem*, Proc. Natl. Acad. Sci.
  USA 38 (1952), 886–893.
- K. Fan, *Fixed-point and minimax theorems in locally convex topological linear
  spaces*, Proc. Natl. Acad. Sci. USA 38 (1952), 121–126.
- I. L. Glicksberg, *A further generalization of the Kakutani fixed point
  theorem, with application to Nash equilibrium points*, Proc. Amer. Math. Soc.
  3 (1952), 170–174.
- C. Berge, *Espaces Topologiques: Fonctions Multivoques*, Dunod, Paris (1959),
  Chapter VI, §3.
- K. C. Border, *Fixed Point Theorems with Applications to Economics and Game
  Theory*, Cambridge University Press (1985), Chapters 12, 15, and 19.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A
  Hitchhiker's Guide*, 3rd ed., Springer (2006), Chapters 17 and 20.
