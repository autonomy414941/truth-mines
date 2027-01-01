# Cooperative Games with Transferable Utility

Unconditional, pure-MIT Lean 4.35.0 formalizations of five cornerstone theorems of
cooperative game theory with transferable utility (TU games) on arbitrary finite
player sets `N`:

1. **Unanimity Basis Theorem & Möbius Inversion** (Shapley 1953; Harsanyi 1959)
2. **Shapley's Axiomatization Theorem** and all three canonical formulas for the
   Shapley value (Shapley 1953; Harsanyi 1959)
3. **Young's Strong Monotonicity / Marginality Axiomatization** (Young 1985)
4. **Bondareva–Shapley Theorem** characterizing core nonemptiness via balancedness
   (Bondareva 1963; Shapley 1967)
5. **Shapley–Ichiishi Characterization of Convex Games** and the **Edmonds–Shapley
   Core Vertex Theorem** (Edmonds 1970; Shapley 1971; Ichiishi 1981)

## Modules and Main Declarations

| Declaration(s) | Module | Literature Locator | Summary |
| --- | --- | --- | --- |
| `TUGame`, `FunLike`, `AddCommGroup`, `Module ℝ` | `Basic` | Peleg & Sudhölter (2007), Ch. 2; Maschler–Solan–Zamir (2013), Ch. 16 | Finite cooperative TU games `v : Finset N → ℝ` with `v ∅ = 0` and their real vector-space structure. |
| `core`, `le_of_mem_core`, `mem_core_le_sub_sum_singletons`, `mem_core_le_sub_erase`, `convex_core`, `isClosed_core`, `isCompact_core` | `Basic` | Peleg & Sudhölter (2007), Ch. 3; Maschler–Solan–Zamir (2013), Ch. 17 | The core `core v`, explicit coordinate bounding box, convexity, closedness, and compactness. |
| `unanimityGame`, `harsanyiDividend`, `sum_harsanyiDividend_eq`, `harsanyiDividend_unanimityGame`, `eq_sum_harsanyiDividend_smul_unanimityGame`, `eq_harsanyiDividend_of_eq_sum`, `linearIndependent_unanimityGame` | `Basic` | Shapley (1953); Harsanyi (1959); Peleg & Sudhölter (2007), Ch. 8 | Unanimity games, Harsanyi dividends, Möbius inversion on `Finset N`, and the Unanimity Basis Theorem. |
| `initialSegment`, `predecessors`, `marginalVector`, `sum_marginalVector_initialSegment`, `sum_marginalVector` | `ShapleyValue` | Shapley (1953, 1971) | Player orderings `σ : Fin (Fintype.card N) ≃ N`, marginal contribution vectors, and telescoping efficiency. |
| `shapleyValue`, `shapleyValue_eq_avg_marginalVector`, `shapleyValue_unanimityGame`, `shapleyValue_eq_sum_harsanyiDividend` | `ShapleyValue` | Shapley (1953); Harsanyi (1959); Peleg & Sudhölter (2007), Ch. 8 | Coalition-size weighted formula, uniform average over all `|N|!` orderings, and Harsanyi dividend formula. |
| `IsEfficient`, `AreSymmetricPlayers`, `IsSymmetric`, `IsNullPlayer`, `SatisfiesNullPlayer`, `IsAdditive`, `shapley_axiomatization` | `ShapleyValue` | Shapley (1953); Peleg & Sudhölter (2007), Theorem 8.1.3; Maschler–Solan–Zamir (2013), Ch. 18 | Shapley's axiomatic characterization: Efficiency, Symmetry, Null-Player, and Additivity uniquely determine `shapleyValue`. |
| `SatisfiesMarginality`, `IsStronglyMonotone`, `young_axiomatization_marginality`, `young_axiomatization_strongMonotonicity` | `ShapleyValue` | Young (1985); Peleg & Sudhölter (2007), Ch. 8 | Young's axiomatic characterization without Additivity: Efficiency, Symmetry, and Marginality (equivalently, Strong Monotonicity) uniquely determine `shapleyValue`. |
| `IsBalanced`, `IsBalancedGame`, `bondareva_shapley` | `CoreAndConvexGames` | Bondareva (1963); Shapley (1967); Peleg & Sudhölter (2007), Theorem 3.1.4; Maschler–Solan–Zamir (2013), Section 17.3 | Bondareva–Shapley Theorem: `(core v).Nonempty ↔ IsBalancedGame v`. |
| `IsConvexGame`, `isConvexGame_iff_marginal_mono`, `marginalVector_mem_core_of_isConvex`, `isConvexGame_iff_forall_marginalVector_mem_core`, `core_nonempty_of_isConvex`, `isBalancedGame_of_isConvex`, `shapleyValue_mem_core_of_isConvex` | `CoreAndConvexGames` | Shapley (1971); Ichiishi (1981); Peleg & Sudhölter (2007), Section 3.5 | Supermodularity iff increasing marginal contributions iff every marginal vector lies in `core v`; core nonemptiness, balancedness, and Shapley value membership in the core for convex games. |
| `core_eq_convexHull_marginalVector` | `CoreAndConvexGames` | Edmonds (1970); Shapley (1971); Peleg & Sudhölter (2007), Ch. 3 | Edmonds–Shapley Core Vertex Theorem: for convex `v`, `core v = convexHull ℝ (Set.range (marginalVector v))`. |

## Mathlib v4.35.0 Reuse and Gap Notes

- **What Mathlib v4.35.0 provides and this package reuses directly**:
  - Locally convex Hahn–Banach separation (`Mathlib.Analysis.LocallyConvex.Separation`:
    `geometric_hahn_banach_point_closed` for the Bondareva–Shapley theorem and
    `geometric_hahn_banach_closed_point` for the Edmonds–Shapley core vertex theorem),
    together with `NormedSpace.toLocallyConvexSpace` (`Mathlib.Analysis.LocallyConvex.WithSeminorms`).
  - Compactness and closedness of finite-set convex hulls
    (`Mathlib.Analysis.Convex.Topology`: `Set.Finite.isClosed_convexHull`) and sequential
    compactness in product boxes (`Mathlib.Topology.Sequences`: `IsCompact.tendsto_subseq`).
  - Tuple sorting (`Mathlib.Data.Fin.Tuple.Sort`: `Tuple.sort`, `Tuple.monotone_sort`,
    `Tuple.lt_card_le_iff_apply_le_of_monotone`) for both Ichiishi's converse and the
    Edmonds–Shapley Abel summation argument.
  - Finite permutation/equivalence counting (`Mathlib.Data.Fintype.Perm`).
- **What is missing from Mathlib v4.35.0 and `TruthMines/Core/`**:
  - Mathlib v4.35.0 contains no cooperative TU game theory (`TUGame`, core, Harsanyi
    dividends, Shapley value, Bondareva–Shapley balancedness, convex/supermodular
    games, or core vertex characterizations).
  - Existing modules under `TruthMines/Core/GameTheory/` have zero overlap:
    `GameTheory/ShapleyNetworkDesign.lean` covers undirected network-design potential
    games and Rosenthal's potential (non-cooperative congestion/cost-sharing games),
    `GameTheory/NashEquilibrium/` covers strategic-form Nash equilibrium existence, and
    `GameTheory/AdditiveEFX/` covers indivisible-goods fair division.

## License

All files in this package are released under the MIT license
(`SPDX-License-Identifier: MIT`), with zero Apache-2.0 `TruthMines/Core/` imports
(all external imports are standard Mathlib v4.35.0 modules).

## References

- L. S. Shapley, *A value for n-person games*, in Contributions to the Theory of
  Games II, Ann. of Math. Stud. 28 (1953), 307–317.
- J. C. Harsanyi, *A bargaining model for the cooperative n-person game*, in
  Contributions to the Theory of Games IV, Ann. of Math. Stud. 40 (1959), 325–355.
- O. N. Bondareva, *Some applications of linear programming methods to the theory of
  cooperative games*, Problemy Kibernetiki 10 (1963), 119–139.
- L. S. Shapley, *On balanced sets and cores*, Naval Res. Logist. Quart. 14 (1967),
  453–460.
- J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in
  Combinatorial Structures and Their Applications (1970), 69–87.
- L. S. Shapley, *Cores of convex games*, Internat. J. Game Theory 1 (1971), 11–26.
- T. Ichiishi, *Super-modularity: applications to convex games and to the greedy
  algorithm for LP*, J. Econom. Theory 25 (1981), 283–286.
- H. P. Young, *Monotonic solutions of cooperative games*, Internat. J. Game Theory
  14 (1985), 65–72.
- B. Peleg and P. Sudhölter, *Introduction to the Theory of Cooperative Games*,
  2nd ed., Springer (2007), Chapters 3 and 8.
- M. Maschler, E. Solan, and S. Zamir, *Game Theory*, Cambridge University Press
  (2013), Chapters 17 and 18.
