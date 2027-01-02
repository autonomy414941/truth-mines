# Cooperative Games with Transferable Utility

Unconditional, pure-MIT Lean 4 formalizations of the foundational structure theory of finite
cooperative games with transferable utility (TU games) on arbitrary finite player sets `N`:

1. **Unanimity Basis Theorem & Möbius Inversion** (Shapley 1953; Harsanyi 1959)
2. **Shapley's Axiomatization Theorem** and all three canonical formulas for the Shapley value
   (Shapley 1953; Harsanyi 1959)
3. **Young's Marginality and Strong Monotonicity Axiomatizations** (Young 1985)
4. **Bondareva–Shapley Theorem** characterizing core nonemptiness via balancedness
   (Bondareva 1963; Shapley 1967)
5. **Shapley–Ichiishi Characterization of Convex Games** and the **Edmonds–Shapley Core Vertex
   Theorem** (Edmonds 1970; Shapley 1971; Ichiishi 1981)

## Modules and Public Declarations

| Declaration(s) | Module | Literature Locator | Summary |
| --- | --- | --- | --- |
| `TUGame`, `core`, `unanimityGame`, `harsanyiDividend`, `initialSegment`, `predecessors`, `marginalVector`, `shapleyValue`, `IsEfficient`, `AreSymmetricPlayers`, `IsSymmetric`, `IsNullPlayer`, `SatisfiesNullPlayer`, `IsAdditive`, `SatisfiesMarginality`, `IsStronglyMonotone`, `IsBalanced`, `IsBalancedGame`, `IsConvexGame` | `Statement` | Peleg & Sudhölter (2007), Ch. 2–3, 8; Maschler–Solan–Zamir (2013), Ch. 16–18 | Public vocabulary definitions and vector-space instances (`FunLike`, `AddCommGroup`, `Module ℝ`) for TU games on `N : Type u`. |
| `Claim.tuGame_vector_space_evaluation_laws`, `tuGame_vector_space_evaluation_laws` | `Statement`, `Theorem` (`Proof/Basic`) | Peleg & Sudhölter (2007), Ch. 2; Maschler–Solan–Zamir (2013), Ch. 16 | Extensionality, evaluation, and finite-sum laws for `TUGame N`. |
| `Claim.core_bounds_convexity_and_compactness`, `core_bounds_convexity_and_compactness` | `Statement`, `Theorem` (`Proof/Basic`) | Peleg & Sudhölter (2007), Ch. 3; Maschler–Solan–Zamir (2013), Ch. 17 | Coordinate bounding-box inequalities, convexity, closedness, and compactness of `core v`. |
| `Claim.unanimity_basis_and_mobius_inversion`, `unanimity_basis_and_mobius_inversion` | `Statement`, `Theorem` (`Proof/Basic`) | Shapley (1953); Harsanyi (1959); Peleg & Sudhölter (2007), Ch. 8 | Harsanyi dividends, Möbius inversion on `Finset N`, unique expansion in nonempty unanimity games, and linear independence over `ℝ`. |
| `Claim.marginal_vector_telescoping_laws`, `marginal_vector_telescoping_laws` | `Statement`, `Theorem` (`Proof/ShapleyValue`) | Shapley (1953, 1971) | Initial-segment and predecessor identities together with telescoping sums and efficiency of marginal vectors. |
| `Claim.shapley_value_canonical_formulas`, `shapley_value_canonical_formulas` | `Statement`, `Theorem` (`Proof/ShapleyValue`) | Shapley (1953); Harsanyi (1959); Young (1985) | Equivalence of coalition-size weighted, uniform ordering average, and Harsanyi dividend formulas, plus satisfaction of all classical value axioms. |
| `Claim.shapley_axiomatization`, `shapley_axiomatization` | `Statement`, `Theorem` (`Proof/ShapleyValue`) | Shapley (1953); Peleg & Sudhölter (2007), Theorem 8.1.3 | Efficiency, Symmetry, Null-Player, and Additivity uniquely characterize `shapleyValue`. |
| `Claim.young_monotonicity_axiomatizations`, `young_monotonicity_axiomatizations` | `Statement`, `Theorem` (`Proof/ShapleyValue`) | Young (1985), Theorem 2; Peleg & Sudhölter (2007), Ch. 8 | Efficiency, Symmetry, and Marginality (or Strong Monotonicity) uniquely characterize `shapleyValue` without Additivity. |
| `Claim.bondareva_shapley_core_nonemptiness`, `bondareva_shapley_core_nonemptiness` | `Statement`, `Theorem` (`Proof/CoreAndConvexGames`) | Bondareva (1963); Shapley (1967); Peleg & Sudhölter (2007), Theorem 3.1.4 | Bondareva–Shapley Theorem: `(core v).Nonempty ↔ IsBalancedGame v`. |
| `Claim.convex_game_marginal_core_characterization`, `convex_game_marginal_core_characterization` | `Statement`, `Theorem` (`Proof/CoreAndConvexGames`) | Shapley (1971); Ichiishi (1981); Peleg & Sudhölter (2007), Section 3.5 | Supermodularity iff increasing marginal contributions iff every marginal vector lies in `core v`, implying core nonemptiness, balancedness, and `shapleyValue v ∈ core v`. |
| `Claim.convex_game_core_convex_hull_marginal_vectors`, `convex_game_core_convex_hull_marginal_vectors` | `Statement`, `Theorem` (`Proof/CoreAndConvexGames`) | Edmonds (1970); Shapley (1971); Peleg & Sudhölter (2007), Ch. 3 | Edmonds–Shapley Core Vertex Theorem: for convex `v`, `core v = convexHull ℝ (Set.range (marginalVector v))`. |

## Relationship to Mathlib

- Reuses locally convex Hahn–Banach separation (`Mathlib.Analysis.LocallyConvex.Separation`:
  `geometric_hahn_banach_point_closed` for Bondareva–Shapley and
  `geometric_hahn_banach_closed_point` for Edmonds–Shapley), finite-set convex-hull closedness
  (`Set.Finite.isClosed_convexHull`), sequential compactness in product boxes
  (`IsCompact.tendsto_subseq`), tuple sorting (`Mathlib.Data.Fin.Tuple.Sort`) for Ichiishi's
  converse and Abel summation, and finite permutation counting (`Mathlib.Data.Fintype.Perm`).
- Mathlib contains no cooperative TU game theory (`TUGame`, core, Harsanyi dividends, Shapley
  value, Bondareva–Shapley balancedness, convex/supermodular games, or core vertex theorems).

## License

All Lean files in this concept package are released under the MIT license
(`SPDX-License-Identifier: MIT`).

## References

- L. S. Shapley, *A value for n-person games*, in Contributions to the Theory of Games II,
  Ann. of Math. Stud. 28 (1953), 307–317 (`doi:10.1515/9781400881970-018`).
- J. C. Harsanyi, *A bargaining model for the cooperative n-person game*, in Contributions to the
  Theory of Games IV, Ann. of Math. Stud. 40 (1959), 325–355 (`doi:10.1515/9781400882168-019`).
- O. N. Bondareva, *Some applications of linear programming methods to the theory of cooperative
  games*, Problemy Kibernetiki 10 (1963), 119–139 (`Zbl 1013.91501`).
- L. S. Shapley, *On balanced sets and cores*, Naval Res. Logist. Quart. 14 (1967), 453–460
  (`doi:10.1002/nav.3800140404`).
- J. Edmonds, *Submodular functions, matroids, and certain polyhedra*, in Combinatorial Structures
  and Their Applications (1970), 69–87 (`Zbl 0268.05019`; reprinted in Springer LNM 2570,
  `doi:10.1007/3-540-36478-1_2`).
- L. S. Shapley, *Cores of convex games*, Internat. J. Game Theory 1 (1971), 11–26
  (`doi:10.1007/BF01753431`).
- T. Ichiishi, *Super-modularity: applications to convex games and to the greedy algorithm for LP*,
  J. Econom. Theory 25 (1981), 283–286 (`doi:10.1016/0022-0531(81)90007-7`).
- H. P. Young, *Monotonic solutions of cooperative games*, Internat. J. Game Theory 14 (1985),
  65–72 (`doi:10.1007/BF01769885`).
- B. Peleg and P. Sudhölter, *Introduction to the Theory of Cooperative Games*, 2nd ed., Springer
  (2007), Chapters 2, 3, and 8 (`doi:10.1007/978-3-540-72945-7`).
- M. Maschler, E. Solan, and S. Zamir, *Game Theory*, Cambridge University Press (2013),
  Chapters 16–18 (`doi:10.1017/CBO9780511794216`).
