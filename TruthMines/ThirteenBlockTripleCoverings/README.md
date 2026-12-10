# Thirteen-Block Triple Coverings

Lean 4 formalization of the $52/27$ thirteen-block triple-covering density obstruction and the
infinite exact covering number $C(2k - c, k, 3) = 14$ ($2k \ge 27c$, $c \ge 2$) from
[`experiments/thirteen-block-triple-coverings`](../../experiments/thirteen-block-triple-coverings/README.md)
for `coveringNumber3 v k` ($C(v, k, 3)$).

## Main Proved Statements

- **`fractional_thirteen_block_obstruction`** (`Main.lean`): Every three-wise intersecting support
  family `S : Finset (Finset (Fin 13))` and feasible weighting `w` at per-label capacity `K > 0`
  satisfies `∑ s ∈ S, w s < (52 / 27) * K`.
- **`thirteen_block_density_bound`** (`Main.lean`): Every triple covering of `Fin v` by `b ≤ 13`
  blocks of size `k` (`3 ≤ k ≤ v`) satisfies `27 * v < 52 * k`.
- **`coveringNumber3_eq_fourteen`** and **`coveringNumber3_two_mul_sub_eq_fourteen`** (`Main.lean`):
  Whenever `c ≥ 2` and `27 * c ≤ 2 * k`, `coveringNumber3 (2 * k - c) k = 14`
  (lowering Gardiner's $k \ge 25c$ / $k \ge 59$ threshold to $2k \ge 27c$).
- **`coveringNumber3_seventy_nine_forty_one`** (`Main.lean`): `coveringNumber3 79 41 = 14`
  ($C(79, 41, 3) = 14$).
- **`coveringNumber3_seventeen_nine_le_thirteen`** and **`fractional_seventeen_ninths_attained`**
  (`AffineAttainment.lean`): Kernel-verified $13$-block triple covering of `Fin 17` by $9$-element
  blocks (`coveringNumber3 17 9 ≤ 13`), attaining fractional density $17/9$ on `Fin 13`.
- **`Questions.lean`**: Registers and settles `ThirteenBlockFractionalObstruction`,
  `CoveringNumber3TwoKMinusCFourteen`, and `CoveringNumber3SeventyNineFortyOne` in `#frontier`, and
  poses the open sharp-endpoint question `ThirteenBlockFractionalSupremumSeventeenNinths` ($17/9$).

## Module Structure

- `Defs.lean` — `IsTripleCovering`, `coveringNumber3`, `IsThreeWiseIntersecting`, `labelLoad`,
  `IsFeasibleWeighting`, and `tripleCovering_induces_feasibleWeighting`.
- `SupportCompression.lean` — Normalization to $(K = 27/2, V = 26)$ and rank-$13$ Carathéodory
  support compression (`compress_to_thirteen_positive_supports`).
- `WeightProfile.lean` — Degree bounds, heavy-pair/quintuple weight caps ($33/8$, $29/4$, $33/5$,
  $87/8$, $29/2$, $699/40$), forced $7$-light / $6$-heavy split, and combinatorial reduction
  `seven_light_six_heavy_reduction` to `ValidSevenSixProfile L C`.
- `DagChecker.lean` — Structural-recursion decidable DAG verifier (`checkDag`, `checkDagSlice`,
  `checkDag_of_slices`) with explicit bidirectional column-permutation witnesses.
- `UniformOverlapDag.lean` — Kernel-verified $17$-node refutation DAG (`uniformOverlapDag_valid`
  via `by decide +kernel`) for uniform three-overlap light profiles.
- `FourOverlapDagData.lean`, `FourOverlapDagUpper.lean`, `FourOverlapDagLower.lean` —
  Kernel-verified $41$-node refutation DAG (`fourOverlapDag_valid` via `by decide +kernel`) for
  single four-overlap light profiles.
- `DagSoundness.lean` — Soundness of `checkDag` against `ValidSevenSixProfile L C`, proving
  `no_valid_seven_light_six_heavy_profile`.
- `AffineAttainment.lean` — Fiber-lifted $14$-block affine plane coverings of $\mathbb{F}_2^3$ for
  all four residues $k \bmod 4$ and the $17$-point, $13$-block size-$9$ witness.
- `Main.lean` — Top-level fractional obstruction, integral density bound, and exact $14$-block
  covering theorems.
- `Questions.lean` — `@[open_question, search_keys ...]` frontier declarations and settlement
  theorems.

## Verification

From a full Lake build workspace at the repository root:

```sh
lake build TruthMines.ThirteenBlockTripleCoverings.Questions
python3 tools/verify_lean.py --compiled --json TruthMines/ThirteenBlockTripleCoverings/*.lean
python3 -E -B tools/check_submission.py --diff main --run-verifiers
```
