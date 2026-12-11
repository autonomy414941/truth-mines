# Upper Bound `< 8440875 / 10000000` for Lebesgue's Universal Covering Problem

In 1914, Henri Lebesgue asked for the minimum area of a planar region `C ⊆ ℝ²` capable of covering every planar subset of diameter at most `1` under Euclidean rigid motions (rotations, reflections, and translations). This package constructs explicit `196`-sided rational convex universal covering polygons and proves in pure Lean 4 (standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry`, zero `native_decide`) that every planar set of diameter at most `1` admits an isometric embedding into them:

- **Stage 5 (`GentleStageBound.lean` / `GentleStagePolygonCheckpoint.lean`)**: `gentleUniversalCoverPolygon`, a `196`-sided rational convex universal cover of exact rational half-shoelace area `0.844087487354400395384…` and Lean-verified measure `volume gentleUniversalCoverPolygon < ENNReal.ofReal (8440875 / 10000000 : ℝ)`, together with two single-cut `196`-gons (`< 844087651 / 1000000000` and `< 844087803 / 1000000000`) and a fixed-coordinate union-hull lower-bound obstruction (`> 8440880122 / 10000000000`).

## Prior Art and Context

- **Classical constructions**: Pál (1920) established the circumscribed regular hexagon (`√3 / 2 ≈ 0.8660254`) and two-corner hexagon cut (`≈ 0.84529946`), followed by Sprague (1936, `0.8441377`), Hansen (1975, `0.8441377084`; 1992, `0.8441153`), [Baez, Bagdasaryan, and Gibbs (2015)](https://arxiv.org/pdf/1502.01251) (`0.8441153`), and [Philip Gibbs (2018)](https://arxiv.org/pdf/1810.10089) ([`Lebesgue.java`](https://github.com/PhilipGibbs/Lebesgue/blob/d4ad5f9960ca57f55138f184672793f80241d704/Lebesgue.java), `0.8440935944`), with rigorous interval-arithmetic area verification by [Gonzalez (2026)](https://doi.org/10.5281/zenodo.21701519) ([PDF](https://f-keys.com/papers/pdf/rigorous-areas-classical-lebesgue-universal-covering.pdf)) (`0.844093594386489758783`). (An unverified lower area claim by [López Miranda (2026)](https://doi.org/10.5281/zenodo.23535128) is geometrically invalid for universal covering.)
- **Positive-knot computational upper bound**: [Ali Uyar (Dec 2026)](https://doi.org/10.5281/zenodo.24852139) ([blog note](https://aliuyar.dev/math/lebesgue-universal-cover-0844088/), [`137-lebesgue-universal-cover`](https://github.com/aliuyar1234/verified-math-bounds/tree/main/137-lebesgue-universal-cover)) obtained a Python-verified rational upper bound `168817577271531 / 200000000000000 = 0.844087886357655` (`< 0.8440879`), noting `< 0.844087` as open and providing no proof-assistant formalization.
- **Lower bounds**: [Brass and Sharifi (2005)](https://doi.org/10.1142/s0218195905001828) (`0.832`), [Tomar (2026)](https://doi.org/10.5281/zenodo.24644666) ([`lebesgue-cover-bound`](https://github.com/tejasvi/lebesgue-cover-bound), `0.8366` in Lean 4), and [Eren (2026)](https://doi.org/10.5281/zenodo.23711421) (`0.8368` in C++).

## Main Theorems and Modules

- `Defs.lean` & `ConstantWidthCompletion.lean`: Defines `IsUniversalCover` and `IsConstantWidthOne` on `Plane = EuclideanSpace ℝ (Fin 2)` and proves via Zorn's lemma (`isUniversalCover_iff_forall_constantWidthOne`) that every planar set of diameter `≤ 1` embeds into a closed convex body of constant width `1`.
- `RotationPlacement.lean`, `SlantedOctagon.lean`, `SegmentBounds.lean`, `QuerySpecVerifier.lean`, `PlacementVerifier.lean`, `TreeVerifier.lean`: Soundness of rational Weierstrass-tick rotation frames, continuous intermediate-value root bracketing for circumscribed regular-hexagon alignment (`∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2`), slanted-octagon polar-cone support bounds, and branch-and-bound box/plane contraction trees.
- `GibbsBaseline.lean` & `StageBootstrap.lean`: Proves Gibbs' baseline reflection reduction (`verifyStage0_sound`) and the multi-layer telescoped stage upgrade (`verifyTelescopedStage_sound`), enabling arbitrary finite chains of nested corner cuts without re-verifying earlier layers.
- `GentleDisjunctiveHullObstruction.lean`: Proves via pairwise-disjoint open upper/lower half-plane star sectors (`volume_gt_of_convex_superset_gentleSingleCutPolygons` and `volume_gt_uyar_of_convex_superset_gentleSingleCutPolygons`, requiring no `MeasurableSet` hypothesis on `C`) that any convex planar set containing both `gentleLeftCutUniversalCoverPolygon` and `gentleRightCutUniversalCoverPolygon` in their fixed hexagon-inscribed coordinates has `197`-vertex convex-hull area `0.8440880122773284… > 8440880122 / 10000000000 > 168817577271531 / 200000000000000`.
- `KernelTypes.lean`, `TreeCutHelpers.lean`, `FastTreeCert.lean`, `UltraTreeCert.lean`, `HyperTreeCert.lean`, `TurboTreeCert.lean`, `BlitzTreeCert.lean`, `WarpTreeCert.lean`: Compositional, zero-typeclass, target-hoisted RLE kernel evaluators (`verifyWarpNode_eq`, `verifyBlitzNode_eq`, `verifyTurboNode_eq`, `verifyHyperNode_eq`, `verifyUltraNode_eq`, `verifyFastNode_to_verifyNodeF`) reducing all sharded certificate subtrees via `decide +kernel` without `native_decide`.
- Six-stage certificate ladder:
  1. `StageBaselineExclusion`: Baseline reflection-fan exclusion (`1,557` nodes).
  2. `StageNegativeKnotAnchor`: Anchor negative-knot corner cut (`kv = -0.080, dv = 0.000280`, `173` nodes).
  3. `StageDeepNegativeKnot`: Deep negative-knot stage (`kv = -0.048, dv = 0.000405`, `7,065` nodes).
  4. `StageSlightNegativeKnot`: Slight negative-knot stage (`kv = -0.014, dv = 0.000434`, `45,513` nodes).
  5. `StageGentlePositiveKnot`: Gentle positive-knot stage (`kv = +0.022, dv = 0.000447`, `162,733` nodes), yielding `< 8440875 / 10000000` in `GentleStageBound.lean`.

## Reproduce

```sh
python3 tools/verify_lean.py --compiled --json TruthMines/LebesgueUniversalCovering/GentleStageBound.lean
python3 tools/verify_lean.py --compiled --json TruthMines/LebesgueUniversalCovering/Questions.lean
```
