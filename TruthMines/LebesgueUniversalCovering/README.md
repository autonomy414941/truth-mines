# Upper Bound `< 844087 / 1000000` for Lebesgue's Universal Covering Problem

In 1914, Henri Lebesgue asked for the minimum area of a planar region `C ⊆ ℝ²` capable of covering every planar subset of diameter at most `1` under Euclidean rigid motions (rotations, reflections, and translations). This package constructs an explicit `196`-sided rational convex universal covering polygon `finalUniversalCoverPolygon` of exact rational area `0.844086956096... < 844087 / 1000000` and proves in Lean 4 (standard axioms only, zero `sorry`, zero `native_decide`) that every planar set of diameter at most `1` admits an isometric embedding into `finalUniversalCoverPolygon`.

## Prior Art and Context

- **Classical constructions**: Pál (1920) established the circumscribed regular hexagon (`√3 / 2 ≈ 0.8660254`) and two-corner hexagon cut (`≈ 0.84529946`), followed by Sprague (1936, `0.8441377`), Hansen (1975, `0.8441377084`; 1992, `0.8441153`), [Baez, Bagdasaryan, and Gibbs (2015)](https://arxiv.org/pdf/1502.01251) (`0.8441153`), and [Philip Gibbs (2018)](https://arxiv.org/pdf/1810.10089) ([`Lebesgue.java`](https://github.com/PhilipGibbs/Lebesgue/blob/d4ad5f9960ca57f55138f184672793f80241d704/Lebesgue.java), `0.8440935944`), with rigorous interval-arithmetic area verification by [Gonzalez (2026)](https://doi.org/10.5281/zenodo.21701519) ([PDF](https://f-keys.com/papers/pdf/rigorous-areas-classical-lebesgue-universal-covering.pdf)) and Truth Mines [`experiments/lebesgue-universal-covering`](../../experiments/lebesgue-universal-covering) (`0.844093594386489758783`). (An unverified lower area claim by [López Miranda (2026)](https://doi.org/10.5281/zenodo.23535128) is geometrically invalid for universal covering.)
- **Positive-knot computational upper bound**: [Ali Uyar (Dec 2026)](https://doi.org/10.5281/zenodo.24852139) ([`137-lebesgue-universal-cover`](https://github.com/aliuyar1234/verified-math-bounds/tree/main/137-lebesgue-universal-cover), [`PAPER.tex`](https://raw.githubusercontent.com/aliuyar1234/verified-math-bounds/main/137-lebesgue-universal-cover/PAPER.tex)) obtained a Python-verified rational upper bound `168817577271531 / 200000000000000 = 0.844087886357655` (`< 0.8440879`), explicitly noting `< 0.844087` as open and providing no proof-assistant formalization.
- **Lower bounds**: [Brass and Sharifi (2005)](https://doi.org/10.1142/s0218195905001828) (`0.832`), [Tomar (2026)](https://doi.org/10.5281/zenodo.24644666) ([`lebesgue-cover-bound`](https://github.com/tejasvi/lebesgue-cover-bound), `0.8366` in Lean 4), and [Eren (2026)](https://doi.org/10.5281/zenodo.23711421) (`0.8368` in C++).

This formalization improves the best upper bound across `0.844087` to `< 844087 / 1000000` (`0.844086956096...`) and provides a full Lean 4 kernel-verified proof from Euclidean isometries and constant-width completion down to exact rational polygon measure.

## Main Theorems and Modules

- `Defs.lean` & `ConstantWidthCompletion.lean`: Defines `IsUniversalCover` and `IsConstantWidthOne` on `Plane = EuclideanSpace ℝ (Fin 2)` and proves via Zorn's lemma (`isUniversalCover_iff_forall_constantWidthOne`) that every planar set of diameter `≤ 1` embeds into a closed convex body of constant width `1`.
- `RotationPlacement.lean`, `SlantedOctagon.lean`, `SegmentBounds.lean`, `QuerySpecVerifier.lean`, `PlacementVerifier.lean`, `TreeVerifier.lean`: Soundness of rational Weierstrass-tick rotation frames, continuous intermediate-value root bracketing for circumscribed regular-hexagon alignment (`∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2`), slanted-octagon polar-cone support bounds, and branch-and-bound box/plane contraction trees.
- `GibbsBaseline.lean` & `StageBootstrap.lean`: Proves Gibbs' baseline reflection reduction (`verifyStage0_sound`) and the multi-layer telescoped stage upgrade (`verifyTelescopedStage_sound`), enabling arbitrary finite chains of nested corner cuts without re-verifying earlier layers.
- `PlanarPolygonArea.lean`, `FinalPolygonArea.lean`, `BaselineCertificates.lean`: Proves that the two-dimensional Lebesgue measure `volume (polyOfHalfPlanes hs)` of a star-triangulated rational half-plane polygon is bounded strictly by its shoelace sum (`volume_polyOfHalfPlanes_lt_of_loop`), verifying `finalStarPolygon_valid` (`< 844087 / 1000000`) for the `196`-sided polygon `finalBoundingPlanes`.
- `KernelTypes.lean`, `TreeCutHelpers.lean`, `FastTreeCert.lean`, `UltraTreeCert.lean`, `HyperTreeCert.lean`, `TurboTreeCert.lean`: Compositional, zero-typeclass, cone-cached kernel evaluators (`verifyTurboNode_eq`, `verifyHyperNode_eq`, `verifyUltraNode_eq`, `verifyFastNode_to_verifyNodeF`) reducing all sharded certificate subtrees via `decide +kernel` without `native_decide`.
- Six-stage certificate ladder (`679,924` branch-and-bound nodes across sharded certificate modules):
  1. `StageBaselineExclusion`: Baseline reflection-fan exclusion (`1,557` nodes).
  2. `StageNegativeKnotAnchor`: Anchor negative-knot corner cut (`kv = -0.080, dv = 0.000280`, `173` nodes).
  3. `StageDeepNegativeKnot`: Deep negative-knot stage (`kv = -0.048, dv = 0.000405`, `7,065` nodes).
  4. `StageSlightNegativeKnot`: Slight negative-knot stage (`kv = -0.014, dv = 0.000434`, `45,513` nodes).
  5. `StageGentlePositiveKnot`: Gentle positive-knot stage (`kv = +0.022, dv = 0.000447`, `162,733` nodes).
  6. `StageFinalPositiveKnot`: Final positive-knot stage (`kv = +0.056, dv = 0.000456`, `462,883` nodes).
- `MainBound.lean`: Chains all six stage theorems into `finalUniversalCoverPolygon` via `finalPolySubset_valid` and proves:
  - `convex_finalUniversalCoverPolygon : Convex ℝ finalUniversalCoverPolygon`
  - `isUniversalCover_finalUniversalCoverPolygon : IsUniversalCover finalUniversalCoverPolygon`
  - `volume_finalUniversalCoverPolygon_lt : volume finalUniversalCoverPolygon < ENNReal.ofReal (844087 / 1000000 : ℝ)`
  - `exists_convex_universal_cover_lt_bound : ∃ C : Set (EuclideanSpace ℝ (Fin 2)), Convex ℝ C ∧ IsUniversalCover C ∧ volume C < ENNReal.ofReal (844087 / 1000000 : ℝ)`
- `Questions.lean`: Registers `LebesgueUniversalCoverSubMillionthBound` (settled by `lebesgueUniversalCoverSubMillionthBound_proved`) and `LebesgueUniversalCoverBelowEightFourFour` (open `< 844 / 1000` frontier question) for `#frontier`.

## Reproduce

```sh
lake build TruthMines.LebesgueUniversalCovering.MainBound TruthMines.LebesgueUniversalCovering.Questions
python3 tools/verify_lean.py --compiled --json TruthMines/LebesgueUniversalCovering/MainBound.lean
python3 tools/verify_lean.py --compiled --json --theorem TruthMines.LebesgueUniversalCovering.lebesgueUniversalCoverSubMillionthBound_proved TruthMines/LebesgueUniversalCovering/Questions.lean
```
