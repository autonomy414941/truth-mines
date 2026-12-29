# Upper Bound `< 8440875 / 10000000` (`0.8440875`) for Lebesgue's Universal Covering Problem

In 1914, Henri Lebesgue asked for the minimum area of a planar region `C ⊆ ℝ²` capable of covering every planar subset of diameter at most `1` under Euclidean rigid motions (rotations, reflections, and translations). This package constructs an explicit `196`-sided rational convex universal covering polygon and proves in pure Lean 4 (standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry`, zero `native_decide`) that every planar set of diameter at most `1` admits an isometric embedding into it:

- **Five-stage dual-cut universal cover (`GentleStageBound.lean` / `MainBound.lean` / `GentleStagePolygonCheckpoint.lean`)**: `gentleUniversalCoverPolygon`, an explicit `196`-sided rational convex universal cover of exact rational half-shoelace area `0.844087487354400395384…` and Lean-verified two-dimensional Lebesgue measure `volume gentleUniversalCoverPolygon < ENNReal.ofReal (8440875 / 10000000 : ℝ)` (`< 0.8440875`), strictly improving on [Ali Uyar (Dec 2026)](https://doi.org/10.5281/zenodo.24852139) (`168817577271531 / 200000000000000 = 0.844087886357655`) and [Philip Gibbs (2018)](https://arxiv.org/pdf/1810.10089) (`0.8440935944`).

## Prior Art and Context

- **Classical constructions**: Pál (1920) established the circumscribed regular hexagon (`√3 / 2 ≈ 0.8660254`) and two-corner hexagon cut (`≈ 0.84529946`), followed by Sprague (1936, `0.8441377`), Hansen (1975, `0.8441377084`; 1992, `0.8441153`), [Baez, Bagdasaryan, and Gibbs (2015)](https://arxiv.org/pdf/1502.01251) (`0.8441153`), and [Philip Gibbs (2018)](https://arxiv.org/pdf/1810.10089) ([`Lebesgue.java`](https://github.com/PhilipGibbs/Lebesgue/blob/d4ad5f9960ca57f55138f184672793f80241d704/Lebesgue.java), `0.8440935944`), with rigorous interval-arithmetic area verification by [Gonzalez (2026)](https://doi.org/10.5281/zenodo.21701519) ([PDF](https://f-keys.com/papers/pdf/rigorous-areas-classical-lebesgue-universal-covering.pdf)) (`0.844093594386489758783`). (An unverified lower area claim by [López Miranda (2026)](https://doi.org/10.5281/zenodo.23535128) is geometrically invalid for universal covering.)
- **Positive-knot computational upper bound**: [Ali Uyar (Dec 2026)](https://doi.org/10.5281/zenodo.24852139) ([blog note](https://aliuyar.dev/math/lebesgue-universal-cover-0844088/), [`137-lebesgue-universal-cover`](https://github.com/aliuyar1234/verified-math-bounds/tree/main/137-lebesgue-universal-cover)) obtained a Python-verified rational upper bound `168817577271531 / 200000000000000 = 0.844087886357655` (`< 0.8440879`), noting `< 0.844087` as open and providing no proof-assistant formalization.
- **Lower bounds**: [Brass and Sharifi (2005)](https://doi.org/10.1142/s0218195905001828) (`0.832`), [Tomar (2026)](https://doi.org/10.5281/zenodo.24644666) ([`lebesgue-cover-bound`](https://github.com/tejasvi/lebesgue-cover-bound), `0.8366` in Lean 4), and [Eren (2026)](https://doi.org/10.5281/zenodo.23711421) (`0.8368` in C++).

## Main Theorems and Modules

- `Defs.lean` & `ConstantWidthCompletion.lean`: Defines `IsUniversalCover` and `IsConstantWidthOne` on `Plane = EuclideanSpace ℝ (Fin 2)` and proves via Zorn's lemma (`isUniversalCover_iff_forall_constantWidthOne`) that every planar set of diameter `≤ 1` embeds into a closed convex body of constant width `1`.
- `RotationPlacement.lean`, `SlantedOctagon.lean`, `SegmentBounds.lean`, `QuerySpecVerifier.lean`, `PlacementVerifier.lean`, `TreeVerifier.lean`: Soundness of rational Weierstrass-tick rotation frames, continuous intermediate-value root bracketing for circumscribed regular-hexagon alignment (`∀ m : Fin 6, supportFun K (hexNorm m) = 1 / 2`), slanted-octagon polar-cone support bounds, and branch-and-bound box/plane contraction trees.
- `GibbsBaseline.lean` & `StageBootstrap.lean`: Proves Gibbs' baseline reflection reduction (`verifyStage0_sound`) and the multi-layer telescoped stage upgrade (`verifyTelescopedStage_sound`), enabling arbitrary finite chains of nested corner cuts without re-verifying earlier layers.
- `PlanarPolygonArea.lean`, `FinalPolygonArea.lean`, `GentleStagePolygonCheckpoint.lean`, `BaselineCertificates.lean`: Exact rational star-triangulation area verification (`volume_polyOfHalfPlanes_lt_of_loop`) proving `volume (polyOfHalfPlanes hs) < ENNReal.ofReal (areaBound : ℝ)` whenever `∑ i, ratDet2 v_i v_{(i+1) mod n} < 2 * areaBound`.
- `KernelTypes.lean`, `TreeCutHelpers.lean`, `FastTreeCert.lean`, `UltraTreeCert.lean`, `HyperTreeCert.lean`, `TurboTreeCert.lean`, `BlitzTreeCert.lean`, `WarpTreeCert.lean`, `StreamTreeCert.lean`, `StreamTreeFast.lean`, `StreamTreeBridge.lean`: Zero-`Mathlib` (`Init`-only) packed-hex streaming decoder, strict zero-retention evaluator with adaptive RPN subtree slicing and pre-decoded `PTreeJ PlaneJ` dictionaries (`verifyJNodePathFastNoSd`, `verifyJNodePathF_join`, `verifyStreamJNodeFast_intro`), and soundness bridge (`streamJNode_sound`, `streamJNode_root_sound`), compressing all `299,379` `.placed` cells across Stages 3–5 into `121` sequential (`Elab.async = false`) pure-`Init` certificate modules (`StageDeepNegativeKnotStream1..5`, `StageSlightNegativeKnotStream1..26`, `StageGentlePositiveKnotStream1..90`) verified via `decide +kernel` without `native_decide`.
- Five-stage certificate ladder:
  1. `StageBaselineExclusion` (`StageBaselineExclusionWest1..4`, `Central`, `North`, `South`, `East`): Baseline reflection-fan exclusion (`1,557` nodes).
  2. `StageNegativeKnotAnchor`: Anchor negative-knot corner cut (`kv = -0.080, dv = 0.000280`, `173` nodes).
  3. `StageDeepNegativeKnot`: Deep negative-knot stage (`kv = -0.048, dv = 0.000405`, `7,065` RPN nodes, `8,484` `.placed` cells).
  4. `StageSlightNegativeKnot`: Slight negative-knot stage (`kv = -0.014, dv = 0.000434`, `45,513` RPN nodes, `58,999` `.placed` cells).
  5. `StageGentlePositiveKnot`: Gentle positive-knot stage (`kv = +0.022, dv = 0.000447`, `162,733` RPN nodes, `231,896` `.placed` cells), yielding `< 8440875 / 10000000 = 0.8440875` in `GentleStageBound.lean` and `MainBound.lean`.
- `GentleStageBound.lean`, `MainBound.lean`, `Questions.lean`: Chains the five-stage certificates into unconditional universal cover theorems (`exists_convex_universal_cover_lt_gentle_bound`, `convexLebesgueUniversalCoverConstant_lt_gentle_bound`, `lebesgueUniversalCoverConstant_lt_gentle_bound`, `lebesgueUniversalCoverConstant_lt_uyar_bound`, `lebesgueUniversalCoverConstant_lt_gibbs_bound`) and `#frontier` declarations.

## Package Layout

This package follows the `TruthMines/Results/<Pkg>/` layout in Lean 4.35 `module` mode:

- `Statement.lean`: extracts the foundational covering definitions (`Plane`, `IsDiameterAtMostOne`, `IsUniversalCover`, `lebesgueUniversalCoverConstant`, `convexLebesgueUniversalCoverConstant`) and declares the six settled `Claim.*` propositions.
- `Solution.lean`: proves all six `Claim.*` theorems in exact 1-to-1 bijection from `MainBound.lean` and `GentleStageBound.lean`.
- `Questions.lean`: preserves the two settled frontier wrappers and four open questions verbatim.

## Reproduce

```sh
lake build TruthMines.Results.LebesgueUniversalCovering.Statement TruthMines.Results.LebesgueUniversalCovering.Solution TruthMines.Results.LebesgueUniversalCovering.Questions
python3 tools/verify_lean.py --compiled --json TruthMines/Results/LebesgueUniversalCovering/Statement.lean TruthMines/Results/LebesgueUniversalCovering/Solution.lean TruthMines/Results/LebesgueUniversalCovering/Questions.lean
```
