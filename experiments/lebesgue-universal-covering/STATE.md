# State: Lebesgue Universal Covering (`< 844087 / 1000000`)

## Verified Lean 4 Modules (12 Core Modules Compiled with `-DwarningAsError=true`, 0 warnings, 0 `sorry`, 0 `native_decide`)
- Foundation & Geometry: `Defs.lean`, `PlanarPolygonArea.lean`, `ConstantWidthCompletion.lean`, `SlantedOctagon.lean`, `SegmentBounds.lean`, `RotationPlacement.lean`, `TreeVerifier.lean`
- Proof Engine & Bootstrap: `PlacementVerifier.lean` (1,512 lines), `QuerySpecVerifier.lean` (426 lines), `GibbsBaseline.lean` (865 lines), `StageBootstrap.lean` (1,844 lines: `verifyAutoPlanes_sound`, `verifyProp10_sound`, `verifyStage0_sound`, `verifyNestedStage_sound`, `verifyTelescopedStage_sound`), `TreeCutHelpers.lean` (153 lines: `certNode_splitVar_cut`, `certNode_splitPlane_cut`, `pairJob_intro`)

## Active Certificate Generation & Exporter (`/tmp/leb_work/`)
- `run_telescoped_posknot.py` -> `/tmp/leb_work/telescoped_posknot_cert.json` (log: `/tmp/leb_work/telescoped_posknot.log`): Strictly nested 7-stage positive-knot ladder (`area = 0.844086614077356 < 844087 / 1000000`). Stages 0..4 (`StageBaselineExclusion` .. `StageSlightNegativeKnot`) saved; currently solving `StageGentlePositiveKnot` -> `StageModeratePositiveKnot` -> `StageFinalPositiveKnot`.
- `lean_witness_gen.py`, `lean_tree_gen.py`, `export_lean_package.py`: Verified in Python across AutoPlanes (171 planes), Prop 10 (11 steps), StarPolygon (`denom = 10^12`, `area = 0.844086614415 < 0.844087`), and witnessed `CertNode` trees. Note: format `ℚ` literals in `export_lean_package.py` as `Rat.divInt num den` (`abbrev qmk (a b : ℤ) : ℚ := Rat.divInt a b`) instead of `(a / b : ℚ)` so kernel `by decide` reduces `ℚ` comparisons directly without hitting Mathlib's `Semifield.toDiv`.

## Remaining Steps for Next Turn
1. Switch `fmt_rat` in `export_lean_package.py` to `Rat.divInt`, confirm `telescoped_posknot_cert.json` completion, and emit + compile `BaselineCertificates.lean`, all stage modules, `MainBound.lean`, and `Questions.lean`.
2. Run `check-lean-claim --standalone`, copy reproducible script to `experiments/lebesgue-universal-covering/` (no bare `assert`), regenerate `prior-work.md`, wire `TruthMines.lean` & `README.md`, clean `/tmp/leb_*`, pass `tools/check_submission.py --diff main`, and promote to `review/lebesgue-universal-covering`.
