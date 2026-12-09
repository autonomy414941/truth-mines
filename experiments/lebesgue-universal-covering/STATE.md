# Lebesgue Universal Covering (`A < 0.844087`) — Worktree Handoff State

## 1. Verified Lean 4 Modules (14 Modules Compiled with `-DwarningAsError=true`, `0` `sorry`, `0` `native_decide`)
- Core proof engine (`Defs.lean`, `PlanarPolygonArea.lean`, `ConstantWidthCompletion.lean`, `SlantedOctagon.lean`, `SegmentBounds.lean`, `RotationPlacement.lean`, `TreeVerifier.lean`, `PlacementVerifier.lean`, `QuerySpecVerifier.lean`, `GibbsBaseline.lean`, `StageBootstrap.lean`).
- `FinalPolygonArea.lean`: Single-pass `O(N)` list-recursion outer polygon area verifier `verifyLoopStar` + `volume_polyOfHalfPlanes_lt_of_loop` (compiled in 4s).
- `TreeCutHelpers.lean`: Compositional `CertNode` cut lemmas + `qmk`, `mkPairSegs`, `checkQiSeg`, `checkYmSeg`, `mkPairSegs_valid`, and `isoStageCover_drop_middle` (compiled in 1.8s).
- `BaselineCertificates.lean`: Kernel-verified `autoPlanes_valid` (171 planes), `prop10_valid` (11 Dual-Farkas steps), and `finalStarPolygon_valid` (`area < 844087 / 1000000`, compiled in 7.5s).

## 2. Certificate Ladder & Active Final Stage Prover
- `/tmp/leb_work/saved_through_gentle_posknot.json` (`62 MB`, complete & backed up):
  - `StageBaselineExclusion` (`447` nodes), `StageNegativeKnotAnchor` (`153` nodes), `StageDeepNegativeKnot` (`1,961` nodes), `StageMidNegativeKnot` (`13,845` nodes), `StageSlightNegativeKnot` (`67,243` nodes), and `StageGentlePositiveKnot (+0.015, 0.000449, sh=8e-8)` (`227,351` nodes; already achieves `< 0.84408755`, strictly below Uyar's `0.844087886`).
- Active background process `PID 1237088` (`python3 -u /tmp/leb_work/run_final_jump.py`, log `/tmp/leb_work/final_jump.log`):
  - Single 2-layer `b0` jump (`isoStageCover_drop_middle`) from `StageGentlePositiveKnot` to `StageFinalPositiveKnot (+0.052, 0.000465, sh=0)` with pre-verified denominator-`10^10` rational outer star polygon area `0.844086982240 < 0.844087`; writes `/tmp/leb_work/complete_posknot_cert.json`.

## 3. Immediate Next Steps on Resume
1. Check `/tmp/leb_work/final_jump.log` & `/tmp/leb_work/complete_posknot_cert.json` (`PID 1237088`).
2. Extract pure `ℚ`/`ℤ`/`Bool` certificate types and Boolean checkers (~350 lines, importing only `Mathlib.Logic.Function.Basic`, `Mathlib.Data.Rat.Init`, `Mathlib.Data.Int.Notation`, verified `rfl`-compatible at `1,004 MB` MAXRSS vs `3,650 MB` with `MeasureTheory`) into `KernelTypes.lean`, imported by `Defs.lean` and `TreeCutHelpers.lean`, so every stage certificate module compiles in `~1.1 GB` RAM (3 GB below `-M 4096`), and split large stages (`StageSlightNegativeKnot`, `StageGentlePositiveKnot`, `StageFinalPositiveKnot`) across content-named helper sub-modules (`<= 10,000` nodes/file, zero serial numbers).
3. Regenerate `BaselineCertificates.lean` + emit/compile all stage modules, `MainBound.lean`, and `Questions.lean`; run `check-lean-claim --standalone`, clean `/tmp/leb_*` and `STATE.md`, refresh `prior-work.md`, pass `tools/check_submission.py --diff main`, and promote to `review/lebesgue-universal-covering`.
