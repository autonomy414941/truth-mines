# Lebesgue Universal Covering (< 0.844087) Worktree Handoff State

## Verified Lean 4 Modules (16 modules, `-DwarningAsError=true`, 0 warnings, 0 `sorry`, 0 `native_decide`)
1. `KernelTypes.lean` (pure `Rat`/`Int`/`Fin` kernel certificate types & verifiers; 1,147 MB MAXRSS — decouples certificate checking from `MeasureTheory`'s 3.6 GB RSS overhead)
2. `TreeCutHelpers.lean` (constructor abbreviations, `mkPairSegs_valid`, explicit-nil grid builders `rowJobs_nil_ok` / `upperTriGrid_nil_ok` / `rectGrid_nil_ok`)
3. `BaselineCertificates.lean` (174 baseline rational half-planes & witnesses)
4. `StageBaselineExclusion.lean` (447-node baseline exclusion stage, verified via `decide +kernel` at 1,800 MB MAXRSS)
5–16. Mathematical soundness engine relinked against `KernelTypes.lean`: `Defs.lean`, `PlanarPolygonArea.lean`, `ConstantWidthCompletion.lean`, `SlantedOctagon.lean`, `SegmentBounds.lean`, `RotationPlacement.lean`, `TreeVerifier.lean`, `PlacementVerifier.lean`, `QuerySpecVerifier.lean`, `GibbsBaseline.lean`, `StageBootstrap.lean`, `FinalPolygonArea.lean`.

Compiled `.olean` cache is preserved at `/tmp/leb_olean/TruthMines/LebesgueUniversalCovering/`.

## Fast Call-By-Value Kernel Tree Evaluator (`/tmp/leb_work/bench_strict6.lean`)
- Identified and solved Lean 4 kernel call-by-name WHNF thunk accumulation inside `Int.ofNat` / `BoxT`:
  - `withStrictInt` outside `Option.some` and `BoxT.mk` forces `Nat.casesOn` / C++ GMP `reduce_nat` to collapse every box bound and rotated vector coordinate into a 3-node literal.
  - Fuelled binary trie `PTree.insF 12` / `PTree.findF 12` avoids `WellFounded.fix` and `Array` `USize` FFI opacity in `decide +kernel`.
  - Precompute `PTree.ofArray baseInt` as a top-level constant (or cut at `chunk_limit = 20`) and prove `verifyNodeF_sound` in `TreeCutHelpers.lean`.

## Certificate Generation Status
- Stages 0–5 (`StageBaselineExclusion` through `StageGentlePositiveKnot`, area `< 0.84408755`) backed up in `/tmp/leb_work/saved_through_gentle_posknot.json`.
- Diagnosed why 2-layer `run_final_jump.py` stalled on `r=1`: dropping `StageSlightNegativeKnot` from `b_cur` left `c_gentle` unclipped across a 10x wider chord. Replaced with full telescoped `/tmp/leb_work/run_final_6layer.py` (PID `1298461`, log `/tmp/leb_work/final_6layer.log`, output `/tmp/leb_work/complete_posknot_cert.json`) stepping `StageGentlePositiveKnot (+0.015, 0.000449)` -> `StageModeratePositiveKnot (+0.034, 0.000457)` -> `StageFinalPositiveKnot (+0.052, 0.000465, sh=0)` (pre-verified 184-gon rational star area `0.844086982240 < 844087 / 1000000`).

## Next Turn Checklist
1. Check `/tmp/leb_work/final_6layer.log` and `/tmp/leb_work/complete_posknot_cert.json`.
2. Add `verifyNodeF` + `verifyNodeF_sound` to `TreeCutHelpers.lean`, emit and compile all stage modules (splitting large stages into `<= 6,000`-node digit-free compass helper modules), `MainBound.lean`, and `Questions.lean`.
3. Run `check-lean-claim --standalone`, `check_prior_art.py`, documentation/script cleanup, `check_submission.py --diff main`, and promote `wip/lebesgue-universal-covering` to `review/lebesgue-universal-covering`.
