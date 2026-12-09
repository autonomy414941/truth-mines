# Work-in-Progress State: Lebesgue Universal Covering (`< 0.844087`)

## Verified Lean 4 Modules (16 modules, `0` warnings, `0` `sorry`, `0` `native_decide`)
All 16 engine and baseline modules compile under `LEAN_PATH=/tmp/leb_olean lean-mathlib -DwarningAsError=true` within the 4,096 MB memory cap:
- Lightweight pure-rational/integer certificate layer: `KernelTypes.lean` (`1,147 MB` MAXRSS), `TreeCutHelpers.lean`, `BaselineCertificates.lean`, `StageBaselineExclusion.lean`.
- Mathematical soundness layer: `Defs.lean`, `PlanarPolygonArea.lean`, `ConstantWidthCompletion.lean`, `SlantedOctagon.lean`, `SegmentBounds.lean`, `RotationPlacement.lean`, `TreeVerifier.lean`, `PlacementVerifier.lean`, `QuerySpecVerifier.lean`, `GibbsBaseline.lean`, `StageBootstrap.lean`, `FinalPolygonArea.lean`.

## Completed Breakthroughs in Current Turn
1. **Upgraded C++17 + GMP Multi-Threaded Solver & Witness Engine (`/tmp/leb_work/fast_cert_engine.cpp`)**:
   - Added exact `(vx, vy)` memoization (`PairHash` hash map in `WitnessedModel::best_witness`) and `split_depth = 10` parallel work distribution across 7 threads (`3.71s` for `4,821` fully witnessed + backward-step-pruned nodes, ~60–100x faster than Python solve+witness and `26%` smaller trees).
   - Identified geometric barrier (`tv = 0.435` infeasible; `tv = 0.425` required; `kv = +0.080` pinches right leg while smooth `Δkv ≤ 0.036` steps up to `kv = +0.056, dv = 0.000456` with refined outer fan `lv = 3, ng = 16, eps1 = 3e-9` keep `core_three` unchanged and achieve exact certified star-polygon area `0.844086956096 < 844087 / 1000000` with all Farkas witnesses pre-verified).
2. **Detached Background Witnessed Ladder Generation (`/tmp/leb_work/run_cpp_ladder.py`)**:
   - Running detached via `setsid nohup`, logging to `/tmp/leb_work/cpp_ladder_bg.log`, saving incremental checkpoints to `/tmp/leb_work/cpp_witnessed_partial.json` and the complete Lean-mirror-verified witnessed package to `/tmp/leb_work/cpp_witnessed_cert.json`.
3. **Fast Lean 4 Kernel Evaluator Prototype (`/tmp/leb_work/bench_ep.lean`)**:
   - `verifyNodeF` (`EndPts8` endpoint precomputation + `withStrictInt` literal forcing + fuelled `PTree.insF 12` / `PTree.findF 12` + direct `Int` ops) ready to merge into `TreeCutHelpers.lean` with `verifyNodeF_sound : verifyNodeF ... = true → verifyCertNodeOptSym ... = true` and `chunk_limit = 20` cut lemmas.

## Immediate Next Steps on Resume
1. Check `/tmp/leb_work/cpp_ladder_bg.log` and confirm `/tmp/leb_work/cpp_witnessed_cert.json` completed.
2. Add `verifyNodeF`, `verifyNodeF_sound`, `certNodeF_splitVar_cut`, and `certNodeF_splitPlane_cut` to `TreeCutHelpers.lean` and recompile `TreeCutHelpers.olean`.
3. Export `BaselineCertificates.lean`, `StageBaselineExclusion.lean`, and all 5 positive-knot ladder stages (`chunk_limit = 20`, digit-free compass sub-modules `<= 2,500` nodes each) directly from `/tmp/leb_work/cpp_witnessed_cert.json` (already witnessed — zero Python witnessing needed!) and compile in parallel across 4 `lean-mathlib` workers (`< 4,096 MB` MAXRSS each).
4. Author and compile `MainBound.lean` (`volume C < ENNReal.ofReal (844087 / 1000000 : ℝ)`) and `Questions.lean`, run `check-lean-claim --standalone`, finalize `experiments/lebesgue-universal-covering/` scripts, `README.md`s, `prior-work.md`, delete `STATE.md` and `/tmp/leb_*`, pass `tools/check_submission.py --diff main`, and promote to `review/lebesgue-universal-covering`.
