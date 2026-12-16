# Weak Cosmic Censorship Conjecture (4D Vacuum Self-Similar Twist Obstructions)

Status: open
Branch: `fg-self-similar-vacuum-twist`
Draft PR: #578

## Verified Progress
- **[Lean]** Rebased `fg-self-similar-vacuum-twist` onto latest `upstream/main` (`4bb4d2c08f`) and compiled core self-similar 4D Cartesian curvature and first multivariable IBP modules (`SpacetimeRicci`, `LinearizedAndIncomingData`, `IncomingDataAndTwist`, `MultivariableIBP`) with `0` `sorry` and `0` errors.
- **[Lean]** Fixed the unit-radius second-derivative jet certificates in `NonlinearRicciJets.lean` by substituting `spatialRadiusSq = 1` prior to sphere-ideal reduction, compiling `NonlinearRicciJets` (`jetHWithin_fg_unitRadius`, `jetD1Within_fg_unitRadius`, `jetD2Within_fg_unitRadius`, `preCJet_fg_unitRadius`, `dPreCJet_diff_fg_unitRadius`, `quadraticRicci_fg_unitRadius`) cleanly with `0` `sorry`, `0` errors, and `0` warnings.
- **[Lean / computation]** Split the second 4D multivariable integration-by-parts and third-order `16 / 33` evaluation pipeline into 5 modular `0`-`sorry` files (`NonlinearRicciJets`, `CubicRicciEvaluation`, `ThirdOrderEvaluation`, `PolarBulkPairs`, `PolarAdjointIBP`), verifying exact polynomial agreement across all 16 entries of `cubicRicci_fg_unitRadius`.

## Next Steps
1. Finish compiling `CubicRicciEvaluation`, `ThirdOrderEvaluation`, `PolarBulkPairs`, and `PolarAdjointIBP` (and trim `NonlinearRicciJets` peak RSS below 5 GiB if needed for CI).
2. Create and compile `FiniteEpsObstruction.lean` (`0` `sorry`) proving `biConeFeffermanGrahamFiniteEpsObstruction : BiConeFeffermanGrahamFiniteEpsObstruction` and the 1-parameter `o(|eps|^(3/2))` bi-cone family non-existence corollary via exact matrix-inverse differentiation on `SelfSimilarDoubleCone` and explicit quartic remainder bounds on `UnitRadiusDoubleConeSlice`.
3. Update `TruthMines/SelfSimilarVacuumTwist/README.md` and run all required CI verification gates (`lean_targets.py`, `lake build`, `verify_lean.py --compiled --require-compiled`, `check_submission.py`).
