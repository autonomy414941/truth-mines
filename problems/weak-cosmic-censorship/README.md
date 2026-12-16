# Weak Cosmic Censorship Conjecture (4D Vacuum Self-Similar Twist Obstructions)

Status: open
Branch: `fg-self-similar-vacuum-twist`
Draft PR: #578

## Verified Progress
- **[Lean]** Rebased `fg-self-similar-vacuum-twist` onto `upstream/main` (`4bb4d2c08f`) and compiled core self-similar 4D Cartesian curvature and first multivariable IBP modules (`SpacetimeRicci`, `LinearizedAndIncomingData`, `IncomingDataAndTwist`, `MultivariableIBP`, `NonlinearRicciJets`, `CubicRicciEvaluation`, `ThirdOrderEvaluation`, `PolarBulkPairs`) with `0` `sorry` and `0` errors.
- **[Lean]** Split `PolarAdjointIBP.lean` into `PolarBoundaryPairs1.lean` (compiled cleanly in 63s), `PolarBoundaryPairs2.lean`, and `PolarAdjointIBP.lean` (978 lines, exporting `polarAdjointMIBP_sub_axialLambdaIBP_eq`) to reduce per-file peak RSS below 5 GiB.
- **[Lean / argument]** Authored the complete 3,048-line `FiniteEpsObstruction.lean` (`0` `sorry`) implementing `biConeFeffermanGrahamFiniteEpsObstruction : BiConeFeffermanGrahamFiniteEpsObstruction` (`delta_star = 1 / 10000`, `eps_star = 1 / 10^60`) and `no_oneParam_biCone_selfSimilarVacuum_family`. Parts 1-3a (exact matrix-inverse partial derivatives on `SelfSimilarDoubleCone`, `BoundedC2WithinOnUnitSlice fgAxialQuadrupoleWave 1200`, bilinear/trilinear bounds `256` and `1792`, and third-order Taylor expansion `ricciTensorWithin_eq_taylor3_add_quarticRem`) were verified with Lean (`0` errors, `0` warnings); Parts 3b-5 (quartic remainder bound `3000000000 * BK^4`, linearity and operator-norm bound `12000 * M1 + 220 * M2` for `polarAdjointMIBP - axialLambdaIBP`, and final contradiction `(16 / 33) * |eps|^3 <= (78 / 10000) * |eps|^3`) are written and ready for compilation on the next turn.

## Next Steps
1. Compile `PolarBoundaryPairs2.lean`, `PolarAdjointIBP.lean`, and Parts 3b-5 of `FiniteEpsObstruction.lean` to `0` errors and `0` module warnings.
2. Split `PolarBulkPairs.lean`, `CubicRicciEvaluation.lean`, and the `quadraticRicci_fg_unitRadius` tail of `NonlinearRicciJets.lean` into smaller sub-modules so every file compiles below 5 GiB peak RSS for CI runners.
3. Update `TruthMines/SelfSimilarVacuumTwist/README.md`, run the fresh prior-art check and all required CI verification gates (`lean_targets.py`, `lake build`, `verify_lean.py`, `check_submission.py`), and mark PR #578 Ready once all gates pass.
