# Few-Gate Multiplicative Complexity (`wip/few-gate-multiplicative-complexity`)

## Verified Modules Completed in Lean 4 (Zero `sorry`, Standard Axioms Only)

1. `TruthMines/MultiplicativeComplexity/FourOutputSeparation.lean`
   - Settles `@[open_question] SeparationWithFourOutputs` positively via
     `theorem separationWithFourOutputs : SeparationWithFourOutputs`.
   - Defines `fourOutputMap : (Fin 6 → F) → Fin 4 → F` with explicit 6-gate general XOR–AND circuit
     `sixGateFourOutputCircuit` (`MCLe fourOutputMap 6`), explicit 7-gate quadratic circuit
     `quadraticFourOutputCircuit`, and machine-checked quotient-coset / hyperplane-certificate proof
     of `¬ QMCLe fourOutputMap 6` over all `652` wedges in `Λ²(𝔽₂⁶)`.

2. `TruthMines/MultiplicativeComplexity/QuadraticWeight.lean`
   - Complete zero-`sorry` Fourier / symplectic library on `Bfn n = (Fin n → ZMod 2) → ZMod 2`:
     * `affSub`, `quadSub`, `polarBilin`, and Dickson symplectic decomposition `alt_wedge_decomp`.
     * Quadratic Walsh spectrum `walshSum_sq_quad` and weight thresholds
       `quad_one_wedge_of_weight_lt` (`8 * wt < 3 * 2^n`) and
       `quad_two_wedges_of_weight_lt` (`16 * wt < 7 * 2^n`).
     * Four-fiber one-wedge extension `lightSupportOneWedgeStep` (`4 * |E| < 2^n`) and sixteen-cell
       two-wedge extension `sixteenCellTwoWedgeStep` (`8 * |E| ≤ 2^n`).
     * Pure-blade weight & shared-factor intersection `pure_wedge_weight_eq`,
       `two_blades_inter_pos`, early-birth light anchors `gate_one_light_anchor`,
       `gate_two_light_anchor`, `gate_one_two_low_joint_light_anchor`, and backwards Walsh readout
       bounds `walsh_readout_wedges`, `three_gate_coupled_readout_wedges`, and
       `two_gate_mixed_readout_wedges`.

## Remaining Modules for Next Turn Before `review/few-gate-multiplicative-complexity`

3. `TruthMines/MultiplicativeComplexity/FiveGateOptimality.lean`
   - Settle `not_separationWithFiveGates : ¬ SeparationWithFiveGates` and
     `noSeparationUpToFiveGatesOnSixInputs : NoSeparationUpToFiveGatesOnSixInputs` by combining
     circuit gate pruning (`r0.succAbove` substitution modulo `affSub n`) with chronological
     `HasQuadCancel` dispatch over `s ≤ 5` using the anchors and backwards Walsh theorems already
     proved in `QuadraticWeight.lean`.

4. `TruthMines/MultiplicativeComplexity/OutputProjectionLowerBounds.lean`
   - Settle `otherOutputProjectionsNeedSixGates : OtherOutputProjectionsNeedSixGates` for all 28
     masks `m ∉ {0, 8, 16, 24}` by annihilating `OutputProjections.direction m` at
     `OutputProjections.pivot m`, applying `FiveGateOptimality` (`MCLe _ 5 → QMCLe _ 5`), and
     refuting `QMCLe _ 5` via 1D quotient coset certificates against `FourOutputSeparation`'s
     `getWedgeMask` table (`652` wedges).

5. `TruthMines/MultiplicativeComplexity/FiveInputOptimality.lean`
   - Settle `not_separationOnFiveInputs : ¬ SeparationOnFiveInputs` on `n = 5` inputs:
     * `ρ = 0`: semantic flattening via `lightSupportOneWedgeStep` (`E = ∅`).
     * `ρ = 1`: `AffGL_5(𝔽₂)` canonical first-birth light anchor (`wt ≤ 7 < 8`) +
       `lightSupportOneWedgeStep`.
     * `ρ ≥ 2`: two-defect wedge extension on `Λ²(𝔽₂⁵) ≅ 𝔽₂¹⁰` (`qMC(W) ≤ dim W + 2 ≤ s'`).

6. Final wiring: add the 5 `import TruthMines.MultiplicativeComplexity.*` lines to `TruthMines.lean`,
   remove `STATE.md` if required by `check_submission.py`, verify `#frontier` settles all 5 target
   questions, pass `lake build` + `verify_lean.py --compiled` + `check_submission.py --diff main`
   (0 errors, 0 warnings), and promote to `review/few-gate-multiplicative-complexity`.
