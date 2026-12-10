# Few-Gate Multiplicative Complexity (`wip/few-gate-multiplicative-complexity`)

## Verified Modules Completed in Lean 4 (Zero `sorry`, Standard Axioms Only)

All four modules below have passed `lake build`, `python3 -E -B tools/verify_lean.py --compiled`,
and `python3 -E -B tools/check_submission.py --diff main` (`0 errors, 0 warnings`), settling
**four of the five** target `@[open_question]` declarations in `FewGateSeparations.lean`:

1. `TruthMines/MultiplicativeComplexity/FourOutputSeparation.lean` (1,033 lines)
   - Settles `@[open_question] SeparationWithFourOutputs` via
     `theorem separationWithFourOutputs : SeparationWithFourOutputs`.

2. `TruthMines/MultiplicativeComplexity/QuadraticWeight.lean` (1,936 lines)
   - Complete Fourier-analytic and symplectic library over `𝔽₂` (`affSub`, `quadSub`, `polarBilin`,
     `alt_wedge_decomp`, `walshSum_sq_quad`, `quad_one_wedge_of_weight_lt`,
     `quad_two_wedges_of_weight_lt`, `lightSupportOneWedgeStep`, `sixteenCellTwoWedgeStep`,
     `pure_wedge_weight_eq`, `two_blades_inter_pos`, `gate_one_light_anchor`,
     `gate_two_light_anchor`, `gate_one_two_low_joint_light_anchor`, `walsh_readout_wedges`,
     `three_gate_coupled_readout_wedges`, `two_gate_mixed_readout_wedges`).

3. `TruthMines/MultiplicativeComplexity/FiveGateOptimality.lean` (1,649 lines)
   - Proves `exists_nonredundant_circuit`, `qmcLe_of_hasWedgeBudget`, `isQuadFn_of_qmcLe`,
     `prefSub_all_quad_budget`, `extend_budget_one_high`, `prefSub_five_gate_budget`, and
     `qmcLe_of_mcLe_le_five` (for arbitrary numbers of inputs `n` and outputs).
   - Settles `@[open_question] NoSeparationUpToFiveGatesOnSixInputs` via
     `theorem noSeparationUpToFiveGatesOnSixInputs : NoSeparationUpToFiveGatesOnSixInputs`.
   - Settles `@[open_question] SeparationWithFiveGates` negatively via
     `theorem not_separationWithFiveGates : ¬ SeparationWithFiveGates`.

4. `TruthMines/MultiplicativeComplexity/OutputProjectionLowerBounds.lean` (743 lines)
   - Eliminates arbitrary error perturbations `e` along `OutputProjections.direction m` via pivot
     post-composition (`mcLe_projFourMap_of_perturbed`), applies `qmcLe_of_mcLe_le_five`, and
     refutes five-gate quadratic circuits across all 28 masks `m ∉ {0, 8, 16, 24}` via an
     eight-functional syndrome cover per direction over the `652` six-input wedges.
   - Settles `@[open_question] OtherOutputProjectionsNeedSixGates` via
     `theorem otherOutputProjectionsNeedSixGates : OtherOutputProjectionsNeedSixGates`.

## Remaining Single Module Before `review/few-gate-multiplicative-complexity`

5. `TruthMines/MultiplicativeComplexity/FiveInputOptimality.lean`
   - Settle `@[open_question] SeparationOnFiveInputs` negatively via
     `theorem not_separationOnFiveInputs : ¬ SeparationOnFiveInputs`:
     * `ρ = 0`: `FiveGateOptimality.prefSub_all_quad_budget` already gives `s` wedges.
     * `ρ = 1`: Symplectic `GL₅(𝔽₂)` normalization (`1,023` non-zero 10-bit quadratic masks to rank
       2 `y₀ y₁` or rank 4 `y₀ y₁ + y₂ y₃`, plus `64` linear square-completions to the 4 canonical
       orbits `x₀ x₁`, `x₀ x₁ + x₂`, `x₀ x₁ + x₂ x₃`, `x₀ x₁ + x₂ x₃ + x₄`):
       - Orbit `x₀ x₁` has Hamming weight `8`, so `U * V` or `U * (V + 1)` has weight `≤ 4 ≤ 7`.
       - Orbits `A, B, C` reduce the `512` `q_V` masks (`q_{01} = 0`) under `AffStab(U)` to
         `11 + 10 + 10 = 31` canonical quadratic representatives (`31 × 32 = 992` `(q_V, l_V)` pairs
         total), every non-quadratic product having a verified one-wedge light anchor of weight
         `≤ 6 ≤ 7 < 8 = 2⁵ / 4`; apply `FiveGateOptimality.extend_budget_one_high` for all later
         gates.
     * `ρ ≥ 2`: Show every subspace `W ≤ Λ²(𝔽₂⁵) ≅ 𝔽₂¹⁰` of dimension `d ≤ s - 2` is covered by at
       most `d + 2 ≤ s` wedges by strong induction to wedge-free `V` of dimension `k`:
       - `k ≥ 6` impossible by natural-number dual-hyperplane double counting on `16 = 2⁴` dual
         functionals (`156 + 15 × 76 = 1,296 > 1,256 = 16 + 155 × 8`, since every hyperplane in
         `𝔽₂¹⁰` contains `75` or `91` non-zero wedges).
       - `k = 2` covered by `3` wedges (`GL₅` pullback to `b₀ = x₀ x₁ + x₂ x₃` + `366` wedge-free
         second basis masks `b₁`).
       - `k = 3` (`2 + 1 ⟹ 3 + 2 = 5`), `k = 4` (`2 + 2 ⟹ 3 + 3 = 6`), and `k = 5` (coset
         pigeonhole `155 > 4 × 31` giving `5` wedges in one `V`-coset, covering a `3D` subspace with
         `4` wedges plus a `2D` complement with `3` wedges `= 7`).

6. Final wiring & promotion:
   - Wire all 5 `TruthMines.MultiplicativeComplexity.*` modules into `TruthMines.lean`, `git rm`
     `STATE.md`, verify `#frontier` reports all 5 target `@[open_question]` declarations settled,
     pass `lake build` + `tools/verify_lean.py --compiled` + `tools/check_submission.py --diff main`
     (`0 errors, 0 warnings`), remove the worktree, and rename `wip/few-gate-multiplicative-complexity`
     to `review/few-gate-multiplicative-complexity`.
