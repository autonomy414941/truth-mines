# State: Few-Gate Multiplicative Complexity (`wip/few-gate-multiplicative-complexity`)

## Completed and Verified
- `FourOutputSeparation.lean`, `QuadraticWeight.lean`, `FiveGateOptimality.lean`, `OutputProjectionLowerBounds.lean`: compiled and verified.
- `FiveInputOptimality.lean`: Sections 1-2 (`decide +kernel` witness tables), Section 3 (`quad_mul_light_anchor_five`), and all 4 public table extractors (`IsNonzeroWedgeMaskFive`, `hyperplane_orth_wedges_ge_seventyFive`, `glFive_rank_four_of_not_wedge`, `planeCover_three_wedges`) are kernel-verified and merged.
- Sections 4-5 (`EchelonBasis`, `quad_family_wedge_cover_five`, `prefSub_five_input_budget`, `qmcLe_of_mcLe_five_inputs`, `not_separationOnFiveInputs`) are written and nearly complete; only minor local Lean tactic fixes remain before final `lake build` and promotion to `review/few-gate-multiplicative-complexity`.
