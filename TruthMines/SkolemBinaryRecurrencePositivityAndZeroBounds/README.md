# Binary Linear Recurrence Polynomial-Horizon Positivity and Real/Cyclotomic Skolem Zero Bounds

Pure-kernel Lean 4 formalization advancing the arithmetic core of Levent Alpöge's `SkolemProblem.lean` (December 7, 2026 Lean statement collection), complementing the recursion-theoretic reductions in `TruthMines.MaurerCartanRidoutSkolemReductions`.

## Modules

1. `BinaryDominanceAndOscillation.lean`
   - Verbatim formalization of `SkolemProblem.lean` definitions (`tower`, `recStep`, `recSeq`, `SkolemBound`, `recSeqList`, `SkolemDecidable`, `SkolemZeroSet`, `IsLinearRecurrence`, `recurrenceCharPoly`, `IsSimpleRecurrence`, `torsionBound`, `ZerosPeriodicFrom`, `skolemPeriod`, `SkolemZerosPeriodic`, `skolemExplicit`, `skolemBound_explicit`, `computable_skolemExplicit`, `skolemZerosPeriodic_explicit`, `PositivityThresholdWith`, `PositivityFiniteWith`, `recurrenceStep`, `listRecurrence`, `IsSimpleList`, `positivityDecision`, `signsExplicit`, and `positivity_explicit`).
   - **Negative-discriminant rational ratio-descent oscillation (`orderTwo_eq_zero_of_neg_disc_window`)**: proves via the rational iteration `r_{t+1} = a_1 - (-a_0)/r_t` and step drop `r_t - r_{t+1} > 1/(4 a_1)` that any order-2 integer linear recurrence with `a_1^2 + 4 a_0 < 0` and `|a_1| ≤ H` that is non-negative on `[m_0, m_0 + 4 H^2 + 3]` vanishes identically on `ℕ`.
   - **Zero-discriminant repeated-root closed form (`orderTwo_zero_disc_formula`)**: extracts `r ≠ 0` with `a_1 = 2 r`, `a_0 = -r^2`, and `r u_m = r^m (r u_0 + m(u_1 - r u_0))`.
   - **Positive-discriminant Binet dominance trichotomy (`orderTwo_pos_disc_trichotomy`)**: uses quadratic-conjugate integer norm bounds `1 ≤ |C_+ C_-|` and Bernoulli root-separation bounds to prove strict sign stabilization for all `m ≥ 8 (H + 1)^6 + 1` whenever `C_+ ≠ 0`.

2. `BinaryPositivityAndSkolemBounds.lean`
   - **Unconditional polynomial-horizon positivity for all order-`k ≤ 2` linear recurrences (`positivityThreshold_linear_order_le_two`, `positivityFinite_linear_order_le_two`)**: settles both eventual-positivity stabilization and finite-prefix positivity testing with the degree-6 polynomial horizon `binaryPolyHorizon H = 8 (H + 1)^6 + 5` across all `k ≤ 2` (without requiring separability or `a_0 ≠ 0`).
   - **Unconditional settlement of `positivity_explicit` at `k ≤ 2` and degree-3 frontier collapse (`positivityThreshold_signsExplicit_order_le_two`, `positivityFinite_signsExplicit_order_le_two`, `positivity_explicit_iff_order_ge_three`, `listRecurrence_nonneg_iff_bounded_order_le_two`)**: proves `binaryPolyHorizon H ≤ signsExplicit k H` symbolically, settles `positivity_explicit` for `k ≤ 2`, collapses full `positivity_explicit` equivalently to `3 ≤ k`, and establishes bounded polynomial-horizon decidability for `listRecurrence a init` when `init.length = a.length` and `a.length ≤ 2`.
   - **Unconditional low-order (`N ≤ 1`) and real-discriminant / cyclotomic binary (`N = 2`) Skolem zero bounds and periodicity (`skolemBound_and_periodic_order_le_one`, `skolemBound_and_periodic_order_two_real_or_cyclotomic`)**: proves `SkolemBound` and `SkolemZerosPeriodic` for all `N ≤ 1`, and proves both the polynomial zero bound `binaryPolyHorizon M ≤ skolemExplicit 2 M` and periodicity of period `12 ∣ skolemPeriod 2` for all `N = 2` recurrences with `(c 0)^2 + 4 (c 1) ≥ 0` or `(c 0)^2 ∈ {0, -(c 1), -2(c 1), -3(c 1)}`.

3. `Questions.lean`
   - Registers 3 settled `@[open_question]` theorems and 3 remaining open frontier targets (`SkolemBinaryNonCyclotomicImaginaryZeroBound`, `AlpogePositivityExplicitOrderGeThree`, and `AlpogeSkolemZeroAndPeriodicityFull`).
