# Collatz Conjecture: `2`-Adic Ghost-Cycle Closures, Contracting-Prefix Certificates, and `(2, 3, ∞)` Exponent-Code Phase Transitions

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) resolutions of open `2`-adic ghost-cycle and `(2, 3, ∞)` exponent-code problems around the **Collatz Conjecture (`collatz-conjecture`)**.

## Main Literature-Advancing Results

1. **Exact `2`-Adic Topological Closure Dichotomy of Ghost Cycles (`GhostCycleTopologicalClosure.lean`, resolving `arXiv:2601.12772v1` Open Question A.1 & Appendix B)**:
   - Madhav Dhiman and Rohan Pandey (*2-Adic Obstructions to Presburger-Definable Characterizations of Collatz Cycles*, `arXiv:2601.12772v1`, Jan 19, 2026) asked whether the set of `2`-adic ghost cycles across all valid parity patterns is topologically dense in `ℤ₂` (Open Question A.1), and whether `5 n + 1` ghost cycles (where nontrivial positive-integer cycles exist, e.g. through `13` and `17` with `2^7 - 5^3 = 3`) exhibit different `2`-adic structural properties than `3 n + 1` (Appendix B).
   - Working directly in Mathlib's `2`-adic integer ring `ℤ_[2]`, we prove that for *every* odd multiplier `q` and odd offset `d`:
     - Under odd-anchored cycle-admissible patterns (`σ 0 = 0`, `q ^ y < 2 ^ x`, Definition 3.1 of `arXiv:2601.12772v1`), `oddAnchoredGhostCycleSet hq d` is **not** dense in `ℤ_[2]` (`not_dense_oddAnchoredGhostCycleSet`), and its exact topological closure is the clopen unit sphere `padicTwoUnitSet = {z : ℤ_[2] | IsUnit z}` (`closure_oddAnchoredGhostCycleSet_eq_units`).
     - Allowing cyclic halving shifts (`0 ≤ σ 0 < σ 1 < ... < x`, `q ^ y < 2 ^ x`), strictly positive rational ghost-cycle points are **topologically dense in all of `ℤ_[2]`** (`dense_unanchoredGhostCycleSet`).
     - Both closures are identical for `3 n + 1` and `5 n + 1` (`threeNPlusOne_and_fiveNPlusOne_identical_closures`), proving complete `2`-adic topological indistinguishability.
2. **Contracting-Prefix Minimum-Cycle Certificates, All-Length Tail Blindness, and First-Principles Non-Semilinearity (`PrefixCertificatesAndTailBlindness.lean`, resolving `arXiv:2601.12772v1` Open Question A.2 & §7)**:
   - Resolves Open Question A.2 (*Effective Certificates of Non-Integrality* from initial segments of the parity vector) from both sides:
     - **Positive direction (`ghostCyclePadic_prefix_congruence`, `contractingPrefix_pins_minimum_oddCycle`)**: Any prefix `(σ_0, ..., σ_r)` fixes `n₀ mod 2^(σ_r)` independently of `(x, y)` and the suffix; for any `3 n + 1` cycle anchored at a minimum `m 0 ≤ m r` with `2 * r ≤ σ_r` (`r ≥ 1`), `prefixKernelNat 3 r σ < 2^(σ_r) * (2^(σ_r) - 3^r)` forces `m 0 = R_r` on the nose and `(2^(σ_r) - 3^r) * R_r ≤ prefixKernelNat 3 r σ`, refuting any suffix extension in `O(r)` operations whenever this prefix bound fails.
     - **Negative direction (`prefix_tail_blindness_impossibility`)**: Without a minimum-element or suffix-length constraint, for *every* `r : ℕ`, the valid prefix `σ_k = 2 k` (`0 ≤ k ≤ r`) extends both to an integral cycle (`ghostCycleRat = 1`, `ghostCyclePadic = 1`) and to a strictly non-integral ghost cycle (`0 < ghostCycleRat = (14 * 4^r - 9 * 3^r) / (16 * 4^r - 9 * 3^r) < 1`, `∀ z : ℤ, ghostCyclePadic ≠ (z : ℤ_[2])`).
   - Also proves from first principles that `cycleIntegralitySet2D q y` is not semilinear in `ℕ × ℕ` for any `q ≥ 1, y ≥ 1` (`not_isSemilinearSet2D_cycleIntegrality`).
3. **Universal `(2, 3, ∞)` No-Wraparound Subsumption Law and Zero-One Residue-Rate Quantization (`KramerTwoThreeInfinityPhaseTransition.lean`, advancing `arXiv:2607.10041v1`)**:
   - Addresses Oliver Kramer's (*Adaptive Search in Collatz Exponent-Code Space via 2-adic and 3-adic Constraints*, `arXiv:2607.10041v1`, July 10, 2026) open problem on provable lower bounds and finite-length coupling of the `2`-adic start representative `r_k ∈ [0, 2^{A_k})` and `3`-adic endpoint representative `M_k ∈ [1, 3^k]`:
     - **Universal No-Wraparound Subsumption (`kramer_two_three_subsumption_law`)**: Whenever `2^k * r_k ≤ 2^{A_k} * (2^k - 1)`, `2^{A_k} * M_k = 3^k * r_k + B_k` holds identically without modulo-`3^k` wraparound, giving `2^{k - A_k} r_k < M_k / (3 / 2)^k < 2^{k - A_k} r_k + 1`.
     - **Zero-One Periodic Rate Quantization (`periodicCode_zero_one_phase_transition`, `periodicCode_nonIntegral_rate_lower_bounds`)**: On `m`-fold periodic codes `w^m`, either `r_{m y} = M_{m y} = n₀` stabilizes (integral cycle, rates `→ 0`) or `(2^x - 3^y) r_{m y} ≥ 2^{m x} + C_3(P)` (`m ≥ 2`) and `(2^x - 3^y) M_{m y} ≥ 3^{m y} + C_3(P)`, forcing asymptotic residue rates `(x / y) log 2 > log 3` and `log 2` with zero intermediate values in `(0, log 3]` or `(0, log 2)`.

## Module Overview

- `GeneralizedCollatzAndGhostCycles.lean`: Concrete `collatzStep`, `collatzShortcut`, `genCollatzStep`, `genShortcutStep`, telescoping orbit equation, `ℤ_[2]` ghost-cycle uniqueness and backward valuation induction, and `5 n + 1` nontrivial cycles at `13` and `17`.
- `GhostCycleTopologicalClosure.lean`: Greedy Syracuse valuation climb and exact `ℤ_[2]` topological closures resolving `arXiv:2601.12772v1` Open Question A.1 and Appendix B.
- `PrefixCertificatesAndTailBlindness.lean`: Contracting-prefix minimum-cycle pinning certificate, all-`r` tail-blindness construction resolving `arXiv:2601.12772v1` Open Question A.2, and `2`-dimensional non-semilinearity.
- `KramerTwoThreeInfinityPhaseTransition.lean`: `(2, 3)`-adic no-wraparound subsumption and zero-one periodic residue-rate quantization for `arXiv:2607.10041v1`.
- `Questions.lean`: `@[open_question, search_keys ...]` registration of the 3 settled theorems and 3 open frontier questions.
