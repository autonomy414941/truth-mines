# Gilbreath's Conjecture: Linear-Threshold Sharpness, Croft Bounded-Gap Phase Transition, and Sharpened Tower Entropy Bounds

Pure-kernel Lean 4 (`v4.35.0`) formalization of **Gilbreath's conjecture** (Proth 1878; Gilbreath 1958), **Croft's bounded-gap problem** (Gardner 1980; Guy §A10; Eppstein 2011), and three new mathematical results sharpening and resolving open threshold questions from Zachary Chase, Zach Hunter, and Terence Tao, *Gilbreath's conjecture: a Cramér random model and a deterministic analysis* (`arXiv:2607.08712v1`, July 2026).

## Module Overview

| Module | Lines | Contents |
| :--- | ---: | :--- |
| `Core.lean` | 415 | Iterated absolute-difference triangle `gilbreathEntry`, `GilbreathPrimeConjecture`, normalized half-gap reduction (`gilbreath_odd_seq_iff_normalized_gaps`), parity homomorphism to `𝔽₂` (`gilbreathEntry_mod_2`), `2`-separated preimage propagation (`is2Separated_preimage_left`, `is2Separated_preimage_right`), and Odlyzko's `{0, 2}` parity-trap criterion (`odlyzko_0_2_trap`). |
| `CroftBoundedGapPhaseTransition.lean` | 528 | Incremental right-diagonal automaton (`stepRightDiag`, `rightDiag_eq_ofFn`), absorbing `1`-wall invariant (`HasAbsorbingOneWall`), unconditional `G = 6` Gilbreath theorem (`croft_gap_6_absorbing_wall`, `croft_gap_6_from_first_5_primes`), and sharp `G = 8` eventual-gap-`2` period-`4` counterexample (`croft_gap_8_eventual_2_counterexample`). |
| `TowerEnumerationAndFailureBound.lean` | 1,773 | Full pure-kernel formalization of the spatial-tower / `2`-separated conditioning machinery (`attained_tower_of_apex_gt_one`, `tower_attained_prob_sq_le`), constructive stars-and-bars injections (`spatialTowers_card_le_choose_2_mul`, `spatialTowers_card_lt_chase_hunter_tao`), and the sharpened probabilistic failure inequality (`gilbreath_failure_prob_sq_le_improved`). |
| `LinearThresholdSharpness.lean` | 1,089 | Right-diagonal dominance (`term_le_gilbreathEntry_add_rightDiag_sum`), exact `𝔽₂` right-diagonal bijection (`rightDiagBinEquiv`) and complement half-space bound (`card_lowRightDiagFinset_mul_2_ge`), maximal `2`-separated parameter range (`eps_of_2_separated_le_half`), and measure-theoretic Second Borel–Cantelli construction (`chase_hunter_tao_linear_threshold_sharpness`) resolving the linear-growth threshold conjecture for Chase–Hunter–Tao Theorem 1.3. |
| `Statement.lean` / `Solution.lean` | 193 | `@[open_question]` frontier registrations for the three new settled results and two open frontier problems (`GilbreathPrimeDiagonalConjecture`, `ChaseHunterTaoContinuousGilbreathDecayQuestion`). |

## Separation of Prior Art vs. New Mathematical Contributions

### Formalized Prior Art (Not Tagged `@[open_question]`)
- **Proth (1878) / Gilbreath (1958) / Odlyzko (1993)**: definition of `GilbreathPrimeConjecture`, normalized half-gap reduction `a_n = (p_{n+1} - p_n)/2 - 1` (`gilbreath_odd_seq_iff_normalized_gaps`), `𝔽₂` Pascal-triangle parity law (`gilbreathEntry_mod_2`), and `{0, 2}` eventual absorption (`odlyzko_0_2_trap`).
- **Chase, Hunter, and Tao (`arXiv:2607.08712v1`, §3–§4, July 2026)**: `{0, d}` interval trapping (`gilbreathEntry_mem_zero_d`, Lemma 3.7), `2`-separated left/right preimage propagation (`is2Separated_preimage_left`, `is2Separated_preimage_right`, Lemma 3.11), downward block-tower extraction and shadow cover (`attained_tower_of_apex_gt_one`, `spatialTower_shadow_cover`, Lemma 4.2), and `2`-separated triangular conditioning (`tower_attained_prob_sq_le`, Lemma 4.3).

### New Mathematical Results (Tagged `@[open_question]` and Settled in `Statement.lean` / `Solution.lean`)

1. **Resolution of the Linear-Growth Threshold Conjecture for Chase–Hunter–Tao Theorem 1.3 (`ChaseHunterTaoLinearThresholdSharpness`)**:
   - In `arXiv:2607.08712v1` (§1.2, Remark 1.5, and Remark 4.5), Chase, Hunter, and Tao proved almost-sure Gilbreath convergence under `a_n ≤ δ n` and `2`-separated anti-concentration `P(a_n ∈ A) ≤ 1 - ε`, conjectured that linear growth `O(n)` is the true breakdown threshold, and noted that they could only prove breakdown at exponential growth `a_n ≥ 2^{n+1}`.
   - We prove (`eps_of_2_separated_le_half`) that `ε ≤ 1/2` is necessary for any probability measure on `ℕ` to satisfy `2`-separated anti-concentration `≤ 1 - ε`, and for **every** `ε ∈ (0, 1/2)` we construct (`chase_hunter_tao_linear_threshold_sharpness`) an explicit product probability measure `μ = Measure.infinitePi ...` on `ℕ → Fin 3` and mutually independent random variables `X_i` satisfying:
     - `X_i(ω) ≤ ⌊(i + 1)/2⌋ + 2⌊√(i + 1)⌋ + 3` for **all** `i` and `ω` (collapsing `2^{n+1}` to `(1/2 + o(1))(i + 1)`);
     - `μ{ω | X_i(ω) ∈ A} ≤ 1 - ε` for **all** `i` and every `2`-separated `A ⊆ ℕ`;
     - `μ{ω | ∀ N, ∃ n ≥ N, gilbreathEntry X(ω) n 0 ≥ 3} = 1`.
   - Key new structural ingredients: right-diagonal dominance `a_m ≤ a_{(m, 0)} + ∑_{k < m} a_{(k, m - 1 - k)}`, block-isolated right-diagonal decomposition (`rightDiag_add_sum_le`), and an exact bijection `rightDiagBinEquiv m : (Fin m → Fin 2) ≃ (Fin m → Fin 2)` whose output-complement involution guarantees `≥ 2^{m-1}` binary vectors of length `m` with right-diagonal sum `≤ m/2`.

2. **Sharp `G = 6` vs. `G = 8` Constant-Gap Phase Transition for Croft's Problem (`CroftBoundedGap6And8PhaseTransition`)**:
   - Eppstein (2011) refuted Croft's bounded-gap heuristic for *unbounded* gap functions `g(n) → ∞`. For uniform constant gap ceilings `p_{n+1} - p_n ≤ G` extending the prime prefix `(2, 3, 5, 7, 11, ...)`, we prove an exact threshold at `G = 6` vs. `G = 8`:
     - **`G = 6` holds unconditionally (`croft_gap_6_absorbing_wall`, `croft_gap_6_from_first_5_primes`)**: every right diagonal of shape `E ++ (1 :: B)` with `E ∈ {0, 2}*` and `B ∈ {0, 1}*` is invariant under appending any normalized gap `x ∈ {0, 1, 2}` (raw gap `∈ {2, 4, 6}`), forcing `gilbreathEntry p r 0 = 1` for all `r ≥ 1`.
     - **`G = 8` fails even with eventual constant gap `2` (`croft_gap_8_eventual_2_counterexample`)**: the sequence `(2, 3, 5, 7, 11, 19, 21, 23, 25, ...)` has row `8` identical to row `4` (`[1, 0, 0, 4, 6, 0, 0, ...]`), yielding `gilbreathEntry p (4m + 7) 0 = 3 ≠ 1` for all `m ≥ 0`.

3. **Sharpening of Spatial-Tower Entropy and Proposition 4.1 (`ImprovedGilbreathTowerEntropyAndFailureBound`)**:
   - Chase, Hunter, and Tao's Lemma 4.4 discards right-endpoint monotonicity `j_r(I_1) ≥ ⋯ ≥ j_r(I_k)` and root anchoring `j_l(I_1) = 1`, counting spatial towers of height `k` by `C(n - 1, k - 1) C(n + k - 1, k - 1)`.
   - Retaining root anchoring and parent containment `j_s ≤ j_{s+1} ≤ j_s + l_s`, we construct two stars-and-bars injections (`towerCode1`, `towerCode2`) proving `|spatialTowers n k| ≤ min(C(n + 2k - 3, 2k - 2), 2^{k-1} C(n + k - 2, 2k - 2))` and the finite strict inequality `2^{k-1} C(n + k - 2, 2k - 2) < C(n - 1, k - 1) C(n + k - 1, k - 1)` for all `2 ≤ k ≤ n`, strictly sharpening `chaseHunterTaoTowerPrefactor n D` and Proposition 4.1 for all `D ≥ 3`, `n ≥ 2`. Putting `m = k - 1` (`m = D - 2` at top height `k = D - 1`), as `n → ∞` at fixed `m`, the **first** branch `C(n + 2m - 1, 2m)` divided by `C(n - 1, m) C(n + m, m)` tends to `1 / C(2m, m) ~ √(π m) / 4^m` as `m → ∞` (giving the base-`4` exponential saving in that iterated limit, whereas the second branch has fixed-`m`, `n → ∞` ratio `2^m / C(2m, m) ~ √(π m) / 2^m`, and the finite strict inequality alone yields no uniform base-`4` rate).


## Open Questions (Prose)

Unproved open frontier definitions from legacy `Questions.lean` (`GilbreathPrimeDiagonalConjecture`, `gilbreathRealVec`, `continuousGilbreathMean`, `ChaseHunterTaoContinuousGilbreathDecayQuestion`) are omitted from `Statement.lean` and retained as prose: Proth/Gilbreath's conjecture on prime iterated differences, and Chase–Hunter–Tao's continuous `Exp(1)` Gilbreath expectation decay conjecture `c_r → 0`.
