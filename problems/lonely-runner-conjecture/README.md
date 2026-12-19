# lonely-runner-conjecture (`w-f84a`)

## Status & Branch
- **Branch**: `lonely-runner-codim3-full-spectrum` (`cbe8190d51`, clean, 8 pure Lean 4 modules, 9,217 lines, `8/8 PASS`)
- **Draft PR**: `#857` (open Draft; early automated feedback addressed in `cbe8190d51`)
- **Target Theorems**: `CodimensionThreeSubtorusSpectrumConjecture` (`∀ n ≥ 4, S_{n-3}(𝕋^n) = S_1(𝕋^4)`) and `FiveRunnerAccumulationPointConjecture` (`acc(S_1(𝕋^5)) = S_1(𝕋^4)`) reduced across all `[0, 1/2]` to `HnfTileRealizationBridge` (`3 ≤ k < 2 * kp`, `N = k + 2 * kp`) in `FullSpectrumStabilization.lean`.

## New Deductive Lemmas Established (`2026-12-19T11:30Z`)
1. **Unconditional `ω(N) ≤ 2` Coprime Subset Realization (`ds = 1`)**:
   Whenever `N` has at most 2 distinct prime factors (`p_1^{e_1}` or `p_1^{e_1} p_2^{e_2}`), `gcd_{j ∈ I_pos}(C₂ 0 j) = 1` implies a singleton `{j_0}` or pair `{j_1, j_2} ⊆ I_pos` has `1 ≤ A_S ≤ N - 1` and `Int.gcd A_S N = 1`, closing immediately via `hopen` (`μ = 1_S`) + `unimodular_switched_fourCol_surjective_realization`.
2. **Complete Elementary Proof of `1 ≤ d < N` and `d * k < N` in Rank-`≤ 1` Detuning (`ds = 1`, all `k_0 = k / gcd(k, kp) ≥ 3`, even when `g_0 = gcd(k, kp) > 1`)**:
   - Using `∑_{i ∈ I_pos} A_i z_i = 1`, collinear detuning `W_i = u_i v` (`gcd(v_0, v_1) = 1`) yields `Q_r = N M_r + P v_r` and `q_{i,r} = A_i M_r + p_i v_r` (`P = α Q_0 + β Q_1`, `d := gcd(P, N)`).
   - If `N_1 = N / d ≤ k - 1` (`d * k > N`), interior slice `j_1 = kp + N_1 ∈ (kp, N - kp)` has `j_1 Q_r ≡ kp Q_r (mod N)`. Single-coordinate pinch + `±ε` perturbation forces `W_{i,0} = 0` (`∀ i`), hence `N ∣ Q_0` (contradiction); simultaneous boundary pinch at `kp` forces `Q_r ≡ ±1 (mod N_0)` (`N_0 = N / g_0`), which at interior slice `j_2 = kp + g_0` (`2(kp + g_0) = N - (k_0 - 2)g_0 < N` for `k_0 ≥ 3`) yields `N * distInt(j_2 Q_r / N) = kp + g_0 > kp` on both coordinates (interior parity hit). And `N_1 = k` implies `k_0 ∣ 2`, contradicting `k_0 ≥ 3`.
   - Merging `I_+ = {i ∈ I_pos | u_i > 0}` gives `U_+ = M * d ≥ d` (`M ≥ 1`), so any unit `g` with `g P - N p' = ±d` and `A_+ / M ≤ g ≤ N - (N - A_+) / M` embeds its slice segment inside `C₂`'s slice.
3. **Rank-2 Detuning Separation (`ds = 1`, `3 ≤ k < 2 * kp`) & `ds ≥ 2` Verification**:
   - Exhaustive check across all 9 tiles of all 7 sub-quarter non-`S_1(𝕋^4)` `3`D tiles up to `N = 349` (`9/35..61/180`) confirmed `0 / 9` admit Rank-2 valid 4-column splits (`any_rank2 = False`), whereas `3/14` (`k = 8 > 2 * kp = 6`) lies strictly in the already-proved top band `D > 1/4`.
   - All `190` reduced fractions admitting any `ds ≥ 2` tile up to `N = 54` lie in `S_1(𝕋^4)` (`0` misses).
   - Caution recorded: on large prime `N = 509, kp = 192, k = 125, Q = (17, 237)`, `min_{|w·t|=1} (k/N) ‖w·tile‖_1 = 4.666 > 3` (since `(Q_0/N, Q_1/N)` is well-distributed, where coprime `A = 1` works directly on the same `Q`); short `|w·t| = 1` flatness `< 3` occurs specifically when coprime same-`Q` splits are obstructed.

## Immediate Next Step on Next Turn
- Formalize the Rank-`≤ 1` detuning proof + `ω(N) ≤ 2` coprime-subset theorem in Lean 4, and close the deductive transference link for obstructed Rank-2 (`ω(N) ≥ 3`) and `ds ≥ 2` to complete `HnfTileRealizationBridge`, pass all gates, and promote PR `#857` via `gh pr ready 857`.
