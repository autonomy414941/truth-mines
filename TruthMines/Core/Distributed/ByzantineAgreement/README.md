# Synchronous Byzantine Agreement and Crash-Consensus Round Complexity

Pure-MIT formalization of the classical positive protocols and tight round/resilience thresholds of synchronous fault-tolerant consensus, under `TruthMines.Core.Distributed.ByzantineAgreement`:

1. **Lamport–Shostak–Pease Oral Messages (`OM(m)`) and Tight Unauthenticated Resilience** (Pease–Shostak–Lamport, JACM 1980; Lamport–Shostak–Pease, ACM TOPLAS 1982; Lynch Ch. 6 §6.3.2): constructive `(m + 1)`-round Exponential Information Gathering / `OM(m)` protocol packaged directly as a `SyncProtocol` from `TruthMines.Core.Distributed.FLPImpossibility.ByzantineLowerBound`, proving Interactive Consistency (IC1 & IC2) and Byzantine Agreement for all `n ≥ 3 * f + 1`, and combining with `byzantine_agreement_lower_bound` to establish the exact threshold `↔ 3 * f + 1 ≤ n` for all `2 ≤ n`.
2. **Dolev–Strong Authenticated Byzantine Agreement** (Dolev & Strong, SIAM J. Comput. 1983; Lamport–Shostak–Pease §4 A4; Lynch Ch. 6 §6.2.4; Raynal Ch. 14): `(f + 1)`-round authenticated Byzantine Broadcast (single-commander Byzantine Agreement), Interactive Consistency, and multi-input Byzantine Agreement in a general unforgeable signature-chain model with both faulty-sender unforgeability (`IsUnforgeable`) and honest-protocol signature provenance (`RespectsSignatures`, yielding universal `honest_signer_provenance`), proving Agreement, Validity, and Termination for all `n > f` (and multi-input Strong-Validity Byzantine Agreement for all `n ≥ 2 * f + 1`).
3. **Fischer–Lynch Synchronous Crash-Consensus Round Lower Bound (`f + 1` Rounds)** (Fischer & Lynch, IPL 1982; Aguilera & Toueg, IPL 1999 Theorem 1; Lynch Ch. 6 §6.7 Theorem 6.33; Raynal Ch. 14): bivalency and gradual-omission proof that any deterministic synchronous crash-consensus protocol tolerating `f` crashes on `n ≥ f + 2` processes requires at least `f + 1` rounds, paired with the matching `(f + 1)`-round binary `FloodSet` upper bound to obtain the exact round-complexity threshold `↔ f + 1 ≤ R`.

## Reuse and Gap Note

* **Core reuse**: `OralMessages.lean` and `DolevStrong.lean` directly import `TruthMines.Core.Distributed.FLPImpossibility.ByzantineLowerBound` and reuse its exact synchronous unauthenticated protocol definitions and lower bound (`SyncProtocol`, `ByzantineAdversary`, `execState`, `execOutput`, `SolvesByzantineAgreement`, `byzantine_agreement_lower_bound`) without redefining them.
* **Mathlib reuse & gap**: Builds on `Mathlib.Data.Finset.Card` and `Mathlib.Data.Fintype.Fin` for finite-set cardinality, pigeonhole arguments, and `Fin n` process indexing. Neither Mathlib nor existing `TruthMines/Core/` modules previously contained constructive Byzantine Agreement protocols (`OM(m)`, Dolev–Strong), authenticated unforgeable signature-chain executions, or the synchronous `f + 1` crash-consensus round lower bound (`CrashSyncProtocol`, `FloodSet`).

## Modules

| Module | Contents |
| :--- | :--- |
| `OralMessages.lean` | `strictMajority`, `strictMajority_congr`, `strictMajority_eq_of_strict_majority`, `activeSet`, `activeSet_cons`, `evalOM`, `omProtocol`, `om_execState_stable`, `om_execState_nil`, `om_execState_honest_relay`, **LSP Lemma 1** (`evalOM_honest_commander`), **LSP Theorem 1** (`evalOM_agreement`), `omProtocol_ic2`, `omProtocol_ic1`, `omProtocol_solvesByzantineAgreement`, and **Exact Unauthenticated Threshold** (`sync_byzantine_agreement_threshold_iff`). |
| `DolevStrong.lean` | `SignedMsg`, `SignedMsg.ValidChain`, `AuthSyncProtocol`, `AuthByzantineAdversary`, `authExecState`, `authDelivered`, `authExecOutput`, `IsUnforgeable`, `RespectsSignatures`, `honest_signer_provenance`, `SolvesAuthBroadcast`, `DSState`, `dsDecide`, `dsDecideBool`, `dolevStrongProtocol`, `dolevStrongProtocol_respectsSignatures`, `ds_extracted_mono`, `ds_toRelay_valid`, `dolevStrong_extracted_eq`, `dolevStrong_honest_commander_extracted_eq_singleton`, **Dolev–Strong Theorem 1** (`dolevStrong_solvesAuthBroadcast`), `SolvesAuthInteractiveConsistency`, `SolvesAuthByzantineAgreement`, `DSICState`, `dolevStrongICProtocol`, `dolevStrongICProtocol_respectsSignatures`, `dolevStrongBAProtocol`, `dolevStrongIC_solvesAuthInteractiveConsistency`, `dolevStrongBA_solvesAuthByzantineAgreement`, and `authenticated_breaks_unauthenticated_barrier`. |
| `CrashRoundLowerBound.lean` | `CrashSyncProtocol`, `CrashPattern`, `CrashPattern.delivers`, `CrashPattern.crashedBefore`, `crashedBy`, `mem_crashedBy`, `crashedBy_mono`, `crashExecState`, `crashExecOutput`, `SolvesCrashConsensus`, `not_solvesCrashConsensus_eq_rounds`, **Fischer–Lynch Round Lower Bound** (`crash_consensus_round_lower_bound`), `floodSetProtocol`, `floodSet_solvesCrashConsensus`, and **Exact Crash Round Complexity** (`crash_consensus_round_threshold_iff`). |

## Key Theorems

| Theorem | Module | Statement / Significance |
| :--- | :--- | :--- |
| `evalOM_honest_commander` & `omProtocol_ic2` | `OralMessages.lean` | **Lamport–Shostak–Pease Lemma 1 (IC2)**: when commander `c` is honest and `2 * t + k < n`, every honest process evaluates `OM(k)` to `c`'s value. |
| `evalOM_agreement` & `omProtocol_ic1` | `OralMessages.lean` | **Lamport–Shostak–Pease Theorem 1 (IC1)**: when `t ≤ k` and `2 * t + k < n`, all honest processes agree on `OM(k)` for every commander `c` (honest or faulty). |
| `omProtocol_solvesByzantineAgreement` | `OralMessages.lean` | For all `3 * f + 1 ≤ n`, the `(f + 1)`-round `omProtocol n f` satisfies `SolvesByzantineAgreement (omProtocol n f) f`. |
| `sync_byzantine_agreement_threshold_iff` | `OralMessages.lean` | **Exact Unauthenticated Resilience Threshold**: for all `2 ≤ n` and `f : ℕ`, synchronous unauthenticated `f`-Byzantine Agreement is solvable iff `3 * f + 1 ≤ n`. |
| `dolevStrong_extracted_eq` & `dolevStrong_solvesAuthBroadcast` | `DolevStrong.lean` | **Dolev–Strong Theorem 1**: under unforgeable signature chains (`IsUnforgeable`) and honest signature provenance (`RespectsSignatures`), `(f + 1)`-round Dolev–Strong achieves identical extracted sets across honest processes and solves authenticated Byzantine Broadcast for all `n, f` (non-vacuous for all `n ≥ f + 1`). |
| `dolevStrongIC_solvesAuthInteractiveConsistency` | `DolevStrong.lean` | Running `n` parallel Dolev–Strong instances solves authenticated Interactive Consistency in `f + 1` rounds for all `n ≥ f + 1`. |
| `dolevStrongBA_solvesAuthByzantineAgreement` | `DolevStrong.lean` | Majority over Dolev–Strong Interactive Consistency solves multi-input Strong-Validity authenticated Byzantine Agreement in `f + 1` rounds for all `n ≥ 2 * f + 1`. |
| `authenticated_breaks_unauthenticated_barrier` | `DolevStrong.lean` | In the gap `f + 1 ≤ n ≤ 3 * f` (`2 ≤ n`, `1 ≤ f`), contrasts authenticated single-commander Byzantine Broadcast and Interactive Consistency (solvable in `f + 1` rounds) against unauthenticated multi-input `f`-Byzantine Agreement (impossible); direct same-task multi-input Strong-Validity BA contrast at `2 * f + 1 ≤ n ≤ 3 * f` is given by `dolevStrongBA_solvesAuthByzantineAgreement`. |
| `crash_consensus_round_lower_bound` | `CrashRoundLowerBound.lean` | **Fischer–Lynch Round Lower Bound**: for `f + 2 ≤ n`, any `R`-round deterministic synchronous crash-consensus protocol tolerating `f` crashes requires `f + 1 ≤ R`. |
| `floodSet_solvesCrashConsensus` | `CrashRoundLowerBound.lean` | **Matching Upper Bound**: binary `FloodSet` solves `f`-crash consensus in `R` rounds for every `f + 1 ≤ R`. |
| `crash_consensus_round_threshold_iff` | `CrashRoundLowerBound.lean` | **Exact Crash Round Threshold**: for `f + 2 ≤ n`, synchronous `f`-crash consensus is solvable in `R` rounds iff `f + 1 ≤ R`. |

## References

* L. Lamport, R. Shostak, M. Pease, *The Byzantine Generals Problem*, ACM Transactions on Programming Languages and Systems 4(3), 1982, pp. 382–401.
* M. Pease, R. Shostak, L. Lamport, *Reaching Agreement in the Presence of Faults*, Journal of the ACM 27(2), 1980, pp. 228–234.
* D. Dolev and H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*, SIAM Journal on Computing 12(4), 1983, pp. 656–666.
* M. J. Fischer and N. A. Lynch, *A Lower Bound for the Time to Assure Interactive Consistency*, Information Processing Letters 14(4), 1982, pp. 183–186.
* M. K. Aguilera and S. Toueg, *A Simple Bivalency Proof that t-Resilient Consensus Requires t + 1 Rounds*, Information Processing Letters 71(3–4), 1999, pp. 155–158.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 6 (§6.2.1 `FloodSet`, §6.2.4 authenticated Byzantine agreement, §6.3.2 `EIGByz`, §6.7 Theorem 6.33).
* M. Raynal, *Fault-Tolerant Message-Passing Distributed Systems*, Springer, 2018, Chapter 14.

## License

All modules in this package are released under the MIT License (`SPDX-License-Identifier: MIT`) and contain no copied or adapted Apache-2.0 code.
