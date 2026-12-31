# FLP Impossibility and Synchronous Byzantine Agreement Lower Bound

Formalization of two foundational impossibility theorems of distributed computing in message-passing models, under `TruthMines.Core.Distributed.FLPImpossibility`:

1. **Fischer–Lynch–Paterson (FLP) Impossibility Theorem** (JACM 1985): No deterministic asynchronous message-passing protocol on $n \ge 2$ processes solves binary consensus in the presence of a single crash fault.
2. **Pease–Shostak–Lamport / Fischer–Lynch–Merritt Byzantine Lower Bound** (JACM 1980; Distributed Computing 1986): No fixed-round ($R$-round) deterministic synchronous unauthenticated message-passing protocol on $n \ge 2$ processes solves $f$-Byzantine Agreement ($f \ge 1$) unless $n \ge 3f + 1$.

## Model Distinction

The sibling files in `TruthMines/Core/Distributed/` (`SharedMemory.lean`, `WaitFreeSystems.lean`, `LinearizableObjects.lean`) formalize **shared-memory** wait-free decision trees and linearizable shared objects. This package is self-contained and pure MIT, formalizing two **message-passing** models:

* Asynchronous point-to-point message passing with a global multiset message buffer and multiplicity-respecting eventual delivery fairness (`AsyncSystem.lean`, `FLPBivalence.lean`).
* Synchronous lock-step round-based unauthenticated message passing with equivocating Byzantine faults (`ByzantineLowerBound.lean`).

## Modules

| Module | Contents |
| :--- | :--- |
| `AsyncSystem.lean` | `AsyncProtocol`, `Config`, `Event`, `Schedule`, `applyEvent`, `applySchedule`, `ReachableFrom`, `Reachable`, **FLP Lemma 1** (`commute_events`, `commute_event_schedule`, `commute_schedules`), message conservation (`count_le_count_applySchedule_add_deliveries`), `InfiniteRun`, `IsNonfaulty`, `IsAdmissible`, `StagedSchedule`, `exists_pFree_admissibleRun`, `IsOneCrashConsensus`, `SatisfiesValidity`. |
| `FLPBivalence.lean` | Valence predicates (`CanDecide`, `Univalent`, `Bivalent`), **FLP Lemma 2** (`exists_bivalent_initConfig`), **FLP Lemma 3** (`exists_bivalent_delayed_event`), stage-draining bivalent schedule construction, and **FLP Impossibility** (`flp_impossibility`, `flp_impossibility_of_validity`, `flp_impossibility_of_init_undecided`). |
| `ByzantineLowerBound.lean` | `SyncProtocol`, `ByzantineAdversary`, `execState`, `execOutput`, `SolvesByzantineAgreement`, 6-process covering hexagon proof (`not_solvesByzantineAgreement_three_one`), 2-process impossibility (`not_solvesByzantineAgreement_two`), and general resilience lower bound (`byzantine_agreement_lower_bound`). |

## Key Theorems

* `commute_events`, `commute_event_schedule`, `commute_schedules` — FLP Lemma 1 (commutativity of disjoint-process events and schedules).
* `exists_bivalent_initConfig` — FLP Lemma 2 (existence of a bivalent initial configuration).
* `exists_bivalent_delayed_event` — FLP Lemma 3 (bivalent delayed-event extension).
* `flp_impossibility` — No deterministic asynchronous protocol on `2 ≤ Fintype.card P` processes solves 1-crash-resilient binary consensus (`¬ IsOneCrashConsensus proto`).
* `flp_impossibility_of_validity` — Validity corollary of FLP impossibility.
* `flp_impossibility_of_init_undecided` — Literal FLP partial-correctness variant with undecided initial states and weak termination (`¬ IsWeakOneCrashConsensus proto`).
* `not_solvesByzantineAgreement_three_one` — Impossibility of 1-Byzantine Agreement on 3 synchronous unauthenticated processes via the 6-process covering hexagon.
* `byzantine_agreement_lower_bound` — For any fixed-round (`R`-round) synchronous unauthenticated protocol on `2 ≤ n` processes with `1 ≤ f`, `SolvesByzantineAgreement proto f → 3 * f + 1 ≤ n`.

## References

* M. J. Fischer, N. A. Lynch, M. S. Paterson, *Impossibility of Distributed Consensus with One Faulty Process*, Journal of the ACM 32(2), 1985, pp. 374–382.
* M. Pease, R. Shostak, L. Lamport, *Reaching Agreement in the Presence of Faults*, Journal of the ACM 27(2), 1980, pp. 228–234.
* M. J. Fischer, N. A. Lynch, M. Merritt, *Easy Impossibility Proofs for Distributed Consensus Problems*, Distributed Computing 1(1), 1986, pp. 26–39.
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapters 6 and 21.
