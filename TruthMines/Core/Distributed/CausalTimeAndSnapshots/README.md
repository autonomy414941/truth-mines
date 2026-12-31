# Causal Time, Vector Clocks, and Distributed Global Snapshots

Self-contained, pure-MIT formalization of the classical theory of logical time, causal order, vector-clock dimension bounds, and distributed global snapshots in asynchronous message-passing systems, under `TruthMines.Core.Distributed.CausalTimeAndSnapshots`:

1. **Happened-Before, Lamport Logical Clocks, Consistent Cuts, and Causal Linearizations** (Lamport, CACM 1978; Mattern 1989): strict partial order `HappenedBefore`, explicit Lamport scalar clock satisfying the Clock Condition, the bounded distributive lattice `ConsistentCut E` (reusing Mathlib's `LowerSet`) of global states with frontier characterization, and existence and equivalence of causal linearizations.
2. **Mattern–Fidge Vector Clocks and Charron-Bost's Dimension Lower Bound** (Fidge 1988; Mattern 1988/1989; Charron-Bost, IPL 1991): vector clocks characterizing causality (`e ≺ e' ↔ vectorClock e < vectorClock e'`) and concurrency (`Concurrent e e' ↔ incomparable`), equivalence with the operational recursive update rule, and an explicit $n$-process crown execution proving that no vector clock of dimension $k < n$ can characterize causality.
3. **Chandy–Lamport Distributed Snapshot Algorithm** (Chandy & Lamport, ACM TOCS 1985): asynchronous FIFO-channel transition system, marker-propagation snapshot protocol, Snapshot Consistency Theorem, Sandwich Reachability Theorem ($S_{\mathrm{init}} \rightsquigarrow S^* \rightsquigarrow S_{\mathrm{final}}$ via causally equivalent reordering), and Stable Property Detection Theorem.

## Modules

| Module | Contents |
| :--- | :--- |
| `HappenedBefore.lean` | `EventOf`, `DirectEdge`, `Execution`, `HappenedBefore`, `HappenedBeforeEq`, `Concurrent`, `strictCausalPast`, `causalPast`, `happenedBefore_wf`, `lamportClock`, `lamportClock_strictMono`, `CausalEvent` (`PartialOrder`), `ConsistentCut := LowerSet (CausalEvent E)` (inheriting `SetLike`, `CompleteLattice`, `BoundedOrder`, and `CompletelyDistribLattice` from Mathlib), `ConsistentCut.frontier` (`mem_iff_lt_frontier`, `frontier_sup`, `frontier_inf`, `ext_frontier`), `causalPastCut`, and `CausalLinearization` (`exists_realizing_cut`, `exists_causalLinearization`, `localHistory_eq`, `causalLinearization_equivalence`). |
| `VectorClocks.lean` | `vectorClock`, `vectorClock_self`, `lt_vectorClock_iff`, `happenedBeforeEq_iff_vectorClock_le`, `vectorClock_injective`, `happenedBefore_iff_vectorClock_lt`, `concurrent_iff_vectorClock_incomparable`, `happenedBefore_iff_self_coord_le`, `vectorClock_eq_update`, `vectorClockRec`, `vectorClock_eq_recursive`, `not_vectorClock_of_crown`, `charronBostExecution`, `charronBostA`, `charronBostB`, `charronBost_crown`, `charronBost_lower_bound`, and `vectorClock_dimension_tight`. |
| `ChandyLamport.lean` | `FIFOSystem`, `GlobalState`, `AppAction`, `TraceStep`, `AppStep`, `ValidTrace`, `Reachable`, `IsStable`, `ValidTrace.chan_conservation`, `ValidTrace.proc_eq_last`, `AppStep.commute_of_ne_proc`, `AdjacentSwap`, `CausallyEquiv`, `traceExecution`, `ChannelItem`, `eraseMarkers`, `ChanStatus`, `SnapState`, `initSnap`, `SnapComplete`, `recordedGlobalState`, `SnapAction`, `SnapStep`, `SnapTrace`, `extractAppSteps`, `recordedAfter`, `tagSnapActions`, `tagSnapActions_untag`, `chandyLamport_consistentCut`, `chandyLamport_channel_state_of_empty_init`, `chandyLamport_sandwich_reachability`, `chandyLamport_reachable_sandwich`, `chandyLamport_stable_property`, and `exists_completed_snapshot`. |

## Key Theorems

| Theorem | Module | Statement / Significance |
| :--- | :--- | :--- |
| `Execution.lamportClock_strictMono` | `HappenedBefore.lean` | **Lamport's Clock Condition** (Lamport 1978, C1–C2): `e ≺ e' → lamportClock e < lamportClock e'`. |
| `ConsistentCut` (`LowerSet`, `CompletelyDistribLattice`, `CompleteLattice`) & `frontier_sup` / `frontier_inf` | `HappenedBefore.lean` | **Mattern's Lattice of Global States** (Mattern 1989): consistent cuts form a bounded distributive lattice isomorphic via `frontier` to a sublattice of `P → ℕ`. |
| `CausalLinearization.exists_realizing_cut` & `exists_causalLinearization` | `HappenedBefore.lean` | Every execution admits a causal linearization (and one realizing any chosen consistent cut as a prefix). |
| `CausalLinearization.causalLinearization_equivalence` | `HappenedBefore.lean` | Any two causal linearizations induce identical per-process local event histories and respect every send-before-receive dependency. |
| `Execution.happenedBefore_iff_vectorClock_lt` | `VectorClocks.lean` | **Mattern–Fidge Characterization** (Fidge 1988; Mattern 1988): `e ≺ e' ↔ vectorClock e < vectorClock e'` (soundness and completeness). |
| `Execution.concurrent_iff_vectorClock_incomparable` | `VectorClocks.lean` | Two events are concurrent if and only if their vector clocks are incomparable in `P → ℕ`. |
| `Execution.vectorClock_eq_recursive` | `VectorClocks.lean` | The causal-past frontier vector clock equals the operational message-passing recursive vector clock `vectorClockRec`. |
| `charronBost_crown` & `charronBost_lower_bound` | `VectorClocks.lean` | **Charron-Bost's Dimension Lower Bound** (Charron-Bost 1991): for every `n ≥ 1`, `charronBostExecution n` admits no vector-clock characterization into `Fin k → ℕ` for any `k < n`. |
| `vectorClock_dimension_tight` | `VectorClocks.lean` | Exact dimension tightness: `n` coordinates suffice for every `n`-process execution and `n` coordinates are necessary in the worst case. |
| `chandyLamport_consistentCut` & `chandyLamport_channel_state_of_empty_init` | `ChandyLamport.lean` | **Snapshot Consistency** (Chandy & Lamport 1985): every completed snapshot induces a `ConsistentCut` of `traceExecution` whose membership matches the action-derived pre/post-recording tagging `tagSnapActions acts`, and each recorded channel state equals the exact FIFO sequence of in-transit messages across that cut. |
| `chandyLamport_sandwich_reachability` & `chandyLamport_reachable_sandwich` | `ChandyLamport.lean` | **Sandwich Reachability** (Chandy & Lamport 1985, §4): there exists a causally equivalent execution trace `t_pre ++ t_post` from `G_init` through `S* = recordedGlobalState σ_final hcomp` to `σ_final.erase`. |
| `chandyLamport_stable_property` | `ChandyLamport.lean` | **Stable Property Detection** (Chandy & Lamport 1985, §5): for every stable global predicate `Q`, `Q G_init → Q S*` and `Q S* → Q σ_final.erase`. |
| `exists_completed_snapshot` | `ChandyLamport.lean` | Non-vacuity: for any finite process type `P` and initial state `G_init` with empty channels, there exists a valid completed Chandy–Lamport snapshot execution. |

## References

* L. Lamport, *Time, Clocks, and the Ordering of Events in a Distributed System*, Communications of the ACM 21(7), 1978, pp. 558–565.
* K. M. Chandy and L. Lamport, *Distributed Snapshots: Determining Global States of Distributed Systems*, ACM Transactions on Computer Systems 3(1), 1985, pp. 63–75 (§3.2 algorithm, §4 equivalence/reachability Theorem 1 p. 72, §5 stable properties).
* C. J. Fidge, *Timestamps in Message-Passing Systems That Preserve the Partial Ordering*, Proceedings of the 11th Australian Computer Science Conference (ACSC'88), 1988, pp. 56–66.
* F. Mattern, *Virtual Time and Global States of Distributed Systems*, in *Parallel and Distributed Algorithms*, North-Holland, 1989 (proceedings of the 1988 International Workshop on Parallel and Distributed Algorithms), pp. 215–226.
* B. Charron-Bost, *Concerning the Size of Logical Clocks in Distributed Systems*, Information Processing Letters 39(1), 1991, pp. 11–16 (Theorem 2, p. 14).
* N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapters 18 (Logical Time) and 19 (Global Snapshots and Stable Properties).
* M. Raynal, *Distributed Algorithms for Message-Passing Systems*, Springer, 2013, Chapters 6 (Global States and Snapshots) and 7 (Logical Time and Vector Clocks).
