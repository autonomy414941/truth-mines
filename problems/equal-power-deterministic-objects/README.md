# Equal set agreement power of inequivalent deterministic types
Status: open

## Target
[Zhu, OPODIS 2025, p. 4:15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15) asks whether equal set agreement power can conceal inequivalence for deterministic objects without ports and at consensus number one. Compare [Chan, Hadzilacos and Toueg, PODC 2018](https://doi.org/10.1145/3212734.3212775) with ports and at higher levels.

## Central gap
The [pulse type](https://github.com/tomato414941/truth-mines/pull/598) and its independent product with DOR have the same set agreement profile (Lean). Prove that registers and pulse objects cannot wait-free linearly implement one fresh product instance even for a fixed three-client test. This is object implementation, not a claim about a wait-free task separation.

## Ruled out
* **Lean.** Comparing numerical set agreement bounds cannot separate these two objects. The theorem `EqualPower.profiles` computes all of them.

## Next
The branch contains a checked atomic client invariant in `Serial` and `Shadow`. The finite implementation lower bound still needs formalization. Research moved to arithmetic at the operator's request, leaving this question available.

## Branch / PR
[Preserved work at de693e93](https://github.com/autonomy414941/truth-mines/tree/de693e93c9816d87ab378c1d563f767fac28064b/TruthMines/EqualPower) on `equal-set-agreement-power`. Individual Lean modules checked. No PR pending the distinguishing result.

## Progress
**Argument.** Use a fixed test client of [Lo and Hadzilacos, §3 and Fig. 3](https://ftp.cs.toronto.edu/csrg-technical-reports/357/dor.ps) ([report page](https://ftp.cs.toronto.edu/csrg-technical-reports/357/), [PODC 1997](https://doi.org/10.1145/259380.259428)). Their deterministic type DOR admits enrollments 0 to 5 from anyone, with duplicates generally poisoning the instance. Three processes each enroll their own index i then i+3 and reveal the order of the first two leaders. Each leader waits for another enrollment at the same level after its own, the helper waits for a leader before each of its enrollments. This is a test of linearizable implementation using an external client who may delay calls. At most one process is blocked at a time until a reply. Seek a direct bivalence proof against pulse implementations restricted just to this finite client. On the other side, combine DOR with pulses and recheck the two-process lower bound using an induction based on remaining steps.
 
**Lean.** The product type (a pulse cell and one DOR component, with independent operations) also has power (1, infinity, infinity, ...). At a critical configuration a pulse race can be kept hidden, even if DOR operations are available. Opposed DOR enrollments force a pattern of future enrollments. By recoding two enrollment choices as flags in the disputed cell one obtains a strictly shorter bivalent configuration. Induct on remaining work, with finiteness proved from wait-freedom on infinite schedules. Checked all k and all finite process sets, including projection to two processes. The unresolved step is the impossibility of implementing the product from pulses. The following is a plan for the finite test.

### Three-client implementation proof

**Lean, second turn.** The library has arbitrary persistent private states. A local invocation ignores the snapshot result. Every subsequent access can also return the high-level reply. Linearizability is per finite history, via independent interleavings of serial calls with concrete steps. Forced outcomes after solo enrollment and the erasure case are checked. Complete the race case and induct directly on depth to show uniqueness in every reachable state.

### Original plan (argument)
* Include explicit invocation and return steps in the implementation. Each of three clients has a private state, phase and in-flight bit. Each low-level step between them uses an ordinary register or pulse call. A local step can use a dummy snapshot. Only the scheduler enforces `Client.ready`, which is monotone in other phases. Every active trajectory terminates under wait-freedom because each actor can finish at most three operations.
* Require that every finite schedule admits insertion of `Shadow.tick` operations between invocation and response, once per completed call and optionally for pending calls. This is the linearization point definition. The serial phase is at least the number of returns, and equal when idle. Thus every tick meets `ready` in the shadow by monotonicity. By `Shadow.Correct.next`, all returns from reveals agree. Solo first completions by a or b before anyone else starts force opposite winners by `goes_first`.
* Take a last bivalent configuration. Until a reveal has returned at least two clients are ready by `available`. If the two steps commute or one erases the other (including local events), omit the single actor whose state may differ and keep scheduling the other ready actors until some reveal finishes, using readiness in the less advanced run. The same schedule works in the other by monotonicity. `TwoShot.Call.classify` supplies this dichotomy outside a single instance.
* For two silent calls on one pulse instance use `pulse_race`, then `Close.advance` on any two ready actors to take one step or two consecutive steps maintaining equal private states and paired memories. A read has no effect, hence already falls under erasure. This forces a common outcome, contrary to bivalence.
