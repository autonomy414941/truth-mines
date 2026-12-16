# Equal set agreement power of inequivalent deterministic types
Status: open

## Target
[Zhu, OPODIS 2025, p. 4:15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15) asks whether equal set agreement power can conceal inequivalence for deterministic objects without ports and at consensus number one. Compare [Chan, Hadzilacos and Toueg, PODC 2018](https://doi.org/10.1145/3212734.3212775) with ports and at higher levels.

## Central gap
[The pulse object](https://github.com/tomato414941/truth-mines/pull/598) has power (1, infinity, infinity, ...). It retains its consensus upper bound with auxiliary types that cannot themselves be critical. Need a second type with a different ability, e.g. for a distinguishing task or a linearizable operation history.

## Ruled out
* **Argument.** Comparing better numerical set agreement bounds above level one cannot separate objects containing the pulse protocol.

## Next
Check whether the stronger connectivity of terminal vectors under single-coordinate changes can be exploited. For pulse algorithms a pair of opposed steps can be followed by common steps while at least two processes remain active. At most one process then needs to differ.

## Branch / PR
None.

## Progress
**Argument.** Use a fixed test client of [Lo and Hadzilacos, §3 and Fig. 3](https://ftp.cs.toronto.edu/csrg-technical-reports/357/dor.ps) ([report page](https://ftp.cs.toronto.edu/csrg-technical-reports/357/), [PODC 1997](https://doi.org/10.1145/259380.259428)). Their deterministic type DOR admits enrollments 0 to 5 from anyone, with duplicates generally poisoning the instance. Three processes each enroll their own index i then i+3 and reveal the order of the first two leaders. Each leader waits for another enrollment at the same level after its own, the helper waits for a leader before each of its enrollments. This is a test of linearizable implementation using an external client who may delay calls. At most one process is blocked at a time until a reply. Seek a direct bivalence proof against pulse implementations restricted just to this finite client. On the other side, combine DOR with pulses and recheck the two-process lower bound using an induction based on remaining steps.
 
**Lean.** The product type (a pulse cell and one DOR component, with independent operations) also has power (1, infinity, infinity, ...). At a critical configuration a pulse race can be kept hidden, even if DOR operations are available. Opposed DOR enrollments force a pattern of future enrollments. By recoding two enrollment choices as flags in the disputed cell one obtains a strictly shorter bivalent configuration. Induct on remaining work, with finiteness proved from wait-freedom on infinite schedules. Checked all k and all finite process sets, including projection to two processes. The unresolved step is the impossibility of implementing the product from pulses. Working on linearization points for the finite test above.
