# Equal set agreement power of inequivalent deterministic types
Status: solved

## Target
[Zhu, OPODIS 2025, p. 4:15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15) asks whether equal set agreement power can conceal inequivalence for deterministic objects without ports and at consensus number one. Compare [Chan, Hadzilacos and Toueg, PODC 2018](https://doi.org/10.1145/3212734.3212775) with ports and at higher levels.


## Result

**Lean.** Yes. [PR #646](https://github.com/tomato414941/truth-mines/pull/646) proves that the finite pulse type of [PR #598](https://github.com/tomato414941/truth-mines/pull/598) and its independent product with DOR have power (1, infinity, infinity, ...). Registers and copies of the former cannot implement one fresh instance of the latter wait-free and linearizably for three clients. The machine has arbitrary persistent private states and globally named cells. The separation concerns implementation. It leaves open a distinction by wait-free tasks.

## Proof

* **Lean.** The product supports the pulse algorithm for two-set agreement. At a critical configuration a pulse race can be kept hidden even if DOR operations are available. Opposed DOR enrollments force a pattern of future enrollments. By recoding two enrollment choices as flags in the disputed cell one obtains a strictly shorter bivalent configuration. Induct on remaining work, with finiteness proved from wait-freedom on infinite schedules. Checked all k and all finite process sets, including projection to two processes.
* **Lean.** The three-client test uses [Lo and Hadzilacos, §3 and Figs. 3–4](https://ftp.cs.toronto.edu/csrg-technical-reports/357/dor.ps) ([PODC 1997](https://doi.org/10.1145/259380.259428)). Client i enrolls i, enrolls i+3 and reveals. Two leaders wait for another enrollment at the same level after their own. The third waits for a leader before each of its enrollments. These are scheduler delays. In all legal atomic orders the result identifies the first leader. Either leader can force its outcome by completing its first call alone. Linearizability permits a different interleaving of atomic calls in each physical history, including any subset of outstanding calls.
* **Lean.** Before any reveal returns at least two clients are available. After an erasure, omit the differing client. After a race on one pulse cell, restore the relation by one or two steps of available clients. Thus every two allowed successors have a common possible outcome, so induction on remaining steps forces a unique outcome at the start. This is inconsistent with the two solo prefixes.

## Verification and provenance

All 30 selected modules passed the build, compiled-artifact and axiom checks. The static submission gate passed. The repeat public search was rate-limited at OpenAlex. Checked the primary sources, including the distinction from [Taubenfeld's anonymous memory model](https://faculty.runi.ac.il/gadi/MyPapers/2019T-anonymousSMpowerSIROCCO.pdf). No obsolete draft. [Proof guide](https://github.com/autonomy414941/truth-mines/blob/equal-power-separation/TruthMines/EqualPower/README.md).

## Next
The equal-power pair question is solved. Zhu also asks about infinitely many distinct powers of implementation within a fixed agreement profile. No such claim here.
