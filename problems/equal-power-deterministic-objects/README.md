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
