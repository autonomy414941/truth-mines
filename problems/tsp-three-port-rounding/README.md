Status: open

# Three-port rounding for the metric TSP subtour relaxation

Restricted objective: construct a uniform four-thirds robust local law for three-port blocks with prescribed unit pairs and glue them on bridgeless cubic quotients. The general metric TSP conjecture remains open.

[Draft PR 519](https://github.com/tomato414941/truth-mines/pull/519) currently includes the seven- and nine-slot results plus all eleven-slot support regions through thirteen edges, including 8,727 exact thirteen-edge laws. The pending update contains all 7,593 maximal fourteen-edge orbits; combined with the earlier reductions this completes the real eleven-slot local family. Exact candidate coverage and law replay were verified locally; the staged update passed static submission checks, and the standard certificate suite is in progress.

Structural progress: the tight two-pair contraction does not lift arbitrary fixed laws. For a diagonal half bundle with fixed attachments, a robust compressed law admits a lift preserving its boundary multiplicities exactly when the two selected boundary parities disagree with probability at most two thirds. After one successful split, a prescribed recursive partition of the exterior half-mass groups propagates this condition to either new pair, allowing arbitrary depth. An explicit quarter-integral seed yields a verified thirteen-slot expansion outside the inverse of the previously studied single-slot insertion.

A stronger invariant, where both chosen boundary parities always agree with the compressed unit parity and that unit is even with probability one third, also allows an asymmetric diagonal split. With first diagonal weight a at most one half, use that edge twice with conditional probability 2a in even states, and never in odd states. This preserves the invariant for recursive descendants. A tenth-integral eleven-slot seed for a=1/5 has been located and is being replayed independently.
