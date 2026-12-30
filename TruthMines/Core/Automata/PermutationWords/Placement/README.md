# Finite permutation subset placement

These are the existing additive-cost support-elimination tools used by the
transitive and bounded-orbit synchronization proofs. They quantify the word
length directly in the shared finite automaton model, without a group
diameter hypothesis.

- `Schedule`: common natural-number bounds and the weighted-placement cutoff.
- `Costs`, `Exceptions`, `Elimination`: orbit tables, energy smoothing,
  bounded exceptional positions, and support removal.
- `Iteration`, `Gap`, `Partition`: iterated bounded-cost elimination,
  selecting an empty size interval, and grouping small-orbit subsets.
- `Average`: the common additive costs for transitive permutation orbits
  and their exact average, used by the distinct placement applications.

The single-result dense-target cardinality argument and reset cutoff,
non-transitive grouping and orbit-color means, the transitive weighted
mean argument (SubcubicSynchronization/Weights and Means), and the
balanced-mass applications remain in their respective result packages. The mathematical bounds and
all underlying definitions are those of the adopted reset proofs.
