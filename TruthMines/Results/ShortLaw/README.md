# Superlinear Length of Laws for Symmetric Groups

For every constant $C \in \mathbb{N}$, the shortest nonidentity two-variable law in the
symmetric group $S_N$ has reduced length greater than $C N$ for all sufficiently large $N$.
This resolves the superlinearity question of Beker, Milićević, and Mrazović
(`arXiv:2607.08557`, §1).

## Formalized Claim

The claim specification lives in [Statement.lean](Statement.lean) and is proved in
[Solution.lean](Solution.lean):

- `Claim.symmetric_group_laws` (proved as `symmetric_group_laws` in [Solution.lean](Solution.lean)): for every $C : \mathbb{N}$, there exists $N_0$ such that for
  all $N \ge N_0$ and every $w \in F_2$ (`FreeGroup Bool`) with $w \ne 1$, if $w$ evaluates to
  $1$ under every homomorphism $F_2 \to S_N$, then $C N < |w|$.

## Proof Structure

- [Paths.lean](Paths.lean): constructs permutations from consistent vertex labelings of a walk.
- [Runs.lean](Runs.lean) through [Reserve.lean](Reserve.lean): places long periodic stretches on
  short cycles while preserving available vertices.
- [Supply.lean](Supply.lean) through [Packing.lean](Packing.lean): charges overlapping subwords of
  a reference path and optimizes unrepresented vertices plus reference cost.
- [Density.lean](Density.lean) through [Capture.lean](Capture.lean): multi-scale window tests and
  endpoint charging.
- [Obstruction.lean](Obstruction.lean) through [Descent.lean](Descent.lean): iterates periodic mass
  growth to rule out short laws.
- [Solution.lean](Solution.lean): translates the tape walk conclusion into `FreeGroup Bool`.
