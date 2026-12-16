# Strong Ruskai–Audenaert decomposition

Status: open

For an m-input, n-output quantum channel, must there be an exact equal mixture of n channels of Kraus rank at most m? Equivalently a positive semidefinite Choi matrix of input marginal I should be an average of n such matrices of rank at most m.

**Literature (checked statements).** Ruskai (2007), arXiv:0708.1902 §2 and Kumar–Wolf (2026), arXiv:2607.23066 Conjecture 1. The latter prove the strong conjecture for qubit inputs, describe the known qubit output case, and prove a general bound 2^(max(0,r−m)) terms in Theorem 5 for Choi rank r. Theorem 4 with r terms allows unequal weights.

**Plan (argument, being checked).** Seek a linear bound in place of exponential via simultaneous rank reduction. In the compact centrally symmetric feasible set of half-splits of a Choi matrix P, consider the two summands' common support. If its dimension exceeds m, the two-sided perturbations preserving the marginal have dimension at least two by rank-nullity. Aim to prove that the subset with intersection dimension at most m is connected by descending through the relative boundaries of these faces. Symmetry and closed rank conditions would then give a split with both excess ranks at most half the original excess, rounded down.
