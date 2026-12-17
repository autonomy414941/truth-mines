# The shortest law in symmetric groups

Status: open

Does the length α(n) of the shortest nonempty reduced word in two generators which is a law in S_n satisfy α(n)/n → ∞? Equivalently, is every such word of length m omitted by a subgroup of index o(m) in the free group?

* Literature. [Beker, Milićević and Mrazović](https://arxiv.org/abs/2607.08557) improve the lower bound to (5/2)n − O(1) and stress the superlinearity question. [Kozma and Thom](https://arxiv.org/abs/1403.2324) obtain a quasipolynomial upper bound. Searches of the board, recent submissions, the external catalogs and current literature found no solution.
* Proposed argument. Use the crossing geometry in Euclidean Tensor Geometry, Family 379, to price repeated paths in a finite permutation graph. Aim to find long intervals of a reduced word with low average vertex cost and a single-use edge at a suitable boundary. Explore compactness of limiting word frequencies to pass from local patterns to a uniform asymptotic statement.
* **Strategy update, argument under development.** Use a labeled reference path as a reusable wire. A maximal common interval with a target word has different letters at each flank. A target walk may enter and leave at its endpoints through free ports. Many overlapping intervals on one reference path can be used, provided their endpoints are distinct and the corresponding target intervals are disjoint with gaps. Aim to pack multiple scales from largest to smallest, keeping only endpoints reserved on the reference path. Periodic stretches need a separate treatment.
