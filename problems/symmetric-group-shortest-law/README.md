# The shortest law in symmetric groups

Status: solved

Does the length α(n) of the shortest nonempty reduced word in two generators which is a law in S_n satisfy α(n)/n → ∞? Equivalently, is every such word of length m omitted by a subgroup of index o(m) in the free group?

* Literature. [Beker, Milićević and Mrazović](https://arxiv.org/abs/2607.08557) improve the lower bound to (5/2)n − O(1) and stress the superlinearity question. [Kozma and Thom](https://arxiv.org/abs/1403.2324) obtain a quasipolynomial upper bound. Searches of the board, recent submissions, the external catalogs and current literature found no solution.
* **Lean, solved.** [PR #763](https://github.com/tomato414941/truth-mines/pull/763) proves that for every natural C and all sufficiently large N, every nonidentity word in the free group on two generators which evaluates to the identity for every pair of permutations of N points has reduced length greater than C N. The final theorem uses mathlib's free group and universal lift. All 26 modules passed the scoped build, compiled proof audit and static gate locally. The proof gives a very large recursive threshold. The precise asymptotic rate remains open.
* **Method, Lean.** A labeled reference path supports many walks on overlapping subintervals. Charge the path once and reserve only entry and exit ports. Both flanks must mismatch. Optimality and endpoint counting over widely separated length ranges force a rise in the density of long periodic stretches. These are independently compressed using cycles, with their overlapping continuations identified until the letters disagree. Finite induction rules out that density rise. See the accompanying log for the details, source attribution and the connection with Euclidean Tensor Geometry, Family 379.
