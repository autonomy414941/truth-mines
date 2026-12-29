# IPZ sparsification

The package proves the structural set-family sparsification theorem and
native CNF corollary of R. Impagliazzo, R. Paturi, and F. Zane,
[Which Problems Have Strongly Exponential Complexity?](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf),
JCSS 63 (2001), 512–530, §2, Theorem 1, Reduce, and subsequent proof (pp. 519–523), and Corollary 1.
See also Cygan et al., *Parameterized Algorithms* (Springer, 2015),
Chapter 14 (lower bounds from ETH). The result is classical reusable
foundation mathematics, not a new complexity separation.

* `ipz_sparsification` (Theorem.lean) gives, for every fixed width k and
  ε > 0, a uniform C and at most exp(ε n) restrictions of every width-k
  family on any n-element finite universe. Each restriction has at most
  C n sets and at most C occurrences of each point. Every cover of the
  input covers one restriction and conversely, pointwise over all
  subsets. The constants are uniform over arbitrary universe types and
  input families. Empty clauses are handled by the empty choice of
  leaves. Use ε log 2 for base two.
* `ipz_native_cnf` (CNF.lean) specializes directly to the existing
  `CookLevin.CNF` truth relation and preserves every assignment's truth
  value, original numeric variable names, clause restriction, width,
  linear number of clauses and bounded occurrence per variable.
  Here n is the number of distinct variable names actually used;
  repeated literals and clauses in the input are allowed. This uses
  the canonical Resolution variable support and recovers the existing
  Resolution clause-set view. The occurrence and explicitly preserved
  original support conclusions strengthen the classical size-only bound.
* `Flower.mem_heart_iff_all` proves exact equality of any
  chosen heart with the intersection of its weak flower. The
  existence of a minimum-priority reduction tree follows from a
  finite candidate family and strict growth of the finite upward
  closure. The tree is constructed noncomputably; no executable
  sparsifier, operation count, or Turing-machine time bound is claimed.

The proof follows the original binary heart/petal weak-sunflower
branching, giving priority to the smallest clause size and then
smallest petal size. Along a branch every introduced clause is new,
removed clauses cannot reappear, and smaller introductions charge
removals through the point load. A weighted binary leaf sum
(1,z)/(1+z) yields the arbitrarily small exponential rate. The finite
upper closure and minimal-family filter are explicitly related to
Mathlib's `upperClosure` and `Minimal`, and the proof directly uses
Mathlib's `IsAntichain` and `Finset.slice`.

## Prior formalizations

The related
[CslibFrontier sparsification module](https://www.cslib.io/cslib-frontier/CslibFrontier/Logics/Propositional/ClauseSet/Sparsification.html)
contains the IPZ clause-set and CNF cover theorem, following the
Calabro–Impagliazzo–Paturi approach. Uezato and Sonoda,
[Uniform Subexponential TC⁰-Frege Refutations of CNFs](https://arxiv.org/abs/2612.06123),
also have a quantitative sparsification-tree formalization in
[lean-cs](https://github.com/shosonoda/lean-cs/tree/40e8c4becdf3f33f369b4ac155746a8272be2759/tc0-subexp/TC0SubExp/Sparsification)
at commit 40e8c4becdf3f33f369b4ac155746a8272be2759.
These are relevant prior formalizations, not missing mathematical
novelty. The present independent proof uses an arbitrary finite
set-family formulation with explicit restriction and occurrence
conclusions, a different introduction-history/weighted-leaf argument,
and the existing repository's native CNF semantics.
No external Lean code or docstrings were copied and no additional
dependency was added. The theorem is absent from the repository's Core
and its current Mathlib dependencies.
