# Minimum disjoint binary affine partition

Status: open for external review. See [Truth Mines draft #540](https://github.com/tomato414941/truth-mines/pull/540). The related OR–AND–MOD theorem allows overlap and does not establish hardness for the disjoint problem or unrestricted circuits.

Latest outcome: executable deterministic conditional-expectation row selection is kernel-checked. It halves nonzero survivors per row, guarantees separation with logarithmically many rows, and is wired into the concrete graph-to-Boolean-table correctness theorem. The exact partition threshold, polynomial table length and absence of compressed three-frames therefore hold for that specified output, not only an existential choice. The scan-charge model bounds row selection by 4 M d(d+1) for M constraints of width d. Commit 9673cd2b passed the local kernel audit and the static gate.

Remaining: external novelty/formal review and the ordinary runtime account for candidate generation, integer arithmetic, and table output. The scan model is not a verified evaluator-runtime bound; the source independent-set NP/APX theorem is cited.
