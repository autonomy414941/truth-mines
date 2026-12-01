# Announcement: Problem 16 of Feng and Yan for trees of maximum degree three

Posted on 30 November 2026:

- as a comment on the open thread about this question, https://github.com/the-omega-institute/trureturing/issues/27651#issuecomment-7288625116
- as an issue, in shorter form, on the repository that holds the 31-vertex tree, https://github.com/rainwangphy/aftd-platform/issues/2

Follow-up on 1 December 2026, in the same thread, saying that the certificate now covers seven vertices of degree three: https://github.com/the-omega-institute/trureturing/issues/27651#issuecomment-7296497109

Second follow-up on 1 December 2026, in the same thread, saying that the certificate covers nine vertices of degree three, so the least number in a counterexample is exactly ten: https://github.com/the-omega-institute/trureturing/issues/27651#issuecomment-7301799360

## Text

**Feng–Yan Problem 16, trees of maximum degree three: the least counterexample has 31 vertices, and every counterexample has at least seven vertices of degree three**

Feng and Yan ([arXiv:2611.07503](https://arxiv.org/abs/2611.07503), Problem 16) ask whether the partial Petrial polynomial of every tree of maximum degree at most three is log-concave. Published examples include a tree on 47 vertices with a one-path family ([the-omega-institute/trureturing#27651](https://github.com/the-omega-institute/trureturing/issues/27651)), and a tree on 31 vertices with a Lean proof ([AFTD, `op_1239_subcubic_tree_counterexample31`](https://github.com/rainwangphy/aftd-platform/blob/cbd5dd269d/lean/AFTD/Kb/Tcs/Op1239SubcubicTreeCounterexample31.lean), 22 November 2026). We add two results about where counterexamples can occur.

1. **31 is the least order.** An exhaustive enumeration, up to isomorphism, of all trees of maximum degree at most three on 1 to 32 vertices finds no failure of log-concavity on 30 or fewer vertices (305,411,031 trees), exactly one tree on 31 vertices, which is the AFTD tree, and exactly one on 32 vertices, which is its extension by one leaf. Attaching a path to one leaf of the 31-vertex tree gives a counterexample at every order from 31.
2. **At most six vertices of degree three is never enough.** Every tree of maximum degree at most three with at most six vertices of degree three has a log-concave partial Petrial polynomial, whatever its order. The proof uses the recurrence $C_{r+2}=C_{r+1}+2C_r$ for inserting vertices on one edge and reduces all subdivision lengths to finitely many integer inequalities, checked exactly for the 11 trees with one to six vertices of degree three. Trees with no vertex of degree three are paths, for which the statement is already known (Deng and Zhang, cited below). The 31-vertex tree has ten vertices of degree three, so the least number in a counterexample is between seven and ten.

**How each claim is checked.**

- The least order rests on computation, not on Lean. Two enumerations with different decompositions agree: one classifies trees by their centroid ([`enumerate.cpp`](https://github.com/tomato414941/truth-mines/blob/00d945de9c/experiments/partial-petrial-trees/enumerate.cpp)), the other, written separately for the review, by their center. Both give the number of trees in OEIS A000672 at every order up to 32 and the same failing trees. Fingerprints of each tree together with its polynomial agree for every order up to 32. A third enumeration, which grows trees one leaf at a time, agrees with both through 31 vertices.
- The second result is a written proof with an exact integer certificate ([`SUBDIVISIONS.md`](https://github.com/tomato414941/truth-mines/blob/00d945de9c/experiments/partial-petrial-trees/SUBDIVISIONS.md), [`subdivision_certificate.py`](https://github.com/tomato414941/truth-mines/blob/00d945de9c/experiments/partial-petrial-trees/subdivision_certificate.py)). The recurrence, the polynomials and the final formula were compared with a brute-force computation over all diagonals on small cases.
- Lean checks only the one-path extension of a counterexample in a recurrence model ([`PathExtension.lean`](https://github.com/tomato414941/truth-mines/blob/00d945de9c/TruthMines/PartialPetrial/PathExtension.lean)).

**Reproduce.** From the repository root: `python3 -B experiments/partial-petrial-trees/subdivision_certificate.py` (about four minutes), and the commands in [`MINIMUM.md`](https://github.com/tomato414941/truth-mines/blob/00d945de9c/experiments/partial-petrial-trees/MINIMUM.md) (about three minutes on four cores).

**Related work.** The edge recurrence specializes Feng, Guo and Yan ([arXiv:2606.03166](https://arxiv.org/abs/2606.03166)). Deng and Zhang ([arXiv:2608.01748](https://arxiv.org/abs/2608.01748)) treat trees with one vertex of degree three or two adjacent ones. We found no earlier statement of the least order or of the bound on vertices of degree three in a search of GitHub, arXiv and two public registries on 30 November 2026. That search does not prove that none exists.

**Who did what.** The results were found and proved by an AI agent (GPT-6.2-Sol at its xhigh setting) and reviewed by a second one (Claude Fable 5.2 at xhigh and high), which wrote the second enumeration and the brute-force checks. A third model (Gemini 4 Neon at XHigh) read both enumeration programs. A person directs the project and decides what is published.
