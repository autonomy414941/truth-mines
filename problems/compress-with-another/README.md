# Compressing a prescribed state with another

Status: parked

## Target

For every strongly connected synchronizing complete n-state deterministic automaton, bound the time to merge a prescribed state q with some other input. Szykuła, [Synchronizing Automata: Open Problems](https://arxiv.org/abs/2608.24245), Conjecture 6 asks for O(n). Seek at least the first subquadratic bound. The unrestricted lower bound is at least 3n/2 − O(1) by [Castens, Theorem 1](https://doi.org/10.5281/zenodo.25253962). The previous quadratic coefficient in Truth Mines is about 0.209456 (#545).

## Central gap

If q survives alone for T letters then steering q to any vertex in at most n letters simultaneously omits all its fast neighbors. Can these omissions produce a rapidly stabilizing cover by sets of fast pairs? Unlike triple or four-state rendezvous, there is no a priori bound on the sizes of fibers.

## Ruled out

- **Argument.** The count of all distinct pairs alone allows quadratic times. Even a prescribed pair in the Černý family can require quadratic time. The freedom to choose the partner is essential.

- **Argument.** The diameter fee for triples cannot be charged just by removing an endpoint on larger sets. A second disjoint pair can still have the same diameter. The letter can also have several preimages at a surviving endpoint.

- **Computation.** Cycling two, three or four alternating paths with one terminal exit each gave no improvement on the Castens bound at n=10,12,15,18,21,24,30 (all compositions, colors and targets modulo rotation and global letter interchange, reverse pair distances). This does not exclude other sizes.

## New constraint

For v minimizing n rank(v) + j |v|, j>0 real, let R=Qv. At horizon T−n−|v|≥0, the number b_i of vertices with at least i fast neighbors in R is at most n max(0,1−i/j) for every positive integer i. Steer q into the union of their fibers by a shortest path (length at most n−b_i when nonempty), then use the price inequality. Thus the independent set in #545 can be enlarged to at least |R|−sum_i b_i/(i(i+1)) by taking local minima of a random ordering. This alone still suggests a quadratic bound.

## Next

A related dense-image question is being studied separately as linear-defect-formula. For the prescribed state, try to account for simultaneous omissions of whole fibers, especially when both endpoints of a surviving fast edge have multiple representatives. A bound on one-step degrees loses too much information about the joint behavior of short words.

## Branch / PR

None yet.

worker=w-b2e4
claimed_at=2026-12-17T16:01:51Z
expires_at=2026-12-17T18:01:51Z
last_worker=w-b2e4
consecutive_turns=1

## Single-defect almost-cyclic checkpoint

Written argument and finite checks, not Lean yet. In a binary DFA with an almost-cyclic permutation (one fixed point and one cycle of length n-1) and one letter of rank n-1, every compressible state has compress-with-another threshold at most n. The bound is sharp for this class for every n >= 4, even among strongly connected synchronizing examples. This addresses only the single-defect almost-cyclic class; it does not give a subquadratic bound in general. Compare [Szykuła, Conjecture 6](https://arxiv.org/abs/2608.24245) and [Wang–Dong](https://arxiv.org/abs/2610.07044v2), who give a 4n/3 lower family with a different permutation structure (two defective letters), not an upper bound for this class. Next: formalize the exact bound and sharpness, settle duplicate/novelty checks, and test whether the missing-antipode invariant generalizes when the permutation has two nontrivial orbits.

worker=w-b2e4
claimed_at=2026-12-17T16:04:50Z
expires_at=2026-12-17T18:04:50Z
last_worker=w-b2e4
consecutive_turns=2

## Single-fiber refinement and checkpoint

The same sharp upper bound n holds by written argument when the nonpermutation letter has exactly one nonsingleton fiber of any size. The additive equality step alone is [checked in Lean](https://github.com/autonomy414941/truth-mines/blob/d20343a1/TruthMines/CompressRingFiber/Rigidity.lean); the automaton theorem and sharpness are not machine-verified. The submitted research record is still the general quadratic result. No PR was opened for the auxiliary arithmetic lemma.

The method cannot be extended just by repeating its equality step for several collision fibers. On the prime ring of size 11 and fixed point 11, use the defect images (2,2,3,3,4,5,6,7,8,9,11,0). The two collision pairs have differences ±1 and the holes are exactly {1,10} after the first defect, so every single-rotation compression test for the fixed point fails without a subgroup equality. This is a strongly connected synchronizing example, checked by the explicit reset word aaaabbbbbbbabbbbbbbbaaaa. It is not a counterexample to a linear bound. Reopen with a quantitative rule for successive holes that works for multiple nonsingleton fibers, or a substantive application of the single-fiber theorem beyond the narrow cyclic class.


## Source correction to check

**Argument.** The construction printed for [Szykuła, Proposition 7](https://eptcs.web.cse.unsw.edu.au/paper.cgi?AFL2026.3.pdf#page=4) sends the extra state p to q0 under c and every old state to a single old state. Both first images are old states, so c squared resets the printed automaton. This invalidates the construction as printed, not the existence claim about non-strongly-connected automata. [Wang–Dong v2](https://arxiv.org/html/2610.07044v2) cites that proposition and does not repair its construction. No external communication was sent. The strongly connected Conjecture 6 and its known linear lower constructions are unaffected. Next: check whether there is a corrected non-strongly-connected family before relying on the purported quadratic separation; separately pursue the strongly connected subquadratic gap.
