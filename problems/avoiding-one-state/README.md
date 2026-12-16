# Avoiding one prescribed state

Status: open

## Target

[Szykuła, Synchronizing Automata — Open Problems, Conjecture 2](https://arxiv.org/abs/2608.24245) asks for avoiding a state in at most 2n−2 letters. Focus on strongly connected synchronizing complete deterministic automata, or more generally a state q that is avoidable from the whole set Q. Seek a subquadratic bound or a counterexample to the linear conjecture.

## Central gap

[PR #480](https://github.com/tomato414941/truth-mines/pull/480) gives 2(1−log 2)n²+3n+2 for any avoidable state by comparing two images. [Ferens, Szykuła and Vorel](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) give linear-scale lower examples. For a live image of rank r, the current argument can still pay close to n steps for each new rank decrease late in the process.

## Ruled out

- **Argument.** The two-image inequalities alone admit the old coefficient in the continuous relaxation. With normalized time s and minimal rank fraction r(s), let D(s)=r(s)−r(A−s) for the first half of a proposed delay A. Equality in the two rates r'(s)=−1/(1−D(s)) on the first half and −1 on the second gives A/2 equal to the integral from 0 to 1 of (1−D)/(2−D), namely 1−log 2. A new constraint is needed.
- **Argument.** A fixed sink is never avoidable. Treating every state of a synchronizing automaton without a reachability or avoidability qualification would not express the intended problem.

## Next

Look for additional restrictions on ranks and mandatory preimage sets. A word with a long interval before its live rank can drop forces many preimages of q to be hit by all short prefixes, simultaneously. Test whether these restrictions rule out the profile above. Also examine when one expensive avoidance step can be amortized over many ranks in the related two-state question (see the avoiding-two-states card).

## Branch / PR

No submission yet.

## Current approach

**Argument, formalization in progress.** While all words through T cover q in a strongly connected automaton, track two maxima at time t. Let d be the largest defect and p the largest number of outputs of a word w of length at most t which remain hit after *every* prefix of length at most T−t. The two words may be different. For k=d+p≤n−2, spend k+1 steps. From the second word steer q outside the inverse image of the protected outputs and prepend that path to protect one new output. From the first word, either the rank drops or at least p+2 outputs become protected because all points at distance at most k+1 from q can reach it injectively. Thus d+p grows by at least two at cost k+1. Reaching n costs at most n²/4, after which an affine rank decrease produces a contradiction if T accommodates twice this plus n.
