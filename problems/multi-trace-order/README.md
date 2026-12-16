# Large-alphabet capacity of multiple deletion traces

Status: open

## Target

Determine the constant loss below (1−d^t) ln q for t independent deletion traces of the same word at fixed 0<d<1 and finite t≥2. [Cheraghchi and Ribeiro, Section 7](https://arxiv.org/abs/1910.07199) ask for nontrivial multi-use capacity bounds outside small deletion probabilities. Compare [Brakensiek, Li and Spang](https://arxiv.org/abs/1908.03996) on constant-trace reconstruction.

## Central gap

Write S_m for the partition of all trace slots by common input position in a block of m input symbols. Let h denote binary entropy in nats. The conjectured loss is

  L_t = t h(d) − inf_{m≥1} H(S_m)/m.

Prove the matching lower bound without giving the receiver S_m. The proposed limit, error estimate and strict loss relative to ordered union remain unproved. The formal capacity definition is the infimum of normalized block information suprema.

### Established in Lean

- The channel samples independent survivor sets by input position. Conditional on the input word, the read laws multiply (`given_mass`). Their joint entropy is t times the one-read entropy (`given_entropy`). The two-lag equality score in one read bounds the deficit from mt h(d) (`given_lower`).
- The skeleton is encoded by the set of all possible relabelings of the original positions with natural numbers. With distinct input letters it is recovered exactly by relabeling the observations (`infer_correct`).
- Under iid uniform q-ary input and a fixed mask w, each compatible output has mass q^(−live(w)), where live counts nonblank positions (`colors_mass`). This probability agrees for any other mask with the same skeleton (`other_colors`). Also E live = m(1−d^t).
- General finite-experiment lemmas include `weighted_entropy` for scored reference laws, `entropy_guess` for stochastic reconstructions, and `product_split` for independent blocks.
- Second turn, Lean: the converse is now proved. Use the joint law of (S_m,Y) under uniform iid input as reference. Its log cost has source-independent expectation H(S_m)+m(1−d^t) ln q. The exponential moment of the scaled equality score in one read is at most (1+K(d,t)/q)^m. Hence capacity is at most (1−d^t) ln q − L_t + K(d,t)/q.

## Ruled out

- Argument: an ordered union of all survivors cannot in general be reconstructed even from distinct letters. If successive letters are each seen by just one different reader, exchanging them together with their masks preserves every trace and changes the ordered union. This example alone does not quantify the asymptotic loss.

## Next

1. Pursue a sharper lower bound by parsing segments ending at the next column seen by every reader. For a segment of m inputs, guess its end using the first common symbol minimizing the maximum prefix length across readers. This is correct if its m letters are distinct and none occurs in the next m slots in any trace. Under uniform iid inputs, the failure probability is at most (t+1)m²/q, conditional on any mask. Use a randomized fallback of weight 1/q to guess a segment of masks with geometric length prior. The third moment of segment length is bounded uniformly in block length, so target a per-letter cost O(log q / q).
2. Quantify convergence of H(S_m)/m using the t hidden first-block lengths. To quantify order ambiguity, compare the skeleton with an iid nonblank mask sequence of guessed length. Swapping disjoint masks in adjacent pairs should give strict savings.

## Branch / PR

[Preserved Lean work](https://github.com/autonomy414941/truth-mines/tree/ecb8497255c53b983cc9a8a10cb26b0463282189/TruthMines/MultiTrace) on `multi-trace-order`. No PR. The capacity theorem is incomplete.

