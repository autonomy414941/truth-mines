# Large-alphabet capacity of multiple deletion traces

Status: open

## Target

Determine the constant loss below (1−d^t) ln q for t independent deletion traces of the same word at fixed 0<d<1 and finite t≥2. [Cheraghchi and Ribeiro, Section 7](https://arxiv.org/abs/1910.07199) ask for nontrivial multi-use capacity bounds outside small deletion probabilities. Compare [Brakensiek, Li and Spang](https://arxiv.org/abs/1908.03996) on constant-trace reconstruction.

## Central gap

Write S_m for the partition of all trace slots by common input position in a block of m input symbols. Let h denote binary entropy in nats. The candidate loss is

  L_t = t h(d) − inf_{m≥1} H(S_m)/m.

Matching finite bounds have been proved. Now quantify the order loss and its decay with t. The formal capacity definition is the infimum of normalized block information suprema.

### Established in Lean

- The channel samples independent survivor sets by input position. Conditional on the input word, the read laws multiply (`given_mass`). Their joint entropy is t times the one-read entropy (`given_entropy`). The two-lag equality score in one read bounds the deficit from mt h(d) (`given_lower`).
- The skeleton is encoded by the set of all possible relabelings of the original positions with natural numbers. With distinct input letters it is recovered exactly by relabeling the observations (`infer_correct`).
- Under iid uniform q-ary input and a fixed mask w, each compatible output has mass q^(−live(w)), where live counts nonblank positions (`colors_mass`). This probability agrees for any other mask with the same skeleton (`other_colors`). Also E live = m(1−d^t).
- General finite-experiment lemmas include `weighted_entropy` for scored reference laws, `entropy_guess` for stochastic reconstructions, and `product_split` for independent blocks.
- Second turn, Lean: the converse is now proved. Use the joint law of (S_m,Y) under uniform iid input as reference. Its log cost has source-independent expectation H(S_m)+m(1−d^t) ln q. The exponential moment of the scaled equality score in one read is at most (1+K(d,t)/q)^m. Hence capacity is at most (1−d^t) ln q − L_t + K(d,t)/q.
- Second turn, Lean: the matching iid lower bound holds with cost O(log q / q). Parse segments ending at the next column seen by every reader. For a segment of m inputs the first common symbol minimizing the maximum prefix length identifies the boundary if its letters are distinct and none occurs in the next m slots in any trace. The conditional failure probability is at most (t+1)m²/q. Use a randomized fallback of weight 1/(q+1) to guess a segment of masks with geometric length prior. The third moment of segment length is bounded uniformly in block length.
- Second turn, Lean: H(S_m)/m approximates the infimum within t ln(m+1)/m by guessing the t hidden first-block lengths.

## Ruled out

- Argument: an ordered union of all survivors cannot in general be reconstructed even from distinct letters. If successive letters are each seen by just one different reader, exchanging them together with their masks preserves every trace and changes the ordered union. This example alone does not quantify the asymptotic loss.

## Next

1. Investigate the many-reader asymptotic L_t ∼ ln 2 · (d(2−d))^t. For the upper bound pay binary entropy for the all-blank event. The possible first nonblank columns of a shape should be among columns disjoint from every preceding column. All terms beyond adjacent disjointness should cost at most a constant times (d+(1−d)d²)^t.
2. For the lower bound compare against the skeleton law with iid nonblank columns and guessed length. In the expected extra log cost for exposing the first nonblank mask, symmetrize the first two masks. When disjoint they give two possible starts for the same shape. Their summed costs should give at least twice ln 2. This would recover the adjacent disjointness term in full and establish strict extra loss even at fixed t.

## Branch / PR

[Preserved Lean work](https://github.com/autonomy414941/truth-mines/tree/ecb8497255c53b983cc9a8a10cb26b0463282189/TruthMines/MultiTrace) on `multi-trace-order`. No PR. The capacity theorem is incomplete.

