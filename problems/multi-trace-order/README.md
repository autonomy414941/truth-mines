# Large-alphabet capacity of multiple deletion traces

Status: open

## Target

Determine the constant loss below (1−d^t) ln q for t independent deletion traces of the same word at fixed 0<d<1 and finite t≥2. [Cheraghchi and Ribeiro, Section 7](https://arxiv.org/abs/1910.07199) ask for nontrivial multi-use capacity bounds outside small deletion probabilities. Compare [Brakensiek, Li and Spang](https://arxiv.org/abs/1908.03996) on constant-trace reconstruction.

## Central gap

Write S_m for the partition of all trace slots by common input position in a block of m input symbols. Let h denote binary entropy in nats. The conjectured loss is

  L_t = t h(d) − inf_{m≥1} H(S_m)/m.

Prove the converse for arbitrary correlated sources, and the matching lower bound without giving the receiver S_m. The proposed limit, error estimate and strict loss relative to ordered union remain unproved. The formal capacity definition is the infimum of normalized block information suprema.

### Established in Lean

- The channel samples independent survivor sets by input position. Conditional on the input word, the read laws multiply (`given_mass`). Their joint entropy is t times the one-read entropy (`given_entropy`). The two-lag equality score in one read bounds the deficit from mt h(d) (`given_lower`).
- The skeleton is encoded by the set of all possible relabelings of the original positions with natural numbers. With distinct input letters it is recovered exactly by relabeling the observations (`infer_correct`).
- Under iid uniform q-ary input and a fixed mask w, each compatible output has mass q^(−live(w)), where live counts nonblank positions (`colors_mass`). This probability agrees for any other mask with the same skeleton (`other_colors`). Also E live = m(1−d^t).
- General finite-experiment lemmas include `weighted_entropy` for scored reference laws, `entropy_guess` for stochastic reconstructions, and `product_split` for independent blocks.

## Ruled out

- Argument: an ordered union of all survivors cannot in general be reconstructed even from distinct letters. If successive letters are each seen by just one different reader, exchanging them together with their masks preserves every trace and changes the ordered union. This example alone does not quantify the asymptotic loss.

## Next

1. For the iid output reference law Q, use `other_colors` to lower bound Q(y) by Pr(S_m=shape(w)) q^(−live(w)) on every realization. Under Q the exponential moment of t times the equality score in one read should be at most (1+K(d,t)/q)^m by exposing one symbol at a time. Combine with `weighted_entropy` and `given_lower`.
2. Bound H(S_m,Y) under iid uniform input using the exact coloring law. In `entropy_guess` mix the inferred skeleton with its prior at equal weights. The expected cost should be at most ln 2 plus H(S_m) times the probability of a repeated input letter, at most m²/q.
3. For block concatenation guess the t first-block output lengths. This costs at most t ln(m+1). Apply both entropy inequalities to mn symbols in two different blockings. Let q grow first, then m.
4. To quantify order ambiguity, compare the skeleton with an iid nonblank mask sequence of guessed length. Disjoint nonblank masks in fixed adjacent pairs can be swapped independently. Each such pair gives two equiprobable preimages and should save ln 2.

## Branch / PR

[Preserved Lean work](https://github.com/autonomy414941/truth-mines/tree/ecb8497255c53b983cc9a8a10cb26b0463282189/TruthMines/MultiTrace) on `multi-trace-order`. No PR. The capacity theorem is incomplete.
