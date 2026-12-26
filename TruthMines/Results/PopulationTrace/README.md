# Sparse population recovery from deletion traces

[Theorem 1.2 and Section 1.2 of Narayanan](https://arxiv.org/abs/2004.06828)
ask how the sample cost and running time of learning a mixture change
with the word length. Each trace starts with an independent sample from
the same unknown distribution on binary words of length $n$. Deletions
are independent across positions and traces, with known fixed probability
in $(0,1)$.

[The main theorem](Solution.lean) (stated as `Claim.population_recovery` in
[Statement.lean](Statement.lean)) treats the sample question. For
all sufficiently large $n$, every $\ell\ge 1$ and $0<\varepsilon\le 1$,
a single estimator works for all populations supported on at most
$\ell$ words, with arbitrary real masses. It achieves TV error at most
$\varepsilon$ except with probability at most $e^{-n}$, using at most

$$
\varepsilon^{-2}\exp(244\ell^2(\log n)^{131})
$$

traces. The threshold may depend on the deletion probability. This
improves the length dependence in Narayanan's first sample bound.
The exponent 131 is large. The dependence on support size in log samples
remains quadratic, compared with the lower bound of order $\ell\log n$
for $\ell\le n^{0.49}$ at fixed accuracy from
[Ban et al.](https://arxiv.org/abs/1904.05532).

## What the estimator sees

It sees empirical joint probabilities for the output length and the
values of at most $128002\ell(\log n)^3$ selected output bits. The
decoder may choose **any** distribution fitting those entries within
$\varepsilon\exp(-80\ell^2(\log n)^{131})$. These constraints are linear
over the full simplex. Even a dense fit to the same approximate table
must be within the TV tolerance. This formulation has exponentially
many possible source words and gives no efficient running time bound.

## How the proof deals with dense alternatives

* [Slices](Slices.lean) and [Propagation](Propagation.lean) fix the output
  length and work backwards over prefixes of a trace. In the triangular
  inverse the same-rank term has coefficient of modulus at most one.
  Branching on a bit only occurs when rank drops. [Evaluation](Evaluation.lean)
  transfers bounds on the observed entries to source moments.
* [Surplus](Surplus.lean) splits the candidate minus truth into positive
  and negative parts. The negative part is supported on at most $\ell$
  words. [Compression](Compression.lean) reduces the positive part to at
  most one more atom than the number of queries while preserving all
  these measurements and its total mass, which equals TV.
* For each remaining positive atom, [Witness](Witness.lean) multiplies
  centered separating factors from the circular reconstruction proof,
  one for each negative atom, then takes a squared modulus. This gives
  a source statistic with no cancellation and a controlled inverse.
  [Stability](Stability.lean) bounds the mass of each positive atom and
  sums over the compressed support.
* [Budget](Budget.lean) bounds the table size and conditioning.
  [Samples](Samples.lean) proves simultaneous concentration of all entries.
