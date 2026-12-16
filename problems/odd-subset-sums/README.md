# Odd-order binary subset sums

Status: open

For M binary words of length n require different coordinatewise integer sums for distinct subsets of exactly h words. Bound the asymptotic binary adder design rate. [D’yachkov §5.1.1](https://arxiv.org/pdf/1401.7505#page=45) asks about improving the entropy bound for designs. Equation (7) for the stricter multiset Bₕ model gives about 0.56 bits for h=3, also see [Fan, Gu, Hachimori and Miao Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8).

## Proposed strategy (argument)

Odd order h=2s−1 has no balanced choice of signs. Form an auxiliary balanced tuple with s positive and s negative slots, count prefix collisions Q by the Fourier moment in [PR 690](https://github.com/tomato414941/truth-mines/pull/690). Transmit the identity of one negative message and the signed suffix sum D from only the other 2s−1 slots. Given a coloring by slot labels, this suffices for subset decoding when entries are distinct. Charge repetition errors via the preceding Fourier moment. The centered mean-square estimate should be (2s−1)/4 for each suffix coordinate by expanding the spin sum with one slot omitted. This gives a tentative upper rate PS/(sS+(s−1)P) in nats with P=ln(4^s/binom(2s,s)), S=ln ∑_{1−s≤i≤s} exp(t((2s−1)/4−(i−1/2)²)). At s=2 and t=ln(3)/2 this evaluates to about 0.50878 bits (computation). Investigate whether one can cross 1/2.
