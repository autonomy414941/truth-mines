# Odd-order binary subset sums

Status: open

For M binary words of length n require different coordinatewise integer sums for distinct subsets of exactly h words. Bound the asymptotic binary adder design rate. [D’yachkov §5.1.1](https://arxiv.org/pdf/1401.7505#page=45) asks about improving the entropy bound for designs. Equation (7) for the stricter multiset Bₕ model gives about 0.56 bits for h=3, also see [Fan, Gu, Hachimori and Miao Lemma 3.4](https://arxiv.org/pdf/1905.10180#page=8).

## Proposed strategy (argument)

Odd order h=2s−1 has no balanced choice of signs. Form an auxiliary balanced tuple with s positive and s negative slots, count prefix collisions Q by the Fourier moment in [PR 690](https://github.com/tomato414941/truth-mines/pull/690). Transmit the identity of one negative message and the signed suffix sum D from only the other 2s−1 slots. Given a coloring by slot labels, this suffices for subset decoding when entries are distinct. Charge repetition errors via the preceding Fourier moment. The centered mean-square estimate should be (2s−1)/4 for each suffix coordinate by expanding the spin sum with one slot omitted. This gives a tentative upper rate PS/(sS+(s−1)P) in nats with P=ln(4^s/binom(2s,s)), S=ln ∑_{1−s≤i≤s} exp(t((2s−1)/4−(i−1/2)²)). At s=2 and t=ln(3)/2 this evaluates to about 0.50878 bits (computation). Investigate whether one can cross 1/2.

## Current status (Lean)

The all-odd formula and a 0.50877991 bound for triples have compiled individually, using PR 690. Averaging the squared signed sum over all ways to omit one of 2s slots gives the precise variance bound. Waiting to run final checks against the merged prerequisite.

## Crossing 1/2 for triples (argument and computation)

New approach for the strict inequality between binary subset-sum rates of orders three and two. The latter is at least 1/2 by Lindström. Weight the signed quadruples with prefix difference zero by a product of K over suffix differences d, with K(0)=1, K(±1)=z=√(1/2), K(±2)=0. This is the characteristic function of the conjugate pair exp(±iπ/4). Thus Q is still a fourth moment and Q ≥ M⁴(3/8)^a((3+4z)/8)^b by bit flips. The old repetition argument still works. For one coordinate split the phase sum over the other coordinates into A and B by that bit. The weight of d=0 is |A|⁴+4|AB|²+|B|⁴. The weight of |d|=1 before multiplying by z is 4 Re(A conj B)(|A|²+|B|²), at most 4/3 times the former by (|A|−|B|)²(|A|²+|B|²−|AB|)≥0. Hence at most 4z/(3+4z) of the weighted mass has |d|=1. Average over which slot to omit. The other three transformed bits are all equal with frequency at most z/(3+4z). Given the omitted bit, the sum of K over the four possible triple counts with a factor 1/3 on either extreme equals 1+4z/3. The exponential comparison gives S=ln(1+4z/3)+(z/(3+4z))ln 3, L=ln(1+4z/3). Choosing the suffix fraction ln(8/3)/(2S+L) yields the candidate rate log₂(8/3) S/(2S+L)≈0.49950920425 (computation). Verify independently, then formalize.

## Results (Lean)

[PR 691](https://github.com/tomato414941/truth-mines/pull/691) merged with the odd-order formula and the 0.50877991 bound for triples. The weighted strategy above worked. [PR 696](https://github.com/tomato414941/truth-mines/pull/696) verifies an eventual upper bound of **0.49950921 bits per test** for triples and proves the order-two construction with 2^⌊n/2⌋ items by encoding x and x³ over a binary field. For every sufficiently large n there is a design for pairs supporting at least 2^(0.00048 n) times as many items as any design for triples. Scoped builds and compiled checks passed for all 34 affected modules.

The formal proof of the local weight inequality uses perpendicular phases. For r=√(1/2), (3−4r)(|u+v|⁴+|u+iv|⁴) ≤ (3+4r)(|u−v|⁴+|u−iv|⁴). Switching one suffix phase rotates the bit-one part by a quarter turn, so averaging gives the required parity comparison. Repeated entries contribute at most a polynomial loss. Exact rates remain open. For h≥5 one might optimize a general characteristic function with nonnegative first s moments and charge each truncated count separately (proposal).
