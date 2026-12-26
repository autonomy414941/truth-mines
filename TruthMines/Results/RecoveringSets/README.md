# Recovering sets in the Boolean lattice

[Bidkhori and Huang (2011), Definition 2.2 and Theorem 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p75/pdf/#page=3)
study a family R of subsets of an n-set in which the unordered
pair of different members is determined by its union alone and
also by its intersection alone. [Statement.lean](Statement.lean)
keeps the paper's literal four-distinct-member hypothesis. It
derives the unordered-pair formulation when |R|≥4. Smaller
families are handled separately.

Their argument with independent uniform draws gives exponential
rate h₂(1/4)/2 = 0.405639… in bits (printed as 0.4056), with
prefactor √3. [Solution.lean](Solution.lean) improves this to

    |R| ≤ √3 · 2^(0.4037 n).

The Lean theorem `TruthMines.Results.RecoveringSets.recovering_bound`
clears powers and gives the integer inequality

    |R|^10000 ≤ 3^5000 · 2^(4037 n).

This concerns unique unions and unique intersections of distinct
unordered pairs from one family. The Sandglass Conjecture has
different decoding conditions involving two families.

## Why correlate the samples?

Use nats below. Put N=|R|≥4. Let Q be any joint law of two
members X,Y with uniform marginals. Either output, together
with one of three labels (diagonal and the two orientations),
identifies the ordered pair. Thus

    H(Q) ≤ ln 3 + (H(X∪Y)+H(X∩Y))/2.

At coordinate i let a be the probability of absence, b the
probability of joint absence and δᵢ=b−a². The two output
entropies at that coordinate are h(b) and h(1−2a+b), where h
is binary entropy. Its second derivative is at most −4. The
quadratic tangent at 1/4, with outward rounding, gives

    (h(b)+h(1−2a+b))/2 ≤ 0.562345 + 1.0986 δᵢ.

Indeed, the average linear term brings in 1.0986(a−1/2)²
in addition to the covariance. The quadratic remainder pays
at least 2(a−1/2)². These bounds are in
[Orientation.lean](Orientation.lean), [Curvature.lean](Curvature.lean)
and [Outputs.lean](Outputs.lean).

A small negative correlation can lower the right side to
first order while costing only second order in joint entropy.
The difficulty is controlling all coordinates simultaneously.

## Sequential coupling

Choose any set S of coordinates. Start with independent uniform
draws. In each step let o be the projection to previously exposed
coordinates. Resample each member uniformly in its own o-cell,
multiplying the independent transition by

    D = 1 − U(X′) U′(Y′).

Here U is half the next absence bit minus half its conditional
mean, and U′ is the corresponding signal in the second cell.
Both are centered and bounded by 1/2 in absolute value. Each
marginal stays uniform and all previous bits stay fixed. This
uses the conditional sampling construction from [the antithetic
Sandglass bound](../SandglassCoupling/README.md).

Let V be the average conditional variance of the next bit.
Two estimates supply the tradeoff.

1. For every real function f on R, its covariance across the
   two samples stays between −Var(f)/16 and Var(f)/256.
   Indeed, writing m for the conditional mean of f and d for
   the conditional mean of Uf, the new product mean is the
   old product mean of m minus that of d. Cauchy–Schwarz gives
   E[d²]≤(Var(f)−Var(m))/16. Applying the two covariance
   bounds with opposite signs preserves both. In the upper
   bound there is an extra saving (17/16)(Ed)². For the bit
   itself Ed=V/2, so δᵢ≤1/1024−0.265625 V².
   See [SmallSignal.lean](SmallSignal.lean) and
   [Spectrum.lean](Spectrum.lean).
2. The independent cell transition K is doubly stochastic.
   The entropy loss in applying KD is at most the expectation
   under the actual transition of D−1. This follows by the
   log-sum inequality and ln D≤D−1, proved directly in
   [Transport.lean](Transport.lean). The conditional expectation
   is the product of the two signal energies. Each energy is
   one quarter of a conditional variance, with mean V/4 and
   maximum 1/16. The upper covariance estimate bounds this
   loss by V²/16+0.000016. See [Cost.lean](Cost.lean).

## Summing the gains

Write L for the joint entropy loss in one step and T for the
entropy of the next bit given the earlier bits. The quadratic
tangent at 1/2 gives T≤0.193148+2V. Completing a square yields

    L + 1.0986(δᵢ−1/1024) + 0.042 T ≤ 0.01583.

Unexposed coordinates satisfy δᵢ≤1/1024. Summing and applying
the output bounds gives, for every S,

    2 ln N + 0.042 H(X∩S)
      ≤ ln 3 + (0.562345 + 1.0986/1024)n + 0.01583 |S|.

See [Step.lean](Step.lean), [Exposure.lean](Exposure.lean) and
[Outputs.lean](Outputs.lean).

Apply this twice with a fixed member and its complement.
Each projection is injective away from the fixed member.
At least one is fully injective, since simultaneous collisions
give a chain of three members. The sum of the two projection
entropies is therefore at least 2 ln N−ln 2, by using a single
flag for the possible exception. The two exposures together
cost exactly n positions. [Complement.lean](Complement.lean)
and [Solution.lean](Solution.lean) finish the arithmetic.
