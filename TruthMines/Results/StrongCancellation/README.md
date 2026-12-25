# A tie penalty for strongly cancellative sets on products of chains

For a subset C of the product of k chains, require for every triple
of distinct members x,y,z that

    x ∨ y ≠ x ∨ z    and    x ∧ y ≠ x ∧ z.

These are coordinatewise maxima and minima. This is strong
cancellation in [Bidkhori and Huang (2011), Definition 2.1](https://doi.org/10.37236/562).
The restriction to distinct triples matters. In particular x and
one other input may still give the same projection at x.

For chains of m elements their [Corollary 5.3 and Theorem 5.4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p75/pdf/#page=8)
give a construction of size m^⌊k/2⌋ and the upper bound

    (2m)^(k/2) + k(m−1)/2 + 1.

## Result

For all m≥2 and k≥0, [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) proves

    (|C|−1)^(4m) · (m−1)^((m−1)² k) ≤ m^(m² k).

Here the subtraction on the left is truncated at zero.
The Lean theorem is `TruthMines.Results.StrongCancellation.strong_bound`.
In particular |C|≤1+B(m)^k with

    B(m) = (m^(m²)/(m−1)^((m−1)²))^(1/(4m)) ≤ exp(1/4) √m.

Some exponential bases, rounded to six decimal places, are

| m | Paired coordinates | New upper | Theorem 5.4 |
| --- | ---: | ---: | ---: |
| 3 | 1.732051 | 1.809246 | 2.449490 |
| 4 | 2.000000 | 2.156152 | 2.828427 |
| 5 | 2.236068 | 2.466406 | 3.162278 |
| 16 | 4.000000 | 4.806004 | 5.656854 |

The binary case was already settled by Bidkhori and Huang's
Theorem 4.2. The exact nonbinary exponential rates remain open.
[Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (`bound`) also proves the nonuniform version
|C|≤1+∏ᵢ B(mᵢ) for factors of possibly different sizes mᵢ≥2,
in logarithmic form with the cost function below.

## Proof

Use natural logarithms. Write φ(t)=−t ln t and h(t)=φ(t)+φ(1−t),
with φ(0)=0. Let X,Y be independent uniform members of C.

### Accounting for the exception

Fix X=x. Both projections on Y are injective away from x.
Either one can have at most one collision, involving x itself,
costing at most 2 ln(2)/|C| in entropy. A collision of the join
requires a strictly smaller member, and a collision of the meet
requires a strictly larger one. Both simultaneously would give
three members on a chain, violating strong cancellation at the
least one. Thus at most one projection pays this cost.
[Exception.lean](Exception.lean) and [Distinct.lean](Distinct.lean)
give

    2 ln |C| − 2 ln(2)/|C| ≤ H(x ∨ Y) + H(x ∧ Y).

For |C|≥2, the left side is at least 2 ln(|C|−1).

### An interval for every letter

By subadditivity, average the individual coordinate costs over x.
Let p be the law of a letter Yᵢ, and consider a threshold Xᵢ of
mass t with probability a strictly below it. Except at the threshold,
each output letter occurs on only one side, with its original mass.
The two threshold masses are a+t and 1−a. The sum of the two
projection entropies is therefore H(p)+Δ(t,a), with

    Δ(t,a) = φ(a+t) + φ(1−a) − φ(t).

[Threshold.lean](Threshold.lean) checks this identity even for
zero-probability letters. The threshold itself has distribution p,
so this extra term receives weight t in the average.

Define J(x)=(x+xφ(x)−(1−x)φ(1−x))/2. Then J′=h on (0,1).
The key estimate from [Interval.lean](Interval.lean) is

    t Δ(t,a) ≤ J(a+t) − J(a) − J(t).

Indeed, fix t and consider the right side minus the left. It
vanishes at a=0, is symmetric under a ↦ 1−t−a, and its derivative
is g(1−t−a)−g(a), where g(x)=x ln(1+t/x). Concavity of the logarithm
makes g increasing, so the minimum is attained at the endpoints.

### Summing the penalties

The intervals [a,a+t] are consecutive in alphabet order. Summing
telescopes to J(1)−J(0)=1/2, but the subtraction of J(t) remains.
Thus the mean cost at one coordinate is at most

    1/2 + ∑ⱼ (φ(pⱼ)−J(pⱼ)).

[Tangent.lean](Tangent.lean) shows that the tangent to φ−J at 1/m
bounds it from above on [0,1]. Its derivative is
(1−x)ln((1−x)/x)−1, decreasing up to one half and at most −1
thereafter. Consequently the last bound is at most

    cost(m) = 1/2 + m (φ(1/m)−J(1/m)) = 2 ln B(m).

Nonnegativity of J gives cost(m)≤ln m+1/2, replacing the ln 2
allowance in the earlier exponential bound by 1/2. Retaining J
gives the stronger alphabet-dependent bound.
