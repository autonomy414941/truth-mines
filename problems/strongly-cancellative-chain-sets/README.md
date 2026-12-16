# Strongly cancellative sets on products of chains

Status: open

## Target

Determine the growth of the largest strongly cancellative set in the product of k copies of an m-element chain. [Bidkhori and Huang (2011)](https://doi.org/10.37236/562), [preprint, Definition 2.1 and Section 5](https://arxiv.org/abs/0909.2817), require that for any three distinct members a,b,c both a∨b≠a∨c and a∧b≠a∧c. Their construction gives m^⌊k/2⌋, their published Theorem 5.4 gives exponential base at most √(2m).

## Central gap

Lean (PR #621) now bounds |C| by 1+∏ᵢ B(mᵢ), where B(m)=(m^(m²)/(m−1)^((m−1)²))^(1/(4m)) ≤ exp(1/4)√m. For ternary words this leaves exponential base between 1.73205… and 1.80925 (rounded up). Exact rates for m≥3 remain open.

Fix a member x. Each projection on the other word can have just one doubleton fiber involving x, and at most one projection can have such a fiber since otherwise C contains a chain of three elements. Thus the sum of the two entropies is at least 2ln(|C|−1). For a letter of mass t with probability a strictly below it, the two coordinate costs add to the letter entropy plus Δ(t,a)=φ(a+t)+φ(1−a)−φ(t), φ(t)=−t ln t. For J the primitive of binary entropy with J(0)=0, tΔ(t,a)≤J(a+t)−J(a)−J(t) by symmetry and a derivative sign. Sum over successive letters, then use an upper tangent to φ−J at 1/m.

## Ruled out

- Argument: having two separate message families with one directional decoder per family is too weak to prove a √m upper rate for m>1. A centered sandglass with odd m≥3 achieves rate (m+1)/2 in that model.

## Next

The interval estimate is strict at interior letters of positive mass. To close the gap to √m one needs more than coordinatewise entropy, since uniform ternary letters yield a conditional entropy strictly larger than ln(3)/2. Test the interaction between the two simultaneous injectivity requirements, or construct examples above the paired-coordinate lower bound.

## Branch / PR

[PR #621](https://github.com/tomato414941/truth-mines/pull/621) — strong-chain-cancellation. All ten new Lean modules passed local builds and compiled axiom checks. The static submission checks passed.

## Current strategy

Aim for the unrestricted exponential rate, either an exact √m
upper bound or a family exceeding the paired-coordinate construction.
Examine tensor ranks using both injectivity constraints together
and search for product-compatible codes. New barriers or numerical
evidence alone will remain on the card.
