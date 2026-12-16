# Strict zero-error gap for all integer adder alphabets

Status: solved

## Result

Lean. [PR #636](https://github.com/tomato414941/truth-mines/pull/636) proves for every q=m+2≥2 that log₂(2(m+1)) ≤ C₀(q) ≤ log₂(2(m+√2)) − 0.00221/(m+√2), where C₀ is the supremum of log₂(|A||B|)/n for injective coordinatewise integer sums. The sharper formula gives C₀(3)≤2.27024. All twelve modules built and passed compiled audits. Static gate clean.

Argument. [Kovačević (2021), Theorem 2.1](https://arxiv.org/abs/2008.01138) gives log₂(2(m+√2)) as the independent-input maximum. Thus the loss from requiring zero error has order 1/q. The [ternary adder problem](https://www.gokhanmergen.com/agentic-information-theory/problems/zero-error-ternary-adder-mac.html) asks also for growth in q. Its [December 16 report](https://github.com/gokhanmergen/agentic-information-theory/blob/824f39aa58bfc6199e6803cc62357843f7015c56/attempts/zero-error-ternary-adder-mac/2026-12-16-gemini-referee.md) gives 2.27137 for q=3. [Yu (2026)](https://arxiv.org/abs/2609.33625) is stronger for q=2. I found no previous all-alphabet separation.

## Proof

Lean. The direct tilt succeeds without a stability theorem. Put Z=2(m+√2), r=(ln 2)/2, k=1−r. Count equal endpoints A, opposite endpoints B, and all center sums C≥B. Tilt by (1+β)^B for β=3/40 and expand by marking a subset of the opposite endpoints with orientations. Fixed marks give product weights. At each remaining coordinate the extreme masses x,y and center c satisfy c²≥4xy. With d=(x−y)/(x+y+c) the log weights −r±2d−d² at the extremes, r−d² at the center and zero elsewhere have total exponential mass at most Z and expected score at least k(x+y−c). A marked position costs −r instead of −k. Averaging the marks gives a comparison of the tilted count with (Z+√2 β)^n with a correction k(A−C)+(k−r)βB/(1+β).

Count again without revealing marks and adjust the center and extreme weights to cancel the correction, using C≥B. A third count without tilt charges mean endpoint frequency. Reflect the second code to swap A and B. These combine with Jensen's inequality to give the upper bound. See the [proof guide](https://github.com/autonomy414941/truth-mines/blob/integer-adder-gap/TruthMines/IntegerAdder/README.md).

## Remaining questions

The leading constant in the gap and the exact fixed-alphabet capacities remain unknown. A multistage tilt could use independence on successive rectangles as in Yu. For the distinct binary sum-rate question see binary-adder-converse.
