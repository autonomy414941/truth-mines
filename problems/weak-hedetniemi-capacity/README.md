# Weak Hedetniemi conjecture for Shannon OR-capacity

Status: open

## Target

Resolve [Zeiss, Conjecture 2](https://arxiv.org/abs/2610.41977).
Must the Shannon OR-capacity of the categorical product of two finite
graphs tend to infinity whenever both factor capacities tend to infinity?
Theorem 3 there gives an upper bound exp((log m)^(1/2+o(1))) for the
infimum at factor threshold m. The goal is boundedness or a lower
bound tending to infinity. This is separate from the product question
for a single fractional Haemers bound.

## Strategy

**Argument to explore.** Try a Ramsey-type edge covering of a large
complete graph by graphs of bounded fitting rank over all but a small
fraction of a common family of fields. Then averaging the log ranks after
taking the categorical product with a complete graph caps the exceptional
contributions. Investigate combining the recursive triangle Ramsey
construction (see [Steiner et al.](https://arxiv.org/abs/2608.02522),
Section 3) with field-dependent representations.
