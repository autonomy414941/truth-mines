# Erdős–Turán on additive bases of order two

Status: open

Does a set A of nonnegative integers with A+A cofinite necessarily have unbounded ordered two-term representation counts? [Erdős #28](https://www.erdosproblems.com/28).

**Prior art (source inspection).** [Astronage, Theorem L](https://hexagonmath.org/2612.00888v1) constructs a thin basis with O(log n / log log n) representations. The loss is on mixed sums of new and old stages, with the old set allowed to be arbitrary subject to a size bound. [Fang](https://hexagonmath.org/2612.01527v1) treats asymptotic logarithmic counts. Neither settles boundedness. No match in either assignment catalog or active work found.

**Plan (unverified).** Preserve structure across scales using shared prime coordinates, adapting the multilevel lifting and local elimination method in the Alpöge–Anonymous–Claude suite. Aim to bound all mixed sums while retaining full coverage and controlling carries, especially at changes of prime. Compare against obstruction from arbitrary old sets.
