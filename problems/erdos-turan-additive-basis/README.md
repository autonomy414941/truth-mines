# Erdős–Turán on additive bases of order two

Status: open

Does a set A of nonnegative integers with A+A cofinite necessarily have unbounded ordered two-term representation counts? [Erdős #28](https://www.erdosproblems.com/28).

**Prior art (source inspection).** [Astronage, Theorem L](https://hexagonmath.org/2612.00888v1) constructs a thin basis with O(log n / log log n) representations. The loss is on mixed sums of new and old stages, with the old set allowed to be arbitrary subject to a size bound. [Fang](https://hexagonmath.org/2612.01527v1) treats asymptotic logarithmic counts. Neither settles boundedness. No match in either assignment catalog or active work found.

**Plan (unverified).** Preserve structure across scales using shared prime coordinates, adapting the multilevel lifting and local elimination method in the Alpöge–Anonymous–Claude suite. Aim to bound all mixed sums while retaining full coverage and controlling carries, especially at changes of prime. Compare against obstruction from arbitrary old sets.

**Barrier (argument, not Lean).** Astronage Prop. 4.4 cannot have the mixed count replaced by o(log N / log log N) under just the size assumption on D, N the order of the finite abelian group. Fix g constant for the new set U's ordered self-sums. For large N take a random D with Bernoulli parameter p=N^(-1/2)/2. Put L=log N, t=floor(sqrt(N)/L^4), k=floor(L/(12 log L)). For a fixed t-subset T of U, count witnesses (v,S) with S a k-subset of v-T contained in D. Mean μ=N binom(t,k)p^k. For two independent uniformly chosen potential witnesses let I be their intersection size. Writing d(h)=|T∩(T+h)|, the average binom(I,r) equals
[binom(k,r)/binom(t,r)]² times the average over h of binom(d(h),r).
The r=1 term divided by p is k²/(Np). For r≥2, sum d(h)² = E(T) ≤ g t² and d(h)≤t, so the sum of the terms divided by p^r is at most (g/N) sum_{r=2}^k (k²/(tp))^r/r! ≤ N^(-1/2+o(1)) (indeed ≤ N^(-7/12+o(1)) retaining k!). The Janson denominator including the diagonal, divided by μ², is bounded by the sum of these estimates, since 1_{I>0} p^(-I) ≤ sum_{r≥1} binom(I,r)p^(-r). The lower-tail bound gives probability of zero witnesses ≤ exp(-Ω(sqrt(N)/k²)). This beats N^t choices. With positive probability |D|≤sqrt(N) and every T with bounded self-sums has a witness. Any U+U=G has |U|≥sqrt(N), hence works as a source of T. This only rules out arbitrary-old-set extensions. In particular it says nothing against a coordinated tower, since D itself need not have bounded self-sums.

**Current direction (unverified).** Cross-scale pairs over a fixed prime can use bounded polynomial elimination. Naively tensoring blocks multiplies multiplicities. Test whether a moving decomposition or offset depending on earlier digits avoids that accumulation. Checked the reading edition's LevelApproximationByRadiusGrowth and SecondStageWeightProductReduction for the two-level budget and elimination arguments. No use of the suite's conclusions as hypotheses.
