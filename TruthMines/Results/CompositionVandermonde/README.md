# All-order Vandermonde bounds and fixed-alphabet second-order separation from entropy for the compositional channel

In each test of a $q$-ary compositional multiple-access channel (B–MAC), every item carries one of $q$ labels and the channel outputs the multiplicity histogram of the $h$ active items. A code of $M$ items and $n$ tests is $h$-separable (`Composition.Separates h f`) when distinct $h$-subsets of items produce distinct $n$-tuples of histograms. Let $R(h, q)$ denote the limsup of $(\ln M) / n$ as $n \to \infty$ (all logarithms in nats).

[D'yachkov, Polyanskii, Shchukin and Vorobyev, Sections II.D and III.F–G](https://arxiv.org/pdf/1701.06085#page=5) (*IEEE Transactions on Information Theory* 65(6), 3738–3750, 2019) state the multinomial Shannon-entropy upper bound (`Composition.benchmark q h`, their Eq. (18))

$$
C(h, q) = \frac{1}{h} H\bigl(\mathrm{Multinomial}(h; 1/q, \dots, 1/q)\bigr),
$$

quote the leading-order fixed-$q$ bounds $\frac{(q - 1)\ln h}{4 h}(1 + o(1)) \le R(h, q) \le \frac{(q - 1)\ln h}{2 h}(1 + o(1))$ in Section III.F (citing Egorova and Potapova, *Problems of Information Transmission* 54(2), 116–123, 2018 for $q > 2$, where the upper bound is again the unimproved entropy bound $C(h, q)$), and highlight the challenge of improving $C(h, q)$ at fixed $q$ and large $h$. At fixed $q$ as $h \to \infty$, their combinatorial graph bound Eq. (19) stays bounded away from zero ($\Theta_q(1)$) while $C(h, q) = \Theta_q((\ln h) / h) \to 0$, so Eq. (19) does not improve on $C(h, q)$ in the fixed-$q$, growing-$h$ regime (unlike regimes where $q$ grows rapidly relative to $h$). By the second-order multinomial entropy expansion (see e.g. [Cichoń and Gołębiewski, *DMTCS* Proc. AQ (2012), Theorem 1](https://dmtcs.episciences.org/en/articles/2993/download#page=7)), for fixed $q \ge 2$ as $h \to \infty$,

$$
C(h, q) = \frac{(q - 1) \ln(2 \pi h / q) - \ln q + (q - 1) + o(1)}{2 h},
$$

whose lower-bound direction is proved formally from finite sums in `benchmark_asymptotic_lower`.

## Relationship to prior results in `TruthMines`

- **Binary case $q = 2$ ([`TruthMines/Results/VandermondeSums`](../VandermondeSums/README.md)).**
  Informally, at $q = 2$ the two-symbol histogram of an $h$-subset is determined by the multiplicity of symbol $1$, corresponding to the binary subset-sum design model `OddSums.Tests h`, for which `VandermondeSums.tests_asymptotic_rate` already proves the all-order bound $R(h, 2) \le \frac{\ln(\pi h / 2) + 3 / \sqrt{h}}{2 h}$ via one-dimensional Wallis-product inequalities on central binomial coefficients, eliminating the $+1 / (2 h)$ second-order constant of binary binomial entropy. **Only alphabets $q \ge 3$ are new here** (the Lean theorems retain `2 ≤ q` for uniform indexing).
- **Even-order $q$-ary Gaussian suffix ([`TruthMines/Results/Composition`](../Composition/README.md)).**
  For $q \ge 3$, `TruthMines/Results/Composition` formalized a discrete-Gaussian suffix bound solely for **even** orders $h = 2 s$ and certified a formal gap in the growing-alphabet diagonal regime $h = 2 q$ ($q \ge 10000$). At fixed $q \ge 3$ and large $h$, it did not cover odd orders $h = 2 s - 1$, left the Local-CLT comparison with `Composition.benchmark q h` outside the formal proof, and even heuristically reduced the $+(q - 1) / (2 h)$ second-order constant of $C(h, q)$ only by half, to $+(q - 1) / (4 h)$.
- **Why $q \ge 3$ requires new multi-alphabet analysis.**
  Unlike $q = 2$, $q$-ary histogram collision counts $T_q(k)$ and the multinomial entropy $C(h, q)$ carry $q - 1 \ge 2$ coupled degrees of freedom without a closed-form Wallis product. Improving $C(h, q)$ formally across all fixed $q \ge 3$ and all parities of $h$ requires (i) a $(q - 1)$-dimensional Fejér/Vandermonde suffix kernel coupled with both even and odd colored slot-multiplicity bounds, and (ii) a formal multi-alphabet Local-CLT for $T_q(k)$ together with a matching formal asymptotic lower bound on `Composition.benchmark q h`.

## Main results

Let $T_q(k)$ be the number of pairs of $q$-ary words of length $k$ with identical histograms (`(Composition.ties q k).card`), and write

$$
I_q(k) = \frac{q^{2 k}}{T_q(k)} = \mathrm{Composition.inverseChance}\ q\ k, \qquad P_q(k) = \ln I_q(k).
$$

1. **Fixed-$q$, all-order second-order separation below `Composition.benchmark q h` ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean), [Asymptotic.lean](Asymptotic.lean), [LocalCLT.lean](LocalCLT.lean), [Recurrence.lean](Recurrence.lean)).**
   Setting the Vandermonde suffix band to $m(s) = (\lfloor\sqrt{s}\rfloor + 1)(\lfloor s^{1/4}\rfloor + 1) \asymp s^{3/4}$ defines a unified all-order upper bound `compVandermondeRate q h` covering every $q \ge 2$ and every $h \ge 3$ (both even and odd). Theorem `compVandermondeRate_asymptotic` proves that for every fixed $q \ge 2$, as $h \to \infty$,

   $$
   2 h \cdot \mathrm{compVandermondeRate}\ q\ h - \bigl((q - 1)\ln(2 \pi h / q) - \ln q\bigr) \longrightarrow 0,
   $$

   while `benchmark_asymptotic_lower` proves the matching asymptotic lower bound on `Composition.benchmark q h`. Combining the two, `compVandermondeRate_beats_benchmark` and `separates_rate_below_benchmark` prove that for every fixed $q \ge 2$ and $\varepsilon > 0$, for all sufficiently large $h$ (even or odd),

   $$
   R(h, q) \le \mathrm{compVandermondeRate}\ q\ h \le C(h, q) - \frac{(q - 1) - \varepsilon}{2 h}.
   $$

   For every fixed alphabet $q \ge 3$, this improves the second-order $O(1 / h)$ term of D'yachkov, Polyanskii, Shchukin and Vorobyev's multinomial entropy bound $C(h, q)$ across both even and odd orders $h$—eliminating the entire $+(q - 1) / (2 h)$ second-order constant and doubling the $(q - 1) / (4 h)$ second-order gain heuristically predicted for the even-order discrete-Gaussian suffix. The leading factor-of-two asymptotic problem in Section III.F, between $\frac{q - 1}{4 h}\ln h$ and $\frac{q - 1}{2 h}\ln h$, remains open.

2. **Closed-form even and odd multi-band Vandermonde bounds ([Statement.lean](Statement.lean), [Solution.lean](Solution.lean), [Rates.lean](Rates.lean), [Kernel.lean](Kernel.lean), [Moments.lean](Moments.lean)).**
   For all integers $q \ge 2$, $s \ge 2$, and $m \ge 1$, writing $P = P_q(s)$, $S_b = P_q(m)$, and $P_b = P_q(s + m) - P_q(m)$:
   - **Even orders $h = 2 s \ge 4$ (`even_compositional_vandermonde_rate`):**

     $$
     R(2 s, q) \le \mathrm{compEvenBound}\ q\ s\ m
     = \max\!\left(\frac{P \, S_b}{s \bigl(P + 2 S_b - P_q(s + m)\bigr)},\; \frac{P_b}{s}\right).
     $$

   - **Odd orders $h = 2 s - 1 \ge 3$ (`odd_compositional_vandermonde_rate`):**

     $$
     R(2 s - 1, q) \le \mathrm{compOddBound}\ q\ s\ m
     = \max\!\left(\frac{P \, S_b}{(s - 1) P + (2 s - 1) S_b - (s - 1) P_q(s + m)},\; \frac{P_b}{s}\right).
     $$

## Proof overview

- **Multi-alphabet Vandermonde kernel (`Kernel.lean`, `Moments.lean`).**
  For a shifted signed histogram difference $z \in \mathbb{N}^q$ ($z_c = s + d_c$), `qMatches q s m z` counts auxiliary $2 m$-tuples whose signed multiplicity shift cancels $d$, defining the normalized kernel

  $$
  \mathrm{qKernel}\ q\ s\ m\ z = \frac{|\mathrm{qMatches}\ q\ s\ m\ z|}{T_q(m)}.
  $$

  On the discrete grid `QGrid q (s + m)` of $(2(s + m) + 1)$-th roots of unity, `qKernel` has nonnegative Fourier weights `qProb q s m` (`qProb_nonneg`, `q_fourier_kernel`), satisfies $\mathrm{qKernel}(q, s, m, (s, \dots, s)) = 1$ (`qKernel_center`), sums to at most $I_q(m)$ over any injective family of shifted difference vectors (`sum_qKernel_le`), and has exact $(2 s)$-th uniform translation moment $q^{2 s} I_q(m) / I_q(s + m)$ (`q_vandermonde_moment`). Coupling $a$ prefix tests with $b$ `qKernel`-weighted suffix tests gives the joint Fourier moment `CQ q s m f g` (`CQ_fourier`), the translation-averaging lower bound $M^{2 s} I_q(m)^b \le I_q(s)^a I_q(s + m)^b \, \mathrm{CQ}(q, s, m, f, g)$ (`CQ_lower`), and constant-factor repeated-slot absorption (`CQ_bad`).

- **Even and odd colored packing (`Rates.lean`).**
  Ordered tuples are not determined directly by their signed suffix histograms because permuting same-sign slots preserves every histogram difference. Instead, we bound weighted sums over non-colliding tuples via the slot-coloring multiplicity bounds of [`SubsetSumPacking.lean`](../../Core/InformationTheory/SubsetSumPacking.lean), paying the fixed factor `EvenSums.labels s` $= (2 s)^{2 s}$:
  - For even orders $h = 2 s$, `EvenSums.multiplicity` bounds the total `cValue` weight of distinct prefix-balanced tuples per sequence of suffix differences by `labels s`, and combining `sum_qKernel_le` with `CQ_bad` at $d = 2$ yields `CQ_even_upper` ($\mathrm{CQ} \le 2 \, \mathrm{labels}(s) \, I_q(m)^b + (8 s^2 M)^s$).
  - For odd orders $h = 2 s - 1$, `separates_odd_shared` reduces `Separates (2 * s - 1) f` to `OddSums.Shared s` on the expanded incidence columns, and summing `OddSums.packing_for_item` over the $M$ possible values of one designated shared slot yields `CQ_odd_upper` ($\mathrm{CQ} \le 2 \, \mathrm{labels}(s) \, M \, I_q(m)^b + (8 s^2 M)^s$), replacing $M^{2 s}$ by $M^{2 s - 1}$ after dividing by $M$. Strict monotonicity (`inverseChance_strictMono`) and strict submultiplicativity (`inverseChance_add_lt_mul`) ensure non-degeneracy of the optimal prefix-suffix split `comp_vandermonde_split` for all $q \ge 2$, $s \ge 2$, and $m \ge 1$.

- **Elementary inductive Local-CLT (`Recurrence.lean`, `LocalCLT.lean`, `Asymptotic.lean`).**
  Projecting the first symbol multiplicity (`ties_card_eq_dp`) expresses both the reciprocal inverse chance $I_{q+1}(k)^{-1} = T_{q+1}(k) / (q + 1)^{2 k}$ (`inv_inverseChance_succ`) and the unnormalized multinomial entropy (`totalEntropy_succ`) as one-dimensional binomial sums at bias $p = 1 / (q + 1)$. Two-sided Robbins-Stirling bounds, 1D Hoeffding/Chernoff concentration outside the integer window `windowRadius k` $= (\lfloor\sqrt{k}\rfloor + 1)\lfloor k^{1/8}\rfloor \asymp k^{5/8}$ (`binomProb_tail_le`), and a direct Riemann-sum limit for the 1D Gaussian grid (`gaussHalfSum_tendsto`, with zero `MeasureTheory` imports) establish both `log_inverseChance_asymptotic` and `benchmark_asymptotic_lower` by induction on $q$. At $m(s) \asymp s^{3/4}$, $P_q(s + m) - P_q(s) \to 0$ while $2 P_q(m) - P_q(s + m) \to +\infty$, collapsing both the even and odd Vandermonde numerators to $2 P_q(s) + o(1) = (q - 1)\ln(2 \pi h / q) - \ln q + o(1)$.
