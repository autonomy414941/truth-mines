# All-order Vandermonde bounds and fixed-alphabet separation from entropy for the compositional channel

In each test of a $q$-ary compositional multiple-access channel (B–MAC), every item carries one of $q$ labels and the channel outputs the multiplicity histogram of the $h$ active items. A code of $M$ items and $n$ tests is $h$-separable (`Composition.Separates h f`) when distinct $h$-subsets of items produce distinct $n$-tuples of histograms. Let $R(h, q)$ denote the limsup of $(\ln M) / n$ as $n \to \infty$ (all logarithms in nats).

[D'yachkov, Polyanskii, Shchukin and Vorobyev, Sections II.D and III.F–G](https://arxiv.org/pdf/1701.06085#page=5) (*IEEE Transactions on Information Theory* 65(6), 3738–3750, 2019) establish the multinomial Shannon-entropy upper bound (`Composition.benchmark q h`)

$$
C(h, q) = \frac{1}{h} H\bigl(\mathrm{Multinomial}(h; 1/q, \dots, 1/q)\bigr)
= \frac{(q - 1) \ln(2 \pi h / q) - \ln q + (q - 1) + o(1)}{2 h}
$$

and pose the problem of improving $C(h, q)$ at **fixed alphabet size $q$ and large order $h$** (their general graph bound improves on $C(h, q)$ only in the opposite regime of large $q$ and fixed $h$). Earlier work in [`TruthMines/Composition`](../Composition/README.md) formalized a discrete-Gaussian suffix bound for even orders $h = 2 s$ and proved a uniform gap along the diagonal $h = 2 q$ ($q \ge 10000$), leaving the fixed-$q$, large-$h$ Local-CLT comparison and small-alphabet bounds outside the formal proof.

## Main results

Let $T_q(k)$ be the number of pairs of $q$-ary words of length $k$ with identical histograms (`(Composition.ties q k).card`), and write

$$
I_q(k) = \frac{q^{2 k}}{T_q(k)} = \mathrm{Composition.inverseChance}\ q\ k, \qquad P_q(k) = \ln I_q(k).
$$

1. **Fixed-$q$, all-order separation below `Composition.benchmark q h` ([Asymptotic.lean](Asymptotic.lean), [LocalCLT.lean](LocalCLT.lean)).**
   Setting the Vandermonde suffix band to $m(s) = (\lfloor\sqrt{s}\rfloor + 1)(\lfloor s^{1/4}\rfloor + 1) \asymp s^{3/4}$ defines a unified all-order upper bound `compVandermondeRate q h` covering every $q \ge 2$ and every $h \ge 3$ (both even and odd). Theorem `compVandermondeRate_asymptotic` proves that for every fixed $q \ge 2$, as $h \to \infty$,

   $$
   2 h \cdot \mathrm{compVandermondeRate}\ q\ h - \bigl((q - 1)\ln(2 \pi h / q) - \ln q\bigr) \longrightarrow 0,
   $$

   while `benchmark_asymptotic_lower` proves the matching asymptotic lower bound on `Composition.benchmark q h`. Combining the two, `compVandermondeRate_beats_benchmark` and `separates_rate_below_benchmark` prove that for every fixed $q \ge 2$ and $\varepsilon > 0$, for all sufficiently large $h$ (even or odd),

   $$
   R(h, q) \le \mathrm{compVandermondeRate}\ q\ h \le C(h, q) - \frac{(q - 1) - \varepsilon}{2 h}.
   $$

   This resolves D'yachkov, Polyanskii, Vorobyev and Shchukin's fixed-$q$, large-$h$ entropy-bound question for every $q \ge 2$ across both parities of $h$, eliminating the entire $+(q - 1) / (2 h)$ second-order constant of $C(h, q)$ and doubling the $(q - 1) / (4 h)$ gain of the even-order discrete-Gaussian suffix. The leading factor-of-two gap in the $\frac{q - 1}{2 h} \ln h$ main term at fixed $q$ remains open.

2. **Closed-form even and odd multi-band Vandermonde bounds ([Rates.lean](Rates.lean), [Kernel.lean](Kernel.lean), [Moments.lean](Moments.lean)).**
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

3. **Certified small-alphabet rate bounds ([SmallAlphabets.lean](SmallAlphabets.lean)).**
   Using the exact polynomial recurrence `ties_card_eq_dp` and fixed-point rational logarithm certificates from [`TruthMines/Sandglass/Log.lean`](../Sandglass/Log.lean), we certify strict finite-order rate bounds improving every entry in the benchmark table of [`TruthMines/Composition/README.md`](../Composition/README.md) alongside concrete odd-order ternary bounds:

   | $q$ | $h$ | Band $m$ | Entropy $C(h, q)$ | Gaussian bound (`Composition`) | Vandermonde bound | Theorem |
   | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
   | 3 | 3 | 1 | 0.721883 | — | **0.633801** | `ternary_three_rate` |
   | 3 | 4 | 1 | 0.620281 | 0.508442 | **0.507715** | `ternary_four_rate` |
   | 3 | 5 | 1 | 0.531841 | — | **0.456699** | `ternary_five_rate` |
   | 3 | 10 | 2 | 0.346675 | 0.294146 | **0.281005** | `ternary_ten_rate` |
   | 3 | 40 | 3 | 0.121858 | 0.108236 | **0.100659** | `ternary_forty_rate` |
   | 4 | 8 | 2 | 0.561682 | 0.470467 | **0.458605** | `quaternary_eight_rate` |
   | 8 | 16 | 3 | 0.686084 | 0.580745 | **0.559333** | `octal_sixteen_rate` |
   | 16 | 32 | 6 | 0.758600 | 0.646505 | **0.620965** | `hex_thirtytwo_rate` |

## Proof overview

- **Multi-alphabet Vandermonde kernel (`Kernel.lean`, `Moments.lean`).**
  For a shifted signed histogram difference $z \in \mathbb{N}^q$ ($z_c = s + d_c$), `qMatches q s m z` counts auxiliary $2 m$-tuples whose signed multiplicity shift cancels $d$, defining the normalized kernel

  $$
  \mathrm{qKernel}\ q\ s\ m\ z = \frac{|\mathrm{qMatches}\ q\ s\ m\ z|}{T_q(m)}.
  $$

  On the discrete grid `QGrid q (s + m)` of $(2(s + m) + 1)$-th roots of unity, `qKernel` has nonnegative Fourier weights `qProb q s m` (`qProb_nonneg`, `qKernel_fourier`), satisfies $\mathrm{qKernel}(q, s, m, (s, \dots, s)) = 1$, sums to at most $I_q(m)$ over distinct histogram differences (`sum_qKernel_le`), and has exact $(2 s)$-th uniform translation moment $q^{2 s} I_q(m) / I_q(s + m)$ (`q_vandermonde_moment`). Coupling $a$ prefix tests with $b$ `qKernel`-weighted suffix tests gives the joint Fourier moment `CQ q s m f g` (`CQ_fourier`), a translation-averaging lower bound $M^{2 s} I_q(s)^{-a} (I_q(s + m) / I_q(m))^{-b}$, and constant-factor repeated-slot absorption (`CQ_bad`).

- **Even and odd packing (`Rates.lean`).**
  For even orders $h = 2 s$, distinct balanced $2 s$-tuples map injectively by their suffix histograms (`EvenSums.distinct_packing`), while for odd orders $h = 2 s - 1$, `separates_odd_shared` and `OddSums.shared_packing` inject balanced $2 s$-tuples sharing a single anchor coordinate and avoiding further collisions into `Fin M × SuffixHistograms`, replacing $(M^s)^2$ by $M \cdot (M^{s - 1})^2 = M^{2 s - 1}$. Strict monotonicity (`inverseChance_strictMono`) and strict submultiplicativity (`inverseChance_add_lt_mul`) ensure non-degeneracy of the optimal prefix-suffix split for all $q \ge 2$, $s \ge 2$, and $m \ge 1$.

- **Elementary inductive Local-CLT (`LocalCLT.lean`, `Asymptotic.lean`).**
  Projecting the first symbol multiplicity reduces both $T_{q+1}(k)^{-1} q^{2k}$ (`inv_inverseChance_succ`) and the unnormalized multinomial entropy (`totalEntropy_succ`) to 1D binomial expectations at bias $p = 1 / (q + 1)$. Two-sided Robbins-Stirling bounds, 1D Chernoff/Hoeffding window concentration at radius $\asymp \sqrt{k} (\ln k + 1)$, and a direct Riemann-sum limit for the 1D Gaussian grid (`gaussHalfSum_tendsto`, with zero `MeasureTheory` imports) establish both `log_inverseChance_asymptotic` and `benchmark_asymptotic_lower` by induction on $q$. At $m(s) \asymp s^{3/4}$, $P_q(s + m) - P_q(s) \to 0$ while $2 P_q(m) - P_q(s + m) \to +\infty$, collapsing both the even and odd Vandermonde numerators to $2 P_q(s) + o(1) = (q - 1)\ln(2 \pi h / q) - \ln q + o(1)$.
