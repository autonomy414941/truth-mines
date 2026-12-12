# Tribonacci Ratio-Sum Asymptotics, Quotient-Profile Obstruction, and Circle/Divisor Lattice Bridges

Pure-kernel Lean 4 formalization (`TruthMines.GaussCircleAndDirichletDivisor`, 6 modules) directly
advancing the §7 open problem of Benoît Cloitre (*Fibonacci, Dirichlet, and Gauss in a single sum*,
`arXiv:2607.20960v1`, §7, p. 11) on Tribonacci fractional-part ratio sums
$\mathcal{T}(n) = \sum_{k=1}^n \{T_n / T_k\}$, alongside a fixed-schedule arbitrary-depth ceiling
for Xiyu Hu's Step-6 cubic-cone recursion (`arXiv:2612.02554v1`), canonical Gauss circle and
Dirichlet divisor remainder infrastructure, and Xiangyu Wang's small-cap exponent-pair coordinate
dominance calculations (`arXiv:2611.41762v1`).

## Main Contributions

1. **Unconditional `3 / 5`-Range Settlement, Non-Weakening `(0, 2 n / 5]` Reduction, and Linear $\Omega(n)$ Quotient-Profile Obstruction for Cloitre's §7 Tribonacci Problem (`TribonacciFractionalPartAsymptotics.lean`, `Questions.lean`)**:
   - In §7 of `arXiv:2607.20960v1` (p. 11), B. Cloitre defines $T_1 = 1, T_2 = 1, T_3 = 2, T_{j+3} = T_{j+2} + T_{j+1} + T_j$ and $\mathcal{T}(n) = \sum_{k=1}^n \{T_n / T_k\}$, asking whether $\mathcal{T}(n) = n / 2 + o(n)$ and whether any analogue of his order-2 periodic quotient profiles $\omega(\lfloor n / k \rfloor)$ governs the remainder.
   - **All-Index Spectral Representation & Unified Remainder Formula**: Constructs $\tau \in (9/5, 37/20)$ ($\tau^3 = \tau^2 + \tau + 1$), $s = \sqrt{\tau} \in (4/3, 7/5)$, and the unit-circle eigenfactor $\zeta \in \mathbb{C}$ ($|\zeta| = 1$), proving exact spectral formulas for `tribonacciTrace d`, `tribonacciSymTrace d`, and `tribonacciInt z` ($\forall z \in \mathbb{Z}$) together with the unified 3-term modulo-$T_k$ remainder decomposition (`tribonacciModRem_spectral_eq`):
     $$R(n, k) = -2 c_1 s^{3k - n} \operatorname{Re}(\zeta^{n - k}) - 2 s^{2n - 3k} \operatorname{Re}(c_2 \zeta^k) - 2 s^{-n} \operatorname{Re}(c_2 \zeta^{2k - n}).$$
   - **Irrationality & Zero-Measure-Theory Antipodal Sign Equidistribution**: Proves $(\zeta^k).\mathrm{im} \ne 0$ for all $k \ge 1$ (`tribonacciUnit_pow_im_ne_zero`) via simultaneous integer eliminants on $(P_k, S_k)$, and establishes unconditionally (`tribonacciUnit_re_pos_density`, `tribonacciSymTrace_pos_density`) that $\#\{1 \le j \le M : \operatorname{Re}(w \cdot \zeta^j) > 0\} / M \to 1 / 2$ for every $w \in \mathbb{C} \setminus \{0\}$ (in particular $\#\{1 \le d \le M : S_d > 0\} / M \to 1 / 2$).
   - **Exact Main-Term Settlement Above the `2 / 5` Phase Transition & Non-Weakening Reduction**:
     - Upper-half limit: $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor n / 2 \rfloor + 1}^n \{T_n / T_k\} = \frac{1}{4}$ (`tribonacciFractSum_upperHalf_tendsto`);
     - Intermediate phase-transition slice: $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor 2n / 5 \rfloor + 1}^{\lfloor n / 2 \rfloor} \{T_n / T_k\} = \frac{1}{20}$ (`tribonacciFractSum_midSlice_tendsto`);
     - Combined three-fifths settlement: $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor 2n / 5 \rfloor + 1}^n \{T_n / T_k\} = \frac{3}{10}$ (`tribonacciFractSum_above_2_div_5_tendsto`);
     - Unconditional asymptotic bounds on the full sum: $(\frac{3}{10} - \varepsilon) n \le \mathcal{T}(n) \le (\frac{7}{10} + \varepsilon) n$ eventually for every $\varepsilon > 0$ (`tribonacciFractSum_asymptotic_window`);
     - Exact non-weakening reduction (`tribonacciFractSum_lower_2_div_5_reduction`, `cloitreTribonacci_lower_2_div_5_iff`):
       $$\mathcal{T}(n) = \frac{1}{2} n + o(n) \iff \lim_{n \to \infty} \frac{1}{n} \sum_{k = 1}^{\lfloor 2n / 5 \rfloor} \left\{\frac{T_n}{T_k}\right\} = \frac{1}{5}.$$
   - **Linear $\Omega(n)$ Obstruction to Cloitre's Quotient-Profile Method (`tribonacciFractSum_quotient_profile_obstruction`)**:
     For **every** sequence of profiles $\omega_n : \mathbb{N} \to \mathbb{R}$ (even $n$-dependent) and every $\varepsilon > 0$,
     $$\sum_{k = 1}^n \left|\left\{\frac{T_n}{T_k}\right\} - \omega_n\!\left(\left\lfloor \frac{n}{k} \right\rfloor\right)\right| \ge \left(\frac{3}{10} - \varepsilon\right) n$$
     for all sufficiently large $n$, ruling out any $o(n)$ quotient-profile decomposition $\sum_{k=1}^n \omega(\lfloor n / k \rfloor) + o(n)$ on $\mathcal{T}(n)$.

2. **Arbitrary-Depth Ceiling for Fixed Cubic-Freezing Step-6 Iteration & Branch-8 Active Regime (`CubicConeMultiscaleAndSaddleBarriers.lean`)**:
   - Proves that under the fixed cubic-freezing scale schedule $a_0 = 0,\; a_{j+1} \le \min(1/6 + \frac{2}{3} a_j, 1/3)$ (`IsCubicFreezeSchedule`) of X. Hu (`arXiv:2612.02554v1`, §II.8 Step 6), the parameterized Step-6 recursion (`IsDegreeVanishingRecursion`) satisfies $e_1 \le \frac{6\,\mathrm{deg}^2 + 8\,\mathrm{deg} + 3}{9(\mathrm{deg}+1)^2} < \frac{2}{3}$ for every depth $R \ge 1$ (`all_depth_all_degree_cubic_freeze_rigidity`), giving **$e_1 \le 9/16$ for all $R \ge 1$ at $\mathrm{deg} = 3$** (`cubic_cone_all_depth_saving_le_9_div_16`), attained at $R = 3$ (`cubic_cone_depth_progression_sharp`). *(Scope note: applies strictly to iterating the fixed cubic-freezing Step-6 recursion; Hu's broader §II.10 phase-transformation question modifies the underlying phase/freezing geometry and remains open.)*
   - Proves coupled Farey-slice maximization over $D \ge 0$ along $d = a - D / 15$ vs. fixed-$d$ decrease $E(D, a) = E(0, a) - D / 40$, minimization at $d = a$ over $d \le a$ for $D = 0$ (`huBranch8Exponent_kink_and_D_bounds`), the exact active-regime equivalence $5 / (8 - e) \le 40 / (61 - 3 e) \iff e \le 3 / 5$ (`huSaddle_active_regime_iff`), and the two-line balance evaluation at $e = 9 / 16$ (`global_minimax_saddle_and_branch8_floor`).

3. **Canonical Lattice Remainders, Quotient Summation, and Generalized Recurrence Infrastructure (`LatticeRemaindersAndHyperbola.lean`, `FibonacciLucasParityEquivalence.lean`, `SmallCapExponentPairsAndDominance.lean`)**:
   - Formalizes `gaussCircleCount`, `gaussCircleError`, `dirichletDivisorSum`, `divisorMainTerm` (via `Real.eulerMascheroniConstant`), and `dirichletDivisorError`, Dirichlet's symmetric $\sqrt{N}$-hyperbola identity (`dirichlet_symmetric_hyperbola_identity`), Cloitre's quotient-summation and hyperbola main-term cancellations, circle downward dyadic inversion, and the finite $J$-step divisor upward dyadic inversion inequality (`divisor_upward_dyadic_inversion_bound`).
   - Formalizes Cloitre's generalized Fibonacci and Lucas congruences modulo $F_k^{(c)}$ and $L_k^{(c)}$ (`arXiv:2607.20960v1`, §§1–5, 7) and the two-sided companion-matrix step-$d$ Tribonacci identity (`tribonacci_two_sided_step_identity`, prior art: Irmak & Alp; K. Adegoke, *Weighted Tribonacci sums*, 2018, Eq. (1.6)).
   - Formalizes coordinate-box convexity and `A`/`B` preservation (`IsValidExponentPairCoords`), Wang's two-coordinate rational dominance $(k_d, \ell_d) < (p_{d+1}, q_{d+1})$ for $d \ge 4$ (`arXiv:2611.41762v1`, Corollary 1.2) with $d = 3$ second-coordinate reversal, and single-chord separation for $(89/2395, 4061/4790)$ (`arXiv:2611.41762v1`, Proposition 3.6).

## Primary References

- Benoît Cloitre, *Fibonacci, Dirichlet, and Gauss in a single sum*, `arXiv:2607.20960v1` (July 2026), https://arxiv.org/abs/2607.20960.
- Xiyu Hu, *Power Improvements: Maxima of Sine Sums, the Circle and Divisor Problems, and Point-to-Point Geodesic Counting on Translation Surfaces*, `arXiv:2612.02554v1` (December 2026), https://arxiv.org/abs/2612.02554.
- Xiangyu Wang, *Small cap decoupling, exponential sums and lattice points*, `arXiv:2611.41762v1` (November 2026), https://arxiv.org/abs/2611.41762.
- Xi Cen, Zhipeng Gao, Yujie Zhang, and Zihao Zhang, *New bounds for the circle and divisor problems via decoupling*, `arXiv:2610.21730v1` (October 2026), https://arxiv.org/abs/2610.21730.
- Kunle Adegoke, *Weighted Tribonacci sums* (2018), Eq. (1.6) (attributed to N. Irmak and M. Alp).
