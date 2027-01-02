# Tribonacci Fractional-Part Ratio Sums: Upper `3 / 5`-Range Limit and `(0, 2 n / 5]` Reduction

Pure-kernel Lean 4 formalization (`TruthMines.NumberTheory.TribonacciFractionalParts`, 4 modules) establishing
an unconditional partial result on the upper three-fifths range $(2n/5, n]$ and an equivalent
reduction to the lower two-fifths range $(0, 2n/5]$ for the §7 open problem of Benoît Cloitre
(*Fibonacci, Dirichlet, and Gauss in a single sum*, `arXiv:2607.20960v1`, §7, p. 11) on the
Tribonacci fractional-part sum $\mathcal{T}(n) = \sum_{k=1}^n \{T_n / T_k\}$.

## Main Results

1. **Two-Sided Companion-Matrix Step Identity and Unified Spectral Remainder Law (`Proof/CompanionMatrixAndStepIdentity.lean`, `Proof/FractionalPartAsymptotics.lean`)**:
   - Formalizes the two-sided Tribonacci sequence `tribonacciInt : ℤ → ℤ` ($T_1 = 1, T_2 = 1, T_3 = 2$,
     $T_{z+3} = T_{z+2} + T_{z+1} + T_z$), the `3 × 3` companion-matrix step-$d$ identity
     $T(k + d) = P_d T(k) - S_d T(k - d) + T(k - 2d)$ (`tribonacci_two_sided_step_identity`; prior
     art: N. Irmak & M. Alp; K. Adegoke, *Weighted Tribonacci sums*, 2018, Eq. (1.6)), and the
     modulo-$T_k$ reduction `tribonacci_mod_divisor_reduction`.
   - Constructs the dominant Tribonacci root $\tau \in (9/5, 37/20)$ ($\tau^3 = \tau^2 + \tau + 1$),
     $s = \sqrt{\tau} \in (4/3, 7/5)$, and the unit-circle eigenfactor $\zeta \in \mathbb{C}$
     ($|\zeta| = 1$), proving exact all-index Binet formulas for `tribonacciTrace d`,
     `tribonacciSymTrace d`, and `tribonacciInt z` ($\forall z \in \mathbb{Z}$) together with the
     3-term modulo-$T_k$ remainder formula (`tribonacciModRem_spectral_eq`):
     $$R(n, k) = -2 c_1 s^{3k - n} \operatorname{Re}(\zeta^{n - k}) - 2 s^{2n - 3k} \operatorname{Re}(c_2 \zeta^k) - 2 s^{-n} \operatorname{Re}(c_2 \zeta^{2k - n}).$$

2. **Eigenangle Irrationality and Antipodal Sign Density (`Proof/FractionalPartAsymptotics.lean`)**:
   - Proves $(\zeta^k).\mathrm{im} \ne 0$ for all $k \ge 1$ (`tribonacciUnit_pow_im_ne_zero`) via
     simultaneous integer eliminants on $(P_k, S_k)$.
   - Proves via an elementary antipodal-cancellation argument (`tribonacciUnit_re_pos_density`)
     that $\#\{1 \le j \le M : \operatorname{Re}(w \cdot \zeta^j) > 0\} / M \to 1 / 2$ for every
     $w \in \mathbb{C} \setminus \{0\}$, and in particular $\#\{1 \le d \le M : S_d > 0\} / M \to 1 / 2$
     (`tribonacciSymTrace_pos_density`).

3. **Unconditional Upper `(2 n / 5, n]` Limit and Equivalent `(0, 2 n / 5]` Reduction (`Proof/FractionalPartAsymptotics.lean`, `Statement.lean` / `Theorem.lean`)**:
   - Upper-half limit: $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor n / 2 \rfloor + 1}^n \{T_n / T_k\} = \frac{1}{4}$ (`tribonacciFractSum_upperHalf_tendsto`).
   - Intermediate slice limit: $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor 2n / 5 \rfloor + 1}^{\lfloor n / 2 \rfloor} \{T_n / T_k\} = \frac{1}{20}$ (`tribonacciFractSum_midSlice_tendsto`).
   - Combined upper three-fifths limit: $\lim_{n \to \infty} \frac{1}{n} \sum_{k = \lfloor 2n / 5 \rfloor + 1}^n \{T_n / T_k\} = \frac{3}{10}$ (`tribonacciFractSum_above_2_div_5_tendsto`).
   - Unconditional full-sum window: $(\frac{3}{10} - \varepsilon) n \le \mathcal{T}(n) \le (\frac{7}{10} + \varepsilon) n$ eventually for every $\varepsilon > 0$ (`tribonacciFractSum_asymptotic_window`).
   - Equivalent range reduction (`tribonacciFractSum_lower_2_div_5_reduction`, `cloitreTribonacci_lower_2_div_5_iff`):
     $$\mathcal{T}(n) = \frac{1}{2} n + o(n) \iff \lim_{n \to \infty} \frac{1}{n} \sum_{k = 1}^{\lfloor 2n / 5 \rfloor} \left\{\frac{T_n}{T_k}\right\} = \frac{1}{5}.$$
   - Pointwise $L^1$ non-approximability (`tribonacciFractSum_pointwise_L1_lower_bound`):
     $\sum_{k = 1}^n |\{T_n / T_k\} - \omega_n(\lfloor n / k \rfloor)| \ge (\frac{3}{10} - \varepsilon) n$
     eventually for every sequence $\omega_n : \mathbb{N} \to \mathbb{R}$, quantifying bimodal
     near-$\{0, 1\}$ oscillation inside the $\lfloor n / k \rfloor \in \{1, 2\}$ blocks (a pointwise
     $L^1$ property that does not rule out signed sum decompositions with within-block cancellation).

## Primary References

- Benoît Cloitre, *Fibonacci, Dirichlet, and Gauss in a single sum*, `arXiv:2607.20960v1` (July 2026), https://arxiv.org/abs/2607.20960.
- Kunle Adegoke, *Weighted Tribonacci sums* (2018), Eq. (1.6) (attributed to N. Irmak and M. Alp).

## Verification and Landmark Record

- Landmark record: [`landmarks/tribonacci-fractional-parts.json`](../../../landmarks/tribonacci-fractional-parts.json)
- Build gateway: `lake build TruthMines.NumberTheory.TribonacciFractionalParts.Theorem`
- Verify Lean modules:
  `python3 tools/verify_lean.py --compiled --require-compiled TruthMines/NumberTheory/TribonacciFractionalParts/Statement.lean TruthMines/NumberTheory/TribonacciFractionalParts/Theorem.lean TruthMines/NumberTheory/TribonacciFractionalParts/Proof/CompanionMatrixAndStepIdentity.lean TruthMines/NumberTheory/TribonacciFractionalParts/Proof/FractionalPartAsymptotics.lean`
- Concept audit: `python3 tools/check_concepts.py`
