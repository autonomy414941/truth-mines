# Legendre Square-Interval Sieves: Unconditional Amplifications, Primorial Phase Transitions, and Level-1/2 Weighted-Sieve Barriers

Pure-kernel Lean 4 formalization studying **Legendre's Conjecture** (1798; Landau's 1912 ICM
Problem #3: for every $n \ge 1$, $(n^2, (n+1)^2)$ contains a prime) together with its almost-prime
relaxations, primorial covering thresholds, and explicit Jurkat--Richert weighted linear-sieve
barriers (Dudek--Johnston 2025/2026 `arXiv:2501.18048`; Campbell 2026 `arXiv:2603.10356v2`,
*J. Number Theory*; Sorenson--Webster 2025).

## Verified Modules

- `TruthMines/LegendreSquareIntervalSieves/Defs.lean`:
  Formalizes `LegendreConjectureAt`, `LegendreConjecture`, `AlmostPrimeInSquareInterval k n`
  ($\Omega(a) = \text{a.primeFactorsList.length} \le k$), and `PrimorialCoversLength n`
  ($j(P(n)) > 2n$), proving `almostPrimeInSquareInterval_one_iff`,
  `legendreConjectureAt_of_not_primorialCoversLength`, and
  `primorialCoversLength_of_not_legendreConjectureAt`.
- `TruthMines/LegendreSquareIntervalSieves/DivisorScalingCeiling.lean`:
  Formalizes prime-divisor rescaling (`almostPrimeTwo_of_prime_scaling`), pure-kernel `11`-smooth
  Pierpont Lucas primality certificates (`prime_of_checkSmoothPierpontPrime`), a **13-prime,
  $622\times$ range extension** (`almostPrimeTwo_of_campbell_inputs`) of Campbell's Lemma 2.1
  (`arXiv:2603.10356v2`) from $n^2 \le 10^{31}$ to $1 \le n \le 78{,}802{,}782{,}088{,}716{,}054$
  ($n^2 > 6.209 \times 10^{33}$) from the identical Sorenson--Webster and maximal prime-gap inputs
  $(N_0 = 7.05 \cdot 10^{13},\ X_{\max} = 6.8 \cdot 10^{19},\ G = 1724)$, and the sharp discrete and
  continuous single-window scaling ceilings (`divisor_scaling_discrete_ceiling`,
  `divisor_scaling_continuous_ceiling`, `campbell_window_no_continuous_scaling`).
- `TruthMines/LegendreSquareIntervalSieves/SylvesterSchurAmplification.lean`:
  Proves direct pure-kernel verification through $n = 360$ (`legendreConjectureAt_of_le_360`),
  Erdős binomial valuation bounds on $\binom{n^2 + 2n}{2n}$ (`choose_legendre_le_of_prime_dvd_le`),
  the unconditional **Sylvester--Schur--Legendre Theorem** (`exists_prime_dvd_gt_two_mul`: every
  $(n^2, (n+1)^2)$ for $n \ge 1$ contains a multiple of a prime $p > 2n$, forcing cofactor
  $2d \le n + 1$ in `exists_prime_cofactor_le_half`), and **Superlinear Anchor-Phase
  Greatest-Prime-Factor Amplification** (`exists_prime_dvd_gt_mul_of_ge`: for every $K \in \mathbb{N}$
  and $n \ge \max(16, 2^{10 + 2K} + 1)$, $P^+((n^2, (n+1)^2)) > K n$).
- `TruthMines/LegendreSquareIntervalSieves/WeightedSieveBarrier.lean`:
  Proves the **Level-$1/2$ Jurkat--Richert Weighted Linear-Sieve Barriers** at distribution level
  $\theta \le 1/2$ across $0 < k_1 \theta \le 4$:
  `weightedSieveMainTerm_nonpos_le_half` (every non-negative $P_2$-admissible additive weight
  profile $\psi$ that is continuous on $[1/k_1, \theta]$ and subinterval-integrable against
  $F(k_1(\theta - u)) / u$ has asymptotic linear-sieve main term $\le 0$),
  `kuhn_weightedSieveMainTerm_nonpos_le_half` and `kuhn_interior_weightedSieveMainTerm_nonpos_le_half`
  (jump-permitting barriers for subinterval-integrable Kuhn step weights `kuhnWeight uCut c` with
  $1/3 < u_{\mathrm{cut}} \le \theta$, $c > 0$, and unconditionally for every interior cutoff
  $1/3 < u_{\mathrm{cut}} < \theta$ when $F$ is continuous on $(0, \infty)$, excluding the
  non-integrable boundary cutoff $u_{\mathrm{cut}} = \theta$ where $1/(\theta - u)$ diverges),
  strict negativity for Richert's logarithmic weights (`richert_weightedSieveMainTerm_lt_zero`),
  the large-$k_1$ divergence barrier (`weightedSieveMainTerm_lt_zero_of_large_sifting` for
  $k_1 > 2 e^2 / (1 - \theta)$), and the **Square-vs.-Cube Distribution Dichotomy**
  (`richert_cube_level_two_thirds_pos`: strict positivity $(3/2)\log 3 - \log(12288/3125) > 0$ at
  cube level $\theta = 2/3$, $(k_1, k_2) = (6, 5/2)$).
- `TruthMines/LegendreSquareIntervalSieves/PrimorialCoveringCerts.lean`:
  Formalizes CRT prime-assignment interval certificates (`primorialCoversLength_of_verifyCert`) and
  verifies 23 pure-kernel (`decide +kernel`) covering certificates establishing
  `primorialCoversLength_of_sporadic` ($n \in \{43, 44, 47, 48, 49, 61..65\}$) and
  `primorialCoversLength_of_ge_67_le_5806` ($67 \le n \le 5{,}806$).
- `TruthMines/LegendreSquareIntervalSieves/PrimorialPoolCerts.lean`:
  Proves the **Master $\{3, 5, 7\}$-Wheel Reserve-Prime Theorem**
  (`primorialCoversLength_of_sevenSmooth_le_reserve`: $16 |\mathcal{S}_7(n)| \le 19 |\mathcal{Q}(n)|
  \implies \text{PrimorialCoversLength } n$ for $n \ge 14$), $2^e q > \sqrt{p}$ Pocklington
  primality soundness, and 18 pure-kernel prime-pool certificates proving
  `primorialCoversLength_of_ge_5807_le_262144` ($5{,}807 \le n \le 262{,}144 = 2^{18}$).
- `TruthMines/LegendreSquareIntervalSieves/PrimorialPhaseTransition.lean`:
  Proves `not_primorialCoversLength_of_le_42` ($1 \le n \le 42$), the pure primorial-sieve deduction
  `legendreConjectureAt_of_primorialSieve_le_42`, the sharp first failure
  `exact_first_primorial_covering` at $n = 43$, the analytic central-binomial asymptotic theorem
  `primorialCoversLength_of_ge_262144` ($n \ge 2^{18}$), and the complete permanent covering
  threshold `primorialCoversLength_of_ge_67` ($\forall n \ge 67,\ \text{PrimorialCoversLength } n$)
  together with `eventually_primorialCoversLength`.
- `TruthMines/LegendreSquareIntervalSieves/Questions.lean`:
  Registers open frontier questions (`LegendreConjectureQuestion`,
  `AlmostPrimeTwoBetweenSquaresQuestion`, `ThreeHalfPowerPrimeDivisorLegendreQuestion`) and settled
  theorems (`PrimorialSieveExactPhaseTransition`,
  `SylvesterSchurSuperlinearLegendreAmplification`,
  `CampbellDivisorScalingExtensionAndCeiling`, `LevelHalfWeightedLinearSieveBarrier`) in `#frontier`.
