# Piltz Divisor `L`-Series, Lindelöf Reduction, Multilinear Hyperbola Barriers, and Ramanujan–Wilson Second Moments

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) advancing the open Piltz general divisor problem
(`wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x`) and the critical-line growth
theory of the Riemann zeta function (`riemann-hypothesis-grh`).

## Overview of Modules and Main Theorems

### 1. `PiltzDivisorLSeriesAndLaurentContinuation.lean`
- **`piltzDivisor_LSeries_eq_riemannZeta_pow`**: Defines the general `k`-fold Piltz divisor function
  `piltzDivisor k n` (`d_0(n) = δ_{n,1}`, `d_{k+1} = d_k ⍟ 1`), proves `d_1(n) = 1` and
  `d_2(n) = |divisors n|` for `n ≥ 1`, `d_k(n) ≤ n^k`, absolute convergence on `1 < s.re`, and the
  exact Dirichlet-series identity `L(d_k, s) = ζ(s)^k` on `{s : ℂ | 1 < s.re}`.
- **`integral_Ioi_log_pow_mul_neg_cpow`**: Exact Laplace–Mellin pole integrals
  `∫_{t > 1} (log t)^j t^{-s} dt = j! / (s - 1)^{j + 1}` for all `j : ℕ` and `1 < s.re`.
- **`riemannZeta_pow_eq_laurent_add_remainder`**: Any discrete Piltz remainder bound
  `|∑_{n=1}^N d_k(n) - N P(log N)| ≤ C N^β` (`0 < β < 1`) analytically continues
  `ζ(s)^k - piltzLaurentPrincipalPart P s` onto `{s : ℂ | β < s.re ∧ s ≠ 1}` via the Bochner–Abel
  remainder integral `s * piltzRemainderIntegral k P s`, with uniform bound
  `‖piltzRemainderIntegral k P s‖ ≤ M / (s.re - β)`.
- **`piltz_leading_coeff_eq_inv_factorial`**: Unconditional leading-coefficient uniqueness: any
  polynomial `P` of degree `≤ k - 1` (`k ≥ 1`) achieving `|Δ_{k, P}(N)| = O(N^β)` (`0 < β < 1`)
  must satisfy `P.coeff (k - 1) = 1 / (k - 1)!`.
- **`piltz_subhalf_implies_zeta_critical_power_bound` & `piltz_conjecture_implies_lindelofHypothesis`**:
  Unconditional Hardy–Littlewood–Titchmarsh reduction proving that sub-half Piltz bounds (`β < 1/2`)
  at order `k` enforce `‖ζ(1/2 + i t)‖ ≤ B^{1/k} |t|^{1/k}` (`|t| ≥ 1`), and consequently
  `PiltzDivisorConjecture → LindelofHypothesis`.

### 2. `MultilinearHyperbolaAndPhaseBlindBarriers.lean`
- **`piltzDivisor_nat_sum_succ_eq_sum_sum`, `piltzDivisor_nat_sum_succ_eq_sum_mul_div`,
  `piltzSummatory_succ_eq_sum_div`**: Exact discrete hyperbola summatory recursions
  `D_{k+1}(N) = ∑_{b=1}^N D_k(⌊N / b⌋) = ∑_{a=1}^N d_k(a) ⌊N / a⌋`.
- **`piltzSummatory_le_mul_one_add_log_pow` & `piltzSummatory_ge_mul_log_pow`**: All-order
  two-sided logarithmic envelopes `c_k N (log N)^{k - 1} ≤ D_k(N) ≤ N (1 + log N)^{k - 1}` for
  every `k ≥ 1` and `N ≥ 1`, with explicit recursive constant `c_k = piltzLowerConst (k - 1) > 0`.
- **`exists_coord_le_of_prod_le`, `am_gm_fin_rpow_eq_iff`, &
  `multilinear_hyperbola_phase_blind_barrier`**: `k`-dimensional Dirichlet hyperbola covering lemma
  and exact `k`-variable AM-GM equality characterization, proving that for every `k ≥ 2`, `N > 0`,
  and positive scale cuts `A : Fin k → ℝ` with `N ≤ ∏ i, A i`,
  `(k / 2) N^{(k - 1)/k} ≤ (1 / 2) ∑_i ∏_{j ≠ i} A_j`
  with equality if and only if `∀ i, A i = N^{1/k}`. This establishes an exact factor-of-2 exponent
  doubling `(k - 1)/k = 2 · (k - 1)/(2k)` relative to Piltz's conjecture and proves `(k - 1)/k ≥ 2/3 > 1/2`
  for all `k ≥ 3`, blocking any phase-blind hyperbola parameter choice from crossing `Re s = 1/2`.

### 3. `SquarefreeTensorAndAllOrderSecondMoments.lean`
- **`piltzDivisor_mul_of_coprime`, `piltzDivisor_prime_pow`, `piltzDivisor_prime`,
  `piltzDivisor_prime_sq`**: Multiplicativity and exact prime-power formula
  `d_k(p^e) = C(e + k - 1, k - 1)` (`k ≥ 1`).
- **`piltzDivisor_mul_eq_of_squarefree` & `piltzDivisor_prime_sq_deficit`**: Exact squarefree
  tensor collapse `d_k(n) d_l(n) = d_{k l}(n)` (`n ≠ 0`, `Squarefree n`) contrasted against the
  strict prime-square deficit `d_{k^2}(p^2) - d_k(p^2)^2 = (k (k - 1) / 2)^2 > 0` (`k ≥ 2`).
- **`nwc_marginals_and_unique`, `antiDiagReduce_spec`, `piltzDivisor_sq_le_sq_order`, &
  `piltzDivisor_sq_order_le_square_conv`**: Purely combinatorial Fréchet–Northwest-Corner transport
  coupling and greedy `2 × 2` anti-diagonal minor elimination proving the two-sided pointwise
  inequalities `d_k(n)^2 ≤ d_{k^2}(n) ≤ ∑_{m^2 a = n} d_{k^4}(m) d_k(a)^2` without Euler products
  or Möbius sieving.
- **`piltz_second_moment_two_sided_ramanujan_wilson` & `piltz_second_moment_exceeds_cauchy_schwarz`**:
  Two-sided all-order Ramanujan–Wilson second-moment bounds
  `c_k N (log N)^{k^2 - 1} ≤ ∑_{n=1}^N d_k(n)^2 ≤ N (1 + log N)^{k^2 - 1}` for all `k ≥ 1`, `N ≥ 1`,
  demonstrating unbounded `(log N)^{(k - 1)^2}` amplification over the Cauchy–Schwarz floor
  `D_k(N)^2 / N` for every `k ≥ 2`.

### 4. `Questions.lean`
Registers the settled propositions and proof witnesses alongside the open `PiltzGeneralDivisorConjecture`
and `RiemannZetaLindelofHypothesis` frontier entries.

## References
- A. Piltz, *Über das Gesetz, nach welchem die mittlere Darstellbarkeit der natürlichen Zahlen als
  Produkte einer gegebenen Anzahl Faktoren mit der Grösse dieser Zahlen wächst* (Berlin, 1881).
- G. H. Hardy and J. E. Littlewood, *The approximate functional equation in the theory of the
  zeta-function, with applications to the divisor-problems of Dirichlet and Piltz*, Proc. London
  Math. Soc. (2) **21** (1923), 39–74.
- B. M. Wilson, *Proofs of some formulae enunciated by Ramanujan*, Proc. London Math. Soc. (2)
  **21** (1922), 235–255.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function* (2nd ed., revised by D. R. Heath-Brown,
  Oxford University Press, 1986), §§12.1–12.3 and Theorem 13.3.
