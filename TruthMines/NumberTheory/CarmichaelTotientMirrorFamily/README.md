# Unconditional Resolution of He's Open Problem 16 on Carmichael's Mirror Totient Family $X_{2^s q}$

## Problem Statement and Literature Context

For $k \ge 1$, let $X_k = \{n \in \mathbb{N} : \varphi(n) = k\}$ denote the totient preimage fiber of
$k$. **Carmichael's Totient Function Conjecture** (R. D. Carmichael, *Bull. Amer. Math. Soc.* 13
(1907), 241–243 and 28 (1922), 109–110; V. L. Klee 1947; K. Ford, *Ann. of Math.* 150 (1999),
283–311; R. K. Guy, *Unsolved Problems in Number Theory*, Problem B39) asserts that $|X_k| \ne 1$
for every $k \ge 1$. Closely related is [Erdős Problem #51](https://www.erdosproblems.com/51), which
asks whether $\min(X_k) / k \to \infty$ along an infinite sequence of totient values $k$.

Following A. G. Shannon, P. J.-S. Shiue, T.-X. He, and C. Saito (*Notes on Number Theory and
Discrete Mathematics* 31(3) (2025), 504–534), Tian-Xiao He (*"The Family $X_{q p^s}$ for Distinct
Primes $q, p$ in Connection with Carmichael's Totient Conjecture"*,
[arXiv:2610.34808](https://arxiv.org/abs/2610.34808), October 2026) analyzed the two-prime-power
family $X_{q p^s}$ across all distinct primes $q \ne p$ and exponents $s \ge 1$:
- When $q, p$ are both odd primes, $X_{q p^s} = \varnothing$.
- When $q = 2$ and $p$ is an odd prime, He completely determined $X_{2 p^s}$ for all $s \ge 1$
  (showing $|X_{2 p^s}| \in \{0, 2\}$ for $p \ge 5$ and $|X_{2 \cdot 3^s}| \in \{2, 4\}$).
- For the **mirror family** $p = 2$ ($X_{2^s q}$ for an odd prime $q$), He solved $s = 1$ and
  $s = 2$ ($q \ge 7$, leaving $q = 3, 5$ as finite computations in Table 1 without a structural
  formula), observed in Table 2 that the $s = 2$ dichotomy $q \equiv 1 \pmod 6$ breaks down at
  $s = 3, 4$, and posed **Open Problem 16** (§5.4 & Table 3) for $s \ge 3$:
  - **Open Problem 16**: Give a complete characterization of $X_{2^s q}$ for all odd primes $q$ and
    all $s \ge 3$.
  - **Open Problem 16(a)**: Is there a congruence condition on $q$ (generalizing $q \equiv 1 \pmod 6$
    at $s = 2$) under which $|X_{2^s q}| \in \{0, 2\}$ for all $s$?
  - **Open Problem 16(b)**: Give a direct verification that $|X_{2^s q}| \ne 1$ for every odd prime
    $q$ and every $s \ge 1$.

## Transparent Prior-Art Separation

- **Klee's divisibility criterion for singleton totient fibers**: V. L. Klee (*Bull. Amer. Math.
  Soc.* 53(12) (1947), 1183–1186; extended by Masai–Valette 1982, Schlafly–Wagon 1994, and Ford
  1999) proved that any $k$ with $|X_k| = 1$ must satisfy $2^2 \cdot 3 \cdot 7 \cdot 43 \mid k$.
  Because $2^s q$ and $q p^s$ have at most one odd prime factor, Klee's theorem already implies
  $|X_{2^s q}| \ne 1$ (Open Problem 16(b)) and $|X_{q p^s}| \ne 1$. We include self-contained
  elementary proofs (`mirror_family_card_ne_one`, `distinct_primes_totient_fiber_card_ne_one`)
  directly from our dyadic-tower formula to complete He's framework, and do **not** register
  $|X_{2^s q}| \ne 1$ as a standalone `@[open_question]` novelty.
- **Mendelsohn's $2^{64} - 1$ nontotient covering and Vassilev-Missana's emptiness criteria**:
  N. S. Mendelsohn (*Math. Mag.* 49(1) (1976), 37–39) used the seven prime divisors
  $\{3, 5, 17, 257, 641, 65537, 6700417\}$ of $2^{64} - 1$ together with Dirichlet's theorem to show
  that infinitely many primes $q$ satisfy $X_{2^s q} = \varnothing$ for all $s \ge 1$, and M. V.
  Vassilev-Missana (*NNTDM* 2(3) (1996), 45–46; 2(4) (1996), 41–48) gave criteria for when
  $X_{2^l q} = \varnothing$. Neither work determined the exact cardinality $|X_{2^s q}|$ when
  nonempty, nor whether a prime $q$ can satisfy $|X_{2^s q}| \in \{0, 2\}$ for all $s \ge 1$ while
  attaining $|X_{2^s q}| = 2$ at one or more exponents, nor the post-horizon non-monotonicity of
  $s \mapsto |X_{2^s q}|$.
- **Novel contributions registered in `Statement.lean`**:
  1. Complete closed-form cardinality master formula for $|X_{2^s q}|$ across **all** $s \ge 1$ and
     **all** odd primes $q$, including all Fermat primes $q = F_j$ (resolving He's Open Problem 16).
  2. Unconditional **One-Step Escape Theorem** ($X_{2^s q} \ne \varnothing \implies \forall s' > s,\ |X_{2^{s'} q}| \ge 3$)
     and **Complete Dichotomy Collapse**
     $(\forall s \ge 1,\ |X_{2^s q}| \in \{0, 2\}) \iff (\forall s \ge 1,\ X_{2^s q} = \varnothing)$,
     combined with the explicit coprime congruence $q \equiv 15511380746462593381 \pmod{2^{64} - 1}$
     to settle He's Open Problem 16(a) completely.
  3. Pre-horizon linear growth ($d + 2 \le |X_{2^{a+d} q}|$ for $d < 32$), permanent post-horizon
     floor ($32 \le |X_{2^s q}|$ for all $s \ge a + 32$), and **strict non-monotonicity** of
     $s \mapsto |X_{2^s q}|$ at He's Table-2 prime $q = 31$
     ($|X_{2^{39} \cdot 31}| = 33 > 32 = |X_{2^{40} \cdot 31}|$) induced by Euler's factorization
     $F_5 = 2^{32} + 1 = 641 \times 6700417$.

## Summary of Machine-Checked Modules

1. **`Proof/MirrorFamilyMasterFormula.lean` (`1,316` lines)**:
   - Universal quadratic preimage bound $n \le 2 \varphi(n)^2$ (`le_two_mul_totient_sq`) and
     computable `Finset` fibers `totientFiberFinset k` and `oddTotientFiberFinset k`.
   - Exact dyadic-tower decomposition (`mirror_family_dyadic_card_eq`):
     $$|X_{2^s q}| = 2 |O_{2^s q}| + \sum_{t=1}^{s-1} |O_{2^t q}|.$$
   - Fermat-binary odd totient uniqueness (`odd_totient_eq_two_pow_iff`), Euler's $d = 32$ phase
     transition $O_{2^{32}} = \varnothing$ (`oddTotient_two_pow_32_empty`), and the exact
     closed-form master formulas (`odd_mirror_fiber_card_eq`, `mirror_family_master_card_eq`):
     $$|O_{2^t q}| = \bigl|\{a \in [1, t] : \text{Prime}(2^a q + 1) \land \text{fermatBitValid}(t - a)\}\bigr| + \mathbf{1}_{\text{fermatSquareActive}(t, q)}.$$

2. **`Proof/DichotomyCollapseAndSierpinskiResolution.lean` (`897` lines)**:
   - Certified Fermat horizon $d < 32$ (`fermatBitValid_of_lt_32`), One-Step Escape
     (`mirror_family_next_step_card_ge_3`), and Complete Dichotomy Collapse
     (`mirror_family_zero_or_two_iff_always_empty`).
   - Explicit coprime congruence $q \equiv 15511380746462593381 \pmod{2^{64} - 1}$ and infinitude of
     odd primes satisfying $|X_{2^s q}| \in \{0, 2\}$ (`mirror_family_empty_of_sierpinski_modEq`,
     `infinite_primes_mirror_family_always_empty`, `infinite_primes_mirror_family_zero_or_two`).
   - Direct elementary proof of $|X_{2^s q}| \ne 1$ and $|X_{q p^s}| \ne 1$ across all distinct
     primes $q \ne p$ and $s \ge 1$ (`mirror_family_card_ne_one`,
     `distinct_primes_totient_fiber_card_ne_one`).
   - Pre-horizon linear growth (`mirror_family_linear_growth_below_fermat_horizon`), permanent
     post-horizon floor (`mirror_family_permanent_floor_above_fermat_horizon`), exact trajectory of
     He's Table-2 prime $q = 31$ across $1 \le s \le 40$ (`q31_mirror_exact_trajectory`), and
     Euler-horizon strict non-monotonicity (`mirror_family_euler_horizon_non_monotone`).

3. **`Statement.lean` and `Theorem.lean`**:
   - `Statement.lean` declares the transparent problem definitions and the three closed `Claim.*`
     propositions (`Claim.carmichaelMirrorFamilyMasterFormula`,
     `Claim.carmichaelMirrorDichotomyCollapseResolution`,
     `Claim.carmichaelMirrorEulerHorizonNonMonotonicity`), proved in 1-to-1 bijection in
     `Theorem.lean`.
   - The unproved definitions `CarmichaelTotientConjecture` and
     `ErdosMinimalTotientPreimageRatioUnbounded` from the retired `@[open_question]` /
     `TruthMines.Frontier` workflow were omitted from `Statement.lean` and remain recorded in prose.

## Verification and Landmark Record

- Landmark record: [`landmarks/carmichael-totient-mirror-family.json`](../../../landmarks/carmichael-totient-mirror-family.json)
- Build gateway: `lake build TruthMines.NumberTheory.CarmichaelTotientMirrorFamily.Theorem`
- Verify Lean modules:
  `python3 tools/verify_lean.py --compiled --require-compiled TruthMines/NumberTheory/CarmichaelTotientMirrorFamily/Statement.lean TruthMines/NumberTheory/CarmichaelTotientMirrorFamily/Theorem.lean TruthMines/NumberTheory/CarmichaelTotientMirrorFamily/Proof/MirrorFamilyMasterFormula.lean TruthMines/NumberTheory/CarmichaelTotientMirrorFamily/Proof/DichotomyCollapseAndSierpinskiResolution.lean`
- Concept audit: `python3 tools/check_concepts.py`
