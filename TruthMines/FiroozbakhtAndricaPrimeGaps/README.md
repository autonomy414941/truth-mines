# Firoozbakht, Andrica, Oppermann, and Cramér–Granville Prime-Gap Conjectures: Exact Reductions, Chebyshev's `30`-Adic Bound, and Unconditional Incompatibility

Pure-kernel Lean 4 formalization (`zero sorry`, `zero native_decide`, standard axioms only) of the
implication network and asymptotic barriers linking **Firoozbakht's Conjecture** (1982),
**Andrica's Conjecture** (1986), **Oppermann's Conjecture** (1882), **Legendre's Conjecture**,
**Brocard's Conjecture** (1904), and **Cramér's / Granville's Prime-Gap Conjectures**.

## Main Results & Module Overview

- `Defs.lean`: `1`-indexed prime enumeration (`nthPrime`, `nthPrimeZero`) and consecutive prime
  gaps (`primeGap`), formal statements of Firoozbakht's, Andrica's, Oppermann's, Legendre's,
  Brocard's, and Cramér–Granville's conjectures, and exact real-to-integer equivalences:
  - `firoozbakhtConjecture_iff_nat`:
    $p_{n+1}^{1/(n+1)} < p_n^{1/n} \iff p_{n+1}^n < p_n^{n+1}$,
  - `andricaConjecture_iff_nat`:
    $\sqrt{p_{n+1}} - \sqrt{p_n} < 1 \iff (p_{n+1} - p_n - 1)^2 < 4 p_n$.
- `ImplicationHierarchy.lean`: Unconditional implication hierarchy among interval and radical
  prime-gap conjectures:
  - `oppermann_implies_two_primes_between_squares` & `oppermann_implies_legendre`: Oppermann's
    conjecture forces at least two distinct primes inside every $(m^2, (m + 1)^2)$ ($m \ge 1$).
  - `oppermann_implies_brocard`: `OppermannConjecture → BrocardPrimeSquareConjecture` ($\ge 4$
    primes strictly between $p_n^2$ and $p_{n+1}^2$ for all $n \ge 2$).
  - `oppermann_implies_andrica`: `OppermannConjecture → AndricaConjecture` for all $n \ge 1$.
  - `legendre_implies_weak_andrica`: Legendre's conjecture implies
    $p_{n+1} - p_n \le 4 \lfloor\sqrt{p_n}\rfloor + 3$ and $\sqrt{p_{n+1}} - \sqrt{p_n} < 2$.
- `ChebyshevThirtyAdicBound.lean`: Elementary pure-`ℕ` proof of Chebyshev's 1852 `30`-adic
  prime-counting lower bound without Stirling's formula, real integrals, or $\psi(x) - \vartheta(x)$
  error estimates:
  - `chebyshevDenom_dvd_chebyshevNumer` & `chebyshevTerm_le_pow_primeCounting`:
    $C(m) = \frac{(30m)! m!}{(15m)!(10m)!(6m)!} \mid \prod_{p \le 30m} p^{\lfloor\log_p(30m)\rfloor}
    \le (30m)^{\pi(30m)}$ via the exact floor identity
    $x + \lfloor x/30 \rfloor - (\lfloor x/2 \rfloor + \lfloor x/3 \rfloor + \lfloor x/5 \rfloor)
    \in \{0, 1\}$.
  - `chebyshevBase_pow_le_mul_chebyshevTerm` & `chebyshevBase_pow_le_nthPrime_pow`: Degree-$8$
    rational telescoping with $M = 2^{14} \cdot 3^9 \cdot 5^5 = 1{,}007{,}769{,}600{,}000$
    ($\frac{\log M}{30} \approx 0.92129202 > \frac{e^\gamma}{2} \approx 0.890536$), proving
    $M^{\lfloor p_n / 30 \rfloor - 1} \le p_n^{n + 8}$ for every prime $p_n \ge 30$.
- `PrimeTableAndCertifiedPrefix.lean`: Soundness of trial-division primality (`isPrimeBool_eq_true_iff`),
  exact certification of the first $169$ primes up to $p_{169} = 1009$ (`nthPrime_one_sixty_nine`),
  and pure-kernel (`by rfl`) unconditional verification of Firoozbakht's conjecture for $1 \le n \le 168$
  (`firoozbakht_verified_prefix`), Andrica's conjecture for $1 \le n \le 168$
  (`andrica_verified_prefix`), and Oppermann's conjecture for $2 \le m \le 31$
  (`oppermann_verified_prefix`).
- `FiroozbakhtImpliesAndricaAndGranvilleBarrier.lean`:
  - `firoozbakht_implies_andrica`: **Unconditional proof** that `FiroozbakhtConjecture → AndricaConjecture`
    for all $n \ge 1$ (without assuming PNT or RH), bridging $n \le 168$ with Chebyshev's
    `30`-adic bound for $p_n \ge 1009$.
  - `firoozbakht_tail_cramer_bound` & `firoozbakht_implies_cramer`: Unconditional proof that
    `FiroozbakhtConjecture` forces $p_{n+1} - p_n < \frac{1089}{1000} (\log p_n)^2$ for all
    $n \ge 10^6$ and hence `CramerBoundConjecture`.
  - `eulerMascheroniConstant_lt_three_fifths`, `twelve_elevenths_lt_granvilleConstant`, and
    `not_firoozbakht_and_granville`: Certifies $\gamma < \frac{3}{5}$ (via $H_{25} - \log 25$),
    hence $2 e^{-\gamma} > \frac{12}{11} > \frac{1089}{1000} > \frac{25}{23} > \frac{30}{\log M}$,
    proving **unconditionally** that Firoozbakht's Conjecture and Granville's Cramér-model
    Conjecture cannot both hold.
- `Questions.lean`: `#frontier` registration of the open conjectures and settled theorems.

## References

- D. Andrica, *Note on a conjecture in prime number theory*, Studia Univ. Babeș-Bolyai Math.
  **31**(4) (1986), 44–48.
- P. L. Chebyshev, *Mémoire sur les nombres premiers*, J. Math. Pures Appl. (1) **17** (1852),
  366–390.
- F. Firoozbakht, *Problem 8: Prime power roots*, Riverbend Community Math Center (1982).
- A. Granville, *Harald Cramér and the distribution of prime numbers*, Scand. Actuar. J. **1995**(1),
  12–28.
- A. Kourbatov, *Upper bounds for prime gaps related to Firoozbakht's conjecture*, J. Integer Seq.
  **18** (2015), Article 15.11.2 (`arXiv:1506.03042`).
- N. K. Sinha, *On a new property of primes that leads to a generalization of Cramer's conjecture*,
  `arXiv:1010.1399` (2010).
- Z.-W. Sun, *On a sequence involving primes*, Bull. Aust. Math. Soc. **88**(2) (2013), 197–205.
