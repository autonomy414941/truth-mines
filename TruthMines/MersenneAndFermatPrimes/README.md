# Divisor Laws, Squarefreeness Barriers, and Frontier Classifications for Mersenne and Fermat Primes

This package develops a pure-kernel Lean 4 formalization of the structural divisor laws, exact primality and squarefreeness characterizations, Wieferich and Sophie Germain barriers, and verified frontier boundaries for **Fermat numbers** $F_n = 2^{2^n} + 1$, **Mersenne numbers** $M_p = 2^p - 1$, **Wagstaff numbers** $W_p = (2^p + 1) / 3$, **double-Mersenne numbers** $M_{M_p} = 2^{2^p - 1} - 1$, and the **Catalan–Mersenne tower** $c_0 = 2,\; c_{k+1} = 2^{c_k} - 1$.

All theorems compile under `-DwarningAsError=true -DautoImplicit=false` with zero `sorry`, zero `native_decide`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical background and prior art

Six classical and contemporary open problems govern prime values and prime-power divisors of $2^p - 1$ and $2^{2^n} + 1$:

1. **Infinitude of Mersenne primes and finiteness of Fermat primes.** Whether infinitely many primes $p$ yield prime $M_p = 2^p - 1$ (Lenstra–Pomerance–Wagstaff heuristic) and whether every Fermat number $F_n = 2^{2^n} + 1$ with $n \ge 5$ is composite (Eisenstein 1844; Hardy–Wright) remain open. Only five Fermat primes $F_0 = 3, F_1 = 5, F_2 = 17, F_3 = 257, F_4 = 65537$ are known; $F_5$ through $F_{11}$ are completely factored, $F_{12}$ and $F_{13}$ have known prime factors, and $F_{14}$ is the smallest Fermat number with no known prime factor (while $F_{20}$ and $F_{24}$ are certified composite by Pépin's test without a known factor).
2. **Jakóbczyk's squarefreeness hypothesis and Klaška's 2026 generalized Fermat tower criteria.** Jakóbczyk (*Ann. Polon. Math.* 1951) asked whether every Fermat number $F_n$ and every prime-index Mersenne number $M_p$ is square-free. Jiří Klaška (*INTEGERS* 26 (2026), #A77, DOI `10.5281/zenodo.20931052`) established the Goldbach GCD trichotomy for generalized Fermat towers $F_n(a, b) = a^{b^n} + 1$, exact base-$a$ Wieferich + multiplicative-order equivalences for $p^2 \mid F_n(a, 2)$, and counterexamples $3^2 \mid 17^{17^n} + 1$ and $17^2 \mid 110^{110^2} + 1$ refuting Ribenboim's informal claim on $a^{a^n} + 1$. For composite-exponent Mersenne numbers $M_m$, Laniewski (`arXiv:2609.00039v1`, Aug 2026) analyzed radical defects on positive-density exponent families divisible by $6, 20, 21$ (density $47 / 210$).
3. **The Bateman–Selfridge–Wagstaff New Mersenne Conjecture (1989).** Bateman, Selfridge, and Wagstaff (*Amer. Math. Monthly* 96 (1989), 125–128; surveyed by Wagstaff, *J. Integer Seq.* 28 (2025), Article 25.7.2) conjectured that for every odd natural number $p \ge 3$ (equivalently, every odd prime $p$), if any two of the following hold, then so does the third:
   - $p = 2^k \pm 1$ or $p = 4^k \pm 3$ for some $k \ge 1$;
   - $M_p = 2^p - 1$ is prime;
   - $W_p = (2^p + 1) / 3$ is prime.
   Exactly nine primes $p \in \{3, 5, 7, 13, 17, 19, 31, 61, 127\}$ (OEIS A107360) are currently known to satisfy all three conditions simultaneously.
4. **Catalan–Mersenne and double-Mersenne primes.** Catalan (1876) noted that $c_0 = 2, c_1 = 3, c_2 = 7, c_3 = 127, c_4 = 2^{127} - 1$ are all prime (OEIS A007013), leaving $c_5 = 2^{2^{127} - 1} - 1 = M_{M_{127}}$ unresolved. More generally, among prime Mersenne exponents $p$, $M_{M_p}$ is prime for $p \in \{2, 3, 5, 7\}$ and composite for $p \in \{13, 17, 19, 31\}$ (Robinson 1957; Keller 1976, 1981; OEIS A263686), making $M_{M_{61}}$ the first open double-Mersenne candidate.
5. **Xinyao Chen's 2025 conjecture and Wagstaff's double-Mersenne obstruction.** Wagstaff (*J. Integer Seq.* 28 (2025), Article 25.7.2, Conjecture 2) analyzed Xinyao Chen's August 2025 conjecture that every Mersenne prime $M_p$ is the smallest Mersenne prime congruent to $1 \pmod{p}$, proving the exact order reduction $M_q \equiv 1 \pmod{p} \iff \operatorname{ord}_p(2) \mid (q - 1)$ and showing that primality of $M_{M_{89}}$ or $M_{M_{107}}$ would directly refute Chen's conjecture via the Mersenne primes $M_{19937}$ and $M_{86243}$.

## Module architecture and main proved results

### 1. `FermatDivisorLawsAndPepinCriterion.lean` — Fermat–Mersenne duality, Klaška's Goldbach tower trichotomy, Euler–Lucas divisor laws, Pépin's exact criterion, and complete frontier classification below $F_{14}$

- **Reduction of $2^m + 1$ primes and Fermat–Mersenne product duality**:
  - `power_plus_one_prime_exists_fermat`: for every $m \ge 1$, if $2^m + 1$ is prime, then $m = 2^n$ for some $n \in \mathbb{N}$ (so $2^m + 1 = F_n$).
  - `prod_fermatNumber_add_two` and `prod_fermatNumber_eq_mersenne_two_pow`: for every $n \in \mathbb{N}$, $\prod_{k < n} F_k + 2 = F_n$ and $\prod_{k < n} F_k = M_{2^n}$.
- **Klaška's Goldbach Tower GCD Trichotomy (*INTEGERS* 26 (2026), #A77, Proposition 1)**:
  - `klaska_goldbach_tower_trichotomy`: for all $a \ge 1$, even $b \ge 2$, and $m \neq n$, $\gcd(F_n(a, b), F_m(a, b)) \in \{1, 2\}$, equals $1$ when $a$ is even, and equals $2$ when $a$ is odd.
  - `fermatNumber_pairwise_coprime` and `fermatNumber_minFac_injective`: distinct Fermat numbers $F_m, F_n$ ($m \neq n$) are coprime, yielding infinitely many pairwise distinct prime factors via `n ↦ (fermatNumber n).minFac`.
- **Euler and Lucas strengthened Fermat divisor laws**:
  - `euler_fermat_prime_divisor_order`: every prime $q \mid F_n$ satisfies $\operatorname{ord}_q(2) = 2^{n+1}$ and $2^{n+1} \mid (q - 1)$.
  - `lucas_fermat_prime_divisor_congruence`: for every $n \ge 2$ and every prime $q \mid F_n$, $\left(\frac{2}{q}\right) = 1$, forcing the strengthened congruence $2^{n+2} \mid (q - 1)$ (so $q = k \cdot 2^{n+2} + 1$).
- **Pépin's Exact Primality Theorem (`pepin_primality_iff`) and pure-kernel classification up to $F_{13}$ (plus $F_{23}$)**:
  - `pepin_primality_iff`: for every $n \ge 1$,
    $$\operatorname{Nat.Prime}(F_n) \;\Longleftrightarrow\; (3 : \mathbb{Z}/F_n\mathbb{Z})^{2^{2^n - 1}} = -1.$$
  - `fermatNumber_prime_iff_le_four_below_fourteen`: pure-kernel `iteratedSquareMod` Pépin certificates for $F_0, \dots, F_4$ together with explicit pure-kernel divisor certificates for $F_5$ ($641$), $F_6$ ($274177$), $F_7$ ($59649589127497217$), $F_8$ ($1238926361552897$), $F_9$ ($2424833$), $F_{10}$ ($45592577$), $F_{11}$ ($319489$), $F_{12}$ ($114689$), and $F_{13}$ ($2710954639361$) prove unconditionally that for all $n \le 13$, $\operatorname{Nat.Prime}(F_n) \iff n \le 4$ (and `fermatNumber_twenty_three_not_prime` certifies $167772161 \mid F_{23}$, $\neg\operatorname{Nat.Prime}(F_{23})$).

### 2. `SquarefreenessAndWieferichBarriers.lean` — $\mathbb{Z}/p^2\mathbb{Z}$ order lifting, Klaška's Wieferich criteria, universal exclusion of $1093$ and $3511$, Ribenboim counterexamples, and Laniewski's $47/210$ barrier

- **Multiplicative order lifting mod $p^2$ and base-$a$ Wieferich characterization**:
  - `orderOf_zmod_prime_sq_dichotomy` and `isBaseWieferichPrime_iff_orderOf_sq_eq`: for every prime $p \nmid a$, the multiplicative order $D = \operatorname{ord}_{p^2}(a)$ satisfies $D = d$ or $D = p \cdot d$ where $d = \operatorname{ord}_p(a)$, with $D = d \iff a^{p-1} \equiv 1 \pmod{p^2}$ (`IsBaseWieferichPrime a p`, Klaška Lemma 1).
- **Exact prime-square divisor characterizations for $F_n(a, 2)$, $F_n$, and prime-index $M_p$**:
  - `prime_sq_dvd_generalizedFermatTower_two_iff` and `prime_sq_dvd_fermatNumber_iff` (Klaška Theorems 4–5): for every odd prime $p \nmid a$, $p^2 \mid (a^{2^n} + 1) \iff \operatorname{IsBaseWieferichPrime}(a, p) \wedge \operatorname{ord}_p(a) = 2^{n+1}$; specializing to $a = 2$,
    $$p^2 \mid F_n \;\Longleftrightarrow\; \operatorname{IsWieferichPrime}(p) \;\wedge\; \operatorname{ord}_p(2) = 2^{n+1}.$$
  - `mersenne_prime_index_divisor_laws` and `prime_sq_dvd_mersenne_prime_index_iff`: for every odd prime $p$ and prime $q \mid M_p$, $\operatorname{ord}_q(2) = p$, $2p \mid (q - 1)$, and $q \bmod 8 \in \{1, 7\}$; for every prime $p$ and prime $q$,
    $$q^2 \mid M_p \;\Longleftrightarrow\; q \mid M_p \;\wedge\; \operatorname{IsWieferichPrime}(q).$$
- **Universal exclusion of both known Wieferich primes ($1093$ and $3511$) across all $F_n$ and all prime-index $M_p$**:
  - `known_wieferich_primes_certified`, `orderOf_two_mod_thousand_ninety_three` ($\operatorname{ord}_{1093}(2) = 364 = 2^2 \cdot 7 \cdot 13$), and `orderOf_two_mod_three_thousand_five_hundred_eleven` ($\operatorname{ord}_{3511}(2) = 1755 = 3^3 \cdot 5 \cdot 13$).
  - `known_wieferich_never_divide_fermat_or_prime_mersenne`: neither $1093$ nor $3511$ divides **any** Fermat number $F_n$ ($n \in \mathbb{N}$) or **any** prime-index Mersenne number $M_p$ ($p$ prime), because neither $364$ nor $1755$ is a power of $2$ or a prime.
  - `beeger_conjecture_implies_fermat_and_mersenne_squarefree`: if $\{1093, 3511\}$ are the only base-$2$ Wieferich primes (Beeger 1939), then every $F_n$ and every prime-index $M_p$ is square-free.
- **Klaška's Ribenboim counterexamples and Laniewski's $47/210$ composite-Mersenne barrier**:
  - `klaska_ribenboim_diagonal_tower_counterexamples`: $3^2 \mid 17^{17^n} + 1$ for all $n \in \mathbb{N}$ and $17^2 \mid 110^{110^2} + 1$.
  - `prime_sq_dvd_mersenne_of_mul_dvd` and `composite_mersenne_nonSquarefree_density_forty_seven_over_two_ten`: whenever $q \mid M_d$ and $(q \cdot d) \mid m$, one has $q^2 \mid M_m$; across $m \in [0, 210)$, exactly $47$ residue classes satisfy $6 \mid m \vee 20 \mid m \vee 21 \mid m$, forcing $3^2 \mid M_m$, $5^2 \mid M_m$, or $7^2 \mid M_m$ (hence $\neg\operatorname{Squarefree}(M_m)$) on asymptotic density $\ge 47 / 210$ of all exponents.

### 3. `MersenneWagstaffAndDoubleMersenneBarriers.lean` — Dual Sophie Germain theorems, Pocklington certificates up to the $38$-digit $W_{127}$, New Mersenne Conjecture for $p \le 127$, double-Mersenne classification below $M_{M_{61}}$, and Wagstaff's 2025 Chen barriers

- **Dual Euler–Lagrange Sophie Germain theorems and mutual exclusion barrier**:
  - `two_mul_add_one_dvd_mersenne_iff` and `two_mul_add_one_dvd_wagstaff_iff`: for every odd prime $p$,
    $$(2p + 1) \mid M_p \;\Longleftrightarrow\; \operatorname{Nat.Prime}(2p + 1) \wedge p \equiv 3 \pmod 4, \qquad (2p + 1) \mid W_p \;\Longleftrightarrow\; \operatorname{Nat.Prime}(2p + 1) \wedge p \equiv 1 \pmod 4.$$
  - `sophie_germain_mersenne_wagstaff_exclusion_barrier`: for every Sophie Germain prime $p > 5$, $2p + 1$ properly divides either $M_p$ or $W_p$, so $M_p$ and $W_p$ can never simultaneously be prime.
- **Pure-kernel Pocklington engine (`prime_of_pocklington_certificate`) and the New Mersenne Conjecture up to $p = 127$**:
  - Base-$16$ two-level block-chunked modular exponentiation (`powModFast`) + Bezout coprimality certificates prove pure-kernel primality of every Wagstaff prime up to the $38$-digit $W_{127} = (2^{127} + 1) / 3 = 56713727820156410577229101238628035243$ (`wagstaffNumber_hundred_twenty_seven_prime`), alongside Mathlib Lucas–Lehmer certificates up to $M_{521}$ (`mersenneNumber_prime_of_known_small`).
  - `newMersenne_all_nine_triple_exponents_certified` and `newMersenneConjecture_holds_up_to_hundred_twenty_seven`: certifies all nine known triple-coincidence primes $p \in \{3, 5, 7, 13, 17, 19, 31, 61, 127\}$ (OEIS A107360) and proves `NewMersenneConjectureAt p` unconditionally for every odd integer $3 \le p \le 127$.
- **Catalan–Mersenne tower and complete double-Mersenne classification below $p = 61$**:
  - `catalanMersenne_prime_up_to_four`: certifies $c_0, c_1, c_2, c_3, c_4$ prime in pure kernel.
  - `composite_doubleMersenne_thirteen_seventeen_nineteen_thirty_one`: pure-kernel divisor and compositeness certificates $338193759479 \mid M_{M_{13}}$, $231733529 \mid M_{M_{17}}$, $62914441 \mid M_{M_{19}}$, and $295257526626031 \mid M_{M_{31}}$ (certifying compositeness of the $646{,}456{,}993$-digit number $M_{M_{31}} = 2^{2147483647} - 1$ in pure kernel).
  - `doubleMersenne_prime_iff_below_sixty_one`: for every $n < 61$, $\operatorname{Nat.Prime}(M_{M_n}) \iff n \in \{2, 3, 5, 7\}$.
- **Wagstaff's 2025 order reduction and double-Mersenne incompatibility with Chen's Conjecture**:
  - `mersenne_mod_eq_one_iff_orderOf_dvd_pred`: for every odd prime $p$ and $q \ge 1$, $M_q \bmod p = 1 \iff \operatorname{ord}_p(2) \mid (q - 1)$.
  - `doubleMersenne_chen_incompatibility` and `wagstaff_doubleMersenne_chen_frontier_barriers`: whenever $2 \le r$, $1 \le q < M_r$, $r \mid (q - 1)$, and $M_q$ is prime, `ChenMersenneConjectureAt M_r` forces $\neg\operatorname{Nat.Prime}(M_{M_r})$; concretely instantiated unconditionally at $(13, 521)$ and at the open double-Mersenne frontiers $(89, 19937)$ and $(107, 86243)$.

### 4. `Questions.lean` — Registered `@[open_question]` declarations and non-weakening reductions

Registers six `@[open_question]` targets with `@[search_keys ...]` together with pure-kernel non-weakening `↔` reductions:

- `InfinitelyManyMersennePrimesConjecture` (`infinitelyManyMersennePrimes_iff_prime_exponents`);
- `FinitelyManyFermatPrimesConjecture` (`finitelyManyFermatPrimes_iff_pepin_above_thirteen`: exact reduction to Pépin's congruence failing for $n \ge 14$);
- `JakobczykSquarefreeFermatAndMersenneConjecture` (`jakobczykSquarefree_iff_no_wieferich_power_two_or_prime_order`, `beeger_implies_jakobczykSquarefree`);
- `NewMersenneConjecture` (`newMersenneConjecture_iff_prime_above_hundred_twenty_seven`: exact reduction from all odd $p \ge 3$ to prime exponents $p > 127$);
- `CatalanMersenneFifthPrimeConjecture` and `DoubleMersenneAboveThirtyOneExistenceQuestion` (`doubleMersenne_prime_frontier_split`, `catalanMersenneFifth_implies_doubleMersenneAboveThirtyOne`);
- `ChenMersenneSmallestModulusConjecture` (`chenMersenneSmallestModulus_iff_orderOf_barrier`, `chenMersenne_incompatible_with_open_doubleMersenne_frontiers`).

## Verification

From a repository checkout with access to the Mathlib `.olean` cache:

```bash
python3 tools/verify_lean.py --standalone --lean-bin lean-mathlib --jobs 1 \
  TruthMines/MersenneAndFermatPrimes/*.lean
python3 tools/check_records.py
```
