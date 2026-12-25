# Sierpiński Number Problem, Selfridge's Conjecture, and Prime-Covering Order Barriers

Pure-kernel Lean 4 formalization of landmark covering constructions, non-covering Aurifeuillean
fourth-power Sierpiński families, `p`-adic order-lifting towers, and unconditional prime-covering
cardinality and multiplicative-order lower bounds across all five remaining PrimeGrid Selfridge
candidates `{21181, 22699, 24737, 55459, 67607}` (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Mathematical Overview

Wacław Sierpiński (*Elem. Math.* **15**, 1960, 73–74) proved that infinitely many positive odd
integers $k$ have the property that $k \cdot 2^n + 1$ is composite for every $n \ge 1$ (OEIS
A076336). In 1962, John Selfridge exhibited the $7$-prime covering set
$\{3, 5, 7, 13, 19, 37, 73\}$ of period $36$ for $k = 78557$ and conjectured that $78557$ is the
smallest Sierpiński number. Following the Seventeen or Bust and PrimeGrid campaigns, exactly five
odd candidates $k < 78557$ remain unresolved:

$$k \in \{21181,\, 22699,\, 24737,\, 55459,\, 67607\}.$$

Every known proof that an odd integer $k$ is a Sierpiński number proceeds either by a finite
**prime covering set** $S$ (meaning $\forall n \ge 1,\ \exists p \in S,\ p \mid k \cdot 2^n + 1$)
or by algebraic **Aurifeuillean factorization** $4 X^4 + 1 = (2 X^2 - 2 X + 1)(2 X^2 + 2 X + 1)$
when $k = \ell^4$ is a fourth power (none of the five remaining candidates is a nontrivial power).

### Main Machine-Checked Results

1. **Pure-`ℕ` Prime-Slice Valuation Engine (`PrimeSliceValuationEngine.lean`)**:
   - Proves the Stirling-free pure-`ℕ` inequality $s^s \le 3^s s!$ (`pow_self_le_three_pow_mul_factorial`)
     via binomial expansion and $(s+1)^s \le 3 s^s$ without real analysis, alongside the congruent
     prime product bound $(2 h)^s s! < A$ (`mul_pow_factorial_lt_of_congruent_primes`), zero-loop
     analytic window cap (`card_lt_of_zero_loop_window`), and balanced binary-tree divisor scan
     (`card_lt_of_scanned_window`).
   - Constructs a Chinese Remainder negative-slice covering map (`exists_crt_covering_map`):
     whenever $Q = k + 2^e$ is prime and an odd prime $P \ge 3$ divides $\operatorname{ord}_Q(2)$,
     choosing exponents $n_c \equiv c \pmod{P^L}$ and $n_c \equiv -e \pmod U$ (where $U$ is the
     product of the prime-to-$P$ parts of $\operatorname{ord}_p(2)$ over $p \in S$) eliminates all
     primes with $P \nmid \operatorname{ord}_p(2)$ via reciprocity with $Q = k + 2^e$ and partitions
     residues modulo $P^2$ and $P^3$ into bounded fibers, yielding unconditional lower bounds on
     $|\{r \in S : P^2 \mid \operatorname{ord}_r(2)\}|$ (`card_primes_sq_dvd_multOrderTwo_ge`) and
     $|\{r \in S : P^3 \mid \operatorname{ord}_r(2)\}|$ (`card_primes_cube_dvd_multOrderTwo_ge`).

2. **Unconditional High-Order and Quintillion Cardinality Bounds on Selfridge Candidates (`SelfridgeCandidateOrderBounds.lean`, `MersenneOrderAndCardinalityBarriers.lean`)**:
   - **`k = 21181`** ($e = 28$, $Q = 268456637$, $P = 9587737$, zero scan loops): any finite prime
     covering set $S$ contains at least $34{,}842{,}037{,}600{,}477$ odd primes with
     $9587737^2 \mid \operatorname{ord}_r(2)$ (`card_primes_sq_order_covering_21181`) and at least
     **$61{,}253{,}081{,}766{,}942{,}584{,}707 > 6.12 \times 10^{19}$** odd primes with
     $9587737^3 \mid \operatorname{ord}_r(2)$ (`card_primes_cube_order_covering_21181`).
   - **`k = 55459`** ($e = 14$, $Q = 71843$, $P = 2113$, zero scan loops): any finite prime covering
     set $S$ contains at least **$1{,}113{,}551$** odd primes with
     $2113^2 \mid \operatorname{ord}_r(2)$ (`card_primes_sq_order_covering_55459`), proved
     unconditionally in the Lean kernel with zero external C++ deficit checks. By comparison, Yi Yu
     (December 2026, Zenodo `24804270`) formulated conditional quadratic ($\lceil 4 P^2 / 9 \rceil
     = 1{,}984{,}342$) and cubic ($\lceil 4 P^3 / 15 \rceil = 2{,}515{,}748{,}506$) bounds for
     $55459$ contingent on unexecuted external C++ checks; our package establishes the unconditional
     zero-loop quadratic bound $1{,}113{,}551$ directly in pure kernel and does not formalize a
     $2113^3$ specialization for $55459$.
   - **`k = 10223`** ($e = 19$, $Q = 534511$, $P = 5939$, zero scan loops): at least $7{,}483{,}140$
     odd primes in $S$ satisfy $5939^2 \mid \operatorname{ord}_r(2)$
     (`card_primes_sq_order_covering_10223`).
   - **`k = 24737`** ($e = 17$, $Q = 155809$, $P = 541$, zero scan loops): at least $7{,}574$
     odd primes in $S$ satisfy $541^2 \mid \operatorname{ord}_r(2)$
     (`card_primes_sq_order_covering_24737`).
   - **`k = 22699`**: pairwise-coprime exponents `[1, 2, 4, 6, 70, 118]` force $|S| \ge 6$
     (`card_ge_6_covering_22699`), and Mersenne-coprimality reciprocity forces
     $\exists p \in S,\ \operatorname{ord}_p(2) > 300$
     (`exists_prime_multOrderTwo_gt_300_all_candidates`).
   - **`k = 67607`**: semiprime factorization $67607 \cdot 2^{27} + 1 = 198017 \times 45824641$ with
     certified orders $99008$ and $381872$ forces $\exists p \in S,\ \operatorname{ord}_p(2) \ge 99008$
     (`exists_prime_multOrderTwo_ge_67607`), pairwise-coprime exponents force $|S| \ge 10$
     (`card_ge_10_covering_67607`), and $67607 + 2^e$ is certified composite for all
     $1 \le e \le 188$ (`isComposite_polignac_67607_le_188`), explaining why small-shift Polignac
     prime slices are obstructed on $67607$.
   - **Unified Multi-Candidate Theorems (`exists_prime_multOrderTwo_gt_300_all_candidates`, `four_selfridge_candidates_order_ge_99008`, `zero_loop_polignac_candidates_card_ge_7574`)**:
     every finite prime covering set $S$ for any $k \in \{10223, 21181, 22699, 24737, 55459, 67607\}$
     satisfies $\exists p \in S,\ \operatorname{ord}_p(2) > 300$; for any of the four candidates
     $k \in \{21181, 24737, 55459, 67607\}$ satisfies
     $\exists p \in S,\ \operatorname{ord}_p(2) \ge 99{,}008$ ($\ge 2{,}750 \times 36$); and for any
     $k \in \{10223, 21181, 24737, 55459\}$ satisfies $|S| \ge 7{,}574$ and
     $\exists p \in S,\ \operatorname{ord}_p(2) \ge 292{,}681$.

3. **Landmark Coverings, Brier Progressions, Aurifeuillean Fourth Powers, and Order Lifting (`LandmarkCoveringsAndIzotov.lean`)**:
   - Certifies Selfridge's $k = 78557$ (`isSierpinskiNumber_selfridge`), Mendelsohn's prime
     Sierpiński number $k = 271129$ (`prime_mendelsohn`, `isSierpinskiNumber_mendelsohn`), Riesel's
     $k = 509203$ (`isRieselNumber_riesel`), Clavier's simultaneous Sierpiński–Riesel Brier number
     and infinite positive-density Brier progression (`isBrierNumber_clavier_progression`), the
     Filaseta–Izotov fourth-power Aurifeuillean Sierpiński family omitting prime $5$
     (`isSierpinskiNumber_filaseta_izotov_fourth_power`), and Virbalas's exact $p$-adic multiplicative
     order-lifting tower (`virbalas_lifting_tower`, `arXiv:2610.05149v1`).

## Module Layout

| File | Role |
| --- | --- |
| `TruthMines/Results/SierpinskiSelfridgeCoverings/Defs.lean` | Core definitions (`IsSierpinskiNumber`, `IsRieselNumber`, `IsBrierNumber`, `IsPrimeCoveringSet`, pure-`ℕ` `multOrderTwo`) and negative-slice Polignac reciprocity |
| `TruthMines/Results/SierpinskiSelfridgeCoverings/LandmarkCoveringsAndIzotov.lean` | Periodic covering verifier, Selfridge `78557`, Mendelsohn `271129`, Riesel `509203`, Clavier Brier progression, Filaseta–Izotov fourth-power Aurifeuillean family, Virbalas order-lifting tower |
| `TruthMines/Results/SierpinskiSelfridgeCoverings/MersenneOrderAndCardinalityBarriers.lean` | Lucas–Pratt primality and exact order verifiers, universal Mersenne-coprimality order bound (`> 300`), `67607` semiprime order bound (`≥ 99008`), pairwise-coprime cardinality bound, and Polignac compositeness barrier (`1 ≤ e ≤ 188`) |
| `TruthMines/Results/SierpinskiSelfridgeCoverings/PrimeSliceValuationEngine.lean` | Pure-`ℕ` inequality `s^s ≤ 3^s s!`, congruent prime divisor product cap, zero-loop and binary-tree window caps, and CRT negative-slice `P^2` / `P^3` covering bounds |
| `TruthMines/Results/SierpinskiSelfridgeCoverings/SelfridgeCandidateOrderBounds.lean` | Unconditional `P^2` and `P^3` prime-covering bounds on `21181` (`> 6.12 × 10^19`), `55459` (`≥ 1,113,551`), `10223` (`≥ 7,483,140`), `24737` (`≥ 7,574`), `22699` (`|S| ≥ 6`), and unified four-candidate order (`≥ 99,008` and `≥ 292,681`) and cardinality (`≥ 7,574`) syntheses |
| `TruthMines/Results/SierpinskiSelfridgeCoverings/Questions.lean` | Settled and open `@[open_question]` declarations for the frontier index |

## References

- Wacław Sierpiński, *Sur un problème concernant les nombres $k \cdot 2^n + 1$*, Elem. Math. **15** (1960), 73–74.
- Hans Riesel, *Några stora primtal*, Elementa **39** (1956), 258–260.
- Anatoly S. Izotov, *A note on Sierpinski numbers*, Fibonacci Quart. **33**:3 (1995), 206–207.
- Michael Filaseta, Carrie Finch, and Mark Kozek, *On powers associated with Sierpiński numbers, Riesel numbers and Polignac's conjecture*, J. Number Theory **128** (2008), 1916–1940.
- Paulius Virbalas, *On the generalized Sierpiński and Riesel numbers*, `arXiv:2610.05149v1` (October 2026).
- Yi Yu, *Selfridge's Conjecture: Lower Bounds on Prime Coverings for 55459 Follow If Two Checks Pass*, Zenodo `24804270` (December 2026).
