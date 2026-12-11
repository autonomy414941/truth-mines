# Schinzel's Hypothesis H: Exact Equivalences, Finite GCD Decidability, Unconditional Linear Slice, and Sieve / Function-Field Barriers (`TruthMines.SchinzelHypothesisH`)

**Schinzel's Hypothesis H** (Schinzel and Sierpiński, *Acta Arithmetica* **4** (1958), 185–208) predicts that every finite family $F = \{f_1, \dots, f_k\} \subset \mathbb{Z}[X]$ of non-constant irreducible polynomials with positive leading coefficients satisfying **Condition $(S)$** (no prime $p$ divides $\prod_{i=1}^k f_i(n)$ for all $n \in \mathbb{Z}$) simultaneously takes prime values at infinitely many $n \in \mathbb{N}$. It unifies **Bunyakovsky's Conjecture** ($|F| = 1$, including Landau's $n^2 + 1$ problem) and **Dickson's Conjecture** ($\deg f_i = 1$, including the Twin Prime Conjecture, Sophie Germain primes, arbitrary-length Cunningham chains, and shifted-prime quotient representations of $\mathbb{Q}_{>0}$). Only the case $(|F| = 1, \deg f_1 = 1)$ — Dirichlet's theorem on primes in arithmetic progressions — is unconditionally known over $\mathbb{Z}$.

This package formalizes Schinzel's Hypothesis H in pure-kernel Lean 4 (`0` `sorry`, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) and proves:

1. **Exact Non-Weakening Equivalences (`Defs.lean`, `Equivalences.lean`)**:
   - Automatic primitivity under Condition $(S)$ and strict equivalence of the $\mathbb{Z}[X]$-irreducible and $\mathbb{Q}[X]$-irreducible formulations (`isSchinzelTupleZ_iff_isSchinzelTupleQ`, `hypothesisH_iff_Q`).
   - Closure of Schinzel tuples under affine pullbacks $f(X) \mapsto f(q X + r)$ whenever $\gcd(q, |P_F(r)|) = 1$ (`isSchinzelTupleZ_image_affineComp`).
   - Strict equivalence between the **single-witness** statement ($\exists n \in \mathbb{N}$), standard **infinitely-many** Hypothesis H, and the **pairwise-distinct coprime-progression** strengthening (`hypothesisH_iff_atLeastOneNat`, `hypothesisH_iff_coprimeProgressionsDistinct`).
2. **Exact $(D + 1)$-Point Finite GCD Decidability & Sharp Total-Degree Prime Bound (`FixedDivisorCriterion.lean`)**:
   - Equivalence of Condition $(S)$ with strict positivity of every local Bateman--Horn singular-series factor ($\omega_F(p) < p$ for all primes $p$, `hasNoFixedPrimeDivisor_iff_localRootCount_lt`).
   - Universal $(D + 1)$-point consecutive-window theorem (`forall_dvd_eval_iff_dvd_window`, `hasNoFixedPrimeDivisor_iff_windowGcd_eq_one`): for $D = \deg(\prod_{f \in F} f)$ and any $a \in \mathbb{Z}$, Condition $(S)$ holds if and only if
     $$\gcd\bigl(|P_F(a)|, |P_F(a + 1)|, \dots, |P_F(a + D)|\bigr) = 1.$$
   - Sharp Lagrange total-degree bound $\omega_F(p) \le \sum_{f \in F} \deg(f)$ (`hasNoFixedPrimeDivisor_iff_primes_le_totalDegree`) together with an explicit monic irreducible quadratic pair $\{X^2 + 2, X^2 + X + 3\}$ (`quadraticPair_blocked_by_three_gt_card`) showing that Dickson's linear threshold $p \le |F|$ fails for degree $\ge 2$ ($p = 3 > 2 = |F|$ is a fixed divisor while $p = 2$ is not).
3. **Unconditional $(|F| = 1, \deg = 1)$ Proof & Classical Prime-Pattern Deductions (`Equivalences.lean`, `Consequences.lean`)**:
   - Unconditional proof of the single-linear-polynomial case (`schinzel_singleton_degree_one_unconditional`) via `Nat.forall_exists_prime_gt_and_modEq`.
   - Unconditional verification of Schinzel-tuple validity and formal deductions from `DicksonConjecture` / `BunyakovskyConjecture` / `HypothesisH` for Schinzel--Sierpiński shifted-prime ratios $q = (p_1 - 1)/(p_2 - 1)$ and $q = (p_1 + 1)/(p_2 + 1)$ across all $q \in \mathbb{Q}_{>0}$, arbitrary-length Cunningham chains of the first and second kinds, Twin Primes, and Landau's $n^2 + 1$ primes.
4. **Two Machine-Checked Methodological Barrier Theorems (`ParitySieveBarrier.lean`, `FunctionFieldSwanBarrier.lean`)**:
   - **Selberg--Bombieri Sub-Exhaustive Sieve Parity Barrier**: Over any set $S$ of $|S| \ge 2$ primes and any arity $k \ge 1$, the prime-bearing target-parity ensemble $\mathcal{E}_+(k, S)$ ($\Omega_{\mathrm{tot}} \equiv k \pmod 2$) and the zero-prime opposite-parity ensemble $\mathcal{E}_-(k, S)$ ($\Omega_{\mathrm{tot}} \not\equiv k \pmod 2$, containing explicit $(k + 1)$-almost-prime witnesses with $k - 1$ primes and $1$ semiprime) have equal cardinality and **identical divisibility counts** for every proper squarefree modulus $d_T = \prod_{q \in T} q$ ($T \subsetneq S$), so every `AddCommMonoid`-valued sieve linear functional of level $< |S|$ (over $\mathbb{R}$, $\mathbb{C}$, $\mathbb{Q}$, $\mathbb{Z}$, etc.) takes the exact same value on both (`parityBlind_sieveFunctional_eq`).
   - **Swan--Stickelberger Function-Field Barrier in $\mathbb{F}_3[t][X]$**: Over $R = \mathbb{F}_3[t]$, the explicit polynomial
     $$F_{\mathrm{Swan}}(X) = X^{12} + (t^4 + t^3) \in (\mathbb{F}_3[t])[X]$$
     is monic of degree $12$, irreducible in $(\mathbb{F}_3[t])[X]$ (Eisenstein at $t + 1$), and satisfies Condition $(S)$ with $F_{\mathrm{Swan}}(1) - F_{\mathrm{Swan}}(0) = 1$, yet **for every $u \in \mathbb{F}_3[t]$, $F_{\mathrm{Swan}}(u)$ is reducible in $\mathbb{F}_3[t]$** (`not_irreducible_swanPoly_eval`, `naiveFunctionFieldHypothesisHF3_false`), proved via Frobenius $N$-cycle Vandermonde sign parity ($\delta^2 = -1$ vs. $\delta^2 = +1$) on `AdjoinRoot`. Any valid proof of Hypothesis H over $\mathbb{Z}$ must therefore break characteristic-$p$ transfer by exploiting separability / non-vanishing derivative structure absent in $\mathbb{F}_q[t][X]$.

## Module Inventory

- `Defs.lean`: `HasNoFixedPrimeDivisor`, `IsSchinzelTupleZ`, `IsSchinzelTupleQ`, `HypothesisH`, `BunyakovskyConjecture`, `DicksonConjecture`, automatic primitivity, and Gauss-lemma equivalence `isSchinzelTupleZ_iff_isSchinzelTupleQ`.
- `FixedDivisorCriterion.lean`: `localRootCount`, Bateman--Horn local positivity, $(D + 1)$-point evaluation window and `windowGcd F a = 1` decidability, Lagrange total-degree prime bound, and quadratic counterexample to $p \le |F|$.
- `Equivalences.lean`: `affinePoly` pullback closure `isSchinzelTupleZ_image_affineComp`, `hypothesisH_iff_atLeastOneNat`, `hypothesisH_iff_coprimeProgressionsDistinct`, and `schinzel_singleton_degree_one_unconditional`.
- `Consequences.lean`: `isSchinzelTupleZ_of_linear_unit_eval`, shifted-prime rational quotient theorems, arbitrary-length Cunningham chains of both kinds, twin primes, and $n^2 + 1$ primes.
- `ParitySieveBarrier.lean`: `tupleCoord`, `tupleProd`, `sieveModulus`, `targetParityEnsemble`, `oppositeParityEnsemble`, `(k + 1)`-almost-prime semiprime witness, and `parityBlind_sieveFunctional_eq`.
- `FunctionFieldSwanBarrier.lean`: `swanPoly`, Eisenstein irreducibility, Frobenius--Vandermonde parity theorem `not_irreducible_of_monic_deg_mul_four_deriv_X_cube`, `not_irreducible_swanPoly_eval`, and `naiveFunctionFieldHypothesisHF3_false`.
- `MainTheorems.lean` & `Questions.lean`: unified theorem exports and `#frontier` `@[open_question]` declarations.

## References & Attribution

- **Viktor Bunyakovsky**, *Nouveaux théorèmes relatifs à la distinction des nombres premiers et à la décomposition des entiers en facteurs*, *Mém. Acad. Sci. St. Pétersbourg* **6** (1857), 305–329.
- **Leonard Eugene Dickson**, *A new extension of Dirichlet's theorem on prime numbers*, *Messenger of Mathematics* **33** (1904), 155–161.
- **Atle Selberg**, *On elementary methods in prime number theory and their limitations*, *Den 11te Skandinaviske Matematikerkongress* (1949), 13–22; **Enrico Bombieri**, *The asymptotic sieve*, *Rend. Accad. Naz. XL* (1976), 243–269.
- **Andrzej Schinzel and Wacław Sierpiński**, *Sur certaines hypothèses concernant les nombres premiers*, *Acta Arithmetica* **4** (1958), 185–208.
- **Paul T. Bateman and Roger A. Horn**, *A heuristic asymptotic formula concerning the distribution of prime numbers*, *Mathematics of Computation* **16** (1962), 363–367.
- **Richard G. Swan**, *Factorization of polynomials over finite fields*, *Pacific Journal of Mathematics* **12** (1962), 1099–1106.
- **Brian Conrad, Keith Conrad, and Robert Gross**, *Prime specialization in genus 0*, *Journal of Number Theory* **129** (2009), 1379–1407.

## Verification

```bash
lake build TruthMines.SchinzelHypothesisH.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/SchinzelHypothesisH/*.lean
python3 -E -B tools/check_submission.py --diff main
```
