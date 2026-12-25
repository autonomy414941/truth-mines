# Lehmer's Totient Problem and Signed-Prime Spoof Lehmer Factorizations

Pure-kernel Lean 4 formalization of structural obstructions, unconditional factor-count lower
bounds, and pairwise C-compatibility sharpness barriers for **Molnar and Singh's Distinct
Signed-Prime $k$-Lehmer Problem** (`arXiv:2409.17076v2`, November 17, 2025, Section 5) and
**Lehmer's Totient Problem** (D. H. Lehmer, 1932).

## Mathematical Background and Prior Art

**Lehmer's Totient Problem** (D. H. Lehmer, *Bull. Amer. Math. Soc.* 38, 1932, 745–751) asks
whether any composite integer $n \ge 2$ can satisfy $\varphi(n) \mid (n - 1)$. Lehmer proved that
any composite counterexample (a *Lehmer number*, with *Lehmer index* $k = (n - 1) / \varphi(n) \ge
2$) is an odd squarefree Carmichael number with $\omega(n) \ge 7$. Subsequent work on classical
(positive) Lehmer numbers established $3 \mid n \implies k \equiv 1 \pmod{3}$ (E. Lieuwens,
*Math. Comp.* 24, 1970, 939–942), finiteness for fixed $\omega(n)$ and explicit upper bounds on $n$
in terms of $\omega(n)$ (C. Pomerance, 1977; F. Luca and C. Pomerance, 2011), and large branch-tree
computational lower bounds $\omega(n) \ge 14$ (G. L. Cohen and P. Hagis, *Nieuw Arch. Wiskd.* (3)
28, 1980, 177–185) and $\omega(n) \ge 15$ (R. G. E. Pinch, 2007; P. Burcsi, S. Czirbusz, and
G. Farkas, *Ann. Univ. Sci. Budapest. Sect. Comput.* 35, 2011, 43–49).

Writing $n = \prod_{j=1}^r x_j$ relaxes $k \cdot \varphi(n) = n - 1$ to the **spoof $k$-Lehmer
equation**

$$k \prod_{j=1}^r (x_j - 1) = \left(\prod_{j=1}^r x_j\right) - 1.$$

Grant Molnar and Guntas Singh (*Positive spoof Lehmer factorizations*, `arXiv:2409.17076v2`,
November 17, 2025) classified all $76$ nontrivial positive integer spoof solutions for $2 \le r \le
6$ (Theorem 1.2) and noted in Section 5 (*Future Work*) that while twin primes $(p - 2, p)$ yield
two-factor signed-prime $1$-Lehmer factorizations $\{p, 2 - p\}$ (and repeated factors allow
$-7 \cdot 3 \cdot 3$ with $k = 2$), **no $k$-Lehmer factorization consisting of pairwise distinct
signed primes $x_j \in \{\pm p : p \text{ prime}\}$ with $k \neq 1$ is known**. Prior to this
package, no unconditional lower bounds on $|F|$, index sign exclusions ($k \le 0$), or signed mod-3
congruence classifications had been established for Molnar–Singh's distinct signed-prime regime.

## Main Verified Results

1. **Classical Reductions, Twin-Prime `1`-Lehmer Equivalence, and 2-Factor Divisor Completion
   (`Defs.lean`)**:
   - `isLehmerNumber_odd`, `isLehmerNumber_squarefree`, `isLehmerNumber_korselt_and_c_compatible`,
     and `exists_distinctSignedPrimeLehmer_of_isLehmerNumber`: every classical Lehmer number $n$ is
     odd, squarefree, pairwise C-compatible ($p \nmid q - 1$), and embeds canonically into
     `IsDistinctSignedPrimeLehmer` with $2 \le k$ and $|F| = \omega(n)$ positive prime bases.
   - `twin_prime_signed_lehmer_iff` and `two_factor_divisor_completion_iff`: formalizes
     Molnar–Singh's twin-prime `1`-Lehmer equivalence ($\{p, 2 - p\}$ is a signed-prime `1`-Lehmer
     factorization iff $p - 2$ is prime for prime $p \ge 5$) and the exact completion identity
     $((kQ - P)x - kQ)((kQ - P)y - kQ) = kQ(P - 1) + P$ over $\mathbb{Z}^2$ whenever $kQ - P \neq
     0$.

2. **Exclusion of $\pm 2$, Universal Index Positivity ($2 \le k$), and Signed Lieuwens Mod-3
   Dichotomy (`SignedPrimeObstructions.lean`)**:
   - `distinctSignedPrimeLehmer_odd_and_ge_3` and `distinctSignedPrimeLehmer_not_dvd_sub_one`:
     for every distinct signed-prime $k$-Lehmer factorization $(F, k)$ with $k \neq 1$, neither $+2$
     nor $-2$ lies in $F$ ($\forall x \in F, |x| \ge 3$ odd prime), and $|x| \nmid (y - 1)$ for all
     $x, y \in F$.
   - `distinctSignedPrimeLehmer_index_ge_2`: because $x$ and $x - 1$ share strict sign for all
     $|x| \ge 3$, **$k \le 0$ has zero solutions across all cardinalities $|F| \ge 1$**, forcing
     $2 \le k$ and $k \cdot Q_{\mathrm{abs}} = P_{\mathrm{abs}} \mp 1$ according to the parity of
     $|\mathrm{negPrimes}(F)|$.
   - `distinctSignedPrimeLehmer_mod_3_dichotomy` (**new signed generalization of Lieuwens
     1970**): if $3 \in F$ or $-3 \in F$, every $x \in F$ with $|x| \neq 3$ satisfies $x \equiv 2
     \pmod{3}$ (so positive primes $p \neq 3$ satisfy $p \equiv 2 \pmod{3}$ and negative primes
     $-q \neq -3$ satisfy $q \equiv 1 \pmod{3}$). Furthermore:
     - If **exactly one** of $+3, -3$ lies in $F$, then $k \equiv 1 \pmod{3}$ and **$4 \le k$**.
     - If **both** $+3 \in F$ and $-3 \in F$, then **$k \equiv 2 \pmod{3}$** (while their combined
       Euler ratio collapses to $\frac{3 \cdot 3}{2 \cdot 4} = \frac{9}{8}$).

3. **Unconditional 11-Positive-Prime Lower Bound and Sharpness Barrier of Pairwise
   C-Compatibility (`Factor11LowerBound.lean`)**:
   - `euler_prod_le_list_of_threshold` and `c_compatible_primes_ge_5_card_le_10_euler_lt_2`:
     general ordered-list Euler-product monotonicity engine and five-branch C-compatibility analysis
     (splitting on membership of $5, 7, 13, 23$) proving $150 \prod_{p \in S} p \le 299 \prod_{p \in
     S} (p - 1)$ for every pairwise C-compatible set $S$ of at most $10$ primes $\ge 5$.
   - `distinctSignedPrimeLehmer_posPrimes_card_ge_11`,
     `distinctSignedPrimeLehmer_card_ge_11`,
     `distinctSignedPrimeLehmer_card_ge_12_of_neg`, and
     `isLehmerNumber_primeFactors_card_ge_11`: every distinct signed-prime $k$-Lehmer
     factorization $(F, k)$ with $k \neq 1$ satisfies **$11 \le |\mathrm{posPrimes}(F)|$**, hence
     **$11 \le |F|$**, **$12 \le |F|$** whenever $F$ contains at least one negative prime, and
     $11 \le \omega(n)$ in pure kernel for every classical Lehmer number $n$ (note: for classical
     *positive* Lehmer numbers, larger unformalized computational branch trees in the literature
     reach $\omega(n) \ge 14..15$, whereas these are the first unconditional bounds for
     Molnar–Singh's signed-prime setting).
   - `pairwise_c_compatible_euler_barrier_11`: certifies the explicit $11$-prime witness
     $\{5, 7, 13, 17, 19, 23, 37, 59, 67, 73, 83\}$ of pairwise C-compatible primes $\ge 5$ whose
     Euler product strictly exceeds $2$ ($3190377177007975 > 2 \times 1581245316587520$), proving
     that **$11$ is the exact sharp ceiling** of any lower-bound argument relying solely on pairwise
     C-compatibility, the mod-3 Lieuwens dichotomy, and Euler-product monotonicity.

## Module Overview

| File | Description |
| --- | --- |
| `Defs.lean` | `IsLehmerNumber`, `IsSignedPrime`, `IsDistinctSignedPrimeLehmer`, classical Korselt/C-compatibility embedding, twin-prime `1`-Lehmer equivalence, and 2-factor divisor completion |
| `SignedPrimeObstructions.lean` | Exclusion of $\pm 2$, pairwise base-shift coprimality, universal index bound $2 \le k$, and Signed Lieuwens Mod-3 Dichotomy |
| `Factor11LowerBound.lean` | Ordered-list Euler dominance, 5-branch $11$-positive-prime lower bound ($12 \le |F|$ with a negative prime), and 11-prime C-compatibility barrier witness |
| `Statement.lean` | Transparent problem definitions (`IsLehmerNumber`, `IsSignedPrime`, `IsDistinctSignedPrimeLehmer`, `posPrimes`) and the 4 closed `Claim.*` propositions |
| `Solution.lean` | Public theorems proving the 4 `Claim.*` propositions in 1-to-1 bijection |

## Open Questions (Prose Record)

The unproved definitions from the retired `@[open_question]` / `TruthMines.Frontier` workflow were
omitted from `Statement.lean` during consolidation into `TruthMines/Results/`:
- **Molnar–Singh Distinct Signed-Prime `k`-Lehmer Problem** (`arXiv:2409.17076v2`, Section 5):
  Does there exist *no* distinct signed-prime `k`-Lehmer factorization `(F, k)` with `k ≠ 1`?
- **Lehmer's Totient Conjecture** (D. H. Lehmer, 1932):
  Does there exist *no* composite integer `n ≥ 2` with `φ(n) ∣ (n - 1)`?
