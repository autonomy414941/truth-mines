import TruthMines.Frontier
import TruthMines.BrocardRamanujanFactorialSquares.GhostRootObstructionsAndWilsonSieve
import TruthMines.BrocardRamanujanFactorialSquares.OddPowerAndSquareShiftSlices

/-!
# Named Questions and Frontier for Brocard's Problem and Shifted Factorial-Power Equations

Registers **Brocard's Problem / Ramanujan's Factorial-Square Conjecture** (`n! + 1 = m^2`,
H. Brocard 1876 & 1885; S. Ramanujan 1913; Erdős Problem #398) and **Dabrowski's Shifted
Factorial-Square Conjecture** (`n! + A = m^2`, 1996, equivalent to the `k = 2` square-shift branch
`n! + u^2 = m^2` — the unique exponent `k ≥ 2` where fixed-shift finiteness of `n! + u^k = m^k`
remains open unconditionally), together with four machine-checked packages in pure Lean 4 kernel
arithmetic:

1. **Self-Contained Non-Square Dabrowski Cutoffs (Formalizing Prior Bounds of Maohua Le 1998 and
   Jacobi Prime Extraction Below the Radical) and Non-Weakening Square-Shift Equivalence
   (`DabrowskiNonSquareLinearBoundAndSquareShiftReduction`)**.
2. **Non-Trivial Full-Factorial CRT Ghost-Root Obstruction Modulo Divisors of `n!` and Universal
   Fixed-Moduli Square Solvability (`BrocardFullFactorialGhostRootAndAdelicObstruction`)**.
3. **Wilson-Prime Square-Divisibility Lock, Moving-Prime Euler Exclusion Law, and Self-Contained
   Pure-Kernel `n ≤ 1,000` Verification (`BrocardWilsonEulerSieveAndThousandResolution`)**.
4. **Uniform-in-`u_zero` Odd-Power `2`-Adic Cyclotomic Concentration, Erdős–Obláth Quartic
   `1, 3 mod 4` Prime-Part Balance (`2^V T_3 < 4 g^4 T_1`), All-`k ≥ 3` Fixed-Shift Reduction,
   and Dabrowski Square-Shift Cofactor / Odd-Core / `(2^k)!` Slices
   (`OddPowerTwoAdicConcentrationAndSquareShiftSlices`)**.
-/

set_option autoImplicit false

namespace TruthMines.BrocardRamanujanFactorialSquares

/-! ## Open Frontier Questions -/

/-- **Brocard's Problem / Ramanujan's Factorial-Square Conjecture (1876 / 1913; Erdős Problem #398)**:
The only natural numbers `n` for which `n! + 1 = m^2` has a natural-number solution `m` are
`n ∈ {4, 5, 7}` (`4! + 1 = 5^2`, `5! + 1 = 11^2`, `7! + 1 = 71^2`). -/
@[open_question, search_keys "Brocard problem" "Ramanujan factorial square problem" "n! + 1 = m^2" "Erdos problem 398" "Brown numbers"]
def BrocardRamanujanConjecture : Prop :=
  ∀ n : ℕ, (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ (n = 4 ∨ n = 5 ∨ n = 7)

/-- **Dabrowski's Shifted Factorial-Square Conjecture (1996)**:
For every positive integer shift `A ≥ 1`, the Diophantine equation `n! + A = m^2` has only finitely
many solutions `(n, m)` in natural numbers (proved below to be non-weakeningly equivalent to the
nonzero square-shift case `n! + u^2 = m^2`, `u ≥ 1`).

*Literature status across exponents `k ≥ 2` for fixed shifts `u ≥ 1`*:
- Every exponent `k` with an **odd prime divisor `p ∣ k`** (as well as `8 ∣ k`) is settled
  unconditionally for each fixed `u ≥ 1` by D. Berend and J. E. Harmse's general Chebotarev density
  criterion (*Trans. Amer. Math. Soc.* 358 (2006), Theorem 4.1 & Example 4.3,
  `doi:10.1090/S0002-9947-05-03780-3`).
- At `k = 4`, `X^4 - u^4 = (X - u)(X + u)(X^2 + u^2)` lies on the exact `1/2 = 2/4` boundary of
  Berend–Harmse's general polynomial density criterion, **but** fixed-`u` finiteness of
  `n! + u^4 = m^4` itself is **already settled unconditionally** by P. Erdős and R. Obláth
  (*Acta Litt. Sci. Szeged* 8 (1937), §§4–5, pp. 251–254,
  `https://www.renyi.hu/~p_erdos/1937-09.pdf#page=11`): putting `g = gcd(m, u) ≤ u`, their
  `1, 3 mod 4` prime-part factorization gives `2^V T_3 < 4 g^4 T_1`
  (`quartic_shifted_erdos_oblath_mod_four_balance`) and `log(T_1 / T_3) ≤ (1/2 + o(1)) n`, forcing
  `4 log u ≥ 4 log g ≥ (log 2 - 1/2 - o(1)) n`.
- Consequently (`all_exponents_ge_three_fixed_shift_finite_of_odd_prime_and_quartic`), fixed-shift
  finiteness of `n! + u^k = m^k` is settled unconditionally for **every** `k ≥ 3`, leaving `k = 2`
  (`DabrowskiShiftedFactorialSquareConjecture`) as the unique fixed-shift exponent `k ≥ 2` that
  remains open (settled conditionally on `abc` by M. Overholt 1993 / A. Dabrowski 1996 /
  F. Luca 2002). -/
@[open_question, search_keys "Dabrowski factorial square conjecture" "n! + A = m^2" "Overholt abc Brocard"]
def DabrowskiShiftedFactorialSquareConjecture : Prop :=
  ∀ A : ℕ, 1 ≤ A → {n : ℕ | ∃ m : ℕ, n.factorial + A = m ^ 2}.Finite

/-! ## Settled Frontier Reductions, Uniform `2`-Adic Bounds, and Obstructions -/

/-- **Self-Contained Non-Square Dabrowski Cutoffs, Folded Prime-Witness Extraction, and
Non-Weakening Square-Shift Equivalence**:
1. Formalizes in pure kernel the universal cutoff `¬ IsSquare A → n! + A = m^2 → n < 2 * A` of
   Maohua Le (*Smarandache Notions J.* 9 (1998), 125–126, `n < 2 S(A) ≤ 2 A`, tight in integer slope
   at `2! + 2 = 2^2` and `3! + 3 = 3^2`) and the folded Jacobi-reciprocity **prime-witness**
   extraction `exists_odd_prime_nonresidue_lt_deflated` (`D ≥ 5` odd squarefree, `D % 4 = 1` ⟹ odd
   **prime** `q` coprime to `s * D` with `(D / q) = -1` and `q * D.minFac ^ r < s * D` whenever
   `D.minFac ^ r ∣ s`, matching the prime-factor extraction below `rad(s D)` in Theorem 2.1 of
   `mathdiscoveries/brocard-ramanujan-factorial`, `BrocardFactorial/RungeAndShifts.lean`, Zenodo
   `doi:10.5281/zenodo.24999794`; composite witnesses supply no gain over prime witnesses).
2. Uses this self-contained non-square finiteness proof to establish the non-weakening equivalence
   `DabrowskiShiftedFactorialSquareConjecture ↔ ∀ u ≥ 1, {n | ∃ m, n! + u^2 = m^2}.Finite`. -/
@[open_question, search_keys "Dabrowski n! + A = m^2 non-square cutoff" "Dabrowski square shift reduction" "Jacobi prime witness extraction"]
def DabrowskiNonSquareLinearBoundAndSquareShiftReduction : Prop :=
  (∀ A n m : ℕ, ¬ IsSquare A → n.factorial + A = m ^ 2 → n < 2 * A) ∧
  ¬ (∀ A n m : ℕ, ¬ IsSquare A → n.factorial + A = m ^ 2 → n < A) ∧
  (∀ D s : ℕ, 5 ≤ D → D % 2 = 1 → D % 4 = 1 → Squarefree D → 1 ≤ s → s % 2 = 1 →
    ∃ q : ℕ, q.Prime ∧ q % 2 = 1 ∧
      Nat.Coprime (s * D) q ∧ jacobiSym (D : ℤ) q = -1 ∧
      (∀ r : ℕ, D.minFac ^ r ∣ s → q * D.minFac ^ r < s * D)) ∧
  (DabrowskiShiftedFactorialSquareConjecture ↔
    ∀ u : ℕ, 1 ≤ u → {n : ℕ | ∃ m : ℕ, n.factorial + u ^ 2 = m ^ 2}.Finite)

theorem dabrowskiNonSquareLinearBoundAndSquareShiftReduction_proved :
    DabrowskiNonSquareLinearBoundAndSquareShiftReduction :=
  ⟨fun _ _ _ hnsq heq => dabrowski_lt_two_mul_of_not_isSquare hnsq heq,
   dabrowski_linear_slope_two_optimal.2.2,
   fun _ _ hD5 hD2 hD4 hDsf hs1 hs2 =>
     exists_odd_prime_nonresidue_lt_deflated hD5 hD2 hD4 hDsf hs1 hs2,
   dabrowski_all_shifts_iff_square_shifts⟩

/-- **Non-Trivial Full-Factorial CRT Ghost-Root Obstruction Modulo Divisors of `n!`, Prime-Power
Unsplittability, and Universal Fixed-Moduli Square Solvability**:
1. Resolves the companion equation `n! = m^2 + 1` completely for `n ≥ 1` (`(1, 0)` and `(2, 1)`) and
   proves the exact coprime consecutive-factor equivalence `4 Y (Y + 1) = n!` (`n ≥ 4`) with strict
   prime-power unsplittability across `(Y, Y + 1)`.
2. Proves that for **every** `n ≥ 5`, the full factorial congruence `4 Y (Y + 1) ≡ 0 (mod n!)`
   admits a genuinely non-trivial ghost root `1 ≤ Y ≤ n! / 4 - 2` (`(2 Y + 1)^2 % n! = 1` with
   `3 ≤ 2 Y + 1 ≤ n! - 2`), ruling out elimination of any `n ≥ 5` solely by reducing `n! + 1 = m^2`
   modulo divisors `d ∣ n!` (such as the `n`-smooth radical `∏_{p ≤ n} p` or `n!` itself). By
   contrast, exact factor-pair tests on `4 Y (Y + 1) = n!` (such as Peixoto's Algorithm 1,
   `arXiv:2606.23485v1` §7.2.1, which rejects `n = 6` since `6! / 4 = 180` lies strictly between
   `12 · 13` and `13 · 14` even though `Y = 35` satisfies `4 · 35 · 36 = 7 · 6!`) and congruences
   modulo primes `q > n` not dividing `n!` (including `11 ∣ p_6#` in Peixoto's eq. (2) first-`n`-primes
   primorial `p_n# = ∏_{i=1}^n p_i`, where `6! + 1 ≡ 6 (mod 11)` is a nonresidue, and the moving
   primes `q = n + k` below) are not divisor-of-`n!` congruences and can exclude `n`.
3. Proves that for every square shift `u^2` and finite modulus list `L`, `n! + u^2` is
   simultaneously a square modulo every `M ∈ L` (`1 ≤ M`) once `n ≥ L.foldr max 0`. -/
@[open_question, search_keys "Brocard factorial divisor congruence ghost root" "full factorial congruence barrier" "Brocard prime power unsplittability"]
def BrocardFullFactorialGhostRootAndAdelicObstruction : Prop :=
  (∀ n m : ℕ, 1 ≤ n → (n.factorial = m ^ 2 + 1 ↔ (n = 1 ∧ m = 0) ∨ (n = 2 ∧ m = 1))) ∧
  (∀ n : ℕ, 4 ≤ n →
    ((∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔
      ∃ Y : ℕ, 2 ≤ Y ∧ Nat.Coprime Y (Y + 1) ∧ 4 * Y * (Y + 1) = n.factorial)) ∧
  (∀ n : ℕ, 5 ≤ n →
    ∃ Y : ℕ, 1 ≤ Y ∧ Y + 2 ≤ n.factorial / 4 ∧
      n.factorial ∣ 4 * Y * (Y + 1) ∧
      3 ≤ 2 * Y + 1 ∧ (2 * Y + 1) + 2 ≤ n.factorial ∧
      ((2 * Y + 1) ^ 2) % n.factorial = 1) ∧
  (∀ (u : ℕ) (L : List ℕ) (n : ℕ), L.foldr max 0 ≤ n →
    ∀ M ∈ L, 1 ≤ M → ∃ x : ℕ, (n.factorial + u ^ 2) % M = (x ^ 2) % M)

theorem brocardFullFactorialGhostRootAndAdelicObstruction_proved :
    BrocardFullFactorialGhostRootAndAdelicObstruction :=
  ⟨fun _ _ hn => factorial_eq_sq_add_one_iff hn,
   fun _ hn => brocard_iff_coprime_split_gap_one hn,
   fun _ hn => exists_nontrivial_full_factorial_ghost_root hn,
   fun u L _ hn => square_shift_local_solvable_all_moduli u L hn⟩

/-- **Wilson-Prime Square-Divisibility Lock, Moving-Prime Euler Exclusion Law, and Self-Contained
Pure-Kernel `n ≤ 1,000` Brocard–Ramanujan Classification**:
1. **Wilson-prime lock (`k = 1`)**: whenever `(n + 1).Prime` and `n! + 1 = m^2`, `(n + 1)^2`
   divides `n! + 1` (forcing `n + 1` to be a Wilson prime).
2. **Moving-prime Euler exclusion law**: for every odd prime `q = n + k` (`1 ≤ k < q`), if
   `(((k - 1)! : ZMod q) * ((A : ZMod q) * ((k - 1)! : ZMod q) + (-1)^k)) ^ ((q - 1) / 2) = -1`,
   then `¬ ∃ m, n! + A = m^2`.
3. **Self-contained pure-kernel `n ≤ 1,000` classification**: proves via `O(k)` moving-prime modular
   arithmetic (zero `native_decide`) that for all `n ≤ 1,000`, `(∃ m, n! + 1 = m^2) ↔ n ∈ {4, 5, 7}`,
   reducing `BrocardRamanujanConjecture` non-weakeningly to `n > 1,000`. -/
@[open_question, search_keys "Brocard Wilson prime lock" "Brocard moving prime Euler sieve" "Brocard Ramanujan pure kernel sieve"]
def BrocardWilsonEulerSieveAndThousandResolution : Prop :=
  (∀ n m : ℕ, (n + 1).Prime → n.factorial + 1 = m ^ 2 → (n + 1) ^ 2 ∣ n.factorial + 1) ∧
  (∀ n k A q : ℕ, q.Prime → q % 2 = 1 → q = n + k → 1 ≤ k → k < q →
    ((((k - 1).factorial : ℕ) : ZMod q) *
      ((A : ZMod q) * (((k - 1).factorial : ℕ) : ZMod q) + (-1 : ZMod q) ^ k)) ^
        ((q - 1) / 2) = -1 →
    ¬ ∃ m : ℕ, n.factorial + A = m ^ 2) ∧
  (∀ n : ℕ, n ≤ 1000 → ((∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ (n = 4 ∨ n = 5 ∨ n = 7))) ∧
  (BrocardRamanujanConjecture ↔ ∀ n : ℕ, 1000 < n → ¬ ∃ m : ℕ, n.factorial + 1 = m ^ 2)

theorem brocardWilsonEulerSieveAndThousandResolution_proved :
    BrocardWilsonEulerSieveAndThousandResolution :=
  ⟨fun _ _ hp heq => wilson_prime_lock_of_brocard hp heq,
   fun _ _ _ _ hq hqo hqeq hk1 hklt heu =>
     not_factorial_add_eq_sq_of_shifted_prime_euler hq hqo hqeq hk1 hklt heu,
   fun _ hn => brocard_up_to_oneThousand_iff hn,
   brocard_all_iff_no_solution_gt_oneThousand⟩

/-- **Uniform-in-`u_zero` Odd-Power `2`-Adic Cyclotomic Concentration, Erdős–Obláth Quartic
`1, 3 mod 4` Balance & All-`k ≥ 3` Fixed-Shift Reduction, and Dabrowski Square-Shift Slices**:
1. **Exact Legendre binary-digit `2`-adic valuation**: `∀ n e, 2 ^ e ∣ n! ↔ e ≤ n - binaryDigitSum n`.
2. **Uniform-in-`u_zero` odd-power `2`-adic concentration & `2`-adic-deflated bounds
   (`n! ± u^p = m^p`)**: Whereas Berend–Harmse (2006, Theorem 4.1) settles qualitative finiteness
   in `n` for each *fixed* `(p, u)` (with prime exclusions depending on `p u`), for all `n ≥ 2`,
   odd `p ≥ 3`, odd `u_zero ≥ 1`, and `r : ℕ` with `p * r < n - binaryDigitSum n`, any solution to
   `n! + (2^r * u_zero)^p = m^p` satisfies `2 ^ (n - binaryDigitSum n - (p - 1) * r) ∣ (m - 2^r * u_zero)`
   and the **`u_zero`-independent bound** `2 ^ (p * (n - binaryDigitSum n) - p * (p - 1) * r) < n!`
   (excluding all odd `u ≥ 1` and odd `p ≥ 3` simultaneously at Barfield's `n = 10` where
   `10! + 36^4 = 48^4`).
3. **Erdős–Obláth quartic `1, 3 mod 4` prime-part balance & all-`k ≥ 3` fixed-shift reduction**:
   proves `2 ^ (n - binaryDigitSum n) * threeModFourPart n! < 4 * (Nat.gcd m u)^4 * oneModFourPart n!`
   for `n! + u^4 = m^4` (`quartic_shifted_erdos_oblath_mod_four_balance`, the algebraic core of
   Erdős–Obláth 1937 §§4–5, pp. 251–254 settling fixed-`u` `k = 4` despite `X^4 - u^4` sitting on
   the `1/2 = 2/4` boundary of Berend–Harmse's density criterion), and proves that combining
   `OddPrimeShiftedFactorialFinite` with `QuarticFixedShiftFactorialFinite` yields fixed-shift
   finiteness for **all** `k ≥ 3`, leaving `k = 2` square shifts as the unique open fixed-shift
   exponent `k ≥ 2`.
4. **Dabrowski square-shift cofactor slices, odd-core divisor equivalence, and `(2^k)!` exclusions**:
   proves explicit finiteness on bounded/imbalanced slices `m ≤ K * u`, exact odd-core divisor-split
   equivalence for `n! + (2^r * u_zero)^2 = m^2` (`2 * r + 3 ≤ n - s_2(n)`), and unconditional
   impossibility of `(2^k)! + u^2 = m^2` whenever `1 ≤ k` and `2 ^ (2 ^ (k - 1)) ∣ u`. -/
@[open_question, search_keys "uniform in shift factorial power 2-adic bound" "Erdos Oblath quartic factorial balance" "Dabrowski square shift odd core split"]
def OddPowerTwoAdicConcentrationAndSquareShiftSlices : Prop :=
  (∀ n e : ℕ, 2 ^ e ∣ n.factorial ↔ e ≤ n - binaryDigitSum n) ∧
  (∀ n p r u_zero m : ℕ, 2 ≤ n → 3 ≤ p → p % 2 = 1 → 1 ≤ u_zero → u_zero % 2 = 1 →
    p * r < n - binaryDigitSum n →
    n.factorial + (2 ^ r * u_zero) ^ p = m ^ p →
      2 ^ r ∣ m ∧
        2 ^ (n - binaryDigitSum n - (p - 1) * r) ∣ (m - 2 ^ r * u_zero) ∧
        2 ^ (p * (n - binaryDigitSum n) - p * (p - 1) * r) < n.factorial) ∧
  ((10 : ℕ).factorial + 36 ^ 4 = 48 ^ 4 ∧
    (∀ p u m : ℕ, 3 ≤ p → p % 2 = 1 → 1 ≤ u → u % 2 = 1 →
      ¬ ((10 : ℕ).factorial + u ^ p = m ^ p)) ∧
    (∀ p u m : ℕ, 3 ≤ p → p % 2 = 1 → 1 ≤ u → u % 2 = 1 → 1 ≤ m →
      ¬ ((10 : ℕ).factorial = m ^ p + u ^ p))) ∧
  (∀ n u m : ℕ, 1 ≤ u → n.factorial + u ^ 4 = m ^ 4 →
    m ^ 2 + u ^ 2 ≤ 2 * (Nat.gcd m u) ^ 2 * oneModFourPart n.factorial ∧
      2 ^ (n - binaryDigitSum n) * threeModFourPart n.factorial <
        4 * (Nat.gcd m u) ^ 4 * oneModFourPart n.factorial) ∧
  (OddPrimeShiftedFactorialFinite → QuarticFixedShiftFactorialFinite →
    ∀ k u : ℕ, 3 ≤ k → 1 ≤ u → {n : ℕ | ∃ m : ℕ, n.factorial + u ^ k = m ^ k}.Finite) ∧
  (OddPrimeShiftedFactorialFinite →
    ((∀ k u : ℕ, 2 ≤ k → 1 ≤ u → {n : ℕ | ∃ m : ℕ, n.factorial + u ^ k = m ^ k}.Finite) ↔
      (∀ u : ℕ, 1 ≤ u → {n : ℕ | ∃ m : ℕ, n.factorial + u ^ 2 = m ^ 2}.Finite))) ∧
  (∀ u K : ℕ, 1 ≤ u → 1 ≤ K →
    {n : ℕ | ∃ m : ℕ, m ≤ K * u ∧ n.factorial + u ^ 2 = m ^ 2}.Finite ∧
      ({n : ℕ | ∃ m : ℕ, n.factorial + u ^ 2 = m ^ 2}.Finite ↔
        {n : ℕ | ∃ m : ℕ, K * u < m ∧ n.factorial + u ^ 2 = m ^ 2}.Finite)) ∧
  (∀ n r u_zero : ℕ, 1 ≤ u_zero → u_zero % 2 = 1 → 2 * r + 3 ≤ n - binaryDigitSum n →
    ((∃ m : ℕ, n.factorial + (2 ^ r * u_zero) ^ 2 = m ^ 2) ↔
      ∃ a b : ℕ, a * b = n.factorial / 2 ^ (n - binaryDigitSum n) ∧
        (2 ^ (n - binaryDigitSum n - 2 * r - 2) * a + u_zero = b ∨
          b + u_zero = 2 ^ (n - binaryDigitSum n - 2 * r - 2) * a))) ∧
  (∀ k u : ℕ, 1 ≤ k → 2 ^ (2 ^ (k - 1)) ∣ u → ¬ ∃ m : ℕ, (2 ^ k).factorial + u ^ 2 = m ^ 2)

theorem oddPowerTwoAdicConcentrationAndSquareShiftSlices_proved :
    OddPowerTwoAdicConcentrationAndSquareShiftSlices :=
  ⟨two_pow_dvd_factorial_iff_le_sub_binaryDigitSum,
   fun _ _ _ _ _ hn hp hpo hu huo hr heq =>
     odd_power_general_shift_two_adic_deflated_bound hn hp hpo hu huo hr heq,
   barfield_ten_factorial_quartic_vs_odd_power_impossibility,
   fun _ _ _ hu heq => quartic_shifted_erdos_oblath_mod_four_balance hu heq,
   all_exponents_ge_three_fixed_shift_finite_of_odd_prime_and_quartic,
   all_exponents_shifted_power_finite_iff_square_shifts_of_odd_prime,
   fun _ _ hu hK => dabrowski_square_shift_finite_iff_balanced_cofactors hu hK,
   fun _ _ _ hu1 huo hrV => dabrowski_square_shift_odd_core_split_iff hu1 huo hrV,
   fun _ _ hk hdvd => not_dabrowski_two_pow_factorial_high_even_square_shift hk hdvd⟩

end TruthMines.BrocardRamanujanFactorialSquares
