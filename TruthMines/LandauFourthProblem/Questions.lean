import TruthMines.Frontier
import TruthMines.LandauFourthProblem.GaussianRootsAndGaussReciprocity
import TruthMines.LandauFourthProblem.SymmetricMatrixAndVeroneseKernel
import TruthMines.LandauFourthProblem.ChebyshevHooleyAndExponentPhases
import TruthMines.LandauFourthProblem.DispersionAndParityBarriers

/-!
# Named Questions and Frontier for Landau's Fourth Problem (`p = n² + 1`)

**Landau's fourth problem**—posed by Edmund Landau at the `1912` International Congress of
Mathematicians in Cambridge alongside Goldbach's conjecture, the twin prime conjecture, and
Legendre's conjecture—asks whether there exist infinitely many prime numbers of the form
`p = n² + 1`.

In the literature, the two closest unconditional approximations are:
* **Almost-primes**: Henryk Iwaniec (*Invent. Math.* 47:171–188, 1978) proved that `n² + 1` has at
  most two prime factors (`P₂`) infinitely often.
* **Greatest prime factor `P⁺(n² + h)`**: Chebyshev's logarithmic factorization method combined
  with Kloosterman-sum dispersion and Harman's sieve pushed the infinitely-often lower bound
  `P⁺(n² + 1) ≥ n^ϖ` from Hooley's `1.1001` (1967), Deshouillers–Iwaniec's `1.2024` (1982),
  de la Bretèche–Drappeau's `1.2182` (2020), Merikoski's `1.279` (*J. Eur. Math. Soc.* 25, 2023,
  `arXiv:1908.08816v3`), Pascadi's `1.3` (*Forum Math. Pi* 14, 2026, `arXiv:2404.04239v3`),
  Grimmelt and Merikoski's `1.312` (`arXiv:2505.00493v2`, May 2025, matching Merikoski's 2023
  Selberg-conjecture bound unconditionally), and Li's `1.317` (`arXiv:2406.07575v2`, Theorem 1.1
  and Lemma 2.2, obtaining total `< 0.9993` with the same decomposition).

This module registers the open landmark conjecture `LandauFourthProblemConjecture` alongside four
settled structural, repair, phase-transition, and obstruction theorems under `#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.LandauFourthProblem

/-! ## Open landmark conjecture -/

/-- **Landau's Fourth Problem (`1912` ICM)**:
Are there infinitely many natural numbers `n` such that `n² + 1` is prime? -/
@[open_question, search_keys "Landau's fourth problem" "primes of the form n^2 + 1" "infinitely many primes n^2 + 1" "Gaussian primes horizontal line" "arXiv:2505.00493"]
def LandauFourthProblemConjecture : Prop :=
  {n : ℕ | Nat.Prime (landauQuadratic n)}.Infinite

/-! ## Settled reductions, literature repair, phase transitions, and obstructions -/

/-- **Non-Weakening Decimal/Gaussian-Line Reduction and Composite-Modulus Gauss Correspondence**:
1. Infinitude of primes `n² + 1` is strictly equivalent to infinitude of primes `4m² + 1` restricted
   to the three mod-`5` classes `m % 5 ∈ {0, 2, 3}` (`n ≡ 0, 4, 6 (mod 10)`).
2. For every `n ≥ 1`, `n² + 1` is a rational prime if and only if `n + i` is irreducible along the
   horizontal line `Im(z) = 1` in `ℤ[i]`.
3. For every odd prime `p`, `(ρ₁(p) : ℤ) = 1 + χ₄(p)`.
4. Every root `ν ∈ ℤ` of `ν² + 1 ≡ 0 (mod m)` (`m ≥ 1` arbitrary composite or prime) arises from a
   coprime sum-of-two-squares representation `r² + s² = m` with `m ∣ (r ν + s)` and
   `m ∣ (s ν - r)`. -/
@[open_question, search_keys "Landau fourth problem Gaussian line" "Gauss correspondence n^2 + 1" "Merikoski Lemma 17" "arXiv:1908.08816" "primes of the form 4m^2 + 1"]
def LandauGaussianLineAndGaussReciprocityTheorem : Prop :=
  ({n : ℕ | Nat.Prime (landauQuadratic n)}.Infinite ↔
    {m : ℕ | (m % 5 = 0 ∨ m % 5 = 2 ∨ m % 5 = 3) ∧
      Nat.Prime (evenQuarterLandauQuadratic m)}.Infinite) ∧
  (∀ n : ℕ, 1 ≤ n →
    (Nat.Prime (landauQuadratic n) ↔ Irreducible (gaussianHorizontalLine (n : ℤ)))) ∧
  (∀ p : ℕ, ∀ hp : Nat.Prime p, p ≠ 2 →
    (haveI : NeZero p := ⟨hp.ne_zero⟩
     (quadRootCount 1 p : ℤ) = 1 + chiFourInt p)) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ ν : ℤ, (m : ℤ) ∣ ν ^ 2 + 1 →
    ∃ r s : ℤ,
      IsCoprime r s ∧
      r ^ 2 + s ^ 2 = (m : ℤ) ∧
      (m : ℤ) ∣ (r * ν + s) ∧
      (m : ℤ) ∣ (s * ν - r))

/-- Proof of `LandauGaussianLineAndGaussReciprocityTheorem`. -/
theorem landauGaussianLineAndGaussReciprocityTheorem_proved :
    LandauGaussianLineAndGaussReciprocityTheorem :=
  ⟨infinite_landauPrimes_iff_infinite_decimalFilteredPrimes,
   fun _ hn => natPrime_landauQuadratic_iff_irreducible_gaussianHorizontalLine hn,
   fun _ hp hodd => quadRootCount_one_odd_prime hp hodd,
   fun _ hm _ hdvd => exists_coprime_sq_add_sq_of_dvd_sq_add_one hm hdvd⟩

/-- **Refutation and Exact Veronese Resultant Repair of Grimmelt–Merikoski Proposition 4.1**
(`arXiv:2505.00493v2`, page 8):
1. The quartic form `u₂² - 2 u₁ u₃` written in Proposition 4.1 of `arXiv:2505.00493v2` fails the
   claimed modular divisibility `q ∣ F(w₁, z₂)` already at `h = 1, q = 5`.
2. Replacing `2` by `4`, the Veronese resultant `u₂² - 4 u₁ u₃` satisfies unconditional `SL₂(ℤ)`
   coset divisibility `q ∣ veroneseHeegnerQuartic fLeft fRight` for every `q ∈ ℤ` (requiring no
   coprimality or squarefreeness hypothesis).
3. For all positive-definite symmetric integer forms of discriminant `h > 0`,
   `veroneseHeegnerQuartic fLeft fRight = 0 ↔ fLeft = fRight`, and every off-diagonal pair
   `fLeft ≠ fRight` satisfies the sharp lower bound
   `4 * h + 1 ≤ veroneseHeegnerQuartic fLeft fRight`. -/
@[open_question, search_keys "Grimmelt Merikoski Proposition 4.1" "arXiv:2505.00493" "Heegner automorphic kernel quartic" "Veronese resultant symmetric forms"]
def GrimmeltMerikoskiVeroneseKernelRepairTheorem : Prop :=
  (∃ (fLeft fRight : SymTwoForm ℤ) (g : SpecialLinearTwo ℤ),
    fLeft ≠ fRight ∧
    fLeft.discriminant = 1 ∧
    fRight.discriminant = 1 ∧
    (5 : ℤ) ∣ (symCongruenceAction g fLeft).botRight ∧
    (5 : ℤ) ∣ (symCongruenceAction g fRight).botRight ∧
    ¬ ((5 : ℤ) ∣ misprintedHeegnerQuartic fLeft fRight) ∧
    ((5 : ℤ) ∣ veroneseHeegnerQuartic fLeft fRight)) ∧
  (∀ (q : ℤ) (g : SpecialLinearTwo ℤ) (fLeft fRight : SymTwoForm ℤ),
    q ∣ (symCongruenceAction g fLeft).botRight →
    q ∣ (symCongruenceAction g fRight).botRight →
    q ∣ veroneseHeegnerQuartic fLeft fRight) ∧
  (∀ h : ℤ, 0 < h →
    (∀ fLeft fRight : SymTwoForm ℤ,
      fLeft.discriminant = h →
      fRight.discriminant = h →
      0 < fLeft.botRight →
      0 < fRight.botRight →
      (veroneseHeegnerQuartic fLeft fRight = 0 ↔ fLeft = fRight) ∧
        (fLeft ≠ fRight → 4 * h + 1 ≤ veroneseHeegnerQuartic fLeft fRight)) ∧
    (∃ fLeft fRight : SymTwoForm ℤ,
      fLeft ≠ fRight ∧
      fLeft.discriminant = h ∧
      fRight.discriminant = h ∧
      0 < fLeft.botRight ∧
      0 < fRight.botRight ∧
      veroneseHeegnerQuartic fLeft fRight = 4 * h + 1))

/-- Proof of `GrimmeltMerikoskiVeroneseKernelRepairTheorem`. -/
theorem grimmeltMerikoskiVeroneseKernelRepairTheorem_proved :
    GrimmeltMerikoskiVeroneseKernelRepairTheorem :=
  ⟨misprintedHeegnerQuartic_counterexample,
   fun _ g fL fR hL hR => dvd_veroneseHeegnerQuartic_of_common_slTwo_coset g fL fR hL hR,
   fun _ hh => veroneseHeegnerQuartic_zero_iff_and_sharp_offDiag_lower_bound hh⟩

/-- **Pascadi Type I Selberg-Threshold and Grimmelt–Merikoski Spectral-Gap Cancellation Law**:
1. Pascadi's exponential-phase large-sieve Type I exponent reaches the full `1 / 2` ceiling iff
   `α ≤ 5 / 4` (for all `0 < θ < 2 / 5`) and strictly dominates Merikoski's Type I exponent on
   `1 < α < 1 / (2 θ)`.
2. Grimmelt and Merikoski's physical-space `SL₂(ℤ)` Type I and Type II error exponents rewrite as
   `1 - (1/2 - δ_I)(1 - 2 θ)` and `max(1 - (β - (α - 1))/2, 1 - ((2 - α - 3 β)/4)(1 - 2 θ))`,
   achieving power saving `< 1` across `δ_I < 1 / 2` and `α - 1 < β < (2 - α) / 3` for **every**
   spectral gap `0 ≤ θ < 1 / 2`. -/
@[open_question, search_keys "greatest prime factor of n^2 + 1" "arXiv:2404.04239" "arXiv:2505.00493" "Pascadi exceptional Maass forms" "Grimmelt Merikoski spectral gap"]
def LandauGreatestPrimeFactorSpectralCancellationTheorem : Prop :=
  (∀ alpha theta : ℝ, 0 < theta → theta < 2 / 5 →
    (pascadiTypeOneLevel alpha theta = 1 / 2 ↔ alpha ≤ 5 / 4)) ∧
  (∀ deltaI theta : ℝ, 0 ≤ theta → theta < 1 / 2 →
    (deltaI + 1 / 2 + theta * (1 - 2 * deltaI) < 1 ↔ deltaI < 1 / 2)) ∧
  (∀ alpha beta theta : ℝ, 0 ≤ theta → theta < 1 / 2 →
    ((alpha - beta + 1) / 2 < 1 ∧
      (alpha - beta) / 4 + beta + 1 / 2 + theta * ((2 - alpha - 3 * beta) / 2) < 1 ↔
      alpha - 1 < beta ∧ beta < (2 - alpha) / 3))

/-- Proof of `LandauGreatestPrimeFactorSpectralCancellationTheorem`. -/
theorem landauGreatestPrimeFactorSpectralCancellationTheorem_proved :
    LandauGreatestPrimeFactorSpectralCancellationTheorem :=
  ⟨pascadiTypeOne_selberg_threshold_and_dominance.1,
   grimmeltMerikoski_spectral_gap_cancellation.2.1,
   grimmeltMerikoski_spectral_gap_cancellation.2.2.2⟩

/-- **Bilinear Type II Extinction at `5 / 4`, Hard `√31 / 4` Linear-Sieve Ceiling, and Parity
Obstruction**:
1. Every known or level-averaged bilinear Type II interval for `n² + 1` vanishes identically for
   `α ≥ 5 / 4` across `0 ≤ θ ≤ 1 / 3`.
2. The linear-sieve upper density equals `4` at `α = 1` (`4×` overshoot), pure Type I linear
   sieving saturates below `√(3 / 2) < 5 / 4`, and any post-`5 / 4` linear-sieve tail with PNT
   floor `≥ 1 / 4` on `[1, 5 / 4]` is hard-capped at `ϖ < √31 / 4 < 7 / 5 < 2` (and `< √33 / 4 <
   3 / 2` even with `0` cost on `[1, 5 / 4]`).
3. Every divisor-sum sieve truncated at `D < X` is blind between primes `r > D` and `D`-rough
   `P₂` semiprimes `p q` (`p, q > D`). -/
@[open_question, search_keys "Landau fourth problem parity barrier" "Type II bilinear ceiling five quarters" "linear sieve factor four barrier" "Iwaniec P_2 semiprime blindness"]
def LandauDispersionLinearSieveAndParityBarriersTheorem : Prop :=
  (∀ alpha theta : ℝ, 0 ≤ theta → theta ≤ 1 / 3 → 5 / 4 ≤ alpha →
    merikoskiTypeTwoSqfreeTop alpha theta ≤ alpha - 1 ∧
      merikoskiLevelAveragedTypeTwoTop alpha theta ≤ alpha - 1 ∧
      pascadiTypeTwoSqfreeTop alpha theta ≤ alpha - 1 ∧
      grimmeltMerikoskiTypeTwoTop alpha ≤ alpha - 1) ∧
  (∀ theta : ℝ, theta ≠ 1 / 2 → linearSieveUpperDensity 1 theta = 4) ∧
  (∀ varpi : ℝ, 0 ≤ varpi →
    (2 * (varpi ^ 2 - 1) < 1 ↔ varpi < Real.sqrt (3 / 2)) ∧ Real.sqrt (3 / 2) < 5 / 4) ∧
  (∀ subCost varpi : ℝ, 1 / 4 ≤ subCost → 0 ≤ varpi →
    subCost + 2 * (varpi ^ 2 - (5 / 4 : ℝ) ^ 2) < 1 →
      varpi < Real.sqrt 31 / 4 ∧ Real.sqrt 31 / 4 < 7 / 5) ∧
  (∀ (levelD r p q : ℕ), 1 ≤ levelD →
    Nat.Prime r → Nat.Prime p → Nat.Prime q →
    levelD < r → levelD < p → levelD < q →
    ∀ lambdaWeight : ℕ → ℝ,
      truncatedDivisorSieveWeight levelD lambdaWeight r =
        truncatedDivisorSieveWeight levelD lambdaWeight (p * q))

/-- Proof of `LandauDispersionLinearSieveAndParityBarriersTheorem`. -/
theorem landauDispersionLinearSieveAndParityBarriersTheorem_proved :
    LandauDispersionLinearSieveAndParityBarriersTheorem :=
  ⟨fun _ _ h0 h1 ha => bilinearTypeTwo_extinction_at_five_quarters h0 h1 ha,
   linearSieve_factor_four_and_hard_ceilings.1,
   linearSieve_factor_four_and_hard_ceilings.2.2.1,
   linearSieve_factor_four_and_hard_ceilings.2.2.2.1,
   fun _ _ _ _ hD hr hp hq hrD hpD hqD lw =>
     (roughSemiprime_divisor_sieve_blindness hD hr hp hq hrD hpD hqD lw).2.2⟩

end TruthMines.LandauFourthProblem
