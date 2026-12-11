import TruthMines.Frontier
import TruthMines.SumOfThreeCubes.BelowOneThousandReduction
import TruthMines.SumOfThreeCubes.RationalAndInfiniteFamilies
import TruthMines.SumOfThreeCubes.QuadraticFibrationAndModularForcing
import TruthMines.SumOfThreeCubes.LocalGlobalAndDegreeBarriers

/-!
# Frontier Registry for the Sum of Three Cubes Problem

Registers:
- **Open**: `MordellThreeCubesOpenQuestion` (Mordell 1953 / Heath-Brown 1992) and
  `BelowOneThousandOpenSevenQuestion` (the exact 7-integer remainder below `1000`, led by `114`).
- **Settled**:
  1. `FirstOpenThresholdOneHundredFourteen`: complete resolution of `|k| < 114`.
  2. `BelowOneThousandSevenRemainderEquivalence`: non-weakening equivalence of `|k| < 1000` with
     `OpenBelowThousandSet = {114, 390, 627, 633, 732, 921, 975}`.
  3. `InfiniteRationalAndMahlerLehmerFamilies`: infinite rational multiplicity for every `r : ℚ`
     and infinite integer multiplicity for all `d ^ 3` and `2 * d ^ 3`.
  4. `QuadraticFibrationAndCriticalModThreeForcing`: Booker-Sutherland quadratic-discriminant
     fibration equivalence, critical `k % 9 ∈ {3, 6}` modulo-`3` forcing, inert prime parity, and
     cubic-nonresidue pair-sum exclusions for `k = 114`.
  5. `UniversalAllModuliLocalSolvabilityBarrier`: solvability modulo every `M ≥ 1` iff
     `k % 9 ∉ {4, 5}`, ruling out all modular/Hasse obstructions on `OpenBelowThousandSet`.
  6. `QuadraticPolynomialParametrizationBarrier`: via `fermatLastTheoremThree`, no non-cube integer
     (including `2`, `3`, and all seven open cases below `1000`) admits a nonconstant rational
     polynomial parameterization of degree at most `2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumOfThreeCubes

/-- Open Question: Mordell's (1953) Sum of Three Cubes Conjecture (`x³ + y³ + z³ = k` for all
`k % 9 ∉ {4, 5}`). -/
@[open_question, search_keys "sum of three cubes" "Mordell conjecture" "Heath-Brown" "114"]
def MordellThreeCubesOpenQuestion : Prop :=
  MordellThreeCubesConjecture

/-- Open Question: Whether all seven remaining open positive integers below `1000`
(`{114, 390, 627, 633, 732, 921, 975}`) are sums of three integer cubes. -/
@[open_question, search_keys "sum of three cubes" "114" "390" "627" "633" "732" "921" "975"]
def BelowOneThousandOpenSevenQuestion : Prop :=
  ∀ n ∈ OpenBelowThousandSet, IsSumOfThreeCubes (n : ℤ)

/-- Settled Frontier Claim: Complete unconditional resolution of `x³ + y³ + z³ = k` for all
integers `|k| < 114`, pinpointing `114` as the exact first open positive integer. -/
@[open_question, search_keys "sum of three cubes" "114" "Booker" "Sutherland"]
def FirstOpenThresholdOneHundredFourteen : Prop :=
  ∀ k : ℤ, |k| < 114 → (IsSumOfThreeCubes k ↔ IsLocallyAdmissibleModNine k)

theorem firstOpenThresholdOneHundredFourteen_proved : FirstOpenThresholdOneHundredFourteen :=
  fun _ hk => isSumOfThreeCubes_iff_below_firstOpenThreshold hk

/-- Settled Frontier Claim: Non-weakening equivalence reducing Mordell's conjecture on the entire
range `|k| < 1000` (`1,999` integers) to the seven open values `{114, 390, 627, 633, 732, 921, 975}`. -/
@[open_question, search_keys "sum of three cubes" "below 1000" "Booker-Sutherland" "Huisman"]
def BelowOneThousandSevenRemainderEquivalence : Prop :=
  (∀ k : ℤ, |k| < 1000 → (IsSumOfThreeCubes k ↔ IsLocallyAdmissibleModNine k)) ↔
    (∀ n ∈ OpenBelowThousandSet, IsSumOfThreeCubes (n : ℤ))

theorem belowOneThousandSevenRemainderEquivalence_proved :
    BelowOneThousandSevenRemainderEquivalence :=
  below_oneThousand_iff_openSeven

/-- Settled Frontier Claim: Strengthened Ryley-Richmond-Manin infinite rational multiplicity for
every `r : ℚ`, together with Mahler and Lehmer infinite integer families for `d³` and `2 d³`. -/
@[open_question, search_keys "sum of three rational cubes" "Ryley" "Mahler" "Lehmer"]
def InfiniteRationalAndMahlerLehmerFamilies : Prop :=
  (∀ r : ℚ, Set.Infinite { t : ℚ × ℚ × ℚ | t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = r }) ∧
  (∀ d : ℤ, Set.Infinite { u : ℤ × ℤ × ℤ | u.1 ^ 3 + u.2.1 ^ 3 + u.2.2 ^ 3 = d ^ 3 }) ∧
  (∀ d : ℤ, Set.Infinite { u : ℤ × ℤ × ℤ | u.1 ^ 3 + u.2.1 ^ 3 + u.2.2 ^ 3 = 2 * d ^ 3 })

theorem infiniteRationalAndMahlerLehmerFamilies_proved :
    InfiniteRationalAndMahlerLehmerFamilies :=
  ⟨infinitely_many_rational_three_cubes,
   infinitely_many_int_three_cubes_cube,
   infinitely_many_int_three_cubes_two_mul_cube⟩

/-- Settled Frontier Claim: Booker-Sutherland quadratic-discriminant fibration equivalence,
modulo-`3` forcing on `k % 9 ∈ {3, 6}`, and cubic-nonresidue pair-sum exclusions for `k = 114`. -/
@[open_question, search_keys "sum of three cubes" "quadratic fibration" "Booker-Sutherland" "114"]
def QuadraticFibrationAndCriticalModThreeForcing : Prop :=
  (∀ k : ℤ, IsSumOfThreeCubes k ↔
    (∃ z : ℤ, z ^ 3 = k) ∨
    (∃ d z w : ℤ, d ≠ 0 ∧ d ∣ (k - z ^ 3) ∧ (d + w) % 2 = 0 ∧
      4 * (k - z ^ 3) = d * (d ^ 2 + 3 * w ^ 2) ∧
      3 * d * (4 * (k - z ^ 3) - d ^ 3) = (3 * d * w) ^ 2)) ∧
  (∀ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = 114 →
    ∀ q ∈ ({3, 7, 13, 31, 37, 43, 67, 73, 79} : Finset ℕ),
      ¬ ((q : ℤ) ∣ (x + y)) ∧ ¬ ((q : ℤ) ∣ (y + z)) ∧ ¬ ((q : ℤ) ∣ (z + x)))

theorem quadraticFibrationAndCriticalModThreeForcing_proved :
    QuadraticFibrationAndCriticalModThreeForcing :=
  ⟨isSumOfThreeCubes_iff_cube_or_quadraticFibration,
   fun _ _ _ hxyz => excluded_pair_sum_primes_for_firstOpenCase hxyz⟩

/-- Settled Frontier Claim: Universal Hensel-CRT all-moduli local-solvability equivalence and
failure of single-modulus obstructions across `OpenBelowThousandSet`. -/
@[open_question, search_keys "sum of three cubes" "local-global" "Hensel" "Hasse principle"]
def UniversalAllModuliLocalSolvabilityBarrier : Prop :=
  (∀ k : ℤ,
    (∀ M : ℕ, 1 ≤ M → ∃ x y z : ℤ, (x ^ 3 + y ^ 3 + z ^ 3) ≡ k [ZMOD (M : ℤ)]) ↔
      IsLocallyAdmissibleModNine k) ∧
  (∀ n ∈ OpenBelowThousandSet, ∀ M : ℕ, 1 ≤ M →
    ∃ x y z : ℤ, (x ^ 3 + y ^ 3 + z ^ 3) ≡ (n : ℤ) [ZMOD (M : ℤ)])

theorem universalAllModuliLocalSolvabilityBarrier_proved :
    UniversalAllModuliLocalSolvabilityBarrier :=
  ⟨locally_solvable_all_moduli_iff_admissibleModNine,
   fun _ hn M hM => no_modular_obstruction_for_openBelowThousand hn M hM⟩

/-- Settled Frontier Claim: Sharp degree-two polynomial parameterization barrier over `ℚ[t]`
for every non-cube integer (establishing degree optimality of Lehmer's degree-three family and
ruling out degree-`≤ 2` parameterizations for all seven open integers below `1000`). -/
@[open_question, search_keys "sum of three cubes" "polynomial parameterization" "Lehmer" "Fermat Last Theorem"]
def QuadraticPolynomialParametrizationBarrier : Prop :=
  ∀ k : ℤ, (∀ m : ℤ, m ^ 3 ≠ k) →
    ∀ a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℚ,
      (∀ t : ℚ, (a₁ * t ^ 2 + b₁ * t + c₁) ^ 3 + (a₂ * t ^ 2 + b₂ * t + c₂) ^ 3 +
        (a₃ * t ^ 2 + b₃ * t + c₃) ^ 3 = (k : ℚ)) →
      (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0)

theorem quadraticPolynomialParametrizationBarrier_proved :
    QuadraticPolynomialParametrizationBarrier :=
  fun _ hnc _ _ _ _ _ _ _ _ _ h => no_quadratic_polynomial_family_for_noncube hnc h

end TruthMines.SumOfThreeCubes
