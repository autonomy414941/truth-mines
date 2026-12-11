import TruthMines.Frontier
import TruthMines.SingmasterConjecture.DefsAndColumnDecomposition
import TruthMines.SingmasterConjecture.FibonacciCollisionsAndInteriorSharpness
import TruthMines.SingmasterConjecture.TenBillionCutoffAndCentralBinomialCensus
import TruthMines.SingmasterConjecture.MethodBarriersAndLocalObstructions

/-!
# Named Questions and Frontier for Singmaster's Conjecture

This module registers the formally verified non-weakening reductions, finite-cutoff classifications,
sharpness families, and analytic/local obstructions for Singmaster's conjecture (1971), alongside
the genuinely open frontier questions they isolate:

## Settled reductions, finite classifications, and method barriers

* `SingmasterBoundaryStripEquivalenceReduction`:
  Given any eventual uniform interior bound `(interiorRegionSolutionSet W t).card ≤ bInt` for
  `t ≥ tInt` (as established with `bInt = 4` on `W(n) = ⌈exp((log n)^(2/3 + ε))⌉` by
  Matomäki, Radziwiłł, Shao, Tao, and Teräväinen, `arXiv:2106.03335`), full
  `SingmasterBoundedMultiplicity` is strictly equivalent (`↔`) to bounded multiplicity on the
  boundary strip `nontrivialBoundaryStripSet W t`.
* `MatomakiRadziwillShaoTaoTeravainenInteriorSharpness`:
  For any sublinear boundary width `W` satisfying `3 * W n ≤ n` for `n ≥ nThreshold`, there exist
  arbitrarily large integers `t` having at least `4` interior solutions in
  `interiorRegionSolutionSet W t` and at least `6` total Pascal solutions (via the Lind–Singmaster
  infinite Fibonacci family), proving that the MRSTT interior bound `≤ 4` is unconditionally best
  possible.
* `SingmasterTenBillionAndCentralBinomialCensus`:
  Complete classification across `2 ≤ t ≤ 10^10` (`N(t) ≤ 8`, `5 ≤ N(t) ↔ t ∈ {120, 210, 1540,
  3003, 7140, 11628, 24310}`, `7 ≤ N(t) ↔ t = 3003`, and `N(t) ≠ 5 ∧ N(t) ≠ 7`) together with
  exact multiplicity `N(C(2m, m)) = 3` for all `2 ≤ m ≤ 34` (`C(68, 34) > 2.84 × 10^19`).
* `VinogradovKorobovAndGRHKummerPrimeScaleBarrier`:
  Neither unconditional Vinogradov–Korobov prime-sum saving `cVK * x^3 / L^2` below
  `cVK * (log m)^3 < η * (log n)^2` nor conditional GRH square-root cancellation `x / 2 - log log n`
  below `log m < 2 * (log log n + η)` admits any valid prime scale `x = log P ∈ (0, log n]` for
  non-Archimedean Kummer-carry detection.
* `AllModuliMultiColumnPascalCongruenceBarrier`:
  For every modulus `M ≥ 2`, column count `R`, row height `NZero`, and multiplier `v ≥ 1`,
  simultaneous strict left-half congruences `Nat.choose (rowOf k) k ≡ M * v [MOD M]` hold across
  every column `1 ≤ k ≤ R` above row `NZero`, obstructing any finite CRT congruence bound on
  boundary-column multiplicity.

## Open frontier questions

* `SingmasterBoundedMultiplicityQuestion`:
  Singmaster's 1971 conjecture `∃ B, ∀ t ≥ 2, pascalMultiplicity t ≤ B`.
* `SingmasterEightCeilingQuestion`:
  Singmaster's explicit ceiling `∀ t ≥ 2, pascalMultiplicity t ≤ 8` (attained uniquely up to `10^10`
  by `t = 3003`).
* `DeWegerLeftHalfBoundaryCollisionFinitenessQuestion`:
  Finiteness of distinct non-trivial left-half column collisions `2 ≤ k₁ < k₂` with `2 * k₁ ≤ n₁`,
  `2 * k₂ ≤ n₂`, and `Nat.choose n₁ k₁ = Nat.choose n₂ k₂` outside the Lind–Singmaster Fibonacci
  family.
* `CentralBinomialMultiplicityThreeQuestion`:
  Whether `pascalMultiplicity (Nat.choose (2 * m) m) = 3` holds for every `m ≥ 2` (settled for
  `2 ≤ m ≤ 34`).
-/

set_option autoImplicit false

namespace TruthMines.SingmasterConjecture

/-! ## Settled reductions, finite classifications, and method barriers -/

/-- **Non-Weakening Boundary-Strip Equivalence Reduction (MRSTT Remark 1.5)**:
Under any eventual interior multiplicity bound `(interiorRegionSolutionSet W t).card ≤ bInt`
(`t ≥ tInt`), `SingmasterBoundedMultiplicity` is strictly equivalent (`↔`) to a uniform bound on
`(nontrivialBoundaryStripSet W t).card` across `t ≥ 2`. -/
@[open_question, search_keys "Singmaster conjecture" "Pascal triangle boundary strip" "Matomaki Radziwill Shao Tao Teravainen"]
def SingmasterBoundaryStripEquivalenceReduction : Prop :=
  ∀ (W : ℕ → ℕ) (bInt tInt : ℕ),
    (∀ t : ℕ, tInt ≤ t → (interiorRegionSolutionSet W t).card ≤ bInt) →
      (SingmasterBoundedMultiplicity ↔
        ∃ bBd : ℕ, ∀ t : ℕ, 2 ≤ t → (nontrivialBoundaryStripSet W t).card ≤ bBd)

theorem singmasterBoundaryStripEquivalenceReduction_proved :
    SingmasterBoundaryStripEquivalenceReduction :=
  fun W _ _ hInt => singmasterBoundedMultiplicity_iff_boundaryStrip_of_interiorBound W hInt

/-- **Unconditional Sharpness of the MRSTT Interior Four-Solution Bound (`arXiv:2106.03335`)**:
For every sublinear boundary width `W : ℕ → ℕ` with `3 * W n ≤ n` (`n ≥ nThreshold`) and every
cutoff `T : ℕ`, there exists `t ≥ T` with `4 ≤ (interiorRegionSolutionSet W t).card` and
`6 ≤ pascalMultiplicity t`. -/
@[open_question, search_keys "Singmaster conjecture" "Repeated binomial coefficients and Fibonacci numbers" "Lind Singmaster" "interior Pascal triangle"]
def MatomakiRadziwillShaoTaoTeravainenInteriorSharpness : Prop :=
  ∀ (W : ℕ → ℕ) (nThreshold : ℕ),
    (∀ n : ℕ, nThreshold ≤ n → 3 * W n ≤ n) →
      ∀ T : ℕ, ∃ t : ℕ,
        T ≤ t ∧ 4 ≤ (interiorRegionSolutionSet W t).card ∧ 6 ≤ pascalMultiplicity t

theorem matomakiRadziwillShaoTaoTeravainenInteriorSharpness_proved :
    MatomakiRadziwillShaoTaoTeravainenInteriorSharpness :=
  fun W _ hSub T => mrstt_interior_four_bound_sharp W hSub T

/-- **Certified `10^10` Multiplicity Classification and `m ≤ 34` Central Binomial Census**:
Every `2 ≤ t ≤ 10^10` satisfies `N(t) ≤ 8`, `5 ≤ N(t) ↔ t ∈ {120, 210, 1540, 3003, 7140, 11628,
24310}`, `7 ≤ N(t) ↔ t = 3003`, and `N(t) ≠ 5 ∧ N(t) ≠ 7`; moreover `N(C(2m, m)) = 3` for all
`2 ≤ m ≤ 34`. -/
@[open_question, search_keys "Singmaster conjecture" "Equal binomial coefficients" "de Weger" "3003" "central binomial multiplicity"]
def SingmasterTenBillionAndCentralBinomialCensus : Prop :=
  (∀ t : ℕ, 2 ≤ t → t ≤ tenBillionBound →
    pascalMultiplicity t ≤ 8 ∧
      (5 ≤ pascalMultiplicity t ↔ t ∈ highMultiplicitySevenSet) ∧
      (7 ≤ pascalMultiplicity t ↔ t = 3003) ∧
      pascalMultiplicity t ≠ 5 ∧
      pascalMultiplicity t ≠ 7) ∧
  (∀ m : ℕ, 2 ≤ m → m ≤ 34 → pascalMultiplicity (Nat.choose (2 * m) m) = 3)

theorem singmasterTenBillionAndCentralBinomialCensus_proved :
    SingmasterTenBillionAndCentralBinomialCensus :=
  ⟨fun _ htTwo htLe => ten_billion_multiplicity_classification htTwo htLe,
   fun _ hmTwo hmHi => pascalMultiplicity_centralChoose_eq_three hmTwo hmHi⟩

/-- **Vinogradov–Korobov `2/3`-Exponent and Conditional GRH `(log n)^2` Prime-Scale Barriers**:
No admissible prime scale `x = log P ∈ (0, L]` exists for Vinogradov–Korobov Kummer-carry detection
when `cVK * logM^3 < eta * L^2` (`logM < (1 - cVK) * L + eta`), nor for GRH square-root prime-sum
cancellation when `logM < 2 * (logLogN + eta)`. -/
@[open_question, search_keys "Singmaster conjecture" "Vinogradov exponential sum" "Kummer theorem carries" "arXiv:2106.03335"]
def VinogradovKorobovAndGRHKummerPrimeScaleBarrier : Prop :=
  (∀ cVK L logM eta x : ℝ,
    0 < cVK → 0 < L → 0 ≤ logM →
      cVK * logM ^ 3 < eta * L ^ 2 →
      logM < (1 - cVK) * L + eta →
      ¬ AdmissibleVinogradovPrimeScale cVK L logM eta x) ∧
  (∀ L logLogN logM eta x : ℝ,
    logM < 2 * (logLogN + eta) →
      ¬ AdmissibleGRHPrimeScale L logLogN logM eta x)

theorem vinogradovKorobovAndGRHKummerPrimeScaleBarrier_proved :
    VinogradovKorobovAndGRHKummerPrimeScaleBarrier :=
  ⟨fun _ _ _ _ _ hcVK hL hlogM hSub hTop =>
    no_admissibleVinogradovPrimeScale_below_twoThirds_threshold hcVK hL hlogM hSub hTop,
   fun _ _ _ _ _ hSub =>
    no_admissibleGRHPrimeScale_below_logSquared_threshold hSub⟩

/-- **Universal All-Moduli Arbitrary-Column Simultaneous Pascal Congruence Barrier**:
For every modulus `M ≥ 2`, column count `R : ℕ`, row cutoff `NZero : ℕ`, and multiplier `v ≥ 1`,
`2 ≤ M * v` and there exists `rowOf : ℕ → ℕ` such that every column `1 ≤ k ≤ R` simultaneously
satisfies `NZero ≤ rowOf k`, `2 * k < rowOf k`, and
`Nat.choose (rowOf k) k ≡ M * v [MOD M]`. -/
@[open_question, search_keys "Singmaster conjecture" "binomial coefficients modulo m" "Chinese remainder obstruction" "Pascal column periodicity"]
def AllModuliMultiColumnPascalCongruenceBarrier : Prop :=
  ∀ (M R NZero v : ℕ), 2 ≤ M → 1 ≤ v →
    2 ≤ M * v ∧
      ∃ rowOf : ℕ → ℕ,
        ∀ k : ℕ, 1 ≤ k → k ≤ R →
          NZero ≤ rowOf k ∧
            2 * k < rowOf k ∧
            Nat.ModEq M (Nat.choose (rowOf k) k) (M * v)

theorem allModuliMultiColumnPascalCongruenceBarrier_proved :
    AllModuliMultiColumnPascalCongruenceBarrier :=
  fun _ _ _ _ hM hv => unbounded_local_multiplicity_across_arbitrary_columns hM hv

/-! ## Open frontier questions -/

/-- **Singmaster's Conjecture (1971)**:
Does there exist an absolute constant `B : ℕ` such that every integer `t ≥ 2` occurs at most `B`
times as a binomial coefficient `C(n, k)` (`1 ≤ k < n`) in Pascal's triangle? -/
@[open_question, search_keys "Singmaster's conjecture" "How often does an integer occur as a binomial coefficient" "Singmaster 1971"]
def SingmasterBoundedMultiplicityQuestion : Prop :=
  SingmasterBoundedMultiplicity

/-- **Singmaster's Explicit Multiplicity-Eight Ceiling**:
Does every integer `t ≥ 2` satisfy `pascalMultiplicity t ≤ 8` (attained by `t = 3003`, which is
verified in `ten_billion_multiplicity_classification` to be the unique integer `2 ≤ t ≤ 10^10`
with `pascalMultiplicity t ≥ 7`)? -/
@[open_question, search_keys "Singmaster's conjecture" "3003" "multiplicity 8" "Pascal's triangle"]
def SingmasterEightCeilingQuestion : Prop :=
  SingmasterEightCeiling

/-- **De Weger Non-Fibonacci Left-Half Boundary Collision Finiteness**:
Are there only finitely many integers `t ≥ 2` outside the Lind–Singmaster infinite Fibonacci
family (`lindEntry i`, `i ≥ 1`) that admit two distinct non-trivial left-half binomial
representations `Nat.choose n₁ k₁ = t = Nat.choose n₂ k₂` with `2 ≤ k₁ < k₂`, `2 * k₁ ≤ n₁`,
and `2 * k₂ ≤ n₂`?
(Verified in `ten_billion_multiplicity_classification` to consist strictly of the five sporadic
values `{120, 210, 1540, 7140, 24310}` together with the first two Lind–Singmaster terms `3003`
and `11628` across `2 ≤ t ≤ 10^10`, and shown by
`eventual_pascalMultiplicity_le_eight_of_single_boundary_and_mrstt` to imply eventual `N(t) ≤ 8`
when combined with MRSTT's interior bound.) -/
@[open_question, search_keys "Equal binomial coefficients" "de Weger" "Blom" "Singmaster Fibonacci collisions"]
def DeWegerLeftHalfBoundaryCollisionFinitenessQuestion : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    (∀ i : ℕ, 1 ≤ i → t ≠ lindEntry i) →
      ∀ (nOne kOne nTwo kTwo : ℕ),
        2 ≤ kOne → kOne < kTwo → 2 * kOne ≤ nOne → 2 * kTwo ≤ nTwo →
          Nat.choose nOne kOne = t → Nat.choose nTwo kTwo ≠ t

/-- **Central Binomial Exact Multiplicity-Three Conjecture**:
Does every central binomial coefficient `Nat.choose (2 * m) m` (`m ≥ 2`) occur exactly `3` times
in Pascal's triangle (namely at `(2m, m)`, `(C(2m, m), 1)`, and `(C(2m, m), C(2m, m) - 1)`), as
verified through `m = 34` (`C(68, 34) > 2.84 × 10^19`) in
`pascalMultiplicity_centralChoose_eq_three`? -/
@[open_question, search_keys "central binomial coefficient" "Singmaster conjecture" "multiplicity 3" "choose(2m, m)"]
def CentralBinomialMultiplicityThreeQuestion : Prop :=
  ∀ m : ℕ, 2 ≤ m → pascalMultiplicity (Nat.choose (2 * m) m) = 3

end TruthMines.SingmasterConjecture
