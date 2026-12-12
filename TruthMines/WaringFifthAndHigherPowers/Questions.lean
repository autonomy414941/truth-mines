import TruthMines.Frontier
import TruthMines.WaringFifthAndHigherPowers.Defs
import TruthMines.WaringFifthAndHigherPowers.SingularSeriesDescentObstructions
import TruthMines.WaringFifthAndHigherPowers.ExactPositivePowerAnchors
import TruthMines.WaringFifthAndHigherPowers.FifthPowerDicksonAscentAndEisensteinReduction

/-!
# Named Questions and Frontier for Waring's Problem for Fifth and Higher Powers (`G(k)` and `G(1, k)`)

This module registers the formally settled theorems and open frontier questions for Waring's
problem (`G(k)`) and Zenkin–Benfield–Lippard's exact positive-power constant (`G(1, k)`) across
exponents `k ≥ 5`:

* **Open frontier questions**:
  - `WaringFifthPowerAsymptoticSixConjecture`: `G(5) ≤ 6` (`WaringAsymptoticBound 5 6`; best known
    upper bound `G(5) ≤ 17`, Vaughan & Wooley 1995; lower bound `G(5) ≥ 6`).
  - `BenfieldLippardFifthPowerThresholdConjecture`: Benfield & Lippard Conjecture 5.2
    (`arXiv:2404.08193v2`, March 2025): every integer `n > 87918` is a sum of at most `17`
    positive fifth powers (`IsSumOfAtMostPowers 5 17 n`).
  - `WaringSixthPowerExactNineConjecture`: `G(6) ≤ 9` (`WaringAsymptoticBound 6 9`; matching our
    machine-checked `9`-adic descent lower bound `G(6) ≥ 9`; best known `G(6) ≤ 24`).
  - `WaringHigherPowerLinearAsymptoticConjecture`: linear asymptotic growth `G(k) = O(k)` across
    all exponents `k ≥ 2` (currently best known `G(k) ≤ ⌈k (log k + 4.20032)⌉`, Brüdern & Wooley 2023).
* **Settled questions**:
  - `ShortWindowExactPositiveWaringBoundsHigherPowers`: short-window homogeneous splitting transfer
    for `G(1, k)`, the new primitive `(6, 3, 4)` sixth-power identity `11^6 + 88^6 + 90^6 = 21^6 + 74^6 + 78^6 + 92^6`,
    improved `G(1, k)` bounds for `k = 7, 8, 9` (`≤ 38, 48, 62`, lowering Benfield–Lippard Table 1's
    `40, 51, 64`), and the first explicit `G(1, k)` anchors and upper bounds in the literature for
    `10 ≤ k ≤ 15` (`d = 18, 21, 42, 52, 46, 46`, yielding `G(1, k) ≤ 73, 84, 114, 133, 136, 145`
    under Brüdern–Wooley `G(k)` bounds).
  - `EisensteinFifthPowerSubFourFifthsCompressionAndThresholdObstructions`: unconditional all-`N`
    `O(N^(7/10))` six-fifth-power gap compression (`N ≥ 6144`, breaking classical `O(N^(4/5))`
    Dickson greedy gaps), sharpness of the `87918` threshold in Benfield–Lippard Conjecture 5.2
    and `223` for `g(5) = 37`, and universal `mod 3`, equal-center `25`-adic (with varied-center
    escape), and single-block `mod 11` Eisenstein obstructions.
  - `SingularSeriesInfiniteDescentAndSimplexLowerBounds`: unconditional combinatorial simplex lower
    bound `G(k) ≥ k + 1` (`k ≥ 2`), dyadic descent lower bound `G(2^r * m) ≥ 2^(r + 2)` (`r ≥ 2`),
    odd-prime totient descent lower bound `G(p^r * (p - 1) * m) ≥ p^(r + 1)` (`(p, r, m) ≠ (3, 0, 1)`),
    and monotonicity transfer `G(k) ≤ G(1, k)`.
-/

set_option autoImplicit false

namespace TruthMines.WaringFifthAndHigherPowers

/-! ## Open frontier questions -/

/-- **Waring's Problem for Fifth Powers (`G(5) = 6` Conjecture):**
Is every sufficiently large positive integer representable as a sum of at most `6` positive fifth
powers (`WaringAsymptoticBound 5 6`)? -/
@[open_question, search_keys "Waring's problem fifth powers" "G(5) = 6" "Vaughan Wooley fifth powers 17" "WaringAsymptoticBound 5"]
def WaringFifthPowerAsymptoticSixConjecture : Prop :=
  WaringAsymptoticBound 5 6

/-- **Benfield–Lippard Fifth-Power Threshold Conjecture (`arXiv:2404.08193v2`, Conjecture 5.2):**
Is every integer strictly greater than `87918` representable as a sum of at most `17` positive
fifth powers (`IsSumOfAtMostPowers 5 17 n`)? -/
@[open_question, search_keys "Integers that are not the Sum of Positive Powers" "2404.08193" "87918 fifth powers" "Conjecture 5.2 seventeen fifth powers"]
def BenfieldLippardFifthPowerThresholdConjecture : Prop :=
  ∀ n : ℕ, 87918 < n → IsSumOfAtMostPowers 5 17 n

/-- **Waring's Problem for Sixth Powers (`G(6) = 9` Conjecture):**
Is every sufficiently large positive integer representable as a sum of at most `9` positive sixth
powers (`WaringAsymptoticBound 6 9`), matching the `9`-adic singular-series lower bound `G(6) ≥ 9`? -/
@[open_question, search_keys "Waring's problem sixth powers" "G(6) = 9" "Vaughan Wooley sixth powers 24" "WaringAsymptoticBound 6"]
def WaringSixthPowerExactNineConjecture : Prop :=
  WaringAsymptoticBound 6 9

/-- **Linear Asymptotic Waring Constant Conjecture (`G(k) = O(k)`):**
Does there exist an absolute constant `C : ℕ` such that `G(k) ≤ C * k` (`WaringAsymptoticBound k (C * k)`)
for every exponent `k ≥ 2`? -/
@[open_question, search_keys "Waring's problem for larger powers" "Brudern Wooley G(k) linear" "crelle-2023-0072" "asymptotic Waring constant O(k)"]
def WaringHigherPowerLinearAsymptoticConjecture : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → WaringAsymptoticBound k (C * k)

/-! ## Settled questions -/

/-- **Short-Window Homogeneous Splitting Anchors and Improved / First Explicit `G(1, k)` Upper Bounds
(`7 ≤ k ≤ 15`):**
1. Primitive `(6, 3, 4)` sixth-power identity `11^6 + 88^6 + 90^6 = 21^6 + 74^6 + 78^6 + 92^6`;
2. Improved `G(1, k)` bounds for `k = 7, 8, 9` (`G(1, 7) ≤ 38`, `G(1, 8) ≤ 48`, `G(1, 9) ≤ 62`
   under Brüdern–Wooley's `G(7) ≤ 31`, `G(8) ≤ 39`, `G(9) ≤ 47`, lowering Benfield & Lippard
   `arXiv:2404.08193v2` Table 1's `40, 51, 64`);
3. Unconditional universal exact-power anchors and first explicit `G(1, k)` upper bounds in the
   literature for `k = 10, 11, 12, 13, 14, 15` (`d = 18, 21, 42, 52, 46, 46`, giving
   `G(1, 10) ≤ 73`, `G(1, 11) ≤ 84`, `G(1, 12) ≤ 114`, `G(1, 13) ≤ 133`, `G(1, 14) ≤ 136`,
   and `G(1, 15) ≤ 145` under Brüdern–Wooley `G(k)` bounds). -/
@[open_question, search_keys "Zenkin G(1, k) Waring's problem" "2404.08193 Table 1" "Benfield Lippard Section 12" "exact sums of positive tenth powers"]
def ShortWindowExactPositiveWaringBoundsHigherPowers : Prop :=
  (IsSumOfPositivePowers 6 3 995846858345 ∧ IsSumOfPositivePowers 6 4 995846858345) ∧
  (WaringAsymptoticBound 7 31 → ExactPositiveWaringAsymptoticBound 7 38) ∧
  (WaringAsymptoticBound 8 39 → ExactPositiveWaringAsymptoticBound 8 48) ∧
  (WaringAsymptoticBound 9 47 → ExactPositiveWaringAsymptoticBound 9 62) ∧
  ((∃ nStar : ℕ, ∀ u : ℕ, 18 ≤ u → u ≤ 226 → IsSumOfPositivePowers 10 u nStar) ∧
   (WaringAsymptoticBound 10 55 → ExactPositiveWaringAsymptoticBound 10 73)) ∧
  ((∃ nStar : ℕ, ∀ u : ℕ, 21 ≤ u → u ≤ 328 → IsSumOfPositivePowers 11 u nStar) ∧
   (WaringAsymptoticBound 11 63 → ExactPositiveWaringAsymptoticBound 11 84)) ∧
  ((∃ nStar : ℕ, ∀ u : ℕ, 42 ≤ u → u ≤ 815 → IsSumOfPositivePowers 12 u nStar) ∧
   (WaringAsymptoticBound 12 72 → ExactPositiveWaringAsymptoticBound 12 114)) ∧
  ((∃ nStar : ℕ, ∀ u : ℕ, 52 ≤ u → u ≤ 1111 → IsSumOfPositivePowers 13 u nStar) ∧
   (WaringAsymptoticBound 13 81 → ExactPositiveWaringAsymptoticBound 13 133)) ∧
  ((∃ nStar : ℕ, ∀ u : ℕ, 46 ≤ u → u ≤ 1173 → IsSumOfPositivePowers 14 u nStar) ∧
   (WaringAsymptoticBound 14 90 → ExactPositiveWaringAsymptoticBound 14 136)) ∧
  ((∃ nStar : ℕ, ∀ u : ℕ, 46 ≤ u → u ≤ 1314 → IsSumOfPositivePowers 15 u nStar) ∧
   (WaringAsymptoticBound 15 99 → ExactPositiveWaringAsymptoticBound 15 145))

/-- Unconditional pure-kernel proof of `ShortWindowExactPositiveWaringBoundsHigherPowers`. -/
theorem shortWindowExactPositiveWaringBoundsHigherPowers_proved :
    ShortWindowExactPositiveWaringBoundsHigherPowers :=
  ⟨⟨sixth_power_primitive_three_four_collision.1, sixth_power_primitive_three_four_collision.2.1⟩,
   seventh_power_exact_waring_bound_bruedern_wooley,
   eighth_power_exact_waring_bound_bruedern_wooley,
   ninth_power_exact_waring_bound_bruedern_wooley,
   ⟨tenth_power_universal_anchor.2.2, tenth_power_exact_waring_bound_bruedern_wooley⟩,
   ⟨eleventh_power_universal_anchor.2.2, eleventh_power_exact_waring_bound_bruedern_wooley⟩,
   ⟨twelfth_power_universal_anchor.2.2, twelfth_power_exact_waring_bound_bruedern_wooley⟩,
   ⟨thirteenth_power_universal_anchor.2.2, thirteenth_power_exact_waring_bound_bruedern_wooley⟩,
   ⟨fourteenth_power_universal_anchor.2.2, fourteenth_power_exact_waring_bound_bruedern_wooley⟩,
   ⟨fifteenth_power_universal_anchor.2.2, fifteenth_power_exact_waring_bound_bruedern_wooley⟩⟩

/-- **Unconditional `O(N^(7/10))` Eisenstein Six-Fifth-Power Gap Compression, Conjecture 5.2
Sharp Threshold Certificate, and Local Eisenstein Obstructions:**
1. Every integer `N ≥ 6144` lies in `[6 u^5, 34 u^5]` for some `u ≥ 4` and within
   `420 * u^3 * u.sqrt + 458 * u^3 = O(N^(7/10))` above a sum of `6` nonnegative fifth powers;
2. `87918` is not a sum of at most `17` fifth powers while admitting an exact `18`-fifth-power
   representation (sharpness of Benfield–Lippard Conjecture 5.2), and `223` requires `37` fifth powers;
3. Every finite sum of Eisenstein zero-sum six-fifth-power blocks (even with arbitrary distinct
   centers) is divisible by `3`; every equal-center `m`-block sum with `¬ (5 ∣ m)` satisfies
   `5 ∣ S → 25 ∣ S` (escaped by two varied centers); and single blocks avoid `±4 (mod 11)`. -/
@[open_question, search_keys "Eisenstein biquadratic fifth powers" "sub-four-fifths fifth power gap compression" "Loeschian norm Waring fifth powers" "87918 sharp threshold fifth powers"]
def EisensteinFifthPowerSubFourFifthsCompressionAndThresholdObstructions : Prop :=
  (∀ N : ℕ, 6144 ≤ N →
    ∃ u E : ℕ, 4 ≤ u ∧ 6 * u ^ 5 ≤ N ∧ N ≤ 34 * u ^ 5 ∧
      IsSumOfAtMostPowers 5 6 E ∧ E ≤ N ∧
      N - E ≤ 420 * u ^ 3 * u.sqrt + 458 * u ^ 3) ∧
  (¬ IsSumOfAtMostPowers 5 17 87918 ∧ IsSumOfPositivePowers 5 18 87918) ∧
  (¬ IsSumOfAtMostPowers 5 36 223 ∧ IsSumOfPositivePowers 5 37 223) ∧
  (∀ blocks : List (ℤ × ℤ × ℤ),
    (3 : ℤ) ∣ (blocks.map (fun b => eisensteinFifthBlock b.1 b.2.1 b.2.2)).sum) ∧
  (∀ (u : ℤ) (pairs : List (ℤ × ℤ)), ¬ ((5 : ℤ) ∣ (pairs.length : ℤ)) →
    (5 : ℤ) ∣ (pairs.map (fun p => eisensteinFifthBlock u p.1 p.2)).sum →
    (25 : ℤ) ∣ (pairs.map (fun p => eisensteinFifthBlock u p.1 p.2)).sum) ∧
  (∀ u v₁ v₂ : ℤ,
    eisensteinFifthBlock u v₁ v₂ % 11 ≠ 4 ∧ eisensteinFifthBlock u v₁ v₂ % 11 ≠ 7)

/-- Unconditional pure-kernel proof of `EisensteinFifthPowerSubFourFifthsCompressionAndThresholdObstructions`. -/
theorem eisensteinFifthPowerSubFourFifthsCompressionAndThresholdObstructions_proved :
    EisensteinFifthPowerSubFourFifthsCompressionAndThresholdObstructions :=
  ⟨fun _ hN => fifth_power_global_seven_tenths_compression hN,
   conjecture_five_two_sharp_threshold_witness,
   wieferich_chen_thirtyseven_sharp_witness,
   eisenstein_multiblock_universal_mod_three_obstruction,
   eisenstein_equal_center_ramified_twentyfive_obstruction,
   eisenstein_single_block_mod_eleven_obstruction⟩

/-- **Unconditional Singular-Series Infinite-Descent and Simplex Lower Bounds on `G(k)` and `G(1, k)`:**
1. Combinatorial simplex bound `G(k) ≥ k + 1` for every `k ≥ 2`;
2. Dyadic descent bound `G(2^r * m) ≥ 2^(r + 2)` for every `r ≥ 2` and `m ≥ 1`;
3. Odd-prime totient descent bound `G(p^r * (p - 1) * m) ≥ p^(r + 1)` for every odd prime `p`,
   `r ≥ 0`, and `m ≥ 1` with `(p, r, m) ≠ (3, 0, 1)`;
4. Monotonicity transfer `ExactPositiveWaringAsymptoticBound k s → WaringAsymptoticBound k s` (`1 ≤ s`). -/
@[open_question, search_keys "singular series lower bounds G(k)" "Kempner Hardy Littlewood G(2^r) >= 2^(r+2)" "Waring lower bound p^(r+1)" "simplex lower bound G(k) >= k + 1"]
def SingularSeriesInfiniteDescentAndSimplexLowerBounds : Prop :=
  (∀ k : ℕ, 2 ≤ k → ¬ WaringAsymptoticBound k k) ∧
  (∀ r m : ℕ, 2 ≤ r → 1 ≤ m → ¬ WaringAsymptoticBound (2 ^ r * m) (2 ^ (r + 2) - 1)) ∧
  (∀ p r m : ℕ, p.Prime → 3 ≤ p → 1 ≤ m → ¬ (p = 3 ∧ r = 0 ∧ m = 1) →
    ¬ WaringAsymptoticBound (p ^ r * (p - 1) * m) (p ^ (r + 1) - 1)) ∧
  (∀ k s : ℕ, 1 ≤ s → ExactPositiveWaringAsymptoticBound k s → WaringAsymptoticBound k s)

/-- Unconditional pure-kernel proof of `SingularSeriesInfiniteDescentAndSimplexLowerBounds`. -/
theorem singularSeriesInfiniteDescentAndSimplexLowerBounds_proved :
    SingularSeriesInfiniteDescentAndSimplexLowerBounds :=
  ⟨fun _ hk => not_waringAsymptoticBound_self hk,
   fun _ _ hr hm => not_waringAsymptoticBound_dyadic hr hm,
   fun _ _ _ hp hp3 hm hne => not_waringAsymptoticBound_odd_prime_totient hp hp3 hm hne,
   fun _ _ hs hex => waringAsymptoticBound_of_exactPositiveWaringAsymptoticBound hs hex⟩

end TruthMines.WaringFifthAndHigherPowers
