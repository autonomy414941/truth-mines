/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.NonOverlappingCodes.SmallLengthClassifications
import TruthMines.NonOverlappingCodes.BinaryUpperBounds
import TruthMines.NonOverlappingCodes.Length10Classifications
import TruthMines.NonOverlappingCodes.ExceptionalDensity

/-!
# Settled Theorems and Open Frontier Questions for Non-Overlapping Codes

Records the six main machine-checked advances of `TruthMines.NonOverlappingCodes` together
with two open frontier questions on non-overlapping codes:

* `CheeExactBlackburnAlphabetThreshold` (settled): exact determination of the least alphabet
  threshold `q_0(n)` for Blackburn's conjecture on non-overlapping codes for every `n ≥ 2`
  (Chee, `arXiv:2611.28776`, Section IV, Open Problem 1), namely `q_0(n) = 2` for `2 ≤ n ≤ 4`
  and `q_0(n) = n * (⌊n/2⌋ - 2) + ⌈n/2⌉ + 1` for all `n ≥ 5`.
* `CheeSubThresholdMultiBandDichotomy` (settled): general all-`n` multi-band sub-threshold
  dichotomy for Chee's Open Problem 2 (`SubThresholdBands.lean`), establishing `⌊n/2⌋ - 1`
  explicit disjoint bands of sub-threshold exceptional alphabets where `S_n(q) > B_n(q)`,
  `⌊n/2⌋ - 2` explicit disjoint sub-threshold Blackburn-optimal plateaus where `q < q_0(n)` yet
  `S_n(q) = B_n(q)`, and the two-sided quadratic sandwich
  `n^2 / 8 + O(n) ≤ |ℰ_n| ≤ 7 n^2 / 24 + O(n)`.
* `CheeExceptionalAlphabetDensityQuestion` (settled): exact determination of the asymptotic
  quadratic density `lim_{n → ∞} |ℰ_n| / n^2 = 1 / 6` of Chee's Open Problem 2 exceptional
  alphabet set (`MultiWordShiftLowerBound.lean`, `ExceptionalDensity.lean`), establishing the
  explicit non-asymptotic bounds
  `n^2 / 6 - 5 n (⌊√n⌋ + 1) ≤ |ℰ_n| ≤ n^2 / 6 + 9 n (⌊√(n ⌊√n⌋ + 1)⌋ + 1)` for all `n ≥ 6`.
* `CheeLength7And8AllAlphabetClassification` (settled): exact formula for `S_7(q)` and `S_8(q)`
  for every alphabet size `q ≥ 2` and complete characterization of the exceptional sets
  `{2, 3, 4, 5, 10, 11}` (`n = 7`) and `{2, 3, 4, 5, 6, 12, 13, 20}` (`n = 8`).
* `CheeLength9And10AllAlphabetClassification` (settled): exact formula for `S_9(q)` and `S_{10}(q)`
  for every alphabet size `q ≥ 2` via half-horizon bilinear duality (`HalfHorizonDuality.lean`)
  and complete characterization of the multi-band exceptional sets
  `ℰ_9 = {2, 3, 4, 5, 6, 7, 13, 14, 15, 23}` (3 bands) and
  `ℰ_{10} = {2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35}` (4 bands).
* `BinaryNonOverlappingLength30To35UpperBounds` (settled): six improved upper bounds on binary
  non-overlapping code sizes `S_{30}(2) ≤ 10,887,222`, `S_{31}(2) ≤ 21,060,859`,
  `S_{32}(2) ≤ 40,785,147`, `S_{33}(2) ≤ 79,061,627`, `S_{34}(2) ≤ 153,405,402`, and
  `S_{35}(2) ≤ 297,921,980` via the boundary-aware `K = 3` dyadic tail bound
  `T(ρ) ≥ (19/32) ρ (m ρ^n - b)`.
* `BinaryNonOverlapping30ExactQuestion` (open): whether the Stanovnik–Moškon–Mraz construction
  of size `7,555,935` is optimal at the smallest unsettled binary block length `n = 30`.
* `BinaryNonOverlappingScaledLimitQuestion` (open): Blackburn's question (`arXiv:2611.21913`)
  on whether the scaled binary asymptotic density `lim_{n → ∞} n · 2^{-n} · S_n(2)` exists.
-/

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-- **Exact Alphabet Threshold `q_0(n)` for Blackburn's Conjecture (Chee Open Problem 1)**:
for every block length `n ≥ 2`, `blackburnThreshold n` (`= 2` for `2 ≤ n ≤ 4`, and
`n * (n / 2 - 2) + (n + 1) / 2 + 1` for `n ≥ 5`) is the exact least integer `q_0 ≥ 2` such that
`maxNonOverlappingCard q n = blackburnBound n q` holds for all `q ≥ q_0`. -/
@[open_question, search_keys "non-overlapping codes" "cross-bifix-free codes"
  "Blackburn's conjecture" "Yeow Meng Chee" "2611.28776" "alphabet threshold"]
def CheeExactBlackburnAlphabetThreshold : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsLeast {q0 : ℕ | 2 ≤ q0 ∧ ∀ q : ℕ, q0 ≤ q →
      maxNonOverlappingCard q n = blackburnBound n q} (blackburnThreshold n)

theorem cheeExactBlackburnAlphabetThreshold_proved :
    CheeExactBlackburnAlphabetThreshold :=
  fun _ hn => isLeast_blackburnThreshold hn

/-- **General All-`n` Sub-Threshold Multi-Band Dichotomy and Quadratic Bounds on `|ℰ_n|`
(Chee Open Problem 2)**: for all `n ≥ 6`, `S_n(q) > B_n(q)` holds on the initial band
`2 ≤ q ≤ n - 2` and on every higher window `[b n - ⌊n/2⌋, b(n - 1) - 1]` (`2 ≤ b ≤ ⌊n/2⌋ - 1`;
note that the lower endpoint `b n - ⌊n/2⌋` is a sufficient general bound rather than always sharp,
e.g. `q = 13` at `n = 9` and `q = 14` at `n = 10` are also exceptional), whereas
`q < q_0(n)` and `S_n(q) = B_n(q)` hold on every plateau
`[b(n - 1), min(b(n + 1), (b + 1)(n - 2) - 1)]` (`1 ≤ b ≤ ⌊n/2⌋ - 2`), sandwiching `|ℰ_n|`
quadratically between `(n - 3) + (⌊n/2⌋ - 2)(⌊n/2⌋ - 1) / 2` and
`q_0(n) - 2 - ∑_{b=1}^{⌊n/2⌋ - 2} min(2b + 1, n - b - 2)`. -/
@[open_question, search_keys "non-overlapping codes" "cross-bifix-free codes"
  "Blackburn's conjecture" "Yeow Meng Chee" "2611.28776" "Open Problem 2" "exceptional alphabets"]
def CheeSubThresholdMultiBandDichotomy : Prop :=
  (∀ n q : ℕ, 5 ≤ n → 2 ≤ q → q ≤ n - 2 →
    blackburnBound n q < maxNonOverlappingCard q n) ∧
  (∀ n b q : ℕ, 6 ≤ n → 2 ≤ b → b ≤ n / 2 - 1 →
    b * n - n / 2 ≤ q → q ≤ b * (n - 1) - 1 →
    blackburnBound n q < maxNonOverlappingCard q n) ∧
  (∀ n b q : ℕ, 6 ≤ n → 1 ≤ b → b ≤ n / 2 - 2 →
    b * (n - 1) ≤ q → q ≤ min (b * (n + 1)) ((b + 1) * (n - 2) - 1) →
    q < blackburnThreshold n ∧ maxNonOverlappingCard q n = blackburnBound n q) ∧
  (∀ n : ℕ, 6 ≤ n →
    (n - 3) + (n / 2 - 2) * (n / 2 - 1) / 2 ≤ (exceptionalAlphabets n).card ∧
    (exceptionalAlphabets n).card +
      ∑ b ∈ Finset.Icc 1 (n / 2 - 2), min (2 * b + 1) (n - b - 2) ≤
      blackburnThreshold n - 2)

theorem cheeSubThresholdMultiBandDichotomy_proved :
    CheeSubThresholdMultiBandDichotomy :=
  ⟨fun _ _ hn hq2 hqn => maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two hn hq2 hqn,
   fun _ _ _ hn hb2 hb_hi hlo hhi =>
     maxNonOverlappingCard_gt_blackburnBound_of_band hn hb2 hb_hi hlo hhi,
   fun _ _ _ hn hb1 hb_hi hlo hhi =>
     maxNonOverlappingCard_eq_blackburnBound_of_plateau hn hb1 hb_hi hlo hhi,
   fun _ hn => card_exceptionalAlphabets_bounds hn⟩

/-- **Complete All-Alphabet Classifications of `S_7(q)` and `S_8(q)` (Chee Open Problem 2 at
`n = 7, 8`)**: exact values `S_7(q) = exactMaxCard7 q` and `S_8(q) = exactMaxCard8 q` for all
`q ≥ 2`, and exact characterization of all exceptional alphabets where `S_n(q) > B_n(q)`. -/
@[open_question, search_keys "non-overlapping codes" "cross-bifix-free codes"
  "Blackburn's conjecture" "2611.28776" "S_7(q)" "S_8(q)"]
def CheeLength7And8AllAlphabetClassification : Prop :=
  (∀ q : ℕ, 2 ≤ q →
    maxNonOverlappingCard q 7 = exactMaxCard7 q ∧
    (blackburnBound 7 q < maxNonOverlappingCard q 7 ↔
      q ∈ ({2, 3, 4, 5, 10, 11} : Finset ℕ))) ∧
  (∀ q : ℕ, 2 ≤ q →
    maxNonOverlappingCard q 8 = exactMaxCard8 q ∧
    (blackburnBound 8 q < maxNonOverlappingCard q 8 ↔
      q ∈ ({2, 3, 4, 5, 6, 12, 13, 20} : Finset ℕ)))

theorem cheeLength7And8AllAlphabetClassification_proved :
    CheeLength7And8AllAlphabetClassification :=
  ⟨fun _ hq => ⟨maxNonOverlappingCard_7_eq hq, maxNonOverlappingCard_7_gt_blackburnBound_iff hq⟩,
   fun _ hq => ⟨maxNonOverlappingCard_8_eq hq, maxNonOverlappingCard_8_gt_blackburnBound_iff hq⟩⟩

/-- **Complete All-Alphabet Classifications of `S_9(q)` and `S_{10}(q)` (Chee Open Problem 2 at
`n = 9, 10`)**: exact values `S_9(q) = exactMaxCard9 q` and `S_{10}(q) = exactMaxCard10 q` for
every `q ≥ 2`, and complete characterization of the multi-band exceptional alphabet sets
`ℰ_9 = {2, 3, 4, 5, 6, 7, 13, 14, 15, 23}` and
`ℰ_{10} = {2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35}`. -/
@[open_question, search_keys "non-overlapping codes" "cross-bifix-free codes"
  "Blackburn's conjecture" "2611.28776" "S_9(q)" "S_10(q)" "exceptional alphabets"]
def CheeLength9And10AllAlphabetClassification : Prop :=
  (∀ q : ℕ, 2 ≤ q →
    maxNonOverlappingCard q 9 = exactMaxCard9 q ∧
    (blackburnBound 9 q < maxNonOverlappingCard q 9 ↔
      q ∈ ({2, 3, 4, 5, 6, 7, 13, 14, 15, 23} : Finset ℕ))) ∧
  exceptionalAlphabets 9 = {2, 3, 4, 5, 6, 7, 13, 14, 15, 23} ∧
  (∀ q : ℕ, 2 ≤ q →
    maxNonOverlappingCard q 10 = exactMaxCard10 q ∧
    (blackburnBound 10 q < maxNonOverlappingCard q 10 ↔
      q ∈ ({2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35} : Finset ℕ))) ∧
  exceptionalAlphabets 10 = {2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35}

theorem cheeLength9And10AllAlphabetClassification_proved :
    CheeLength9And10AllAlphabetClassification :=
  ⟨fun _ hq => ⟨maxNonOverlappingCard_9_eq hq, maxNonOverlappingCard_9_gt_blackburnBound_iff hq⟩,
   exceptionalAlphabets_9_eq,
   fun _ hq => ⟨maxNonOverlappingCard_10_eq hq, maxNonOverlappingCard_10_gt_blackburnBound_iff hq⟩,
   exceptionalAlphabets_10_eq⟩

/-- **Six Improved Binary Non-Overlapping Code Upper Bounds (`30 ≤ n ≤ 35`)**:
`S_{30}(2) ≤ 10,887,222`, `S_{31}(2) ≤ 21,060,859`, `S_{32}(2) ≤ 40,785,147`,
`S_{33}(2) ≤ 79,061,627`, `S_{34}(2) ≤ 153,405,402`, and `S_{35}(2) ≤ 297,921,980`. -/
@[open_question, search_keys "binary non-overlapping codes" "cross-bifix-free codes"
  "Simon R. Blackburn" "2611.21913" "OEIS A265326" "10887222"]
def BinaryNonOverlappingLength30To35UpperBounds : Prop :=
  maxNonOverlappingCard 2 30 ≤ 10887222 ∧
  maxNonOverlappingCard 2 31 ≤ 21060859 ∧
  maxNonOverlappingCard 2 32 ≤ 40785147 ∧
  maxNonOverlappingCard 2 33 ≤ 79061627 ∧
  maxNonOverlappingCard 2 34 ≤ 153405402 ∧
  maxNonOverlappingCard 2 35 ≤ 297921980

theorem binaryNonOverlappingLength30To35UpperBounds_proved :
    BinaryNonOverlappingLength30To35UpperBounds :=
  ⟨maxBinaryNonOverlapping_30_le,
   maxBinaryNonOverlapping_31_le,
   maxBinaryNonOverlapping_32_le,
   maxBinaryNonOverlapping_33_le,
   maxBinaryNonOverlapping_34_le,
   maxBinaryNonOverlapping_35_le⟩

/-- **Asymptotic Quadratic Density of Exceptional Alphabets for Blackburn's Conjecture**
(Chee Open Problem 2, `arXiv:2611.28776`, Section IV): settled with exact limit
`lim_{n → ∞} |ℰ_n| / n^2 = 1 / 6` (`tendsto_exceptionalAlphabets_density`), via wide multi-word
level-2 shift exceptional bands (`MultiWordShiftLowerBound.lean`) and extended sub-threshold
Blackburn plateaus (`ExceptionalDensity.lean`). -/
@[open_question, search_keys "non-overlapping codes" "Blackburn's conjecture"
  "Yeow Meng Chee" "2611.28776" "Open Problem 2" "exceptional alphabet density"]
def CheeExceptionalAlphabetDensityQuestion : Prop :=
  ∃ c : ℝ,
    Filter.Tendsto
      (fun n : ℕ => ((exceptionalAlphabets n).card : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds c)

theorem cheeExceptionalAlphabetDensityQuestion_proved :
    CheeExceptionalAlphabetDensityQuestion :=
  ⟨(1 : ℝ) / 6, tendsto_exceptionalAlphabets_density⟩

/-- **Exact Maximum Size of a Binary Non-Overlapping Code of Length `30`**:
Stanovnik, Moškon, and Mraz (2024) determined `S_n(2)` exactly for all `n ≤ 29` and constructed
a length-`30` binary non-overlapping code of size `7,555,935` (`7,555,935 ≤ S_{30}(2) ≤ 10,887,222`).
Whether `S_{30}(2) = 7,555,935` holds remains open. -/
@[open_question, search_keys "binary non-overlapping codes" "cross-bifix-free codes"
  "Stanovnik" "OEIS A265326" "7555935"]
def BinaryNonOverlapping30ExactQuestion : Prop :=
  maxNonOverlappingCard 2 30 = 7555935

/-- **Existence of the Scaled Asymptotic Density of Binary Non-Overlapping Codes**
(Blackburn, `arXiv:2611.21913`): whether `lim_{n → ∞} n · 2^{-n} · S_n(2)` converges to a
definite real constant `c`. -/
@[open_question, search_keys "binary non-overlapping codes" "cross-bifix-free codes"
  "Simon R. Blackburn" "2611.21913" "asymptotic constant"]
def BinaryNonOverlappingScaledLimitQuestion : Prop :=
  ∃ c : ℝ, Filter.Tendsto
    (fun n : ℕ => (n : ℝ) * (maxNonOverlappingCard 2 n : ℝ) / (2 : ℝ) ^ n)
    Filter.atTop (nhds c)

end TruthMines.NonOverlappingCodes
