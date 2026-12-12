/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.Frontier
import TruthMines.NonOverlappingCodes.SmallLengthClassifications
import TruthMines.NonOverlappingCodes.BinaryUpperBounds

/-!
# Settled Theorems and Open Frontier Questions for Non-Overlapping Codes

Records the three main machine-checked advances of `TruthMines.NonOverlappingCodes` together
with two open frontier questions on binary non-overlapping codes:

* `CheeExactBlackburnAlphabetThreshold` (settled): exact determination of the least alphabet
  threshold `q_0(n)` for Blackburn's conjecture on non-overlapping codes for every `n ≥ 2`
  (Chee, `arXiv:2611.28776`, Section IV, Open Problem 1), namely `q_0(n) = 2` for `2 ≤ n ≤ 4`
  and `q_0(n) = n * (⌊n/2⌋ - 2) + ⌈n/2⌉ + 1` for all `n ≥ 5`.
* `CheeLength7And8AllAlphabetClassification` (settled): exact formula for `S_7(q)` and `S_8(q)`
  for every alphabet size `q ≥ 2` and complete characterization of the exceptional sets
  `{2, 3, 4, 5, 10, 11}` (`n = 7`) and `{2, 3, 4, 5, 6, 12, 13, 20}` (`n = 8`) where
  `S_n(q) > B_n(q)` (Chee, `arXiv:2611.28776`, Section IV, Open Problem 2 at `n = 7, 8`).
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
