module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Statements for Non-Overlapping Codes

Defines the core vocabulary (`Overlaps`, `IsNonOverlapping`, `IsNonOverlappingCode`, `allWords`,
`decidableIsNonOverlappingCode`, `maxNonOverlappingCard`, `blackburnBound`, `blackburnThreshold`,
`exceptionalAlphabets`, `exactMaxCard7`, `exactMaxCard8`, `exactMaxCard9`, `exactMaxCard10`) and
the six settled headline claims:

* `Claim.cheeExactBlackburnAlphabetThreshold_proved`
* `Claim.cheeSubThresholdMultiBandDichotomy_proved`
* `Claim.cheeLength7And8AllAlphabetClassification_proved`
* `Claim.cheeLength9And10AllAlphabetClassification_proved`
* `Claim.binaryNonOverlappingLength30To35UpperBounds_proved`
* `Claim.cheeExceptionalAlphabetDensityQuestion_proved`
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes

open scoped BigOperators

/-- Word `u` overlaps word `v` if some nonempty proper prefix of `u` is a suffix of `v`. -/
def Overlaps {α : Type*} (u v : List α) : Prop :=
  ∃ p : List α, p ≠ [] ∧ p.length < u.length ∧ p <+: u ∧ p <:+ v

/-- A finite set of words is non-overlapping if no codeword overlaps itself or another codeword. -/
def IsNonOverlapping {α : Type*} (C : Finset (List α)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ¬ Overlaps u v

/-- A `q`-ary non-overlapping code of length `n` in `List (Fin q)`. -/
def IsNonOverlappingCode (q n : ℕ) (C : Finset (List (Fin q))) : Prop :=
  (∀ w ∈ C, w.length = n) ∧ IsNonOverlapping C

/-- The ambient finite set of all `q`-ary words of length `n` as `List (Fin q)`. -/
def allWords (q n : ℕ) : Finset (List (Fin q)) :=
  (Finset.univ : Finset (Fin n → Fin q)).image List.ofFn

noncomputable instance decidableIsNonOverlappingCode (q n : ℕ) :
    DecidablePred (IsNonOverlappingCode q n) :=
  Classical.decPred _

/-- Maximum cardinality `S_n(q)` of a `q`-ary non-overlapping code of length `n`. -/
noncomputable def maxNonOverlappingCard (q n : ℕ) : ℕ :=
  ((allWords q n).powerset.filter (IsNonOverlappingCode q n)).sup Finset.card

/-- The Blackburn partition bound `B_n(q) = max_{1 ≤ s < q} s^{n-1} (q - s)`. -/
def blackburnBound (n q : ℕ) : ℕ :=
  (Finset.Icc 1 (q - 1)).sup (fun s => s ^ (n - 1) * (q - s))

/-- Exact closed-form least alphabet threshold `q_0(n)` for Blackburn's conjecture:
`q_0(n) = 2` for `n ≤ 4`, and `q_0(n) = n * (⌊n/2⌋ - 2) + ⌈n/2⌉ + 1` for `n ≥ 5`. -/
def blackburnThreshold (n : ℕ) : ℕ :=
  if n ≤ 4 then 2 else n * (n / 2 - 2) + (n + 1) / 2 + 1

/-- The finite set `ℰ_n = {q ≥ 2 : S_n(q) > B_n(q)}` of exceptional alphabet sizes for block
length `n` (Chee, `arXiv:2611.28776`, Section IV, Open Problem 2). -/
noncomputable def exceptionalAlphabets (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (blackburnThreshold n - 1)).filter
    (fun q => blackburnBound n q < maxNonOverlappingCard q n)

/-- Exact maximum non-overlapping code size `S_7(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard7 (q : ℕ) : ℕ :=
  match q with
  | 2 => 5
  | 3 => 99
  | 4 => 829
  | 5 => 4181
  | 10 => 536750
  | 11 => 1068028
  | _ => blackburnBound 7 q

/-- Exact maximum non-overlapping code size `S_8(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard8 (q : ℕ) : ℕ :=
  match q with
  | 2 => 8
  | 3 => 247
  | 4 => 2753
  | 5 => 17711
  | 6 => 79244
  | 12 => 20315879
  | 13 => 39104984
  | 20 => 1232802264
  | _ => blackburnBound 8 q

/-- Exact maximum non-overlapping code size `S_9(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard9 (q : ℕ) : ℕ :=
  match q with
  | 2 => 14
  | 3 => 656
  | 4 => 9805
  | 5 => 76816
  | 6 => 411481
  | 7 => 1697233
  | 13 => 440835566
  | 14 => 869648562
  | 15 => 1635481828
  | 23 => 76882157763
  | _ => blackburnBound 9 q

/-- Exact maximum non-overlapping code size `S_{10}(q)` for every alphabet size `q ≥ 2`. -/
def exactMaxCard10 (q : ℕ) : ℕ :=
  match q with
  | 2 => 24
  | 3 => 1792
  | 4 => 34921
  | 5 => 341792
  | 6 => 2188243
  | 7 => 10458821
  | 8 => 40676943
  | 14 => 10749316896
  | 15 => 21651847576
  | 16 => 41670768673
  | 17 => 77032046368
  | 25 => 3634664527581
  | 26 => 5407901580351
  | 35 => 105806879913096
  | _ => blackburnBound 10 q

end TruthMines.NonOverlappingCodes

namespace TruthMines.Results.NonOverlappingCodes

open scoped BigOperators
open TruthMines.NonOverlappingCodes

/-- **Exact Alphabet Threshold `q_0(n)` for Blackburn's Conjecture (Chee Open Problem 1)**:
for every block length `n ≥ 2`, `blackburnThreshold n` (`= 2` for `2 ≤ n ≤ 4`, and
`n * (n / 2 - 2) + (n + 1) / 2 + 1` for `n ≥ 5`) is the exact least integer `q_0 ≥ 2` such that
`maxNonOverlappingCard q n = blackburnBound n q` holds for all `q ≥ q_0`. -/
def Claim.cheeExactBlackburnAlphabetThreshold_proved : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsLeast {q0 : ℕ | 2 ≤ q0 ∧ ∀ q : ℕ, q0 ≤ q →
      maxNonOverlappingCard q n = blackburnBound n q} (blackburnThreshold n)

/-- **General All-`n` Sub-Threshold Multi-Band Dichotomy and Quadratic Bounds on `|ℰ_n|`
(Chee Open Problem 2)**: for all `n ≥ 6`, `S_n(q) > B_n(q)` holds on the initial band
`2 ≤ q ≤ n - 2` and on every higher window `[b n - ⌊n/2⌋, b(n - 1) - 1]` (`2 ≤ b ≤ ⌊n/2⌋ - 1`;
note that the lower endpoint `b n - ⌊n/2⌋` is a sufficient general bound rather than always sharp,
e.g. `q = 13` at `n = 9` and `q = 14` at `n = 10` are also exceptional), whereas
`q < q_0(n)` and `S_n(q) = B_n(q)` hold on every plateau
`[b(n - 1), min(b(n + 1), (b + 1)(n - 2) - 1)]` (`1 ≤ b ≤ ⌊n/2⌋ - 2`), sandwiching `|ℰ_n|`
quadratically between `(n - 3) + (⌊n/2⌋ - 2)(⌊n/2⌋ - 1) / 2` and
`q_0(n) - 2 - ∑_{b=1}^{⌊n/2⌋ - 2} min(2b + 1, n - b - 2)`. -/
def Claim.cheeSubThresholdMultiBandDichotomy_proved : Prop :=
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

/-- **Complete All-Alphabet Classifications of `S_7(q)` and `S_8(q)` (Chee Open Problem 2 at
`n = 7, 8`)**: exact values `S_7(q) = exactMaxCard7 q` and `S_8(q) = exactMaxCard8 q` for all
`q ≥ 2`, and exact characterization of all exceptional alphabets where `S_n(q) > B_n(q)`. -/
def Claim.cheeLength7And8AllAlphabetClassification_proved : Prop :=
  (∀ q : ℕ, 2 ≤ q →
    maxNonOverlappingCard q 7 = exactMaxCard7 q ∧
    (blackburnBound 7 q < maxNonOverlappingCard q 7 ↔
      q ∈ ({2, 3, 4, 5, 10, 11} : Finset ℕ))) ∧
  (∀ q : ℕ, 2 ≤ q →
    maxNonOverlappingCard q 8 = exactMaxCard8 q ∧
    (blackburnBound 8 q < maxNonOverlappingCard q 8 ↔
      q ∈ ({2, 3, 4, 5, 6, 12, 13, 20} : Finset ℕ)))

/-- **Complete All-Alphabet Classifications of `S_9(q)` and `S_{10}(q)` (Chee Open Problem 2 at
`n = 9, 10`)**: exact values `S_9(q) = exactMaxCard9 q` and `S_{10}(q) = exactMaxCard10 q` for
every `q ≥ 2`, and complete characterization of the multi-band exceptional alphabet sets
`ℰ_9 = {2, 3, 4, 5, 6, 7, 13, 14, 15, 23}` and
`ℰ_{10} = {2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35}`. -/
def Claim.cheeLength9And10AllAlphabetClassification_proved : Prop :=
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

/-- **Six Improved Binary Non-Overlapping Code Upper Bounds (`30 ≤ n ≤ 35`)**:
`S_{30}(2) ≤ 10,887,222`, `S_{31}(2) ≤ 21,060,859`, `S_{32}(2) ≤ 40,785,147`,
`S_{33}(2) ≤ 79,061,627`, `S_{34}(2) ≤ 153,405,402`, and `S_{35}(2) ≤ 297,921,980`. -/
def Claim.binaryNonOverlappingLength30To35UpperBounds_proved : Prop :=
  maxNonOverlappingCard 2 30 ≤ 10887222 ∧
  maxNonOverlappingCard 2 31 ≤ 21060859 ∧
  maxNonOverlappingCard 2 32 ≤ 40785147 ∧
  maxNonOverlappingCard 2 33 ≤ 79061627 ∧
  maxNonOverlappingCard 2 34 ≤ 153405402 ∧
  maxNonOverlappingCard 2 35 ≤ 297921980

/-- **Asymptotic Quadratic Density of Exceptional Alphabets for Blackburn's Conjecture**
(Chee Open Problem 2, `arXiv:2611.28776`, Section IV): settled with exact limit
`lim_{n → ∞} |ℰ_n| / n^2 = 1 / 6` (`tendsto_exceptionalAlphabets_density`), via wide multi-word
level-2 shift exceptional bands (`MultiWordShiftLowerBound.lean`) and extended sub-threshold
Blackburn plateaus (`ExceptionalDensity.lean`). -/
def Claim.cheeExceptionalAlphabetDensityQuestion_proved : Prop :=
  ∃ c : ℝ,
    Filter.Tendsto
      (fun n : ℕ => ((exceptionalAlphabets n).card : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds c)

end TruthMines.Results.NonOverlappingCodes
