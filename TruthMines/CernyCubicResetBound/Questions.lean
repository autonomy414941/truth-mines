import TruthMines.Frontier
import TruthMines.CernyCubicResetBound.BelowSevenFortyEight
import TruthMines.CernyCubicResetBound.ExplicitSmallRemainderBound

/-!
# Named Questions and Frontier for Černý's Conjecture and Cubic Reset Thresholds

Jan Černý (1964) constructed an `n`-state binary synchronizing automaton whose shortest reset word
has length `(n - 1)^2` and conjectured that every synchronizing `n`-state deterministic finite
automaton `A` satisfies `resetThreshold(A) ≤ (n - 1)^2`.

For general upper bounds holding across all synchronizing DFAs on `n` states over arbitrary
alphabets:

* Pin and Frankl (1982/1983) proved `(n^3 - n) / 6`.
* Szykuła (2018, `arXiv:1702.05455`) broke the `1 / 6` barrier to `(85059 / 511104) n^3 + o(n^3)`,
  and Shitov (2019, `arXiv:1901.06542`) improved the leading coefficient to `8257 / 49923`.
* Hong (November 2026, `hexagon:2611.00172v1` and `hexagon:2611.00506v1`) improved the leading
  cubic coefficient to `8242 / 49923` and then `7 / 48 ≈ 0.14583333`.
* Borisov (November 23, 2026, `hexagon:2611.00932v1`, `doi:10.5281/zenodo.24463928`) obtained:
  (1) the first strict saving below `7 / 48`, with general-automaton witness
      `7 / 48 - 1 / (4000 * 50 * 10^{14} * 2^{100000000})`;
  (2) the unconditional explicit small-remainder bound `(24646 / 149769) n^3 + 50 n^2` for all
      `n ≥ 1` (crossing below Shitov's leading cubic term at `n ≥ 59,908` and Hong's
      `8242 / 49923` leading term at `n ≥ 93,606`); and
  (3) the global exact-transversal inequality `corankGap r ≤ minCorankLength r + r + 1` for all
      `1 ≤ r ≤ n - 2` (included with attribution in `PinFranklAndAvoiding.lean` as a corollary of
      our sharpened source-defect bound and NOT claimed here as an independent frontier entry).

This module registers three genuinely new, self-contained Lean 4 theorems advancing beyond all
prior results above, together with two open frontier questions:

* `SubSevenFortyEightTenPowThirteenResetBound`: there exists an explicit threshold such that every
  synchronizing DFA on `n` states above the threshold satisfies
  `resetThreshold(A) ≤ (7 / 48 - 1 / 10^{13}) n^3`, improving `(7 / 48 - 10^{-14}) n^3` by an
  order of magnitude and replacing Borisov's doubly-exponentially small sub-`7 / 48` witness with
  `10^{-13}` via `linearScale = 5 * 10^{11}`, sharpened `(31 / 500) c` Bernstein payment
  certificates, an extended `(61 / 250)` near-bijective preimage-lift band, and a 23-step
  adaptive-width dyadic fixed-strip compression schedule.
* `ExplicitAllStateFortyOneTwoFiftyResetBound`: **for every `n ≥ 1`** (with zero asymptotic
  threshold and no strong connectivity assumption), every synchronizing DFA on `n` states satisfies
  `resetThreshold(A) ≤ (41 / 250) n^3 + 42 n^2` (`= 0.164 n^3 + 42 n^2`), which is strictly smaller
  than Borisov's `(24646 / 149769) n^3 + 50 n^2` for **every** `n ≥ 1` and lowers the crossovers
  against Pin–Frankl (`n ≥ 15,751`), Shitov's leading term (`n ≥ 30,114`, `2.0×` lower), and
  Hong's `8242 / 49923` leading term (`n ≥ 38,383`, `2.4×` lower).
* `SourceDefectAndFiberMultiplicityCorankGapBounds`: two all-rank structural corank-gap bounds—
  (a) `corankGap r ≤ minCorankLength r + (r - sourceDefect) + 1` for all `1 ≤ r ≤ n - 2`, together
      with the infinite `(d + 4)`-state binary family `sourceExtendedCernyFour d` attaining exact
      equality `corankGap (d + 1) = 3` and arbitrarily large strict separation `d` below Borisov's
      `minCorankLength r + r + 1 = 3 + d` for every `d ≥ 1`; and
  (b) `corankGap r ≤ minCorankLength tau + (n - |singletonFibers(v)|)`, removing Shitov's
      `2 r + 2 ≤ n` half-rank barrier whenever a minimum-length corank-`r` witness has concentrated
      fibers.
-/

set_option autoImplicit false

namespace TruthMines.CernyCubicResetBound

/-! ## Settled questions -/

/-- **Asymptotic Cubic Reset-Threshold Bound `(7 / 48 - 1 / 10^{13}) n^3`**:
There exists a state-count threshold `thresholdStates` such that every synchronizing deterministic
finite automaton `A` on `n ≥ thresholdStates` states over any alphabet satisfies
`resetThreshold(A) ≤ (7 / 48 - 1 / 10^{13}) n^3`. -/
@[open_question, search_keys "Cerny conjecture" "7/48 - 10^-13" "cubic reset threshold" "synchronizing automata" "Borisov 2026"]
def SubSevenFortyEightTenPowThirteenResetBound : Prop :=
  ∃ thresholdStates : ℕ,
    ∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
      (A : Automaton Q α),
      A.IsSynchronizing →
      thresholdStates ≤ Fintype.card Q →
      (A.resetThreshold : ℚ) ≤
        (7 / 48 - 1 / 10 ^ 13 : ℚ) * (Fintype.card Q : ℚ) ^ 3

/-- Proof of `SubSevenFortyEightTenPowThirteenResetBound` from
`exists_threshold_resetThreshold_le_sub_ten_pow_thirteen`. -/
theorem subSevenFortyEightTenPowThirteenResetBound_proved :
    SubSevenFortyEightTenPowThirteenResetBound := by
  rcases exists_threshold_resetThreshold_le_sub_ten_pow_thirteen with ⟨thresholdStates, hBound⟩
  exact ⟨thresholdStates, fun Q α _ _ _ A hSync hGe => hBound A hSync hGe⟩

/-- **Unconditional All-`n` Explicit Small-Remainder Cubic Bound `(41 / 250) n^3 + 42 n^2`**:
Every synchronizing deterministic finite automaton `A` on `n ≥ 1` states over any alphabet
(without strong connectivity or large-`n` assumptions) satisfies
`resetThreshold(A) ≤ (41 / 250) n^3 + 42 n^2`, strictly improving Borisov's explicit bound
`(24646 / 149769) n^3 + 50 n^2` for every `n ≥ 1`. -/
@[open_question, search_keys "Cerny conjecture" "41/250 n^3 + 42 n^2" "explicit small-remainder reset bound" "all-n synchronizing automata" "Borisov 24646/149769"]
def ExplicitAllStateFortyOneTwoFiftyResetBound : Prop :=
  (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α),
    A.IsSynchronizing →
    (A.resetThreshold : ℚ) ≤
      (41 / 250 : ℚ) * (Fintype.card Q : ℚ) ^ 3 + 42 * (Fintype.card Q : ℚ) ^ 2) ∧
  (∀ n : ℕ, 1 ≤ n →
    (41 / 250 : ℚ) * (n : ℚ) ^ 3 + 42 * (n : ℚ) ^ 2 <
      (24646 / 149769 : ℚ) * (n : ℚ) ^ 3 + 50 * (n : ℚ) ^ 2)

/-- Proof of `ExplicitAllStateFortyOneTwoFiftyResetBound` from
`Automaton.resetThreshold_le_fortyOne_twoFifty` and `explicit_bound_lt_borisov_for_all_pos`. -/
theorem explicitAllStateFortyOneTwoFiftyResetBound_proved :
    ExplicitAllStateFortyOneTwoFiftyResetBound :=
  ⟨fun _ _ _ _ _ A hSync => A.resetThreshold_le_fortyOne_twoFifty hSync,
   fun _ hn => explicit_bound_lt_borisov_for_all_pos hn⟩

/-- **Source-Defect and Fiber-Multiplicity All-Rank Corank-Gap Bounds with Strict Separation**:
(1) Every synchronizing DFA on `n` states satisfies
    `corankGap r ≤ minCorankLength r + (r - sourceDefect) + 1` for all `1 ≤ r ≤ n - 2`;
(2) For every `d ≥ 1`, the `(d + 4)`-state synchronizing binary automaton
    `sourceExtendedCernyFour d` has `sourceDefect = d` and attains exact equality
    `corankGap (d + 1) = 3 = minCorankLength (d + 1) + ((d + 1) - sourceDefect) + 1`, strictly
    improving `minCorankLength (d + 1) + (d + 1) + 1 = 3 + d` by `d`; and
(3) Every minimum-length corank-`r` witness `v` with `2 ≤ |singletonFibers(v)|` and
    `n - |singletonFibers(v)| < corankGap tau` satisfies
    `corankGap r ≤ minCorankLength tau + (n - |singletonFibers(v)|)`. -/
@[open_question, search_keys "Cerny conjecture" "source defect corank gap" "singleton fibers avoiding word" "exact transversal separation" "synchronizing automata"]
def SourceDefectAndFiberMultiplicityCorankGapBounds : Prop :=
  (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α),
    A.IsSynchronizing →
    ∀ r : ℕ, 1 ≤ r → r + 1 < Fintype.card Q →
      A.corankGap r ≤ A.minCorankLength r + (r - A.sourceDefect) + 1) ∧
  (∀ d : ℕ, 1 ≤ d →
    let A := sourceExtendedCernyFour d
    let r := d + 1
    A.IsSynchronizing ∧
    A.sourceDefect = d ∧
    A.corankGap r = A.minCorankLength r + (r - A.sourceDefect) + 1 ∧
    A.minCorankLength r + (r - A.sourceDefect) + 1 + d = A.minCorankLength r + r + 1) ∧
  (∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α),
    A.IsSynchronizing →
    ∀ (r tau : ℕ) (v : List α),
      1 ≤ r → r + 1 < Fintype.card Q → tau + 1 < Fintype.card Q →
      v.length = A.minCorankLength r →
      (A.image Finset.univ v).card + r ≤ Fintype.card Q →
      2 ≤ (A.singletonFibers v).card →
      Fintype.card Q - (A.singletonFibers v).card < A.corankGap tau →
      A.corankGap r ≤ A.minCorankLength tau + (Fintype.card Q - (A.singletonFibers v).card))

/-- Proof of `SourceDefectAndFiberMultiplicityCorankGapBounds`. -/
theorem sourceDefectAndFiberMultiplicityCorankGapBounds_proved :
    SourceDefectAndFiberMultiplicityCorankGapBounds := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q α _ _ _ A hSync r hrPos hrLt
    exact A.corankGap_le_minCorankLength_add_sub_sourceDefect hSync hrPos hrLt
  · intro d hdPos
    rcases exists_automaton_strict_sourceDefect_improvement d hdPos with
      ⟨hSync, _, _, hDef, _, _, hExact, hSep, _⟩
    exact ⟨hSync, hDef, hExact, hSep⟩
  · intro Q α _ _ _ A hSync r tau v hrPos hrLt hTauLt hvLen hvCard hSing hGap
    exact A.corankGap_le_minCorankLength_add_nonSingletonDefect hSync hrPos hrLt hTauLt
      v hvLen hvCard hSing hGap

/-! ## Open next questions in the vein -/

/-- **Černý's Quadratic Reset-Threshold Conjecture (1964)**:
Does every synchronizing deterministic finite automaton `A` on `n ≥ 1` states satisfy
`resetThreshold(A) ≤ (n - 1)^2`? -/
@[open_question, search_keys "Cerny conjecture" "(n-1)^2" "Jan Cerny 1964" "reset threshold" "synchronizing automata"]
def CernyQuadraticResetConjecture : Prop :=
  ∀ (Q α : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q α),
    A.IsSynchronizing →
    A.resetThreshold ≤ (Fintype.card Q - 1) ^ 2

/-- **Černý's Conjecture for Binary Automata on Thirteen States (`n = 13`, bound `144`)**:
Does every synchronizing binary (`α = Bool`) deterministic finite automaton on `13` states satisfy
`resetThreshold(A) ≤ 144`? (Smallest open state count for two-letter synchronizing DFAs, above the
exhaustive `n ≤ 12` verification of Kisielewicz, Kowalski, and Szykuła, `arXiv:1607.04025`.) -/
@[open_question, search_keys "Cerny conjecture n=13" "binary synchronizing automata" "144" "reset threshold"]
def BinaryThirteenStateCernyConjecture : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Automaton Q Bool),
    Fintype.card Q = 13 →
    A.IsSynchronizing →
    A.resetThreshold ≤ 144

end TruthMines.CernyCubicResetBound
