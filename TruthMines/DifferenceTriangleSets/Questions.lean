import TruthMines.Frontier
import TruthMines.Core.DifferencePacking
import TruthMines.DifferenceTriangleSets.Defs
import TruthMines.DifferenceTriangleSets.LayerDualityAndLowerBounds
import TruthMines.DifferenceTriangleSets.WildKotzigCompositionAndHoscMemory
import TruthMines.DifferenceTriangleSets.OptimalK3ZeroExcessRecords
import TruthMines.DifferenceTriangleSets.OptimalK4Records

/-!
# Named Questions and Open Frontier for Difference Triangle Sets and HOSC Memory Limits

Registers settled breakthroughs and open conjectures on Difference Triangle Sets (DTSs), cyclic
Perfect Difference Families (PDFs), and Higher-Order Staircase Code (HOSC) encoding memory limits:

## Settled in This Package
- `SimultaneousOptimalK4Order9Question` (`simultaneousOptimalK4Order9_holds`):
  settles the explicit open case `L = 9, M = 4` of Shehadeh, Kschischang, Sukmadji, and Kingsford
  (*IEEE Trans. Inf. Theory* **71**(4):2517–2538, 2025, `arXiv:2312.13415`, Section VI-D and
  Appendix H-C) by exhibiting a `(9, 4)`-DTS achieving both the parity scope lower bound `91` and
  the odd-`L` sum-of-lengths lower bound `743`.
- `ZeroExcessK3Records16To25AndHosc906Question` (`zeroExcessK3Records16To25AndHosc906_holds`):
  extends the known table of zero-excess perfect `(L, 3)`-DTSs from `L ≤ 15` to
  `L ∈ {16, 17, 18, 19, 20, 22, 25}` and strictly improves the proved infinite-family HOSC `M = 3`
  encoding memory reduction limit from `5 / 6 + 1 / 546` to `5 / 6 + 1 / 906` (with strict
  domination already at every finite iterate `m ≥ 1`).
- `PerfectK4Order16AndHosc1111Question` (`perfectK4Order16AndHosc1111_holds`):
  certifies an explicit perfect `(16, 4)`-DTS (`scope = 160`, `sum-of-lengths = 2337`, cyclic
  `(321, 5, 1)`-PDF and `(321, 5, 1)`-OOC) and gives the first machine-checked proof of
  Proposition 10 of Shehadeh et al. (2025) (`9 / 11 + 6 / 1111` HOSC `M = 4` encoding memory
  limit).
- `LauferKloveNonexistenceAndSumLowerBoundsQuestion`
  (`lauferKloveNonexistenceAndSumLowerBounds_holds`):
  Symmetric Layer Duality `D_t(A) = D_{k+1-t}(A)`, Laufer–Kløve nonexistence of perfect
  `(n, k)`-DTSs for all `k ≥ 5, n ≥ 1`, odd-`n` parity scope bound `10 n + 1 ≤ dtsMaxScope A` for
  `k = 4`, and exact sum-of-lengths lower bounds for `k = 3, 4, 5`.

## Open Conjectures
- `BermondK3PerfectConjecture`: existence of a perfect `(n, 3)`-DTS for every `n ≥ 1` with
  `n ∉ {2, 3}` (Bermond 1979).
- `ShehadehHoscK3FiveSixthsConjecture`: asymptotic HOSC `M = 3` encoding memory floor `5 / 6`
  (Shehadeh et al. 2025, Section VI-E2).
- `OptimalK4ParityScopeConjecture`: exact optimal scope `10 n` (even `n ≥ 4`) and `10 n + 1`
  (odd `n ≥ 5`) for `(n, 4)`-DTSs (Kløve 1990; Shehadeh–Kingsford–Kschischang 2026; Orden 2026,
  smallest open order `n = 23`).
- `ShehadehHoscK4NineEleventhsConjecture`: asymptotic HOSC `M = 4` encoding memory floor `9 / 11`
  (Shehadeh et al. 2025, Section VI-E2).
-/

set_option autoImplicit false

namespace TruthMines.DifferenceTriangleSets

open TruthMines.DifferencePacking

/-! ## Settled Frontier Questions -/

/-- **Settled Open Case (`L = 9, M = 4`) of Shehadeh et al. (2025)**:
Does there exist a `(9, 4)`-Difference Triangle Set simultaneously achieving the minimum scope `91`
and the minimum sum-of-lengths `743`? -/
@[open_question,
  search_keys "2312.13415" "Higher-Order Staircase Codes" "difference triangle set" "simultaneous minimum scope and sum-of-lengths" "L = 9, M = 4"]
def SimultaneousOptimalK4Order9Question : Prop :=
  ∃ A : Fin 9 → NormalizedRuler 4,
    IsSimultaneousOptimalDTS A ∧
    dtsMaxScope A = 91 ∧
    dtsSumOfLengths A = 743 ∧
    hoscEncodingMemoryRatio 11 A = (743 : Rat) / 891 ∧
    IsOpticalOrthogonalCode 183 5 (fun r => rulerCodeword 183 (A r))

theorem simultaneousOptimalK4Order9_holds : SimultaneousOptimalK4Order9Question :=
  exists_simultaneousOptimal_dts_9_4

/-- **Settled Zero-Excess `(L, 3)`-DTS Records (`16 ≤ L ≤ 25`) and `5/6 + 1/906` HOSC `M = 3`
Encoding Memory Improvement**:
Existence of zero-excess perfect `(L, 3)`-DTSs (`scope = 6 L`, `sum-of-lengths = 5 L² + L`) for
`L ∈ {16, 17, 18, 19, 20, 22, 25}` together with an infinite strictly increasing family of perfect
`(L_m, 3)`-DTSs achieving HOSC `M = 3` encoding memory limit `5 / 6 + 1 / 906` (strictly improving
Proposition 8 of Shehadeh et al. 2025, `5 / 6 + 1 / 546`, at every iterate `m ≥ 1`). -/
@[open_question,
  search_keys "2312.13415" "Higher-Order Staircase Codes" "zero-excess perfect difference triangle set" "5/6 + 1/546" "encoding memory reduction"]
def ZeroExcessK3Records16To25AndHosc906Question : Prop :=
  (∀ L ∈ ({16, 17, 18, 19, 20, 22, 25} : Finset Nat),
    ∃ A : Fin L → NormalizedRuler 3,
      IsPerfectDTS A ∧
      IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 6 * L ∧
      dtsSumOfLengths A = 5 * L ^ 2 + L ∧
      IsCyclicPerfectDifferenceFamily (12 * L + 1)
        (fun r i => (((A r).marks i : Nat) : ZMod (12 * L + 1))) ∧
      IsOpticalOrthogonalCode (12 * L + 1) 4
        (fun r => rulerCodeword (12 * L + 1) (A r))) ∧
  (∃ (L : Nat → Nat) (A : (m : Nat) → Fin (L m) → NormalizedRuler 3),
    StrictMono L ∧
    (∀ m : Nat, IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 6 * L m) ∧
    (∀ m : Nat,
      (dtsSumOfLengths (A m) : Rat) =
        ((5 : Rat) + 1 / 151) * (L m : Rat) ^ 2 + ((1 : Rat) - 25 / 151) * (L m : Rat)) ∧
    (∀ m : Nat,
      hoscEncodingMemoryRatio 6 (A m) =
        (5 : Rat) / 6 + (1 : Rat) / 906 + (21 : Rat) / (151 * (L m : Rat))) ∧
    (∀ m : Nat, 1 ≤ m → hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 546) ∧
    (∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
      hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 906 + ε))

theorem zeroExcessK3Records16To25AndHosc906_holds :
    ZeroExcessK3Records16To25AndHosc906Question := by
  refine ⟨exists_new_zeroExcess_perfect_k3_table, ?_⟩
  rcases exists_infinite_k3_hosc_memory_906 with
    ⟨A, hmono, _, hperf, hsum, hmem, hbeat, hasymp⟩
  exact ⟨iteratedWildKotzigCount 25 3, A, hmono, hperf, hsum, hmem, hbeat, hasymp⟩

/-- **Settled Perfect `(16, 4)`-DTS and Machine-Checked HOSC `M = 4` Infinite-Family Memory
Limit (`9/11 + 6/1111`)**:
Existence of a perfect `(16, 4)`-DTS (`scope = 160`, `sum-of-lengths = 2337`, cyclic
`(321, 5, 1)`-PDF, and `(321, 5, 1)`-OOC) together with an infinite strictly increasing family of
perfect `(L_m, 4)`-DTSs achieving HOSC `M = 4` encoding memory limit `9 / 11 + 6 / 1111`. -/
@[open_question,
  search_keys "2502.19517" "2312.13415" "perfect (16, 4) difference triangle set" "cyclic (321, 5, 1) perfect difference family" "9/11 + 6/1111"]
def PerfectK4Order16AndHosc1111Question : Prop :=
  (∃ A : Fin 16 → NormalizedRuler 4,
    IsPerfectDTS A ∧
    IsOptimalScopeDTS A ∧
    dtsMaxScope A = 160 ∧
    dtsSumOfLengths A = 2337 ∧
    IsCyclicPerfectDifferenceFamily 321 (fun r i => (((A r).marks i : Nat) : ZMod 321)) ∧
    IsOpticalOrthogonalCode 321 5 (fun r => rulerCodeword 321 (A r))) ∧
  (∃ (L : Nat → Nat) (A : (m : Nat) → Fin (L m) → NormalizedRuler 4),
    StrictMono L ∧
    (∀ m : Nat, IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 10 * L m) ∧
    (∀ m : Nat,
      hoscEncodingMemoryRatio 11 (A m) =
        (9 : Rat) / 11 + (6 : Rat) / 1111 + (183 : Rat) / (2222 * (L m : Rat))) ∧
    (∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
      hoscEncodingMemoryRatio 11 (A m) < (9 : Rat) / 11 + (6 : Rat) / 1111 + ε))

theorem perfectK4Order16AndHosc1111_holds : PerfectK4Order16AndHosc1111Question := by
  refine ⟨exists_perfect_dts_16_4, ?_⟩
  rcases exists_infinite_k4_hosc_memory_1111 with ⟨A, hmono, _, hperf, hmem, hasymp⟩
  exact ⟨iteratedWildKotzigCount 10 4, A, hmono, hperf, hmem, hasymp⟩

/-- **Settled Structural Obstructions and Universal Lower Bounds**:
Laufer–Kløve nonexistence of perfect `(n, k)`-DTSs for all `k ≥ 5, n ≥ 1`, odd-`n` parity scope
obstruction `10 n + 1 ≤ dtsMaxScope A` for `k = 4`, and universal sum-of-lengths lower bounds for
`k = 3, 4, 5`. -/
@[open_question,
  search_keys "Laufer Klove perfect difference triangle set nonexistence" "difference triangle set sum of lengths lower bound" "symmetric layer duality"]
def LauferKloveNonexistenceAndSumLowerBoundsQuestion : Prop :=
  (∀ (n k : Nat) (A : Fin n → NormalizedRuler k), 1 ≤ n → 5 ≤ k → ¬ IsPerfectDTS A) ∧
  (∀ (n : Nat) (A : Fin n → NormalizedRuler 4), n % 2 = 1 →
    IsDifferenceTriangleSet A → 10 * n + 1 ≤ dtsMaxScope A) ∧
  (∀ (n : Nat) (A : Fin n → NormalizedRuler 3),
    IsDifferenceTriangleSet A → 5 * n ^ 2 + n ≤ dtsSumOfLengths A) ∧
  (∀ (n : Nat) (A : Fin n → NormalizedRuler 4), n % 2 = 1 →
    IsDifferenceTriangleSet A → (18 * n ^ 2 + 3 * n + 1) / 2 ≤ dtsSumOfLengths A) ∧
  (∀ (n : Nat) (A : Fin n → NormalizedRuler 5),
    IsDifferenceTriangleSet A → 253 * n ^ 2 + 25 * n ≤ 18 * dtsSumOfLengths A)

theorem lauferKloveNonexistenceAndSumLowerBounds_holds :
    LauferKloveNonexistenceAndSumLowerBoundsQuestion :=
  ⟨fun _ _ A hn hk => not_isPerfectDTS_of_five_le hk hn A,
   fun _ _ hodd hdts => scope_lower_bound_k4_odd hodd hdts,
   fun _ _ hdts => sumOfLengths_lower_bound_k3 hdts,
   fun _ _ hodd hdts => sumOfLengths_lower_bound_k4_odd hodd hdts,
   fun _ _ hdts => sumOfLengths_lower_bound_k5 hdts⟩

/-! ## Open Conjectures -/

/-- **Open Conjecture (Bermond 1979)**:
A perfect `(n, 3)`-Difference Triangle Set (equivalently, a cyclic `(12 n + 1, 4, 1)` Perfect
Difference Family) exists for every `n ≥ 1` except `n = 2` and `n = 3`. -/
@[open_question,
  search_keys "Bermond conjecture 1979" "perfect (n, 3) difference triangle set" "cyclic (12n+1, 4, 1) perfect difference family"]
def BermondK3PerfectConjecture : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≠ 2 → n ≠ 3 →
    ∃ A : Fin n → NormalizedRuler 3, IsPerfectDTS A

/-- **Open Conjecture (Shehadeh–Kschischang–Sukmadji–Kingsford 2025, Section VI-E2)**:
Higher-Order Staircase Codes with degree parameter `M = 3` achieve asymptotic encoding memory
reduction arbitrarily close to `5 / 6` (equivalently, `(n, 3)`-DTSs achieve normalized sum of
lengths `dtsSumOfLengths A / (6 * n^2)` arbitrarily close to `5 / 6`; narrowed here from
`5 / 6 + 1 / 546` to `5 / 6 + 1 / 906`). -/
@[open_question,
  search_keys "2312.13415" "Higher-Order Staircase Codes" "conjectured memory reduction 5/6" "zero-excess (L, 3)-DTS infinitely many"]
def ShehadehHoscK3FiveSixthsConjecture : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ (n : Nat) (A : Fin n → NormalizedRuler 3),
      1 ≤ n ∧ IsDifferenceTriangleSet A ∧
      hoscEncodingMemoryRatio 6 A < (5 : Rat) / 6 + ε

/-- **Open Conjecture (Kløve 1990; Shehadeh–Kingsford–Kschischang 2026; Orden 2026)**:
For every `n ≥ 4`, the minimum possible scope of an `(n, 4)`-Difference Triangle Set equals `10 n`
when `n` is even (i.e., a perfect `(n, 4)`-DTS / cyclic `(20 n + 1, 5, 1)`-PDF exists for every
even `n ≥ 6`) and `10 n + 1` when `n` is odd (currently verified for `4 ≤ n ≤ 22` and `n = 24`;
`n = 23` is the smallest open order). -/
@[open_question,
  search_keys "optimal (n, 4) difference triangle set" "2502.19517" "cyclic (20n+1, 5, 1) perfect difference family" "Mathon 1987 perfect difference family"]
def OptimalK4ParityScopeConjecture : Prop :=
  ∀ n : Nat, 4 ≤ n →
    ∃ A : Fin n → NormalizedRuler 4,
      IsOptimalScopeDTS A ∧
      dtsMaxScope A = 10 * n + n % 2

/-- **Open Conjecture (Shehadeh–Kschischang–Sukmadji–Kingsford 2025, Section VI-E2)**:
Higher-Order Staircase Codes with degree parameter `M = 4` achieve asymptotic encoding memory
reduction arbitrarily close to `9 / 11`. -/
@[open_question,
  search_keys "2312.13415" "Higher-Order Staircase Codes" "conjectured memory reduction 9/11" "sum-of-lengths (L, 4)-DTS"]
def ShehadehHoscK4NineEleventhsConjecture : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ (n : Nat) (A : Fin n → NormalizedRuler 4),
      1 ≤ n ∧ IsDifferenceTriangleSet A ∧
      hoscEncodingMemoryRatio 11 A < (9 : Rat) / 11 + ε

end TruthMines.DifferenceTriangleSets
