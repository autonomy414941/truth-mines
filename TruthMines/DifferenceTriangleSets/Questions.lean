import TruthMines.Frontier
import TruthMines.Core.DifferencePacking
import TruthMines.DifferenceTriangleSets.Defs
import TruthMines.DifferenceTriangleSets.LayerDualityAndLowerBounds
import TruthMines.DifferenceTriangleSets.WildKotzigCompositionAndHoscMemory
import TruthMines.DifferenceTriangleSets.OptimalK3ZeroExcessRecords
import TruthMines.DifferenceTriangleSets.OptimalK4Records

/-!
# Named Questions and Open Frontier for Difference Triangle Sets and HOSC Memory Limits

Registers the newly settled open problems/record advances and remaining open conjectures on
Difference Triangle Sets (DTSs) and Higher-Order Staircase Code (HOSC) encoding memory limits:

## Newly Settled in This Package
- `SimultaneousOptimalK4Order9Question` (`simultaneousOptimalK4Order9_holds`):
  settles the explicit open case `L = 9, M = 4` of Shehadeh, Kschischang, Sukmadji, and Kingsford
  (*IEEE Trans. Inf. Theory* **71**(4):2517–2538, 2025, `arXiv:2312.13415`, Section VI-D and
  Appendix H-C) by exhibiting a `(9, 4)`-DTS achieving both the parity scope lower bound `91` and
  the odd-`L` sum-of-lengths lower bound `743`.
- `ZeroExcessK3Records16To30AndHosc1086Question` (`zeroExcessK3Records16To30AndHosc1086_holds`):
  doubles the largest known zero-excess perfect `(L, 3)`-DTS order from `L = 15` (`arXiv:2312.13415`,
  `arXiv:2410.16504`) to `L = 30` across eleven new orders
  `L ∈ {16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30}` and strictly improves the best proved
  infinite-family HOSC `M = 3` encoding memory reduction limit from `5 / 6 + 1 / 546` to
  `5 / 6 + 1 / 1086` (with strict domination already at every finite iterate `m ≥ 1`).

(Note: Bermond's 1978 existence conjecture for `(12 n + 1, 4, 1)` Perfect Difference Families —
equivalently, perfect `(n, 3)`-DTSs of scope `6 n` without sum-of-lengths constraint for all
`n ≥ 1, n ∉ {2, 3}` — was settled by Hengrui Liu, Tao Feng, Xiaomiao Wang, and Menglong Zhang,
*Perfect difference families, perfect systems of difference sets and their applications*,
`arXiv:2510.20446`, Theorem 1.3 at `v = 12 n + 1, λ = 1`, and is therefore not registered as an
open problem here; by contrast, the zero-excess sum-of-lengths / `5 / 6` HOSC `M = 3` memory
floor remains open. Supporting formalizations of previously known results, such as Laufer–Kløve
`k ≥ 5` nonexistence in `LayerDualityAndLowerBounds.lean` and Proposition 10 of `arXiv:2312.13415`
in `OptimalK4Records.lean`, are likewise omitted from `@[open_question]`.)

## Open Conjectures
- `ShehadehHoscK3Memory5Over6Conjecture`: asymptotic HOSC `M = 3` encoding memory floor `5 / 6`
  (Shehadeh et al. 2025, Section VI-E2; narrowed here from `5 / 6 + 1 / 546` to
  `5 / 6 + 1 / 1086`).
- `OptimalK4ParityScopeConjecture`: exact optimal scope `10 n` (even `n ≥ 6`) and `10 n + 1`
  (odd `n ≥ 5`) for `(n, 4)`-DTSs with `n ≥ 5`, excluding `n ∈ {2, 3, 4}` where `m(4, 4) = 41`
  (Kløve 1990; Shehadeh–Kingsford–Kschischang, *J. Combin. Des.* **34**(1):37–50, 2026,
  `https://arxiv.org/abs/2502.19517`, Eq. (4); Tyler Satchel Orden, Palomar Registry
  `PALOMAR-2026-12-07-000027`,
  `https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000027&version=1`, verified for
  `5 ≤ n ≤ 22` and `n = 24`, smallest open order `n = 23`).
- `ShehadehHoscK4Memory9Over11Conjecture`: asymptotic HOSC `M = 4` encoding memory floor `9 / 11`
  (Shehadeh et al. 2025, Section VI-E2).
-/

set_option autoImplicit false

namespace TruthMines.DifferenceTriangleSets

open TruthMines.DifferencePacking

/-! ## Newly Settled Frontier Questions -/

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

/-- **Settled Zero-Excess `(L, 3)`-DTS Records (`16 ≤ L ≤ 30`) and `5/6 + 1/1086` HOSC `M = 3`
Encoding Memory Improvement**:
Existence of zero-excess perfect `(L, 3)`-DTSs (`scope = 6 L`, `sum-of-lengths = 5 L² + L`) for
`L ∈ {16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30}` together with an infinite strictly increasing
family of perfect `(L_m, 3)`-DTSs achieving HOSC `M = 3` encoding memory limit `5 / 6 + 1 / 1086`
(strictly improving Proposition 8 of Shehadeh et al. 2025, `5 / 6 + 1 / 546`, at every iterate
`m ≥ 1`). -/
@[open_question,
  search_keys "2312.13415" "Higher-Order Staircase Codes" "zero-excess perfect difference triangle set" "5/6 + 1/546" "encoding memory reduction"]
def ZeroExcessK3Records16To30AndHosc1086Question : Prop :=
  (∀ L ∈ ({16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30} : Finset Nat),
    ∃ A : Fin L → NormalizedRuler 3,
      IsPerfectDTS A ∧
      IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 6 * L ∧
      dtsSumOfLengths A = 5 * L ^ 2 + L ∧
      IsCyclicDifferenceFamily (12 * L + 1)
        (fun r i => (((A r).marks i : Nat) : ZMod (12 * L + 1))) ∧
      IsOpticalOrthogonalCode (12 * L + 1) 4
        (fun r => rulerCodeword (12 * L + 1) (A r))) ∧
  (∃ (L : Nat → Nat) (A : (m : Nat) → Fin (L m) → NormalizedRuler 3),
    StrictMono L ∧
    (∀ m : Nat, IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 6 * L m) ∧
    (∀ m : Nat,
      (dtsSumOfLengths (A m) : Rat) =
        ((5 : Rat) + 1 / 181) * (L m : Rat) ^ 2 + ((1 : Rat) - 30 / 181) * (L m : Rat)) ∧
    (∀ m : Nat,
      hoscEncodingMemoryRatio 6 (A m) =
        (5 : Rat) / 6 + (1 : Rat) / 1086 + (151 : Rat) / (1086 * (L m : Rat))) ∧
    (∀ m : Nat, 1 ≤ m → hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 546) ∧
    (∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
      hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 1086 + ε))

theorem zeroExcessK3Records16To30AndHosc1086_holds :
    ZeroExcessK3Records16To30AndHosc1086Question := by
  refine ⟨exists_new_zeroExcess_perfect_k3_table, ?_⟩
  rcases exists_infinite_k3_hosc_memory_1086 with
    ⟨A, hmono, _, hperf, hsum, hmem, hbeat, hasymp⟩
  exact ⟨iteratedWildKotzigCount 30 3, A, hmono, hperf, hsum, hmem, hbeat, hasymp⟩

/-! ## Open Conjectures -/

/-- **Open Conjecture (Shehadeh–Kschischang–Sukmadji–Kingsford 2025, Section VI-E2)**:
Higher-Order Staircase Codes with degree parameter `M = 3` achieve asymptotic encoding memory
reduction arbitrarily close to `5 / 6` (equivalently, `(n, 3)`-DTSs achieve normalized sum of
lengths `dtsSumOfLengths A / (6 * n^2)` arbitrarily close to `5 / 6`; narrowed here from
`5 / 6 + 1 / 546` to `5 / 6 + 1 / 1086`). -/
@[open_question,
  search_keys "2312.13415" "Higher-Order Staircase Codes" "conjectured memory reduction 5/6" "zero-excess (L, 3)-DTS infinitely many"]
def ShehadehHoscK3Memory5Over6Conjecture : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ (n : Nat) (A : Fin n → NormalizedRuler 3),
      1 ≤ n ∧ IsDifferenceTriangleSet A ∧
      hoscEncodingMemoryRatio 6 A < (5 : Rat) / 6 + ε

/-- **Open Conjecture (Kløve 1990; Shehadeh–Kingsford–Kschischang 2026, Eq. (4))**:
For every `n ≥ 5` (excluding `n ∈ {2, 3, 4}`, since `m(4, 4) = 41 > 40`), the minimum possible
scope of an `(n, 4)`-Difference Triangle Set equals `10 n` when `n` is even (i.e., a perfect
`(n, 4)`-DTS / cyclic `(20 n + 1, 5, 1)`-Difference Family exists for every even `n ≥ 6`) and
`10 n + 1` when `n` is odd (verified for `5 ≤ n ≤ 22` and `n = 24` across
`https://arxiv.org/abs/2502.19517` and Palomar Registry `PALOMAR-2026-12-07-000027`; `n = 23` is
the smallest open order). -/
@[open_question,
  search_keys "optimal (n, 4) difference triangle set" "2502.19517" "cyclic (20n+1, 5, 1) perfect difference family" "Mathon 1987 perfect difference family"]
def OptimalK4ParityScopeConjecture : Prop :=
  ∀ n : Nat, 5 ≤ n →
    ∃ A : Fin n → NormalizedRuler 4,
      IsOptimalScopeDTS A ∧
      dtsMaxScope A = 10 * n + n % 2

/-- **Open Conjecture (Shehadeh–Kschischang–Sukmadji–Kingsford 2025, Section VI-E2)**:
Higher-Order Staircase Codes with degree parameter `M = 4` achieve asymptotic encoding memory
reduction arbitrarily close to `9 / 11`. -/
@[open_question,
  search_keys "2312.13415" "Higher-Order Staircase Codes" "conjectured memory reduction 9/11" "sum-of-lengths (L, 4)-DTS"]
def ShehadehHoscK4Memory9Over11Conjecture : Prop :=
  ∀ ε : Rat, 0 < ε →
    ∃ (n : Nat) (A : Fin n → NormalizedRuler 4),
      1 ≤ n ∧ IsDifferenceTriangleSet A ∧
      hoscEncodingMemoryRatio 11 A < (9 : Rat) / 11 + ε


end TruthMines.DifferenceTriangleSets
