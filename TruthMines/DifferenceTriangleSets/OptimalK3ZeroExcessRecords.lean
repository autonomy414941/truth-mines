module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import TruthMines.Core.DifferencePacking
public import TruthMines.DifferenceTriangleSets.Defs
public import TruthMines.DifferenceTriangleSets.LayerDualityAndLowerBounds
public import TruthMines.DifferenceTriangleSets.WildKotzigCompositionAndHoscMemory

/-!
# New Zero-Excess Perfect `(L, 3)` Difference Triangle Sets (`16 ≤ L ≤ 25`) and Improved HOSC `M = 3` Encoding Memory Limit

Pure-kernel certificates and infinite-family consequences for `k = 3` (`M = 3` in HOSC notation):

1. **Seven New Zero-Excess Perfect `(L, 3)`-DTSs (`L ∈ {16, 17, 18, 19, 20, 22, 25}`)**:
   Shehadeh, Kschischang, Sukmadji, and Kingsford (*IEEE Trans. Inf. Theory* **71**(4):2517–2538,
   2025, `arXiv:2312.13415`, Section VI-C and Appendix H-B) exhibited zero-excess perfect
   `(L, 3)`-DTSs (`scope = 6 L`, `sum-of-lengths = 5 L² + L`) for `L = 1` and `6 ≤ L ≤ 15`. We
   extend the known zero-excess table ten sizes further to `L = 16, 17, 18, 19, 20, 22, 25`,
   proving for each that our witness is simultaneously a perfect `(L, 3)`-DTS, achieves both the
   minimum possible scope `6 L` and the minimum possible sum-of-lengths `5 L² + L` among all
   `(L, 3)`-DTSs (`IsSimultaneousOptimalDTS`), and induces both a cyclic `(12 L + 1, 4, 1)` Perfect
   Difference Family (`v ∈ {193, 205, 217, 229, 241, 265, 301}`) and a `(12 L + 1, 4, 1)` Optical
   Orthogonal Code.
2. **Improved Infinite Perfect `(L, 3)`-DTS Family and HOSC `M = 3` Encoding Memory Limit**:
   Instantiating our pure-kernel Wild–Kotzig–Turgeon iterated composition (`agl1F4Family`) at the
   new record zero-excess base `L₀ = 25` (`scope = 150`, `sum-of-lengths = 3150`) constructs an
   infinite family of perfect `(L_m, 3)`-DTSs (`12 L_m + 1 = 301^(m + 1)`) with exact sum of
   lengths
   `S(A_m) = (5 + 1 / 151) L_m^2 + (1 - 25 / 151) L_m`
   (strictly improving Proposition 8 of Shehadeh et al. 2025, `(5 + 1 / 91) L^2 + (1 - 15 / 91) L`)
   and exact HOSC `M = 3` encoding memory ratio
   `hoscEncodingMemoryRatio 6 A_m = 5 / 6 + 1 / 906 + 21 / (151 * L_m)`,
   strictly improving the best proved `M = 3` HOSC encoding memory reduction limit from
   `5 / 6 + 1 / 546` to **`5 / 6 + 1 / 906`** (a 40% reduction of the additive gap to the
   conjectured `5 / 6` floor, with every finite iterate `m ≥ 1` already strictly below
   `5 / 6 + 1 / 546`).
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.DifferencePacking

namespace TruthMines.DifferenceTriangleSets

/-- Every perfect `(n, k)`-DTS with `n ≥ 1` and `k ≥ 1` has exact maximum scope
`dtsMaxScope A = dtsDifferenceCount n k`. -/
theorem dtsMaxScope_eq_of_isPerfectDTS {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {A : Fin n → NormalizedRuler k} (hperf : IsPerfectDTS A) :
    dtsMaxScope A = dtsDifferenceCount n k := by
  apply Nat.le_antisymm
  · exact (dtsMaxScope_le_iff A).2 hperf.2
  · let M := dtsDifferenceCount n k
    have hM_pos : 1 ≤ M := by
      unfold M dtsDifferenceCount
      have hkk : 2 ≤ k * (k + 1) := by
        have : 1 * 2 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
        omega
      have hdiv : 1 ≤ k * (k + 1) / 2 := by omega
      have : 1 * 1 ≤ n * (k * (k + 1) / 2) := Nat.mul_le_mul hn hdiv
      omega
    rcases (((isPerfectDTS_iff_covers_interval A).1 hperf).2 M).1 ⟨hM_pos, le_rfl⟩ with
      ⟨⟨r, p⟩, hdiff⟩
    have hle1 : M ≤ (A r).scope := by
      rw [← hdiff]
      exact (A r).diff_le_scope p.1.1 p.1.2
    exact Nat.le_trans hle1 (scope_le_dtsMaxScope A r)

/-- Unified certificate-to-theorem deduction for a zero-excess perfect `(L, 3)`-DTS (`L ≥ 1`). -/
theorem exists_zeroExcess_perfect_k3_of_cert {L : Nat} (hL : 1 ≤ L)
    {rulers : List (List Nat)}
    (hcheck : checkPerfectDTSWithSum L 3 (5 * L ^ 2 + L) rulers = true) :
    ∃ A : Fin L → NormalizedRuler 3,
      IsPerfectDTS A ∧
      IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 6 * L ∧
      dtsSumOfLengths A = 5 * L ^ 2 + L ∧
      IsCyclicPerfectDifferenceFamily (12 * L + 1)
        (fun r i => (((A r).marks i : Nat) : ZMod (12 * L + 1))) ∧
      IsOpticalOrthogonalCode (12 * L + 1) 4
        (fun r => rulerCodeword (12 * L + 1) (A r)) := by
  rcases exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum hcheck with ⟨A, hperf, hsum⟩
  have hM : dtsDifferenceCount L 3 = 6 * L := by
    unfold dtsDifferenceCount
    have : 3 * (3 + 1) / 2 = 6 := by decide
    rw [this]
    ring
  have hscope : dtsMaxScope A = 6 * L := by
    rw [dtsMaxScope_eq_of_isPerfectDTS hL (by decide) hperf, hM]
  have hsim : IsSimultaneousOptimalDTS A := by
    refine ⟨isOptimalScopeDTS_of_isPerfectDTS hperf, ?_⟩
    intro B hB
    rw [hsum]
    exact sumOfLengths_lower_bound_k3 hB
  have hpdf :
      IsCyclicPerfectDifferenceFamily (12 * L + 1)
        (fun r i => (((A r).marks i : Nat) : ZMod (12 * L + 1))) := by
    have hv : 2 * dtsDifferenceCount L 3 + 1 = 12 * L + 1 := by omega
    rw [← hv]
    exact cyclicPDF_of_perfectDTS hperf
  have hooc :
      IsOpticalOrthogonalCode (12 * L + 1) 4
        (fun r => rulerCodeword (12 * L + 1) (A r)) := by
    have hbd : IsBoundedScopeDTS (6 * L) A := by
      rw [← hM]
      exact hperf
    exact ooc_of_boundedScopeDTS hbd (by omega)
  exact ⟨A, hperf, hsim, hscope, hsum, hpdf, hooc⟩

/-! ## Explicit Zero-Excess Perfect `(L, 3)`-DTS Certificates (`L ∈ {16, 17, 18, 19, 20, 22, 25}`) -/

/-- Zero-excess perfect `(16, 3)`-DTS certificate (`scope = 96`, `sum-of-lengths = 1296`). -/
def certK3L16 : List (List Nat) :=
  [[0, 3, 77, 96], [0, 11, 78, 95], [0, 6, 79, 94], [0, 5, 85, 92],
   [0, 10, 61, 91], [0, 24, 59, 90], [0, 20, 62, 89], [0, 21, 58, 86],
   [0, 23, 57, 83], [0, 14, 53, 82], [0, 1, 44, 76], [0, 2, 47, 72],
   [0, 16, 49, 71], [0, 8, 46, 64], [0, 9, 50, 63], [0, 4, 40, 52]]

/-- Zero-excess perfect `(17, 3)`-DTS certificate (`scope = 102`, `sum-of-lengths = 1462`). -/
def certK3L17 : List (List Nat) :=
  [[0, 11, 83, 102], [0, 30, 67, 101], [0, 14, 79, 100], [0, 12, 68, 99],
   [0, 2, 82, 98], [0, 8, 84, 97], [0, 26, 66, 95], [0, 6, 70, 94],
   [0, 18, 61, 93], [0, 15, 59, 92], [0, 17, 62, 90], [0, 22, 60, 85],
   [0, 7, 54, 81], [0, 20, 55, 78], [0, 4, 52, 57], [0, 1, 42, 51],
   [0, 3, 39, 49]]

/-- Zero-excess perfect `(18, 3)`-DTS certificate (`scope = 108`, `sum-of-lengths = 1638`). -/
def certK3L18 : List (List Nat) :=
  [[0, 14, 90, 108], [0, 15, 83, 107], [0, 3, 77, 106], [0, 25, 72, 105],
   [0, 20, 78, 104], [0, 9, 91, 102], [0, 6, 65, 101], [0, 21, 70, 100],
   [0, 10, 71, 99], [0, 12, 63, 98], [0, 16, 66, 97], [0, 23, 69, 96],
   [0, 13, 54, 88], [0, 2, 55, 87], [0, 5, 48, 67], [0, 4, 42, 64],
   [0, 1, 40, 57], [0, 7, 44, 52]]

/-- Zero-excess perfect `(19, 3)`-DTS certificate (`scope = 114`, `sum-of-lengths = 1824`). -/
def certK3L19 : List (List Nat) :=
  [[0, 3, 100, 114], [0, 5, 96, 113], [0, 24, 77, 112], [0, 25, 81, 110],
   [0, 8, 78, 109], [0, 27, 79, 107], [0, 7, 83, 106], [0, 2, 71, 105],
   [0, 10, 68, 104], [0, 16, 64, 102], [0, 6, 61, 98], [0, 13, 63, 95],
   [0, 20, 67, 93], [0, 18, 57, 90], [0, 15, 59, 89], [0, 12, 66, 87],
   [0, 19, 62, 84], [0, 9, 49, 60], [0, 1, 42, 46]]

/-- Zero-excess perfect `(20, 3)`-DTS certificate (`scope = 120`, `sum-of-lengths = 2020`). -/
def certK3L20 : List (List Nat) :=
  [[0, 18, 101, 120], [0, 25, 87, 119], [0, 7, 89, 118], [0, 5, 86, 117],
   [0, 13, 92, 116], [0, 30, 78, 115], [0, 21, 76, 114], [0, 17, 80, 113],
   [0, 2, 100, 110], [0, 3, 73, 109], [0, 16, 72, 107], [0, 15, 66, 105],
   [0, 20, 64, 104], [0, 11, 65, 99], [0, 22, 74, 97], [0, 26, 68, 95],
   [0, 6, 49, 77], [0, 8, 58, 67], [0, 1, 47, 61], [0, 4, 45, 57]]

/-- Zero-excess perfect `(22, 3)`-DTS certificate (`scope = 132`, `sum-of-lengths = 2442`). -/
def certK3L22 : List (List Nat) :=
  [[0, 21, 100, 132], [0, 26, 102, 131], [0, 39, 88, 130], [0, 3, 117, 129],
   [0, 34, 90, 128], [0, 18, 92, 127], [0, 30, 89, 125], [0, 31, 84, 124],
   [0, 5, 115, 123], [0, 6, 113, 122], [0, 25, 80, 121], [0, 16, 83, 120],
   [0, 11, 75, 119], [0, 15, 69, 112], [0, 20, 82, 106], [0, 22, 70, 103],
   [0, 23, 73, 101], [0, 1, 72, 99], [0, 2, 68, 87], [0, 14, 60, 77],
   [0, 7, 52, 65], [0, 4, 51, 61]]

/-- Zero-excess perfect `(25, 3)`-DTS certificate (`scope = 150`, `sum-of-lengths = 3150`). -/
def certK3L25 : List (List Nat) :=
  [[0, 6, 140, 150], [0, 12, 112, 149], [0, 28, 104, 148], [0, 5, 127, 147],
   [0, 11, 121, 146], [0, 26, 115, 145], [0, 29, 97, 143], [0, 16, 94, 141],
   [0, 15, 116, 139], [0, 31, 106, 138], [0, 33, 87, 136], [0, 34, 91, 133],
   [0, 21, 82, 132], [0, 18, 83, 131], [0, 2, 90, 130], [0, 24, 84, 129],
   [0, 8, 85, 126], [0, 14, 80, 123], [0, 19, 81, 117], [0, 22, 73, 108],
   [0, 9, 64, 102], [0, 17, 69, 96], [0, 3, 56, 95], [0, 4, 67, 74],
   [0, 1, 59, 72]]

theorem certK3L16_valid : checkPerfectDTSWithSum 16 3 (5 * 16 ^ 2 + 16) certK3L16 = true := by
  decide

theorem certK3L17_valid : checkPerfectDTSWithSum 17 3 (5 * 17 ^ 2 + 17) certK3L17 = true := by
  decide

theorem certK3L18_valid : checkPerfectDTSWithSum 18 3 (5 * 18 ^ 2 + 18) certK3L18 = true := by
  decide

theorem certK3L19_valid : checkPerfectDTSWithSum 19 3 (5 * 19 ^ 2 + 19) certK3L19 = true := by
  decide

theorem certK3L20_valid : checkPerfectDTSWithSum 20 3 (5 * 20 ^ 2 + 20) certK3L20 = true := by
  decide

theorem certK3L22_valid : checkPerfectDTSWithSum 22 3 (5 * 22 ^ 2 + 22) certK3L22 = true := by
  decide

theorem certK3L25_valid : checkPerfectDTSWithSum 25 3 (5 * 25 ^ 2 + 25) certK3L25 = true := by
  decide

theorem exists_zeroExcess_perfect_dts_16_3 :
    ∃ A : Fin 16 → NormalizedRuler 3,
      IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 96 ∧ dtsSumOfLengths A = 1296 ∧
      IsCyclicPerfectDifferenceFamily 193 (fun r i => (((A r).marks i : Nat) : ZMod 193)) ∧
      IsOpticalOrthogonalCode 193 4 (fun r => rulerCodeword 193 (A r)) :=
  exists_zeroExcess_perfect_k3_of_cert (by decide) certK3L16_valid

theorem exists_zeroExcess_perfect_dts_17_3 :
    ∃ A : Fin 17 → NormalizedRuler 3,
      IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 102 ∧ dtsSumOfLengths A = 1462 ∧
      IsCyclicPerfectDifferenceFamily 205 (fun r i => (((A r).marks i : Nat) : ZMod 205)) ∧
      IsOpticalOrthogonalCode 205 4 (fun r => rulerCodeword 205 (A r)) :=
  exists_zeroExcess_perfect_k3_of_cert (by decide) certK3L17_valid

theorem exists_zeroExcess_perfect_dts_18_3 :
    ∃ A : Fin 18 → NormalizedRuler 3,
      IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 108 ∧ dtsSumOfLengths A = 1638 ∧
      IsCyclicPerfectDifferenceFamily 217 (fun r i => (((A r).marks i : Nat) : ZMod 217)) ∧
      IsOpticalOrthogonalCode 217 4 (fun r => rulerCodeword 217 (A r)) :=
  exists_zeroExcess_perfect_k3_of_cert (by decide) certK3L18_valid

theorem exists_zeroExcess_perfect_dts_19_3 :
    ∃ A : Fin 19 → NormalizedRuler 3,
      IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 114 ∧ dtsSumOfLengths A = 1824 ∧
      IsCyclicPerfectDifferenceFamily 229 (fun r i => (((A r).marks i : Nat) : ZMod 229)) ∧
      IsOpticalOrthogonalCode 229 4 (fun r => rulerCodeword 229 (A r)) :=
  exists_zeroExcess_perfect_k3_of_cert (by decide) certK3L19_valid

theorem exists_zeroExcess_perfect_dts_20_3 :
    ∃ A : Fin 20 → NormalizedRuler 3,
      IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 120 ∧ dtsSumOfLengths A = 2020 ∧
      IsCyclicPerfectDifferenceFamily 241 (fun r i => (((A r).marks i : Nat) : ZMod 241)) ∧
      IsOpticalOrthogonalCode 241 4 (fun r => rulerCodeword 241 (A r)) :=
  exists_zeroExcess_perfect_k3_of_cert (by decide) certK3L20_valid

theorem exists_zeroExcess_perfect_dts_22_3 :
    ∃ A : Fin 22 → NormalizedRuler 3,
      IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 132 ∧ dtsSumOfLengths A = 2442 ∧
      IsCyclicPerfectDifferenceFamily 265 (fun r i => (((A r).marks i : Nat) : ZMod 265)) ∧
      IsOpticalOrthogonalCode 265 4 (fun r => rulerCodeword 265 (A r)) :=
  exists_zeroExcess_perfect_k3_of_cert (by decide) certK3L22_valid

theorem exists_zeroExcess_perfect_dts_25_3 :
    ∃ A : Fin 25 → NormalizedRuler 3,
      IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 150 ∧ dtsSumOfLengths A = 3150 ∧
      IsCyclicPerfectDifferenceFamily 301 (fun r i => (((A r).marks i : Nat) : ZMod 301)) ∧
      IsOpticalOrthogonalCode 301 4 (fun r => rulerCodeword 301 (A r)) :=
  exists_zeroExcess_perfect_k3_of_cert (by decide) certK3L25_valid

/-- **Table Theorem for New Zero-Excess Perfect `(L, 3)`-DTSs**:
for every `L ∈ {16, 17, 18, 19, 20, 22, 25}`, there exists a zero-excess perfect `(L, 3)`-DTS
simultaneously minimizing maximum scope (`6 L`) and sum-of-lengths (`5 L² + L`) and inducing a
cyclic `(12 L + 1, 4, 1)` Perfect Difference Family and `(12 L + 1, 4, 1)` Optical Orthogonal
Code. -/
theorem exists_new_zeroExcess_perfect_k3_table :
    ∀ L ∈ ({16, 17, 18, 19, 20, 22, 25} : Finset Nat),
      ∃ A : Fin L → NormalizedRuler 3,
        IsPerfectDTS A ∧
        IsSimultaneousOptimalDTS A ∧
        dtsMaxScope A = 6 * L ∧
        dtsSumOfLengths A = 5 * L ^ 2 + L ∧
        IsCyclicPerfectDifferenceFamily (12 * L + 1)
          (fun r i => (((A r).marks i : Nat) : ZMod (12 * L + 1))) ∧
        IsOpticalOrthogonalCode (12 * L + 1) 4
          (fun r => rulerCodeword (12 * L + 1) (A r)) := by
  intro L hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_zeroExcess_perfect_dts_16_3
  · exact exists_zeroExcess_perfect_dts_17_3
  · exact exists_zeroExcess_perfect_dts_18_3
  · exact exists_zeroExcess_perfect_dts_19_3
  · exact exists_zeroExcess_perfect_dts_20_3
  · exact exists_zeroExcess_perfect_dts_22_3
  · exact exists_zeroExcess_perfect_dts_25_3

/-! ## Improved Infinite Perfect `(L, 3)`-DTS Family and `5/6 + 1/906` HOSC `M = 3` Memory Limit -/

/-- **Improved Infinite Perfect `(L, 3)`-DTS Family and HOSC `M = 3` Encoding Memory Theorem**
(strictly improving Proposition 8 of Shehadeh, Kschischang, Sukmadji, and Kingsford, *IEEE Trans.
Inf. Theory* **71**(4):2517–2538, 2025):

Iterating Wild–Kotzig–Turgeon composition on our zero-excess perfect `(25, 3)`-DTS produces an
infinite strictly increasing sequence `L_m = iteratedWildKotzigCount 25 3 m`
(`12 * L_m + 1 = 301 ^ (m + 1)`) of perfect, scope-optimal `(L_m, 3)`-DTSs `A_m` satisfying:
1. Exact sum of lengths `(5 + 1 / 151) * L_m ^ 2 + (1 - 25 / 151) * L_m`
   (improving `(5 + 1 / 91) * L ^ 2 + (1 - 15 / 91) * L`),
2. Exact HOSC `M = 3` encoding memory ratio `5 / 6 + 1 / 906 + 21 / (151 * L_m)`,
3. Strict domination `hoscEncodingMemoryRatio 6 (A_m) < 5 / 6 + 1 / 546` over the previous
   asymptotic limit already at **every finite iterate `m ≥ 1`**, and
4. Arbitrarily close convergence from above to `5 / 6 + 1 / 906`. -/
theorem exists_infinite_k3_hosc_memory_906 :
    let L := iteratedWildKotzigCount 25 3
    ∃ A : (m : Nat) → Fin (L m) → NormalizedRuler 3,
      StrictMono L ∧
      (∀ m : Nat, 12 * L m + 1 = 301 ^ (m + 1)) ∧
      (∀ m : Nat, IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 6 * L m) ∧
      (∀ m : Nat,
        (dtsSumOfLengths (A m) : Rat) =
          ((5 : Rat) + 1 / 151) * (L m : Rat) ^ 2 + ((1 : Rat) - 25 / 151) * (L m : Rat)) ∧
      (∀ m : Nat,
        hoscEncodingMemoryRatio 6 (A m) =
          (5 : Rat) / 6 + (1 : Rat) / 906 + (21 : Rat) / (151 * (L m : Rat))) ∧
      (∀ m : Nat, 1 ≤ m → hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 546) ∧
      (∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
        hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 906 + ε) := by
  intro L
  rcases exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum certK3L25_valid with
    ⟨A₀, hperf₀, hsum₀⟩
  let A : (m : Nat) → Fin (L m) → NormalizedRuler 3 :=
    fun m => iteratedWildKotzigDTS agl1F4Family A₀ hperf₀ m
  have hL_mono : StrictMono L := iteratedWildKotzigCount_strictMono (by decide) (by decide)
  have hL_pos : ∀ m : Nat, 1 ≤ L m := by
    intro m
    have h0 : 25 ≤ L m := by
      have : L 0 ≤ L m := hL_mono.monotone (Nat.zero_le m)
      simpa [L, iteratedWildKotzigCount] using this
    omega
  have hclosed : ∀ m : Nat, 12 * L m + 1 = 301 ^ (m + 1) := by
    intro m
    have hc := iteratedWildKotzigCount_closed_form 25 3 m
    simpa [L] using hc
  have hperf_all : ∀ m : Nat,
      IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 6 * L m := by
    intro m
    have hp : IsPerfectDTS (A m) := iteratedWildKotzigDTS_isPerfect agl1F4Family A₀ hperf₀ m
    have hM : dtsDifferenceCount (L m) 3 = 6 * L m := by
      unfold dtsDifferenceCount
      have : 3 * (3 + 1) / 2 = 6 := by decide
      rw [this]
      ring
    exact ⟨hp, isOptimalScopeDTS_of_isPerfectDTS hp,
      (dtsMaxScope_eq_of_isPerfectDTS (hL_pos m) (by decide) hp).trans hM⟩
  have hsum_all : ∀ m : Nat,
      (dtsSumOfLengths (A m) : Rat) =
        ((5 : Rat) + 1 / 151) * (L m : Rat) ^ 2 + ((1 : Rat) - 25 / 151) * (L m : Rat) := by
    intro m
    have hinv := iteratedWildKotzig_polynomial_invariant agl1F4Family A₀ hperf₀ m
    have hP3 : 3 * (3 + 1) / 2 = 6 := by decide
    dsimp only at hinv
    rw [hP3, hsum₀] at hinv
    have hnat : 3775 * dtsSumOfLengths (A m) = 3150 * (6 * (L m) ^ 2 + L m) := by
      simpa [A, L] using hinv
    have hrat : (3775 : Rat) * (dtsSumOfLengths (A m) : Rat) =
        (3150 : Rat) * (6 * (L m : Rat) ^ 2 + (L m : Rat)) := by
      exact_mod_cast hnat
    have h3775 : (3775 : Rat) ≠ 0 := by decide
    have hdiv : (dtsSumOfLengths (A m) : Rat) =
        ((3150 : Rat) * (6 * (L m : Rat) ^ 2 + (L m : Rat))) / 3775 := by
      rw [eq_div_iff h3775, mul_comm]
      exact hrat
    rw [hdiv]
    ring
  have hmem_all : ∀ m : Nat,
      hoscEncodingMemoryRatio 6 (A m) =
        (5 : Rat) / 6 + (1 : Rat) / 906 + (21 : Rat) / (151 * (L m : Rat)) := by
    intro m
    have hr := iteratedWildKotzig_k3_hoscMemoryRatio (L₀ := 25) (by decide) A₀ hperf₀ hsum₀ m
    dsimp only [A, L]
    rw [hr]
    have hLm_ne : (iteratedWildKotzigCount 25 3 m : Rat) ≠ 0 :=
      ne_of_gt (by exact_mod_cast (show 0 < iteratedWildKotzigCount 25 3 m from hL_pos m))
    push_cast
    field_simp [hLm_ne]
    ring
  have hbeat_546 : ∀ m : Nat, 1 ≤ m →
      hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 546 := by
    intro m hm
    rw [hmem_all m]
    have hL1 : 7550 ≤ L m := by
      have h1m : L 1 ≤ L m := hL_mono.monotone hm
      have hL1_val : L 1 = 7550 := by decide
      omega
    have hL1_rat : (7550 : Rat) ≤ (L m : Rat) := by exact_mod_cast hL1
    have hpos_denom : (0 : Rat) < 151 * (L m : Rat) := by
      have : (0 : Rat) < (L m : Rat) := lt_of_lt_of_le (by norm_num) hL1_rat
      linarith
    have hrem_le : (21 : Rat) / (151 * (L m : Rat)) ≤ (21 : Rat) / (151 * 7550) := by
      rw [div_le_div_iff₀ hpos_denom (by norm_num)]
      linarith
    have hstrict : (5 : Rat) / 6 + (1 : Rat) / 906 + (21 : Rat) / (151 * 7550) <
        (5 : Rat) / 6 + (1 : Rat) / 546 := by norm_num
    linarith
  have hasymp : ∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
      hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 906 + ε := by
    intro ε hε
    -- Since `StrictMono L` implies `m ≤ L m`, choose `M` above `21 / (151 * ε) + 1` via `ε.den * 21 + 1`!
    obtain ⟨M, hM_gt⟩ : ∃ M : Nat, (21 : Rat) / (151 * ε) < (M : Rat) := by
      rcases exists_nat_gt ((21 : Rat) / (151 * ε)) with ⟨M, hM⟩
      exact ⟨M, hM⟩
    refine ⟨max M 1, fun m hm => ?_⟩
    rw [hmem_all m]
    have hmM : M ≤ m := le_trans (le_max_left M 1) hm
    have hm_le_Lm : m ≤ L m := hL_mono.id_le m
    have hM_le_Lm : (M : Rat) ≤ (L m : Rat) := by exact_mod_cast (le_trans hmM hm_le_Lm)
    have hLm_gt : (21 : Rat) / (151 * ε) < (L m : Rat) := lt_of_lt_of_le hM_gt hM_le_Lm
    have h151ε : (0 : Rat) < 151 * ε := by linarith
    have hmul : (21 : Rat) < (L m : Rat) * (151 * ε) := (div_lt_iff₀ h151ε).1 hLm_gt
    have h151Lm : (0 : Rat) < 151 * (L m : Rat) := by
      have : (0 : Rat) < (L m : Rat) := by exact_mod_cast (show 0 < L m from hL_pos m)
      linarith
    have hrem_lt : (21 : Rat) / (151 * (L m : Rat)) < ε := by
      rw [div_lt_iff₀ h151Lm]
      linarith
    linarith
  exact ⟨A, hL_mono, hclosed, hperf_all, hsum_all, hmem_all, hbeat_546, hasymp⟩

end TruthMines.DifferenceTriangleSets
