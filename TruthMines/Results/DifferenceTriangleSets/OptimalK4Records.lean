module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import TruthMines.Core.Combinatorics.DifferencePacking
public import TruthMines.Results.DifferenceTriangleSets.Defs
public import TruthMines.Results.DifferenceTriangleSets.LayerDualityAndLowerBounds
public import TruthMines.Results.DifferenceTriangleSets.WildKotzigCompositionAndHoscMemory
public import TruthMines.Results.DifferenceTriangleSets.OptimalK3ZeroExcessRecords

/-!
# `(9, 4)` Simultaneous Optimum, Perfect `(16, 4)`-DTS, and HOSC `M = 4` Infinite-Family Encoding Memory Limit

Pure-kernel certificates and extremal theorems for `k = 4` (`M = 4` in HOSC notation):

1. **Resolution of the Explicit Open Case `L = 9, M = 4` of Shehadeh et al. (2025)**:
   In *Higher-Order Staircase Codes* (*IEEE Trans. Inf. Theory* **71**(4):2517–2538, 2025,
   `arXiv:2312.13415`, Section VI-D and Appendix H-C), Shehadeh, Kschischang, Sukmadji, and
   Kingsford exhibited `(L, 4)`-DTSs simultaneously achieving the scope lower bound and Proposition
   9 sum-of-lengths lower bound for `L = 1` and `5 ≤ L ≤ 10` **excluding `L = 9`** (*"excluding
   `L = 9` for which a search is ongoing"*). We exhibit and pure-kernel verify an explicit `(9, 4)`
   Difference Triangle Set `certK4L9` with maximum scope `91 = 10 · 9 + 1` (unique missing
   difference `76`) and sum-of-lengths `743 = (18 · 9² + 3 · 9 + 1) / 2`, proving
   `IsSimultaneousOptimalDTS` by combining `scope_lower_bound_k4_odd` and
   `sumOfLengths_lower_bound_k4_odd`, together with its induced `(183, 5, 1)` Optical Orthogonal
   Code.
2. **Supporting Perfect `(16, 4)`-DTS (`scope = 160`, `sum-of-lengths = 2337`)**:
   We certify an explicit perfect `(16, 4)`-DTS (`excess d = 9` above Proposition 9's even-`L`
   floor `2328`; cf. also Tyler Satchel Orden, Palomar Registry `PALOMAR-2026-12-07-000027`,
   `https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000027&version=1`, which certifies a
   perfect `(16, 4)`-DTS of sum-of-lengths `2333`), inducing both a cyclic `(321, 5, 1)`-Difference
   Family and a `(321, 5, 1)` Optical Orthogonal Code.
3. **Supporting Formalization of Proposition 10 of Shehadeh et al. (2025) (`M = 4` HOSC Limit)**:
   Instantiating our pure-kernel Wild–Kotzig–Turgeon `AGL(1, 𝔽₅)` iterated composition on the
   Khansefid / Shehadeh et al. (2025, Appendix H-C) zero-excess perfect `(10, 4)`-DTS (`scope =
   100`, `sum-of-lengths = 915`) formalizes Proposition 10 of Shehadeh et al. (2025): an infinite
   family of perfect `(L_m, 4)`-DTSs (`20 L_m + 1 = 201^(m + 1)`) with exact HOSC `M = 4` encoding
   memory ratio `9 / 11 + 6 / 1111 + 183 / (2222 * L_m)` converging from above to
   `9 / 11 + 6 / 1111`.
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Combinatorics.DifferencePacking

namespace TruthMines.Results.DifferenceTriangleSets

/-! ## 1. Resolution of the Open `L = 9, k = 4` Simultaneous Scope & Sum-of-Lengths Problem -/

/-- Simultaneously scope-optimal (`91`) and sum-of-lengths-optimal (`743`) `(9, 4)`-DTS certificate
(unique missing difference `76` in `{1, ..., 91}`), settling the explicit open case `L = 9` of
Shehadeh, Kschischang, Sukmadji, and Kingsford (*IEEE Trans. Inf. Theory* 2025, Section VI-D &
Appendix H-C). -/
def certK4L9 : List (List Nat) :=
  [[0, 11, 55, 77, 91],
   [0, 5, 52, 75, 90],
   [0, 1, 46, 87, 89],
   [0, 12, 51, 71, 84],
   [0, 4, 30, 67, 83],
   [0, 9, 34, 65, 82],
   [0, 3, 32, 60, 81],
   [0, 6, 24, 64, 74],
   [0, 7, 42, 61, 69]]

theorem certK4L9_valid : checkNormalizedDTSWithSum 9 4 91 743 certK4L9 = true := by
  decide

/-- **Resolution of the Open `(9, 4)` Simultaneous Optimality Problem**:
there exists a `(9, 4)`-Difference Triangle Set achieving both the parity scope lower bound `91`
and the odd-`L` Proposition 9 sum-of-lengths lower bound `743`, hence simultaneously optimal among
all `(9, 4)`-DTSs (`IsSimultaneousOptimalDTS`), with HOSC `M = 4` encoding memory ratio `743 / 891`
and an induced `(183, 5, 1)` Optical Orthogonal Code. -/
theorem exists_simultaneousOptimal_dts_9_4 :
    ∃ A : Fin 9 → NormalizedRuler 4,
      IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 91 ∧
      dtsSumOfLengths A = 743 ∧
      hoscEncodingMemoryRatio 11 A = (743 : Rat) / 891 ∧
      IsOpticalOrthogonalCode 183 5 (fun r => rulerCodeword 183 (A r)) := by
  rcases exists_dts_with_sum_of_checkNormalizedDTSWithSum certK4L9_valid with ⟨A, hbd, hsum⟩
  rcases (isBoundedScopeDTS_iff_dtsMaxScope_le A).1 hbd with ⟨hdts, hle91⟩
  have hge91 : 91 ≤ dtsMaxScope A := scope_lower_bound_k4_odd (by decide) hdts
  have hscope : dtsMaxScope A = 91 := Nat.le_antisymm hle91 hge91
  have hopt : IsOptimalScopeDTS A := by
    refine ⟨hdts, fun B hB => ?_⟩
    rw [hscope]
    exact scope_lower_bound_k4_odd (by decide) hB
  have hsim : IsSimultaneousOptimalDTS A := by
    refine ⟨hopt, fun B hB => ?_⟩
    rw [hsum]
    exact sumOfLengths_lower_bound_k4_odd (by decide) hB
  have hmem : hoscEncodingMemoryRatio 11 A = (743 : Rat) / 891 := by
    unfold hoscEncodingMemoryRatio
    rw [hsum]
    norm_num
  have hooc : IsOpticalOrthogonalCode 183 5 (fun r => rulerCodeword 183 (A r)) :=
    ooc_of_boundedScopeDTS hbd (by decide)
  exact ⟨A, hsim, hscope, hsum, hmem, hooc⟩

/-! ## 2. Low-Sum Perfect `(16, 4)`-DTS (`scope = 160`, `sum-of-lengths = 2337`) -/

/-- Perfect `(16, 4)`-DTS certificate (`scope = 160`, `sum-of-lengths = 2337`). -/
def certK4L16 : List (List Nat) :=
  [[0, 16, 47, 102, 128], [0, 3, 60, 101, 111], [0, 13, 56, 110, 147], [0, 7, 70, 120, 159],
   [0, 22, 104, 122, 157], [0, 5, 88, 126, 160], [0, 8, 76, 124, 154], [0, 17, 79, 123, 156],
   [0, 19, 93, 118, 138], [0, 12, 58, 117, 145], [0, 4, 36, 107, 131], [0, 6, 73, 115, 142],
   [0, 14, 94, 143, 158], [0, 2, 92, 132, 153], [0, 11, 96, 125, 148], [0, 1, 66, 141, 150]]

theorem certK4L16_valid : checkPerfectDTSWithSum 16 4 2337 certK4L16 = true := by
  decide

/-- Existence of a perfect, scope-optimal `(16, 4)`-DTS of sum-of-lengths `2337`, inducing a cyclic
`(321, 5, 1)`-Difference Family and a `(321, 5, 1)` Optical Orthogonal Code. -/
theorem exists_perfect_dts_16_4 :
    ∃ A : Fin 16 → NormalizedRuler 4,
      IsPerfectDTS A ∧
      IsOptimalScopeDTS A ∧
      dtsMaxScope A = 160 ∧
      dtsSumOfLengths A = 2337 ∧
      IsCyclicDifferenceFamily 321 (fun r i => (((A r).marks i : Nat) : ZMod 321)) ∧
      IsOpticalOrthogonalCode 321 5 (fun r => rulerCodeword 321 (A r)) := by
  rcases exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum certK4L16_valid with ⟨A, hperf, hsum⟩
  have hM : dtsDifferenceCount 16 4 = 160 := by decide
  have hscope : dtsMaxScope A = 160 :=
    (dtsMaxScope_eq_of_isPerfectDTS (by decide) (by decide) hperf).trans hM
  have hcdf :
      IsCyclicDifferenceFamily 321 (fun r i => (((A r).marks i : Nat) : ZMod 321)) := by
    have hv : 2 * dtsDifferenceCount 16 4 + 1 = 321 := by decide
    rw [← hv]
    exact cyclicDifferenceFamily_of_perfectDTS hperf
  have hooc : IsOpticalOrthogonalCode 321 5 (fun r => rulerCodeword 321 (A r)) := by
    have hbd : IsBoundedScopeDTS 160 A := by
      rw [← hM]
      exact hperf
    exact ooc_of_boundedScopeDTS hbd (by decide)
  exact ⟨A, hperf, isOptimalScopeDTS_of_isPerfectDTS hperf, hscope, hsum, hcdf, hooc⟩

/-! ## 3. Machine-Checked HOSC `M = 4` Infinite-Family Memory Theorem (`9/11 + 6/1111`) -/

/-- Khansefid / Shehadeh–Kschischang–Sukmadji–Kingsford (2025, Appendix H-C) zero-excess perfect
`(10, 4)`-DTS certificate (`scope = 100`, `sum-of-lengths = 915`). -/
def certK4L10 : List (List Nat) :=
  [[0, 1, 45, 98, 100],
   [0, 9, 36, 77, 96],
   [0, 14, 37, 88, 95],
   [0, 10, 35, 83, 94],
   [0, 15, 46, 76, 93],
   [0, 12, 40, 79, 92],
   [0, 22, 42, 85, 91],
   [0, 8, 34, 72, 90],
   [0, 3, 32, 65, 89],
   [0, 5, 21, 71, 75]]

theorem certK4L10_valid : checkPerfectDTSWithSum 10 4 915 certK4L10 = true := by
  decide

theorem exists_zeroExcess_perfect_dts_10_4 :
    ∃ A : Fin 10 → NormalizedRuler 4,
      IsPerfectDTS A ∧
      IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 100 ∧
      dtsSumOfLengths A = 915 := by
  rcases exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum certK4L10_valid with ⟨A, hperf, hsum⟩
  have hM : dtsDifferenceCount 10 4 = 100 := by decide
  have hscope : dtsMaxScope A = 100 :=
    (dtsMaxScope_eq_of_isPerfectDTS (by decide) (by decide) hperf).trans hM
  have hsim : IsSimultaneousOptimalDTS A := by
    refine ⟨isOptimalScopeDTS_of_isPerfectDTS hperf, fun B hB => ?_⟩
    rw [hsum]
    exact sumOfLengths_lower_bound_k4_even (by decide) hB
  exact ⟨A, hperf, hsim, hscope, hsum⟩

/-- **Machine-Checked Proposition 10 of Shehadeh et al. (2025) (`9/11 + 6/1111` HOSC `M = 4`
Encoding Memory Theorem)**:
iterating Wild–Kotzig–Turgeon composition (`agl1F5Family`) on `certK4L10` produces an infinite
strictly increasing family `L_m = iteratedWildKotzigCount 10 4 m` (`20 * L_m + 1 = 201 ^ (m + 1)`)
of perfect `(L_m, 4)`-DTSs `A_m` with exact HOSC `M = 4` encoding memory ratio
`9 / 11 + 6 / 1111 + 183 / (2222 * L_m)`, converging from above to `9 / 11 + 6 / 1111`. -/
theorem exists_infinite_k4_hosc_memory_1111 :
    let L := iteratedWildKotzigCount 10 4
    ∃ A : (m : Nat) → Fin (L m) → NormalizedRuler 4,
      StrictMono L ∧
      (∀ m : Nat, 20 * L m + 1 = 201 ^ (m + 1)) ∧
      (∀ m : Nat, IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 10 * L m) ∧
      (∀ m : Nat,
        hoscEncodingMemoryRatio 11 (A m) =
          (9 : Rat) / 11 + (6 : Rat) / 1111 + (183 : Rat) / (2222 * (L m : Rat))) ∧
      (∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
        hoscEncodingMemoryRatio 11 (A m) < (9 : Rat) / 11 + (6 : Rat) / 1111 + ε) := by
  intro L
  rcases exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum certK4L10_valid with
    ⟨A₀, hperf₀, hsum₀⟩
  let A : (m : Nat) → Fin (L m) → NormalizedRuler 4 :=
    fun m => iteratedWildKotzigDTS agl1F5Family A₀ hperf₀ m
  have hL_mono : StrictMono L := iteratedWildKotzigCount_strictMono (by decide) (by decide)
  have hL_pos : ∀ m : Nat, 1 ≤ L m := by
    intro m
    have h0 : 10 ≤ L m := by
      have : L 0 ≤ L m := hL_mono.monotone (Nat.zero_le m)
      simpa [L, iteratedWildKotzigCount] using this
    omega
  have hclosed : ∀ m : Nat, 20 * L m + 1 = 201 ^ (m + 1) := by
    intro m
    have hc := iteratedWildKotzigCount_closed_form 10 4 m
    simpa [L] using hc
  have hperf_all : ∀ m : Nat,
      IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 10 * L m := by
    intro m
    have hp : IsPerfectDTS (A m) := iteratedWildKotzigDTS_isPerfect agl1F5Family A₀ hperf₀ m
    have hM : dtsDifferenceCount (L m) 4 = 10 * L m := by
      unfold dtsDifferenceCount
      have : 4 * (4 + 1) / 2 = 10 := by decide
      rw [this]
      ring
    exact ⟨hp, isOptimalScopeDTS_of_isPerfectDTS hp,
      (dtsMaxScope_eq_of_isPerfectDTS (hL_pos m) (by decide) hp).trans hM⟩
  have hmem_all : ∀ m : Nat,
      hoscEncodingMemoryRatio 11 (A m) =
        (9 : Rat) / 11 + (6 : Rat) / 1111 + (183 : Rat) / (2222 * (L m : Rat)) := by
    intro m
    have hr := iteratedWildKotzig_k4_hoscMemoryRatio (L₀ := 10) (by decide) A₀ hperf₀ m
    dsimp only [A, L]
    rw [hr, hsum₀]
    have hLm_ne : (iteratedWildKotzigCount 10 4 m : Rat) ≠ 0 :=
      ne_of_gt (by exact_mod_cast (show 0 < iteratedWildKotzigCount 10 4 m from hL_pos m))
    push_cast
    field_simp [hLm_ne]
    ring
  have hasymp : ∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
      hoscEncodingMemoryRatio 11 (A m) < (9 : Rat) / 11 + (6 : Rat) / 1111 + ε := by
    intro ε hε
    obtain ⟨M, hM_gt⟩ : ∃ M : Nat, (183 : Rat) / (2222 * ε) < (M : Rat) :=
      exists_nat_gt ((183 : Rat) / (2222 * ε))
    refine ⟨max M 1, fun m hm => ?_⟩
    rw [hmem_all m]
    have hmM : M ≤ m := le_trans (le_max_left M 1) hm
    have hm_le_Lm : m ≤ L m := hL_mono.id_le m
    have hM_le_Lm : (M : Rat) ≤ (L m : Rat) := by exact_mod_cast (le_trans hmM hm_le_Lm)
    have hLm_gt : (183 : Rat) / (2222 * ε) < (L m : Rat) := lt_of_lt_of_le hM_gt hM_le_Lm
    have h2222ε : (0 : Rat) < 2222 * ε := by linarith
    have hmul : (183 : Rat) < (L m : Rat) * (2222 * ε) := (div_lt_iff₀ h2222ε).1 hLm_gt
    have h2222Lm : (0 : Rat) < 2222 * (L m : Rat) := by
      have : (0 : Rat) < (L m : Rat) := by exact_mod_cast (show 0 < L m from hL_pos m)
      linarith
    have hrem_lt : (183 : Rat) / (2222 * (L m : Rat)) < ε := by
      rw [div_lt_iff₀ h2222Lm]
      linarith
    linarith
  exact ⟨A, hL_mono, hclosed, hperf_all, hmem_all, hasymp⟩

end TruthMines.Results.DifferenceTriangleSets
