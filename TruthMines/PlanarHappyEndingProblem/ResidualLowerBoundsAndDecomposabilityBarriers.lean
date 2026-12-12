import TruthMines.PlanarHappyEndingProblem.FerrersHookCyclesAndHeptagonUpperBound

/-!
# Residual Lower Bounds, Collapse of Schroeder's Section 9 Conditional Interval, and Method Barriers

This module formalizes unconditional residual lower-bound obstructions advancing Schroeder (2026,
Section 9), proves the exact conditional collapse of Schroeder's `[114, 121]` interval under the
Erdős–Tuza–Valtr conjecture, and records contiguous-decomposability method barriers:

1. **Unconditional Residual Lower Bounds (`D_n ≥ 2^(n - 2) - n + 1` for all `n ≥ 6`)**:
   - Proves by induction on `cnt` that every cup `U` ending at `x` and cap `A` starting at `x`
     in `esRangeConfig m iMin cnt` satisfy `U.length + A.length ≤ m + 2`.
   - Deduces that `esRangeConfig (n - 2) 2 (n - 4)` avoids residual `n`-junctions
     (`AvoidsResidualJunction n`), yielding `D_n ≥ 2^(n - 2) - n + 1` for all `n ≥ 6`:
     - `D_7 ≥ 26` (`heptagon_residual_ge_26`, matching Schroeder 2026 Section 9 in pure kernel),
     - `D_8 ≥ 57` (`octagon_residual_ge_57`, strictly improving Schroeder 2026 Section 9's
       unconditional `D_8 ≥ 50` by `+7`),
     - `C_n + D_n + 2 ≥ 2^(n - 1) - n + 1` (`heptagon_combined_ge_58`, `octagon_combined_ge_121`,
       strictly improving Schroeder 2026 Section 9's `C_8 + D_8 + 2 ≥ 114` by `+7`).
2. **Exact Collapse of Schroeder's Conditional ETV Interval (`[114, 121] → 121`)**:
   - Schroeder (2026, Section 9, p. 20) notes `D_n ≤ M_n(n - 2, n)` and states that the
     Erdős–Tuza–Valtr (ETV) conjecture places `D_8 ≤ 57` and `C_8 + D_8 + 2 ∈ [114, 121]`.
     Combining `D_n ≤ M_n(n - 2, n)` with our unconditional lower bound `D_n ≥ 2^(n - 2) - n + 1`
     proves `etv_implies_exact_residual_all_n`: under ETV for `(n, n - 2, n)`, `D_n` is pinned to
     the exact value `2^(n - 2) - n + 1` for every `n ≥ 6` (`D_8 = 57`, `C_8 + D_8 + 2 = 121`).
3. **Contiguous-Decomposability Method Barrier and Abscissa-Ordered Reduction**:
   - Proves `contiguouslyDecomposable_method_barrier`: any configuration of size `≥ 2^(k - 2) + 1`
     avoiding convex `k`-gons (`k ≥ 3`) must satisfy `¬ IsContiguouslyDecomposable cfg`.
   - Proves `orderedConfig_avoiding_bound_iff_erdosSzekeresForcing`.
-/

namespace TruthMines.PlanarHappyEndingProblem

open OrderedPlanarConfig

/-! ## Section A: Junction Capacity of `esRangeConfig` and Residual Lower Bounds -/

section ResidualLowerBounds

/-- **Junction Capacity of `esRangeConfig`**:
In `esRangeConfig m iMin cnt` (`1 ≤ m`, `iMin + cnt ≤ m`), for any vertex `x`, any cup `U`
ending at `x` and any cap `A` starting at `x` satisfy `U.length + A.length ≤ m + 2`. -/
theorem esRangeConfig_junction_sum_le (m iMin : ℕ) (hm : 1 ≤ m) :
    ∀ (cnt : ℕ), iMin + cnt ≤ m →
      ∀ (x : Fin (esRangeSize m iMin cnt)) (U A : List (Fin (esRangeSize m iMin cnt))),
        IsCupChain (esRangeConfig m iMin cnt) U → U.getLast? = some x →
        IsCapChain (esRangeConfig m iMin cnt) A → A.head? = some x →
        U.length + A.length ≤ m + 2
  | 0, hLe, _x, U, A, hUCup, _hULast, hACap, _hAHead => by
    unfold esRangeConfig at hUCup hACap
    have hULe : U.length ≤ iMin + 1 := (esCapCupBlock_max_chains (m - iMin) iMin U).2 hUCup
    have hALe : A.length ≤ m - iMin + 1 := (esCapCupBlock_max_chains (m - iMin) iMin A).1 hACap
    have hiLe : iMin ≤ m := by omega
    omega
  | cnt + 1, hLe, x, U, A, hUCup, hULast, hACap, hAHead => by
    let j := iMin + cnt + 1
    let NR := (m - j + j).choose (m - j)
    let cfgL := esRangeConfig m iMin cnt
    let cfgR := esCapCupBlock (m - j) j
    let x' : Fin (esRangeSize m iMin cnt + NR) := x
    let U' : List (Fin (esRangeSize m iMin cnt + NR)) := U
    let A' : List (Fin (esRangeSize m iMin cnt + NR)) := A
    have hULast' : U'.getLast? = some x' := hULast
    have hAHead' : A'.head? = some x' := hAHead
    have ihJunc := esRangeConfig_junction_sum_le m iMin hm cnt (by omega)
    have ihInv := esRangeConfig_invariants m iMin hm cnt (by omega)
    change IsCupChain (cupArcAppend cfgL cfgR) U' at hUCup
    change IsCapChain (cupArcAppend cfgL cfgR) A' at hACap
    rcases cupChain_split_cupArcAppend hUCup with ⟨UL, UR, hUL, _hUR, hUEq, hULNe_imp⟩
    rcases capChain_split_cupArcAppend hACap with ⟨AL, AR, hAL, hAR, hAEq, hARNe_imp⟩
    have hULMax : UL.length ≤ iMin + cnt + 1 := ihInv.1 UL hUL
    have hARMax : AR.length ≤ m - j + 1 := (esCapCupBlock_max_chains (m - j) j AR).1 hAR
    have hULen : U'.length = UL.length + UR.length := by
      rw [hUEq, List.length_append, List.length_map, List.length_map]
    have hALen : A'.length = AL.length + AR.length := by
      rw [hAEq, List.length_append, List.length_map, List.length_map]
    have hSplitFin :
        (∃ xL : Fin (esRangeSize m iMin cnt), x' = Fin.castAdd NR xL) ∨
        (∃ xR : Fin NR, x' = Fin.natAdd (esRangeSize m iMin cnt) xR) := by
      by_cases hLt : x'.1 < esRangeSize m iMin cnt
      · exact Or.inl ⟨⟨x'.1, hLt⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨x'.1 - esRangeSize m iMin cnt, by omega⟩, Fin.ext (by simp [Fin.natAdd]; omega)⟩
    rcases hSplitFin with ⟨xL, hxEq⟩ | ⟨xR, hxEq⟩
    · have hURNil : UR = [] := by
        by_contra hURNe
        have hLast : (UL.map (Fin.castAdd NR) ++
            UR.map (Fin.natAdd (esRangeSize m iMin cnt))).getLast? =
            (UR.map (Fin.natAdd (esRangeSize m iMin cnt))).getLast? :=
          List.getLast?_append_of_ne_nil _ (by simp [hURNe])
        have hLastU := (congrArg List.getLast? hUEq).symm.trans hULast'
        rw [hLastU] at hLast
        cases hEq : UR.getLast? with
        | none => rw [List.getLast?_map, hEq] at hLast; simp at hLast
        | some r =>
          rw [List.getLast?_map, hEq] at hLast
          simp only [Option.map_some, Option.some.injEq] at hLast
          have hLt := fin_castAdd_lt_natAdd xL r
          rw [← hxEq, hLast] at hLt
          exact lt_irrefl _ hLt
      have hxULast : UL.getLast? = some xL := by
        have hLastU := (congrArg List.getLast? hUEq).symm.trans hULast'
        rw [hURNil, List.map_nil, List.append_nil, List.getLast?_map] at hLastU
        cases hEq : UL.getLast? with
        | none => rw [hEq] at hLastU; simp at hLastU
        | some yL =>
          rw [hEq] at hLastU
          simp only [Option.map_some, Option.some.injEq] at hLastU
          have hEq' : Fin.castAdd NR yL = Fin.castAdd NR xL := hLastU.trans hxEq
          exact congrArg Option.some (Fin.ext (by simpa [Fin.castAdd] using Fin.ext_iff.mp hEq'))
      by_cases hARNil : AR = []
      · have hxAHead : AL.head? = some xL := by
          have hHeadA := (congrArg List.head? hAEq).symm.trans hAHead'
          rw [hARNil, List.map_nil, List.append_nil, List.head?_map] at hHeadA
          cases hEq : AL.head? with
          | none => rw [hEq] at hHeadA; simp at hHeadA
          | some yL =>
            rw [hEq] at hHeadA
            simp only [Option.map_some, Option.some.injEq] at hHeadA
            have hEq' : Fin.castAdd NR yL = Fin.castAdd NR xL := hHeadA.trans hxEq
            exact congrArg Option.some (Fin.ext (by simpa [Fin.castAdd] using Fin.ext_iff.mp hEq'))
        have hSum := ihJunc xL UL AL hUL hxULast hAL hxAHead
        change U'.length + A'.length ≤ m + 2
        rw [hULen, hALen, hURNil, hARNil]
        simp only [List.length_nil, add_zero]
        exact hSum
      · have hAL1 : AL.length ≤ 1 := hARNe_imp hARNil
        change U'.length + A'.length ≤ m + 2
        rw [hULen, hALen, hURNil, List.length_nil, add_zero]
        dsimp [j] at hARMax
        omega
    · have hALNil : AL = [] := by
        by_contra hALNe
        have hHead : (AL.map (Fin.castAdd NR) ++
            AR.map (Fin.natAdd (esRangeSize m iMin cnt))).head? =
            (AL.map (Fin.castAdd NR)).head? :=
          List.head?_append_of_ne_nil _ (by simp [hALNe])
        have hHeadA := (congrArg List.head? hAEq).symm.trans hAHead'
        rw [hHeadA] at hHead
        cases hEq : AL.head? with
        | none => rw [List.head?_map, hEq] at hHead; simp at hHead
        | some l =>
          rw [List.head?_map, hEq] at hHead
          simp only [Option.map_some, Option.some.injEq] at hHead
          have hLt := fin_castAdd_lt_natAdd l xR
          have hEq' : Fin.castAdd NR l = Fin.natAdd (esRangeSize m iMin cnt) xR :=
            hHead.symm.trans hxEq
          rw [hEq'] at hLt
          exact lt_irrefl _ hLt
      have hULe : U'.length ≤ j + 1 := by
        rw [hULen]
        by_cases hULNil : UL = []
        · rw [hULNil, List.length_nil, zero_add]
          exact (esCapCupBlock_max_chains (m - j) j UR).2 _hUR
        · have hUR1 : UR.length ≤ 1 := hULNe_imp hULNil
          dsimp [j]
          omega
      change U'.length + A'.length ≤ m + 2
      rw [hALen, hALNil, List.length_nil, zero_add]
      dsimp [j] at hARMax hULe
      omega

/-- Exact binomial identity `esRangeSize (n - 2) 2 (n - 4) = 2 ^ (n - 2) - n + 1` for `n ≥ 6`. -/
lemma esRangeSize_residual_eq (n : ℕ) (hn : 6 ≤ n) :
    esRangeSize (n - 2) 2 (n - 4) = 2 ^ (n - 2) - n + 1 := by
  rw [esRangeSize_eq_sum (by omega : 2 + (n - 4) ≤ n - 2)]
  have hSub : n - 4 + 1 = n - 3 := by omega
  rw [hSub]
  have hSumAll : ∑ i ∈ Finset.range (n - 1), (n - 2).choose i = 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.sum_range_choose]
  have hSplit : ∑ i ∈ Finset.range (n - 1), (n - 2).choose i =
      (n - 2).choose 0 + (n - 2).choose 1 +
      ∑ t ∈ Finset.range (n - 3), (n - 2).choose (2 + t) := by
    rw [show n - 1 = 2 + (n - 3) by omega, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_one]
  rw [Nat.choose_zero_right, Nat.choose_one_right] at hSplit
  have hTotal : 1 + (n - 2) + ∑ t ∈ Finset.range (n - 3), (n - 2).choose (2 + t) = 2 ^ (n - 2) := by
    rw [← hSplit, hSumAll]
  have hGe1 : 1 ≤ ∑ t ∈ Finset.range (n - 3), (n - 2).choose (2 + t) := by
    have h0 : 0 ∈ Finset.range (n - 3) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (f := fun t => (n - 2).choose (2 + t))
      (fun _ _ => Nat.zero_le _) h0).trans' (Nat.choose_pos (by omega))
  omega

/-- For every `n ≥ 6`, `esRangeConfig (n - 2) 2 (n - 4)` avoids residual `n`-junctions
(`AvoidsResidualJunction n`). -/
theorem esRangeConfig_avoidsResidualJunction (n : ℕ) (hn : 6 ≤ n) :
    AvoidsResidualJunction n (esRangeConfig (n - 2) 2 (n - 4)) := by
  have hInv := esRangeConfig_invariants (n - 2) 2 (by omega) (n - 4) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, hA, hLen⟩
    have hLe := hInv.2.1 A hA
    omega
  · have hEq : (n - 2) + 2 = n := by omega
    have hNG := hInv.2.2
    rwa [hEq] at hNG
  · rintro ⟨x, U, A, hUCup, hULen, hULast, hACap, hALen, hAHead⟩
    have hSum := esRangeConfig_junction_sum_le (n - 2) 2 (by omega) (n - 4) (by omega)
      x U A hUCup hULast hACap hAHead
    omega

/-- **Unconditional Residual Lower Bound (`D_n ≥ 2^(n - 2) - n + 1`)** for all `n ≥ 6`. -/
theorem residual_lower_bound_all_n (n : ℕ) (hn : 6 ≤ n) :
    ∃ cfg : OrderedPlanarConfig (2 ^ (n - 2) - n + 1), AvoidsResidualJunction n cfg := by
  let hEq := esRangeSize_residual_eq n hn
  let cfg0 := esRangeConfig (n - 2) 2 (n - 4)
  have hAv := esRangeConfig_avoidsResidualJunction n hn
  refine ⟨castOrderedPlanarConfig hEq cfg0, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, hA, hLen⟩
    exact hAv.1 ⟨A.map (Fin.cast hEq.symm), castOrderedPlanarConfig_capChain hEq hA, by simp [hLen]⟩
  · intro hG
    apply hAv.2.1
    rcases hG with ⟨T, hTSub, hTCard, hTConv⟩
    refine ⟨T, ?_, hTCard, hTConv⟩
    intro p hp
    rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
    exact Finset.mem_image_of_mem cfg0.pts (Finset.mem_univ (i.cast hEq.symm))
  · rintro ⟨x, U, A, hUCup, hULen, hULast, hACap, hALen, hAHead⟩
    exact hAv.2.2 ⟨x.cast hEq.symm, U.map (Fin.cast hEq.symm), A.map (Fin.cast hEq.symm),
      castOrderedPlanarConfig_cupChain hEq hUCup, by simp [hULen],
      by rw [List.getLast?_map, hULast]; rfl,
      castOrderedPlanarConfig_capChain hEq hACap, by simp [hALen],
      by rw [List.head?_map, hAHead]; rfl⟩

/-- **Heptagon Residual Lower Bound (`D_7 ≥ 26`)** (matching Schroeder 2026 Section 9). -/
theorem heptagon_residual_ge_26 :
    ∃ cfg : OrderedPlanarConfig 26, AvoidsResidualJunction 7 cfg := by
  simpa using residual_lower_bound_all_n 7 (by omega)

/-- **Octagon Residual Lower Bound (`D_8 ≥ 57`)**:
strictly improves Schroeder (2026, Section 9, p. 20)'s unconditional `D_8 ≥ 50` by `+7`. -/
theorem octagon_residual_ge_57 :
    ∃ cfg : OrderedPlanarConfig 57, AvoidsResidualJunction 8 cfg := by
  simpa using residual_lower_bound_all_n 8 (by omega)

/-- Exact binomial identity `esRangeSize (n - 2) 1 (n - 4) = 2 ^ (n - 2) - 2` for `n ≥ 6`. -/
lemma esRangeSize_balanced_sub_eq (n : ℕ) (hn : 6 ≤ n) :
    esRangeSize (n - 2) 1 (n - 4) = 2 ^ (n - 2) - 2 := by
  rw [esRangeSize_eq_sum (by omega : 1 + (n - 4) ≤ n - 2)]
  have hSub : n - 4 + 1 = n - 3 := by omega
  rw [hSub]
  have hSumAll : ∑ i ∈ Finset.range (n - 1), (n - 2).choose i = 2 ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.sum_range_choose]
  have hSplit : ∑ i ∈ Finset.range (n - 1), (n - 2).choose i =
      (n - 2).choose 0 +
      (∑ t ∈ Finset.range (n - 3), (n - 2).choose (1 + t)) +
      (n - 2).choose (n - 2) := by
    rw [show n - 1 = (1 + (n - 3)) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_add, Finset.sum_range_one, show 1 + (n - 3) = n - 2 by omega]
  rw [Nat.choose_zero_right, Nat.choose_self] at hSplit
  omega

/-- **Unconditional Balanced + Residual Lower Bound (`C_n + D_n + 2 ≥ 2^(n - 1) - n + 1`)** for `n ≥ 6`:
gives `C_7 + D_7 + 2 ≥ 58` and `C_8 + D_8 + 2 ≥ 121` (strictly improving Schroeder Section 9's `114`). -/
theorem balanced_plus_residual_lower_bound (n : ℕ) (hn : 6 ≤ n) :
    (∃ cfgC : OrderedPlanarConfig (2 ^ (n - 2) - 2), AvoidsCapCupGon n (n - 1) (n - 1) cfgC) ∧
    (∃ cfgD : OrderedPlanarConfig (2 ^ (n - 2) - n + 1), AvoidsResidualJunction n cfgD) := by
  refine ⟨?_, residual_lower_bound_all_n n hn⟩
  have hInv := esRangeConfig_invariants (n - 2) 1 (by omega) (n - 4) (by omega)
  let hEq := esRangeSize_balanced_sub_eq n hn
  let cfg0 := esRangeConfig (n - 2) 1 (n - 4)
  refine ⟨castOrderedPlanarConfig hEq cfg0, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, hA, hLen⟩
    have hLe := hInv.2.1 _ (castOrderedPlanarConfig_capChain hEq hA)
    simp only [List.length_map] at hLe
    omega
  · rintro ⟨U, hU, hLen⟩
    have hLe := hInv.1 _ (castOrderedPlanarConfig_cupChain hEq hU)
    simp only [List.length_map] at hLe
    omega
  · rintro ⟨T, hTSub, hTCard, hTConv⟩
    apply hInv.2.2
    refine ⟨T, ?_, ?_, hTConv⟩
    · intro p hp
      rcases Finset.mem_image.mp (hTSub hp) with ⟨i, _, rfl⟩
      exact Finset.mem_image_of_mem cfg0.pts (Finset.mem_univ (i.cast hEq.symm))
    · omega

theorem heptagon_combined_ge_58 :
    (∃ cfgC : OrderedPlanarConfig 30, AvoidsCapCupGon 7 6 6 cfgC) ∧
    (∃ cfgD : OrderedPlanarConfig 26, AvoidsResidualJunction 7 cfgD) := by
  simpa using balanced_plus_residual_lower_bound 7 (by omega)

theorem octagon_combined_ge_121 :
    (∃ cfgC : OrderedPlanarConfig 62, AvoidsCapCupGon 8 7 7 cfgC) ∧
    (∃ cfgD : OrderedPlanarConfig 57, AvoidsResidualJunction 8 cfgD) := by
  simpa using balanced_plus_residual_lower_bound 8 (by omega)

/-- Every residual configuration `AvoidsResidualJunction n cfg` satisfies
`AvoidsCapCupGon n (n - 2) n cfg` (`D_n ≤ M_n(n - 2, n)`). -/
lemma avoidsCapCupGon_of_avoidsResidualJunction {N n : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsResidualJunction n cfg) :
    AvoidsCapCupGon n (n - 2) n cfg := by
  refine ⟨hAvoid.1, ?_, hAvoid.2.1⟩
  rintro ⟨U, hU, hLen⟩
  exact hAvoid.2.1 (hasConvexNGon_of_isCupChain hU hLen)

lemma splitThresholdCount_residual_eq (n : ℕ) (hn : 6 ≤ n) :
    splitThresholdCount (n - 2) n n = 2 ^ (n - 2) - n + 1 := by
  rw [← esRangeSize_residual_eq n hn, esRangeSize_eq_sum (by omega : 2 + (n - 4) ≤ n - 2)]
  unfold splitThresholdCount
  have h1 : (n - 2) + n - n - 1 = n - 4 + 1 := by omega
  have h2 : n - (n - 2) = 2 := by omega
  rw [h1, h2]

/-- **Exact Collapse of Schroeder's Conditional ETV Interval (`n ≥ 6`)**:
If the `(n, n - 2, n)` case of the Erdős–Tuza–Valtr conjecture holds (`M_n(n - 2, n) ≤ S(n - 2, n, n)`),
then `D_n` equals `2^(n - 2) - n + 1` **exactly** (`N ≤ 2^(n - 2) - n + 1` for every residual
configuration, attained by `residual_lower_bound_all_n`). At `n = 8`, this collapses Schroeder
(2026, Section 9, p. 20)'s conditional interval `C_8 + D_8 + 2 ∈ [114, 121]` to `D_8 = 57` and
`C_8 + D_8 + 2 = 121`. -/
theorem etv_implies_exact_residual_all_n (n : ℕ) (hn : 6 ≤ n)
    (hETV : ∀ (N : ℕ) (cfg : OrderedPlanarConfig N),
      AvoidsCapCupGon n (n - 2) n cfg → N ≤ splitThresholdCount (n - 2) n n) :
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N),
      AvoidsResidualJunction n cfg → N ≤ 2 ^ (n - 2) - n + 1) ∧
    (∃ cfg : OrderedPlanarConfig (2 ^ (n - 2) - n + 1), AvoidsResidualJunction n cfg) := by
  refine ⟨fun N cfg hAv => ?_, residual_lower_bound_all_n n hn⟩
  have hLe := hETV N cfg (avoidsCapCupGon_of_avoidsResidualJunction hAv)
  rwa [splitThresholdCount_residual_eq n hn] at hLe

end ResidualLowerBounds

/-! ## Section B: Contiguous-Decomposability Method Barrier and Abscissa-Ordered Reduction -/

section DecomposabilityMethodBarriers

/-- **Contiguous-Decomposability Method Barrier**:
For every `k ≥ 3`, any configuration of size `≥ 2 ^ (k - 2) + 1` avoiding convex `k`-gons
cannot be contiguously decomposable (`¬ IsContiguouslyDecomposable cfg`). -/
theorem contiguouslyDecomposable_method_barrier (k : ℕ) (hk : 3 ≤ k) :
    ∀ (N : ℕ) (cfg : OrderedPlanarConfig N),
      2 ^ (k - 2) + 1 ≤ N → ¬ HasConvexNGon k cfg.pointFinset →
      ¬ IsContiguouslyDecomposable cfg := by
  intro N cfg hN hNoGon hDecomp
  exact hNoGon ((contiguouslyDecomposable_happy_ending_exact_all_k k hk).1 N cfg hDecomp hN)

/-- **Abscissa-Ordered Avoidance vs. General-Position Forcing Equivalence**:
An upper bound `N ≤ M` on every convex-`k`-gon-free abscissa-ordered planar configuration
`OrderedPlanarConfig N` is equivalent to `ErdosSzekeresForcing k (M + 1)` over all
general-position planar finite point sets. -/
theorem orderedConfig_avoiding_bound_iff_erdosSzekeresForcing (k M : ℕ) :
    (∀ (N : ℕ) (cfg : OrderedPlanarConfig N),
      ¬ HasConvexNGon k cfg.pointFinset → N ≤ M) ↔
    ErdosSzekeresForcing k (M + 1) := by
  constructor
  · intro hU S hGP hCard
    obtain ⟨T, hTSub, hTCard⟩ := Finset.exists_subset_card_eq hCard
    obtain ⟨cfg, hPts⟩ := exists_orderedPlanarConfig_of_generalPosition T (generalPosition_subset hTSub hGP)
    by_contra hNoGon
    have hNoGonCfg : ¬ HasConvexNGon k cfg.pointFinset := by
      intro hG
      rcases (hPts k).mp hG with ⟨Q, hQSub, hQCard, hQConv⟩
      exact hNoGon ⟨Q, hQSub.trans hTSub, hQCard, hQConv⟩
    have hLe := hU T.card cfg hNoGonCfg
    omega
  · intro hES N cfg hNoGon
    by_contra hGt
    exact hNoGon (hES cfg.pointFinset cfg.generalPosition_pointFinset (by rw [cfg.card_pointFinset]; omega))

end DecomposabilityMethodBarriers

end TruthMines.PlanarHappyEndingProblem
