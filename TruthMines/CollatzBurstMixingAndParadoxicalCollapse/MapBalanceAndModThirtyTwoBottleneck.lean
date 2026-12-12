import TruthMines.CollatzBurstMixingAndParadoxicalCollapse.Defs

/-!
# Exact All-Depth Burst–Gap Map Balance Theorem and Mod-`32` Single-Bit Bottleneck

This module develops the exact modular structure of burst-to-gap transitions for the compressed
Syracuse map `S(n) = (3 n + 1) / 2 ^ v₂(3 n + 1)`, proving and refining Edward Y. Chang's Map
Balance Theorem and mod-`32` single-bit bottleneck (`arXiv:2603.25753v1`, March 2026, §§4–5):

1. **Mod-`32` Single-Bit Bottleneck in the Dominant `n ≡ 1 (mod 8)` Class
   (`dominantClass_burstEnd_mod_thirtyTwo`, `dominantClass_gap_dichotomy`)**:
   - `syracuseHalving n = 2 ↔ n % 8 = 1`, with `S(n) = (3 n + 1) / 4`.
   - Within `n % 8 = 1`, `n` terminates a burst (`isBurstOdd n` and `isGapOdd (S n)`) if and only
     if `n % 32 = 9` (long gap `G ≥ 2`, `S(n) % 8 = 7`) or `n % 32 = 25` (short gap `G = 1`,
     `S(n) % 8 = 3`).
2. **Exact Lift Invariance (`burstEnd_lift_invariance`)**:
   Whenever `syracuseHalving r + 2 ≤ depth`, every integer lift `r + 2 ^ depth * lift` preserves
   `syracuseHalving` and `S(·) % 4`; whenever `syracuseHalving r + 3 ≤ depth`, it preserves
   `S(·) % 8`.
3. **All-Depth Map Balance Theorem with Exact Parity Alternation
   (`card_depthShort_and_Long_gapResidues`, `mapBalance_all_depths`)**:
   For every `depth ≥ 5`, there are `2 ^ (depth - 3) - 1` depth-determined gap-initiating burst
   residues modulo `2 ^ depth`, splitting into `(2 ^ (depth - 4), 2 ^ (depth - 4) - 1)` when
   `depth` is odd and `(2 ^ (depth - 4) - 1, 2 ^ (depth - 4))` when `depth` is even, so short-gap
   and long-gap counts differ by **exact magnitude `1`** at every depth `≥ 5`.
-/

set_option autoImplicit false

namespace CollatzBurstMixingAndParadoxicalCollapse

/-! ## Section 1: Dominant `n ≡ 1 (mod 8)` Valuation Law and Mod-`32` Single-Bit Bottleneck -/

theorem odd_of_one_le_syracuseHalving {n : ℕ} (hGe : 1 ≤ syracuseHalving n) :
    n % 2 = 1 := by
  by_contra hNotOdd
  have hEven : n % 2 = 0 := by omega
  have h3Odd : (3 * n + 1) % 2 = 1 := by omega
  unfold syracuseHalving at hGe
  rw [twoValuation_of_odd h3Odd] at hGe
  omega

theorem odd_of_two_le_syracuseHalving {n : ℕ} (hGe : 2 ≤ syracuseHalving n) :
    n % 2 = 1 :=
  odd_of_one_le_syracuseHalving (by omega)

theorem syracuseHalving_eq_one_iff_mod_four {n : ℕ} :
    syracuseHalving n = 1 ↔ n % 4 = 3 := by
  constructor
  · intro hEq
    have hOdd : n % 2 = 1 := odd_of_one_le_syracuseHalving (by omega)
    exact (isGapOdd_iff_mod_four hOdd).mp (by simp [isGapOdd, hEq])
  · intro hMod
    have hOdd : n % 2 = 1 := by omega
    have hGap := (isGapOdd_iff_mod_four hOdd).mpr hMod
    unfold isGapOdd at hGap
    exact decide_eq_true_eq.mp hGap

theorem two_le_syracuseHalving_iff_mod_four {n : ℕ} :
    2 ≤ syracuseHalving n ↔ n % 4 = 1 := by
  constructor
  · intro hGe
    have hOdd : n % 2 = 1 := odd_of_two_le_syracuseHalving hGe
    exact (isBurstOdd_iff_mod_four hOdd).mp (by simp [isBurstOdd, hGe])
  · intro hMod
    have hOdd : n % 2 = 1 := by omega
    have hBurst := (isBurstOdd_iff_mod_four hOdd).mpr hMod
    unfold isBurstOdd at hBurst
    exact decide_eq_true_eq.mp hBurst

/-- `v₂(3 n + 1) = 2` holds if and only if `n ≡ 1 (mod 8)`. -/
theorem syracuseHalving_eq_two_iff_mod_eight {n : ℕ} :
    syracuseHalving n = 2 ↔ n % 8 = 1 := by
  constructor
  · intro hEq
    have hMain := pow_syracuseHalving_mul_syracuseStep n
    rw [hEq] at hMain
    have hStepOdd := syracuseStep_mod_two n
    omega
  · intro hMod
    have hOddQuot : ((3 * n + 1) / 4) % 2 = 1 := by omega
    have hProd : 2 ^ 2 * ((3 * n + 1) / 4) = 3 * n + 1 := by omega
    exact (syracuseHalving_and_step_eq hProd hOddQuot).1

theorem syracuseStep_of_mod_eight_eq_one {n : ℕ} (hMod : n % 8 = 1) :
    syracuseStep n = (3 * n + 1) / 4 := by
  have hOddQuot : ((3 * n + 1) / 4) % 2 = 1 := by omega
  have hProd : 2 ^ 2 * ((3 * n + 1) / 4) = 3 * n + 1 := by omega
  exact (syracuseHalving_and_step_eq hProd hOddQuot).2

theorem syracuseHalving_eq_three_iff_mod_sixteen {n : ℕ} :
    syracuseHalving n = 3 ↔ (3 * n + 1) % 16 = 8 := by
  constructor
  · intro hEq
    have hMain := pow_syracuseHalving_mul_syracuseStep n
    rw [hEq] at hMain
    have hStepOdd := syracuseStep_mod_two n
    have hEight : 2 ^ 3 = 8 := by norm_num
    rw [hEight] at hMain
    omega
  · intro hMod
    have hOddQuot : ((3 * n + 1) / 8) % 2 = 1 := by omega
    have hProd : 2 ^ 3 * ((3 * n + 1) / 8) = 3 * n + 1 := by omega
    exact (syracuseHalving_and_step_eq hProd hOddQuot).1

theorem syracuseStep_of_halving_eq_three {n : ℕ} (hMod : (3 * n + 1) % 16 = 8) :
    syracuseStep n = (3 * n + 1) / 8 := by
  have hOddQuot : ((3 * n + 1) / 8) % 2 = 1 := by omega
  have hProd : 2 ^ 3 * ((3 * n + 1) / 8) = 3 * n + 1 := by omega
  exact (syracuseHalving_and_step_eq hProd hOddQuot).2

theorem shortGap_of_mod_eight_three {m : ℕ} (hMod : m % 8 = 3) :
    syracuseHalving m = 1 ∧ syracuseStep m % 4 = 1 := by
  have hOddQuot : ((3 * m + 1) / 2) % 2 = 1 := by omega
  have hProd : 2 ^ 1 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
  rcases syracuseHalving_and_step_eq hProd hOddQuot with ⟨hv, hs⟩
  refine ⟨hv, ?_⟩
  rw [hs]
  omega

theorem longGap_of_mod_eight_seven {m : ℕ} (hMod : m % 8 = 7) :
    syracuseHalving m = 1 ∧ syracuseStep m % 4 = 3 := by
  have hOddQuot : ((3 * m + 1) / 2) % 2 = 1 := by omega
  have hProd : 2 ^ 1 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
  rcases syracuseHalving_and_step_eq hProd hOddQuot with ⟨hv, hs⟩
  refine ⟨hv, ?_⟩
  rw [hs]
  omega

/-- **Mod-`32` Single-Bit Bottleneck (`arXiv:2603.25753v1`, Theorem 4.2(iii) & §5.1)**:
For `n ≡ 1 (mod 8)`, `n` terminates a burst (`isBurstOdd n` and `isGapOdd (syracuseStep n)`) if and
only if `n % 32 = 9` or `n % 32 = 25`. -/
theorem dominantClass_burstEnd_mod_thirtyTwo {n : ℕ} (hDom : n % 8 = 1) :
    (isBurstOdd n = true ∧ isGapOdd (syracuseStep n) = true) ↔
      (n % 32 = 9 ∨ n % 32 = 25) := by
  have hOdd : n % 2 = 1 := by omega
  have hStep := syracuseStep_of_mod_eight_eq_one hDom
  rw [isBurstOdd_iff_mod_four hOdd, isGapOdd_iff_mod_four (syracuseStep_mod_two n), hStep]
  omega

/-- **Mod-`32` Bit-`4` Gap Dichotomy (`arXiv:2603.25753v1`, Eq. 8)**:
- `n % 32 = 9` gives `S(n) % 8 = 7` and gap length `G ≥ 2` (`isGapOdd (S(S(n))) = true`).
- `n % 32 = 25` gives `S(n) % 8 = 3` and gap length `G = 1` (`isBurstOdd (S(S(n))) = true`). -/
theorem dominantClass_gap_dichotomy (n : ℕ) :
    (n % 32 = 9 →
      syracuseStep n % 8 = 7 ∧
        isGapOdd (syracuseStep n) = true ∧
        isGapOdd (syracuseStep (syracuseStep n)) = true) ∧
    (n % 32 = 25 →
      syracuseStep n % 8 = 3 ∧
        isGapOdd (syracuseStep n) = true ∧
        isBurstOdd (syracuseStep (syracuseStep n)) = true) := by
  constructor
  · intro hNine
    have hDom : n % 8 = 1 := by omega
    have hStep := syracuseStep_of_mod_eight_eq_one hDom
    have hMod8 : syracuseStep n % 8 = 7 := by rw [hStep]; omega
    rcases longGap_of_mod_eight_seven hMod8 with ⟨_, hNextMod4⟩
    exact ⟨hMod8,
      (isGapOdd_iff_mod_four (syracuseStep_mod_two n)).mpr (by omega),
      (isGapOdd_iff_mod_four (syracuseStep_mod_two _)).mpr hNextMod4⟩
  · intro hTwentyFive
    have hDom : n % 8 = 1 := by omega
    have hStep := syracuseStep_of_mod_eight_eq_one hDom
    have hMod8 : syracuseStep n % 8 = 3 := by rw [hStep]; omega
    rcases shortGap_of_mod_eight_three hMod8 with ⟨_, hNextMod4⟩
    exact ⟨hMod8,
      (isGapOdd_iff_mod_four (syracuseStep_mod_two n)).mpr (by omega),
      (isBurstOdd_iff_mod_four (syracuseStep_mod_two _)).mpr hNextMod4⟩

/-! ## Section 2: Exact Lift-Shift Laws and Depth-Determined Burst–Gap Residues -/

/-- Shifting any `r` with `syracuseHalving r < depth` by `2 ^ depth * lift` preserves
`syracuseHalving` and shifts `syracuseStep` by `3 * 2 ^ (depth - syracuseHalving r) * lift`. -/
theorem syracuse_shift_pow_eq {r depth : ℕ}
    (hLt : syracuseHalving r < depth) (lift : ℕ) :
    syracuseHalving (r + 2 ^ depth * lift) = syracuseHalving r ∧
      syracuseStep (r + 2 ^ depth * lift) =
        syracuseStep r + 3 * 2 ^ (depth - syracuseHalving r) * lift := by
  have hv : 2 ^ syracuseHalving r * syracuseStep r = 3 * r + 1 :=
    pow_syracuseHalving_mul_syracuseStep r
  have hSplit : depth = syracuseHalving r + (depth - syracuseHalving r) := by omega
  obtain ⟨rem, hRem⟩ : ∃ rem, depth - syracuseHalving r = rem + 1 :=
    ⟨depth - syracuseHalving r - 1, by omega⟩
  have hNextOdd : (syracuseStep r + 3 * 2 ^ (depth - syracuseHalving r) * lift) % 2 = 1 := by
    have hStepOdd := syracuseStep_mod_two r
    have hFactor : 3 * 2 ^ (depth - syracuseHalving r) * lift = 2 * (3 * 2 ^ rem * lift) := by
      rw [hRem, pow_succ']; ring
    rw [hFactor]
    omega
  have hProd :
      2 ^ syracuseHalving r * (syracuseStep r + 3 * 2 ^ (depth - syracuseHalving r) * lift) =
        3 * (r + 2 ^ depth * lift) + 1 := by
    calc 2 ^ syracuseHalving r * (syracuseStep r + 3 * 2 ^ (depth - syracuseHalving r) * lift)
        = 2 ^ syracuseHalving r * syracuseStep r +
            3 * (2 ^ syracuseHalving r * 2 ^ (depth - syracuseHalving r)) * lift := by ring
      _ = (3 * r + 1) + 3 * 2 ^ depth * lift := by
            rw [hv, ← pow_add, ← hSplit]
      _ = 3 * (r + 2 ^ depth * lift) + 1 := by ring
  exact syracuseHalving_and_step_eq hProd hNextOdd

/-- **Exact Lift-Invariance Theorem**:
If `syracuseHalving r + 2 ≤ depth`, every lift `r + 2 ^ depth * lift` has the same halving
valuation and the same `S(·) % 4` residue; if `syracuseHalving r + 3 ≤ depth`, it also has the
same `S(·) % 8` residue. -/
theorem burstEnd_lift_invariance {r depth : ℕ}
    (hBound : syracuseHalving r + 2 ≤ depth) (lift : ℕ) :
    syracuseHalving (r + 2 ^ depth * lift) = syracuseHalving r ∧
      syracuseStep (r + 2 ^ depth * lift) % 4 = syracuseStep r % 4 ∧
      (syracuseHalving r + 3 ≤ depth →
        syracuseStep (r + 2 ^ depth * lift) % 8 = syracuseStep r % 8) := by
  rcases syracuse_shift_pow_eq (by omega : syracuseHalving r < depth) lift with ⟨hv, hs⟩
  refine ⟨hv, ?_, ?_⟩
  · rw [hs]
    obtain ⟨rem, hRem⟩ : ∃ rem, depth - syracuseHalving r = rem + 2 :=
      ⟨depth - syracuseHalving r - 2, by omega⟩
    have hFactor : 3 * 2 ^ (depth - syracuseHalving r) * lift = 4 * (3 * 2 ^ rem * lift) := by
      rw [hRem, pow_add]; ring
    rw [hFactor]
    omega
  · intro hThree
    rw [hs]
    obtain ⟨rem, hRem⟩ : ∃ rem, depth - syracuseHalving r = rem + 3 :=
      ⟨depth - syracuseHalving r - 3, by omega⟩
    have hFactor : 3 * 2 ^ (depth - syracuseHalving r) * lift = 8 * (3 * 2 ^ rem * lift) := by
      rw [hRem, pow_add]; ring
    rw [hFactor]
    omega

/-- Decidable predicate for a residue `r` whose burst-end gap initiation is determined modulo
`2 ^ depth` (`2 ≤ v₂(3 r + 1) ≤ depth - 2` and `S(r) % 4 = 3`). -/
def isDepthGapBurst (depth r : ℕ) : Bool :=
  decide (2 ≤ syracuseHalving r ∧ syracuseHalving r + 2 ≤ depth ∧ syracuseStep r % 4 = 3)

/-- Short-gap (`S(r) % 8 = 3`) depth-determined burst residue predicate. -/
def isDepthShortGapBurst (depth r : ℕ) : Bool :=
  isDepthGapBurst depth r && decide (syracuseStep r % 8 = 3)

/-- Long-gap (`S(r) % 8 = 7`) depth-determined burst residue predicate. -/
def isDepthLongGapBurst (depth r : ℕ) : Bool :=
  isDepthGapBurst depth r && decide (syracuseStep r % 8 = 7)

/-- Finset of depth-determined gap-initiating burst residues in `{0, ..., 2 ^ depth - 1}`. -/
def depthGapBurstResidues (depth : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ depth)).filter (fun r => isDepthGapBurst depth r = true)

/-- Finset of short-gap (`S(r) % 8 = 3`) burst residues in `{0, ..., 2 ^ depth - 1}`. -/
def depthShortGapResidues (depth : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ depth)).filter (fun r => isDepthShortGapBurst depth r = true)

/-- Finset of long-gap (`S(r) % 8 = 7`) burst residues in `{0, ..., 2 ^ depth - 1}`. -/
def depthLongGapResidues (depth : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ depth)).filter (fun r => isDepthLongGapBurst depth r = true)

theorem depthGapBurstResidues_eq_disjoint_union (depth : ℕ) :
    Disjoint (depthShortGapResidues depth) (depthLongGapResidues depth) ∧
      depthGapBurstResidues depth =
        depthShortGapResidues depth ∪ depthLongGapResidues depth := by
  constructor
  · rw [Finset.disjoint_left]
    intro r hShort hLong
    simp only [depthShortGapResidues, depthLongGapResidues, Finset.mem_filter,
      isDepthShortGapBurst, isDepthLongGapBurst, Bool.and_eq_true, decide_eq_true_eq]
      at hShort hLong
    omega
  · ext r
    simp only [depthGapBurstResidues, depthShortGapResidues, depthLongGapResidues,
      Finset.mem_union, Finset.mem_filter, isDepthShortGapBurst, isDepthLongGapBurst,
      isDepthGapBurst, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hr, hv2, hvd, hm4⟩
      have hm8 : syracuseStep r % 8 = 3 ∨ syracuseStep r % 8 = 7 := by omega
      rcases hm8 with h3 | h7
      · exact Or.inl ⟨hr, ⟨hv2, hvd, hm4⟩, h3⟩
      · exact Or.inr ⟨hr, ⟨hv2, hvd, hm4⟩, h7⟩
    · rintro (⟨hr, hG, _⟩ | ⟨hr, hG, _⟩) <;> exact ⟨hr, hG⟩

/-! ## Section 3: Explicit Boundary Residue and All-Depth Inductive Map Balance Proof -/

/-- Odd-multiplier coefficient (`11` at odd depth, `7` at even depth) of the unique boundary
`v = depth - 2` gap-initiating burst residue. -/
def boundaryGapCoeff (depth : ℕ) : ℕ :=
  if depth % 2 = 1 then 11 else 7

/-- Unique residue `r < 2 ^ depth` (`depth ≥ 4`) with `syracuseHalving r = depth - 2` and
`syracuseStep r % 4 = 3`. -/
def boundaryGapResidue (depth : ℕ) : ℕ :=
  (boundaryGapCoeff depth * 2 ^ (depth - 2) - 1) / 3

private lemma pow_two_mod_three (k : ℕ) :
    (k % 2 = 0 → 2 ^ k % 3 = 1) ∧ (k % 2 = 1 → 2 ^ k % 3 = 2) := by
  induction k with
  | zero => simp
  | succ m ih =>
      have hStep : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [hStep]
      by_cases hEven : m % 2 = 0
      · have h1 := ih.1 hEven; omega
      · have h1 := ih.2 (by omega); omega

/-- Characterization of `boundaryGapResidue depth` for all `depth ≥ 4`. -/
theorem unique_boundary_gapBurst {depth : ℕ} (hDepth : 4 ≤ depth) :
    boundaryGapResidue depth < 2 ^ depth ∧
      syracuseHalving (boundaryGapResidue depth) = depth - 2 ∧
      syracuseStep (boundaryGapResidue depth) = boundaryGapCoeff depth ∧
      (∀ r : ℕ, r < 2 ^ depth →
        syracuseHalving r = depth - 2 → syracuseStep r % 4 = 3 →
          r = boundaryGapResidue depth) := by
  have hExpGe : 2 ≤ depth - 2 := by omega
  have hPowPos : 4 ≤ 2 ^ (depth - 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (depth - 2) := Nat.pow_le_pow_right (by decide) hExpGe
  have hPowFour : 2 ^ depth = 4 * 2 ^ (depth - 2) := by
    have hEq : depth = 2 + (depth - 2) := by omega
    nth_rw 1 [hEq]
    rw [pow_add]
    norm_num
  have hModThree : (boundaryGapCoeff depth * 2 ^ (depth - 2)) % 3 = 1 := by
    unfold boundaryGapCoeff
    by_cases hOddD : depth % 2 = 1
    · have hPow2 := (pow_two_mod_three (depth - 2)).2 (by omega)
      simp only [hOddD, ↓reduceIte]; omega
    · have hPow1 := (pow_two_mod_three (depth - 2)).1 (by omega)
      simp only [hOddD, ↓reduceIte]; omega
  have hCoeffPos : 7 ≤ boundaryGapCoeff depth ∧ boundaryGapCoeff depth ≤ 11 := by
    unfold boundaryGapCoeff
    by_cases hOddD : depth % 2 = 1 <;> simp [hOddD]
  have hProdGe : 1 ≤ boundaryGapCoeff depth * 2 ^ (depth - 2) := by nlinarith
  have hThreeMul : 3 * boundaryGapResidue depth + 1 =
      2 ^ (depth - 2) * boundaryGapCoeff depth := by
    unfold boundaryGapResidue
    have hComm : 2 ^ (depth - 2) * boundaryGapCoeff depth =
        boundaryGapCoeff depth * 2 ^ (depth - 2) := mul_comm _ _
    rw [hComm]
    omega
  have hCoeffOdd : boundaryGapCoeff depth % 2 = 1 := by
    unfold boundaryGapCoeff
    by_cases hOddD : depth % 2 = 1 <;> simp [hOddD]
  rcases syracuseHalving_and_step_eq hThreeMul.symm hCoeffOdd with ⟨hvStar, hsStar⟩
  refine ⟨?_, hvStar, hsStar, ?_⟩
  · have hLt3 : 3 * boundaryGapResidue depth + 1 < 3 * 2 ^ depth + 1 := by
      rw [hThreeMul, hPowFour]
      nlinarith
    omega
  · intro r hrLt hv hsMod4
    have hEqR := pow_syracuseHalving_mul_syracuseStep r
    rw [hv] at hEqR
    have hStepBound : syracuseStep r < 13 := by
      have hUpper : 2 ^ (depth - 2) * syracuseStep r < 12 * 2 ^ (depth - 2) + 1 := by
        rw [hEqR]
        have hR4 : r < 4 * 2 ^ (depth - 2) := by rwa [← hPowFour]
        omega
      nlinarith
    have hCases : syracuseStep r = 3 ∨ syracuseStep r = 7 ∨ syracuseStep r = 11 := by omega
    have hModR : (2 ^ (depth - 2) * syracuseStep r) % 3 = 1 := by
      rw [hEqR]; omega
    have hStepEqCoeff : syracuseStep r = boundaryGapCoeff depth := by
      unfold boundaryGapCoeff
      by_cases hOddD : depth % 2 = 1
      · have hPow2 := (pow_two_mod_three (depth - 2)).2 (by omega)
        simp only [hOddD, ↓reduceIte]
        rcases hCases with h3 | h7 | h11
        · rw [h3] at hModR; omega
        · rw [h7] at hModR; omega
        · exact h11
      · have hPow1 := (pow_two_mod_three (depth - 2)).1 (by omega)
        simp only [hOddD, ↓reduceIte]
        rcases hCases with h3 | h7 | h11
        · rw [h3] at hModR; omega
        · exact h7
        · rw [h11] at hModR; omega
    rw [hStepEqCoeff, ← hThreeMul] at hEqR
    omega

private lemma depthFive_short_and_long_eq :
    depthShortGapResidues 5 = {25, 29} ∧ depthLongGapResidues 5 = {9} := by
  have hShortChar : ∀ r : ℕ,
      isDepthShortGapBurst 5 r = true ↔
        ((r % 8 = 1 ∧ ((3 * r + 1) / 4) % 8 = 3) ∨
          ((3 * r + 1) % 16 = 8 ∧ ((3 * r + 1) / 8) % 8 = 3)) := by
    intro r
    simp only [isDepthShortGapBurst, isDepthGapBurst, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hv2, hv5, _⟩, hm8⟩
      have hvCases : syracuseHalving r = 2 ∨ syracuseHalving r = 3 := by omega
      rcases hvCases with h2 | h3
      · have hr8 := syracuseHalving_eq_two_iff_mod_eight.mp h2
        rw [syracuseStep_of_mod_eight_eq_one hr8] at hm8
        exact Or.inl ⟨hr8, hm8⟩
      · have hr16 := syracuseHalving_eq_three_iff_mod_sixteen.mp h3
        rw [syracuseStep_of_halving_eq_three hr16] at hm8
        exact Or.inr ⟨hr16, hm8⟩
    · rintro (⟨hr8, hm8⟩ | ⟨hr16, hm8⟩)
      · have hv := syracuseHalving_eq_two_iff_mod_eight.mpr hr8
        have hs := syracuseStep_of_mod_eight_eq_one hr8
        rw [hv, hs]
        exact ⟨⟨by omega, by omega, by omega⟩, hm8⟩
      · have hv := syracuseHalving_eq_three_iff_mod_sixteen.mpr hr16
        have hs := syracuseStep_of_halving_eq_three hr16
        rw [hv, hs]
        exact ⟨⟨by omega, by omega, by omega⟩, hm8⟩
  have hLongChar : ∀ r : ℕ,
      isDepthLongGapBurst 5 r = true ↔
        ((r % 8 = 1 ∧ ((3 * r + 1) / 4) % 8 = 7) ∨
          ((3 * r + 1) % 16 = 8 ∧ ((3 * r + 1) / 8) % 8 = 7)) := by
    intro r
    simp only [isDepthLongGapBurst, isDepthGapBurst, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hv2, hv5, _⟩, hm8⟩
      have hvCases : syracuseHalving r = 2 ∨ syracuseHalving r = 3 := by omega
      rcases hvCases with h2 | h3
      · have hr8 := syracuseHalving_eq_two_iff_mod_eight.mp h2
        rw [syracuseStep_of_mod_eight_eq_one hr8] at hm8
        exact Or.inl ⟨hr8, hm8⟩
      · have hr16 := syracuseHalving_eq_three_iff_mod_sixteen.mp h3
        rw [syracuseStep_of_halving_eq_three hr16] at hm8
        exact Or.inr ⟨hr16, hm8⟩
    · rintro (⟨hr8, hm8⟩ | ⟨hr16, hm8⟩)
      · have hv := syracuseHalving_eq_two_iff_mod_eight.mpr hr8
        have hs := syracuseStep_of_mod_eight_eq_one hr8
        rw [hv, hs]
        exact ⟨⟨by omega, by omega, by omega⟩, hm8⟩
      · have hv := syracuseHalving_eq_three_iff_mod_sixteen.mpr hr16
        have hs := syracuseStep_of_halving_eq_three hr16
        rw [hv, hs]
        exact ⟨⟨by omega, by omega, by omega⟩, hm8⟩
  have hShortDec :
      (Finset.range (2 ^ 5)).filter
        (fun r => (r % 8 = 1 ∧ ((3 * r + 1) / 4) % 8 = 3) ∨
          ((3 * r + 1) % 16 = 8 ∧ ((3 * r + 1) / 8) % 8 = 3)) = {25, 29} := by decide
  have hLongDec :
      (Finset.range (2 ^ 5)).filter
        (fun r => (r % 8 = 1 ∧ ((3 * r + 1) / 4) % 8 = 7) ∨
          ((3 * r + 1) % 16 = 8 ∧ ((3 * r + 1) / 8) % 8 = 7)) = {9} := by decide
  constructor
  · unfold depthShortGapResidues
    rw [← hShortDec]
    ext r
    simp only [Finset.mem_filter]
    rw [hShortChar r]
  · unfold depthLongGapResidues
    rw [← hLongDec]
    ext r
    simp only [Finset.mem_filter]
    rw [hLongChar r]

private lemma range_double_split {P : ℕ → Prop} [DecidablePred P] (M : ℕ) :
    ((Finset.range (2 * M)).filter P).card =
      ((Finset.range M).filter P).card +
        ((Finset.range M).filter (fun r => P (r + M))).card := by
  have hImg :
      (Finset.range M).image (fun r => r + M) = Finset.Ico M (2 * M) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩; omega
    · intro hx; exact ⟨x - M, by omega, by omega⟩
  have hUnion : Finset.range (2 * M) = Finset.range M ∪ Finset.Ico M (2 * M) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hDisj : Disjoint (Finset.range M) (Finset.Ico M (2 * M)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hUnion, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hDisj),
    ← hImg, Finset.filter_image,
    Finset.card_image_of_injective _ (fun a b h => by omega)]

private lemma shift_halving_window_iff {d r : ℕ} (_hd : 5 ≤ d) :
    (2 ≤ syracuseHalving (r + 2 ^ d) ∧ syracuseHalving (r + 2 ^ d) + 2 ≤ d) ↔
      (2 ≤ syracuseHalving r ∧ syracuseHalving r + 2 ≤ d) := by
  constructor
  · rintro ⟨hv2, hvd⟩
    by_cases hLt : syracuseHalving r < d
    · rcases syracuse_shift_pow_eq hLt 1 with ⟨hEqV, _⟩
      rw [mul_one] at hEqV
      omega
    · exfalso
      have hMainR := pow_syracuseHalving_mul_syracuseStep r
      have hMainS := pow_syracuseHalving_mul_syracuseStep (r + 2 ^ d)
      obtain ⟨rem, hRem⟩ : ∃ rem, syracuseHalving r = d + rem :=
        ⟨syracuseHalving r - d, by omega⟩
      rw [hRem, pow_add, mul_assoc] at hMainR
      obtain ⟨gap, hGap⟩ : ∃ gap, d = syracuseHalving (r + 2 ^ d) + (gap + 1) :=
        ⟨d - syracuseHalving (r + 2 ^ d) - 1, by omega⟩
      have hDiv : 2 ^ syracuseHalving (r + 2 ^ d) * (syracuseStep (r + 2 ^ d)) =
          2 ^ syracuseHalving (r + 2 ^ d) *
            (2 ^ (gap + 1) * (2 ^ rem * syracuseStep r + 3)) := by
        calc 2 ^ syracuseHalving (r + 2 ^ d) * syracuseStep (r + 2 ^ d)
            = 3 * (r + 2 ^ d) + 1 := hMainS
          _ = (3 * r + 1) + 3 * 2 ^ d := by ring
          _ = 2 ^ d * (2 ^ rem * syracuseStep r) + 3 * 2 ^ d := by rw [← hMainR]
          _ = 2 ^ d * (2 ^ rem * syracuseStep r + 3) := by ring
          _ = 2 ^ syracuseHalving (r + 2 ^ d) *
                (2 ^ (gap + 1) * (2 ^ rem * syracuseStep r + 3)) := by
              nth_rw 1 [hGap]; rw [pow_add, mul_assoc]
      have hPosPow : 0 < 2 ^ syracuseHalving (r + 2 ^ d) := by positivity
      have hCancel := Nat.eq_of_mul_eq_mul_left hPosPow hDiv
      have hOddLhs := syracuseStep_mod_two (r + 2 ^ d)
      have hEvenRhs : (2 ^ (gap + 1) * (2 ^ rem * syracuseStep r + 3)) % 2 = 0 := by
        have hTwo : 2 ^ (gap + 1) * (2 ^ rem * syracuseStep r + 3) =
            2 * (2 ^ gap * (2 ^ rem * syracuseStep r + 3)) := by rw [pow_succ']; ring
        rw [hTwo]; omega
      omega
  · rintro ⟨hv2, hvd⟩
    rcases syracuse_shift_pow_eq (by omega : syracuseHalving r < d) 1 with ⟨hEqV, _⟩
    rw [mul_one] at hEqV
    omega

private lemma boundaryGapResidue_shift_step {d : ℕ} (hd : 4 ≤ d) :
    syracuseStep (boundaryGapResidue d + 2 ^ d) = boundaryGapCoeff d + 12 := by
  rcases unique_boundary_gapBurst hd with ⟨_, hvStar, hsStar, _⟩
  rcases syracuse_shift_pow_eq (by omega : syracuseHalving (boundaryGapResidue d) < d) 1
    with ⟨_, hsShift⟩
  rw [mul_one, hvStar, hsStar] at hsShift
  have hSub : d - (d - 2) = 2 := by omega
  rw [hSub] at hsShift
  norm_num at hsShift
  exact hsShift

/-- Inductive step for `card_depthShort_and_Long_gapResidues` from `d ≥ 5` to `d + 1`. -/
private lemma card_depthShort_and_Long_step {d : ℕ} (hd : 5 ≤ d)
    (ihShort : (depthShortGapResidues d).card =
      if d % 2 = 1 then 2 ^ (d - 4) else 2 ^ (d - 4) - 1)
    (ihLong : (depthLongGapResidues d).card =
      if d % 2 = 1 then 2 ^ (d - 4) - 1 else 2 ^ (d - 4)) :
    (depthShortGapResidues (d + 1)).card =
      (if (d + 1) % 2 = 1 then 2 ^ ((d + 1) - 4) else 2 ^ ((d + 1) - 4) - 1) ∧
    (depthLongGapResidues (d + 1)).card =
      (if (d + 1) % 2 = 1 then 2 ^ ((d + 1) - 4) - 1 else 2 ^ ((d + 1) - 4)) := by
  have hd4 : 4 ≤ d := by omega
  have hd1_4 : 4 ≤ d + 1 := by omega
  rcases unique_boundary_gapBurst hd4 with ⟨hrStarLt, hvStar, hsStar, hUniqueStar⟩
  have hsShiftStar := boundaryGapResidue_shift_step hd4
  let subShort : Finset ℕ :=
    (Finset.range (2 ^ (d + 1))).filter
      (fun r => 2 ≤ syracuseHalving r ∧ syracuseHalving r + 2 ≤ d ∧ syracuseStep r % 8 = 3)
  let topShort : Finset ℕ :=
    (Finset.range (2 ^ (d + 1))).filter
      (fun r => syracuseHalving r = d - 1 ∧ syracuseStep r % 8 = 3)
  let subLong : Finset ℕ :=
    (Finset.range (2 ^ (d + 1))).filter
      (fun r => 2 ≤ syracuseHalving r ∧ syracuseHalving r + 2 ≤ d ∧ syracuseStep r % 8 = 7)
  let topLong : Finset ℕ :=
    (Finset.range (2 ^ (d + 1))).filter
      (fun r => syracuseHalving r = d - 1 ∧ syracuseStep r % 8 = 7)
  have hShortDecomp :
      depthShortGapResidues (d + 1) = subShort ∪ topShort ∧ Disjoint subShort topShort := by
    constructor
    · ext r
      simp only [depthShortGapResidues, subShort, topShort, Finset.mem_union,
        Finset.mem_filter, isDepthShortGapBurst, isDepthGapBurst, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hr, ⟨hv2, hvd1, _⟩, hm8⟩
        by_cases hTop : syracuseHalving r = d - 1
        · exact Or.inr ⟨hr, hTop, hm8⟩
        · exact Or.inl ⟨hr, hv2, by omega, hm8⟩
      · rintro (⟨hr, hv2, hvd, hm8⟩ | ⟨hr, hTop, hm8⟩)
        · exact ⟨hr, ⟨hv2, by omega, by omega⟩, hm8⟩
        · exact ⟨hr, ⟨by omega, by omega, by omega⟩, hm8⟩
    · rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [subShort, topShort, Finset.mem_filter] at h1 h2
      omega
  have hLongDecomp :
      depthLongGapResidues (d + 1) = subLong ∪ topLong ∧ Disjoint subLong topLong := by
    constructor
    · ext r
      simp only [depthLongGapResidues, subLong, topLong, Finset.mem_union,
        Finset.mem_filter, isDepthLongGapBurst, isDepthGapBurst, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨hr, ⟨hv2, hvd1, _⟩, hm8⟩
        by_cases hTop : syracuseHalving r = d - 1
        · exact Or.inr ⟨hr, hTop, hm8⟩
        · exact Or.inl ⟨hr, hv2, by omega, hm8⟩
      · rintro (⟨hr, hv2, hvd, hm8⟩ | ⟨hr, hTop, hm8⟩)
        · exact ⟨hr, ⟨hv2, by omega, by omega⟩, hm8⟩
        · exact ⟨hr, ⟨by omega, by omega, by omega⟩, hm8⟩
    · rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [subLong, topLong, Finset.mem_filter] at h1 h2
      omega
  have hLowerShort :
      (Finset.range (2 ^ d)).filter
        (fun r => 2 ≤ syracuseHalving r ∧ syracuseHalving r + 2 ≤ d ∧ syracuseStep r % 8 = 3) =
      depthShortGapResidues d := by
    ext r
    simp only [depthShortGapResidues, Finset.mem_filter, isDepthShortGapBurst,
      isDepthGapBurst, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hr, hv2, hvd, hm8⟩; exact ⟨hr, ⟨hv2, hvd, by omega⟩, hm8⟩
    · rintro ⟨hr, ⟨hv2, hvd, _⟩, hm8⟩; exact ⟨hr, hv2, hvd, hm8⟩
  have hLowerLong :
      (Finset.range (2 ^ d)).filter
        (fun r => 2 ≤ syracuseHalving r ∧ syracuseHalving r + 2 ≤ d ∧ syracuseStep r % 8 = 7) =
      depthLongGapResidues d := by
    ext r
    simp only [depthLongGapResidues, Finset.mem_filter, isDepthLongGapBurst,
      isDepthGapBurst, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hr, hv2, hvd, hm8⟩; exact ⟨hr, ⟨hv2, hvd, by omega⟩, hm8⟩
    · rintro ⟨hr, ⟨hv2, hvd, _⟩, hm8⟩; exact ⟨hr, hv2, hvd, hm8⟩
  have hModFourOfShift : ∀ r, syracuseHalving r + 2 ≤ d →
      syracuseStep (r + 2 ^ d) % 4 = syracuseStep r % 4 := by
    intro r hvd
    have hInv := (burstEnd_lift_invariance hvd 1).2.1
    rwa [mul_one] at hInv
  have hModEightOfNonBoundary : ∀ r, syracuseHalving r + 3 ≤ d →
      syracuseStep (r + 2 ^ d) % 8 = syracuseStep r % 8 := by
    intro r hv3
    have hInv := (burstEnd_lift_invariance (by omega : syracuseHalving r + 2 ≤ d) 1).2.2 hv3
    rwa [mul_one] at hInv
  have hTwoPow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  have hPosPow4 : 1 ≤ 2 ^ (d - 4) := Nat.one_le_pow _ _ (by decide)
  have hDoublePow4 : 2 ^ (d - 3) = 2 * 2 ^ (d - 4) := by
    have hEq : d - 3 = (d - 4) + 1 := by omega
    rw [hEq, pow_succ']
  have hUpperShortCard :
      ((Finset.range (2 ^ d)).filter
        (fun r => 2 ≤ syracuseHalving (r + 2 ^ d) ∧
          syracuseHalving (r + 2 ^ d) + 2 ≤ d ∧
          syracuseStep (r + 2 ^ d) % 8 = 3)).card =
      (if d % 2 = 1 then 2 ^ (d - 4) - 1 else 2 ^ (d - 4)) := by
    by_cases hOddD : d % 2 = 1
    · have hCoeff11 : boundaryGapCoeff d = 11 := by simp [boundaryGapCoeff, hOddD]
      have hSetEq :
          (Finset.range (2 ^ d)).filter
            (fun r => 2 ≤ syracuseHalving (r + 2 ^ d) ∧
              syracuseHalving (r + 2 ^ d) + 2 ≤ d ∧
              syracuseStep (r + 2 ^ d) % 8 = 3) =
          (depthShortGapResidues d).erase (boundaryGapResidue d) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range,
          depthShortGapResidues, isDepthShortGapBurst, isDepthGapBurst,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hr, hv2S, hvdS, hm8S⟩
          rcases (shift_halving_window_iff hd).mp ⟨hv2S, hvdS⟩ with ⟨hv2, hvd⟩
          have hm4R : syracuseStep r % 4 = 3 := by
            have h4 := hModFourOfShift r hvd; omega
          have hNotB : syracuseHalving r ≠ d - 2 := by
            intro hB
            have hrEq := hUniqueStar r hr hB hm4R
            rw [hrEq, hsShiftStar, hCoeff11] at hm8S
            omega
          have hm8R : syracuseStep r % 8 = 3 := by
            have h8 := hModEightOfNonBoundary r (by omega); omega
          exact ⟨fun hEq => hNotB (hEq ▸ hvStar), hr, ⟨hv2, hvd, hm4R⟩, hm8R⟩
        · rintro ⟨hNe, hr, ⟨hv2, hvd, hm4R⟩, hm8R⟩
          rcases (shift_halving_window_iff hd).mpr ⟨hv2, hvd⟩ with ⟨hv2S, hvdS⟩
          have hNotB : syracuseHalving r ≠ d - 2 := fun hB => hNe (hUniqueStar r hr hB hm4R)
          have h8 := hModEightOfNonBoundary r (by omega)
          exact ⟨hr, hv2S, hvdS, by omega⟩
      have hMemStar : boundaryGapResidue d ∈ depthShortGapResidues d := by
        simp only [depthShortGapResidues, Finset.mem_filter, Finset.mem_range,
          isDepthShortGapBurst, isDepthGapBurst, Bool.and_eq_true, decide_eq_true_eq]
        rw [hvStar, hsStar, hCoeff11]
        exact ⟨hrStarLt, ⟨by omega, by omega, by omega⟩, by omega⟩
      rw [hSetEq, Finset.card_erase_of_mem hMemStar, ihShort]
      simp [hOddD]
    · have hCoeff7 : boundaryGapCoeff d = 7 := by simp [boundaryGapCoeff, hOddD]
      have hSetEq :
          (Finset.range (2 ^ d)).filter
            (fun r => 2 ≤ syracuseHalving (r + 2 ^ d) ∧
              syracuseHalving (r + 2 ^ d) + 2 ≤ d ∧
              syracuseStep (r + 2 ^ d) % 8 = 3) =
          insert (boundaryGapResidue d) (depthShortGapResidues d) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range,
          depthShortGapResidues, isDepthShortGapBurst, isDepthGapBurst,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hr, hv2S, hvdS, hm8S⟩
          rcases (shift_halving_window_iff hd).mp ⟨hv2S, hvdS⟩ with ⟨hv2, hvd⟩
          have hm4R : syracuseStep r % 4 = 3 := by
            have h4 := hModFourOfShift r hvd; omega
          by_cases hB : syracuseHalving r = d - 2
          · exact Or.inl (hUniqueStar r hr hB hm4R)
          · have h8 := hModEightOfNonBoundary r (by omega)
            exact Or.inr ⟨hr, ⟨hv2, hvd, hm4R⟩, by omega⟩
        · rintro (rfl | ⟨hr, ⟨hv2, hvd, hm4R⟩, hm8R⟩)
          · rcases (shift_halving_window_iff (r := boundaryGapResidue d) hd).mpr ⟨by rw [hvStar]; omega, by rw [hvStar]; omega⟩ with ⟨hv2S, hvdS⟩
            rw [hsShiftStar, hCoeff7]
            exact ⟨hrStarLt, hv2S, hvdS, by omega⟩
          · rcases (shift_halving_window_iff hd).mpr ⟨hv2, hvd⟩ with ⟨hv2S, hvdS⟩
            have hNotB : syracuseHalving r ≠ d - 2 := by
              intro hB
              have hrEq := hUniqueStar r hr hB hm4R
              rw [hrEq, hsStar, hCoeff7] at hm8R; omega
            have h8 := hModEightOfNonBoundary r (by omega)
            exact ⟨hr, hv2S, hvdS, by omega⟩
      have hNotMem : boundaryGapResidue d ∉ depthShortGapResidues d := by
        simp only [depthShortGapResidues, Finset.mem_filter, isDepthShortGapBurst,
          Bool.and_eq_true, decide_eq_true_eq]
        rw [hsStar, hCoeff7]; omega
      rw [hSetEq, Finset.card_insert_of_notMem hNotMem, ihShort]
      simp only [hOddD, ↓reduceIte]
      omega
  have hUpperLongCard :
      ((Finset.range (2 ^ d)).filter
        (fun r => 2 ≤ syracuseHalving (r + 2 ^ d) ∧
          syracuseHalving (r + 2 ^ d) + 2 ≤ d ∧
          syracuseStep (r + 2 ^ d) % 8 = 7)).card =
      (if d % 2 = 1 then 2 ^ (d - 4) else 2 ^ (d - 4) - 1) := by
    by_cases hOddD : d % 2 = 1
    · have hCoeff11 : boundaryGapCoeff d = 11 := by simp [boundaryGapCoeff, hOddD]
      have hSetEq :
          (Finset.range (2 ^ d)).filter
            (fun r => 2 ≤ syracuseHalving (r + 2 ^ d) ∧
              syracuseHalving (r + 2 ^ d) + 2 ≤ d ∧
              syracuseStep (r + 2 ^ d) % 8 = 7) =
          insert (boundaryGapResidue d) (depthLongGapResidues d) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range,
          depthLongGapResidues, isDepthLongGapBurst, isDepthGapBurst,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hr, hv2S, hvdS, hm8S⟩
          rcases (shift_halving_window_iff hd).mp ⟨hv2S, hvdS⟩ with ⟨hv2, hvd⟩
          have hm4R : syracuseStep r % 4 = 3 := by
            have h4 := hModFourOfShift r hvd; omega
          by_cases hB : syracuseHalving r = d - 2
          · exact Or.inl (hUniqueStar r hr hB hm4R)
          · have h8 := hModEightOfNonBoundary r (by omega)
            exact Or.inr ⟨hr, ⟨hv2, hvd, hm4R⟩, by omega⟩
        · rintro (rfl | ⟨hr, ⟨hv2, hvd, hm4R⟩, hm8R⟩)
          · rcases (shift_halving_window_iff (r := boundaryGapResidue d) hd).mpr ⟨by rw [hvStar]; omega, by rw [hvStar]; omega⟩ with ⟨hv2S, hvdS⟩
            rw [hsShiftStar, hCoeff11]
            exact ⟨hrStarLt, hv2S, hvdS, by omega⟩
          · rcases (shift_halving_window_iff hd).mpr ⟨hv2, hvd⟩ with ⟨hv2S, hvdS⟩
            have hNotB : syracuseHalving r ≠ d - 2 := by
              intro hB
              have hrEq := hUniqueStar r hr hB hm4R
              rw [hrEq, hsStar, hCoeff11] at hm8R; omega
            have h8 := hModEightOfNonBoundary r (by omega)
            exact ⟨hr, hv2S, hvdS, by omega⟩
      have hNotMem : boundaryGapResidue d ∉ depthLongGapResidues d := by
        simp only [depthLongGapResidues, Finset.mem_filter, isDepthLongGapBurst,
          Bool.and_eq_true, decide_eq_true_eq]
        rw [hsStar, hCoeff11]; omega
      rw [hSetEq, Finset.card_insert_of_notMem hNotMem, ihLong]
      simp only [hOddD, ↓reduceIte]
      omega
    · have hCoeff7 : boundaryGapCoeff d = 7 := by simp [boundaryGapCoeff, hOddD]
      have hSetEq :
          (Finset.range (2 ^ d)).filter
            (fun r => 2 ≤ syracuseHalving (r + 2 ^ d) ∧
              syracuseHalving (r + 2 ^ d) + 2 ≤ d ∧
              syracuseStep (r + 2 ^ d) % 8 = 7) =
          (depthLongGapResidues d).erase (boundaryGapResidue d) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range,
          depthLongGapResidues, isDepthLongGapBurst, isDepthGapBurst,
          Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hr, hv2S, hvdS, hm8S⟩
          rcases (shift_halving_window_iff hd).mp ⟨hv2S, hvdS⟩ with ⟨hv2, hvd⟩
          have hm4R : syracuseStep r % 4 = 3 := by
            have h4 := hModFourOfShift r hvd; omega
          have hNotB : syracuseHalving r ≠ d - 2 := by
            intro hB
            have hrEq := hUniqueStar r hr hB hm4R
            rw [hrEq, hsShiftStar, hCoeff7] at hm8S
            omega
          have hm8R : syracuseStep r % 8 = 7 := by
            have h8 := hModEightOfNonBoundary r (by omega); omega
          exact ⟨fun hEq => hNotB (hEq ▸ hvStar), hr, ⟨hv2, hvd, hm4R⟩, hm8R⟩
        · rintro ⟨hNe, hr, ⟨hv2, hvd, hm4R⟩, hm8R⟩
          rcases (shift_halving_window_iff hd).mpr ⟨hv2, hvd⟩ with ⟨hv2S, hvdS⟩
          have hNotB : syracuseHalving r ≠ d - 2 := fun hB => hNe (hUniqueStar r hr hB hm4R)
          have h8 := hModEightOfNonBoundary r (by omega)
          exact ⟨hr, hv2S, hvdS, by omega⟩
      have hMemStar : boundaryGapResidue d ∈ depthLongGapResidues d := by
        simp only [depthLongGapResidues, Finset.mem_filter, Finset.mem_range,
          isDepthLongGapBurst, isDepthGapBurst, Bool.and_eq_true, decide_eq_true_eq]
        rw [hvStar, hsStar, hCoeff7]
        exact ⟨hrStarLt, ⟨by omega, by omega, by omega⟩, by omega⟩
      rw [hSetEq, Finset.card_erase_of_mem hMemStar, ihLong]
      simp [hOddD]
  have hSubShortCard : subShort.card = 2 ^ (d - 3) - 1 := by
    dsimp [subShort]
    rw [hTwoPow, range_double_split, hLowerShort, ihShort, hUpperShortCard]
    by_cases hOddD : d % 2 = 1 <;> simp only [hOddD, ↓reduceIte] <;> omega
  have hSubLongCard : subLong.card = 2 ^ (d - 3) - 1 := by
    dsimp [subLong]
    rw [hTwoPow, range_double_split, hLowerLong, ihLong, hUpperLongCard]
    by_cases hOddD : d % 2 = 1 <;> simp only [hOddD, ↓reduceIte] <;> omega
  rcases unique_boundary_gapBurst hd1_4 with ⟨hrTopLt, hvTop, hsTop, hUniqueTop⟩
  have hSubTop : (d + 1) - 2 = d - 1 := by omega
  have hTopCards :
      topShort.card = (if (d + 1) % 2 = 1 then 1 else 0) ∧
      topLong.card = (if (d + 1) % 2 = 1 then 0 else 1) := by
    by_cases hOddNext : (d + 1) % 2 = 1
    · have hCoeffTop11 : boundaryGapCoeff (d + 1) = 11 := by
        simp [boundaryGapCoeff, hOddNext]
      have hTopShortEq : topShort = {boundaryGapResidue (d + 1)} := by
        ext r
        simp only [topShort, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hv, hm8⟩
          exact hUniqueTop r hr (by omega) (by omega)
        · rintro rfl
          exact ⟨hrTopLt, by omega, by rw [hsTop, hCoeffTop11]⟩
      have hTopLongEq : topLong = ∅ := by
        ext r
        simp only [topLong, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false, not_and]
        intro hr hv hm8
        have hEq := hUniqueTop r hr (by omega) (by omega)
        rw [hEq, hsTop, hCoeffTop11] at hm8
        omega
      rw [hTopShortEq, hTopLongEq]
      simp [hOddNext]
    · have hCoeffTop7 : boundaryGapCoeff (d + 1) = 7 := by
        simp [boundaryGapCoeff, hOddNext]
      have hTopShortEq : topShort = ∅ := by
        ext r
        simp only [topShort, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
          iff_false, not_and]
        intro hr hv hm8
        have hEq := hUniqueTop r hr (by omega) (by omega)
        rw [hEq, hsTop, hCoeffTop7] at hm8
        omega
      have hTopLongEq : topLong = {boundaryGapResidue (d + 1)} := by
        ext r
        simp only [topLong, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hv, hm8⟩
          exact hUniqueTop r hr (by omega) (by omega)
        · rintro rfl
          exact ⟨hrTopLt, by omega, by rw [hsTop, hCoeffTop7]⟩
      rw [hTopShortEq, hTopLongEq]
      simp [hOddNext]
  have hExpNext : (d + 1) - 4 = d - 3 := by omega
  have hPosPow3 : 1 ≤ 2 ^ (d - 3) := Nat.one_le_pow _ _ (by decide)
  rw [hShortDecomp.1, Finset.card_union_of_disjoint hShortDecomp.2,
    hLongDecomp.1, Finset.card_union_of_disjoint hLongDecomp.2,
    hSubShortCard, hSubLongCard, hTopCards.1, hTopCards.2, hExpNext]
  by_cases hOddNext : (d + 1) % 2 = 1 <;> simp only [hOddNext, ↓reduceIte] <;> omega

/-- **Exact All-Depth Short/Long Gap Count Theorem**:
For every `depth ≥ 5`, `(depthShortGapResidues depth).card` and `(depthLongGapResidues depth).card`
equal `(2 ^ (depth - 4), 2 ^ (depth - 4) - 1)` at odd `depth` and
`(2 ^ (depth - 4) - 1, 2 ^ (depth - 4))` at even `depth`. -/
theorem card_depthShort_and_Long_gapResidues {depth : ℕ} (hDepth : 5 ≤ depth) :
    (depthShortGapResidues depth).card =
      (if depth % 2 = 1 then 2 ^ (depth - 4) else 2 ^ (depth - 4) - 1) ∧
    (depthLongGapResidues depth).card =
      (if depth % 2 = 1 then 2 ^ (depth - 4) - 1 else 2 ^ (depth - 4)) := by
  obtain ⟨extra, rfl⟩ : ∃ extra, depth = 5 + extra := ⟨depth - 5, by omega⟩
  induction extra with
  | zero =>
      change (depthShortGapResidues 5).card = 2 ∧ (depthLongGapResidues 5).card = 1
      rw [depthFive_short_and_long_eq.1, depthFive_short_and_long_eq.2]
      decide
  | succ k ih =>
      have hk5 : 5 ≤ 5 + k := by omega
      rcases ih hk5 with ⟨ihS, ihL⟩
      exact card_depthShort_and_Long_step hk5 ihS ihL

/-- **All-Depth Map Balance Theorem (`arXiv:2603.25753v1`, Theorem 4.2, with Exact Parity Sign)**:
For every `depth ≥ 5`, there are `2 ^ (depth - 3) - 1` depth-determined gap-producing burst
residues modulo `2 ^ depth`, and the signed discrepancy between short-gap (`S(r) ≡ 3 mod 8`) and
long-gap (`S(r) ≡ 7 mod 8`) outcomes is `+1` at odd depths and `-1` at even depths (absolute
difference `1` at every depth `≥ 5`). -/
theorem mapBalance_all_depths {depth : ℕ} (hDepth : 5 ≤ depth) :
    (depthGapBurstResidues depth).card = 2 ^ (depth - 3) - 1 ∧
      ((depthShortGapResidues depth).card : ℤ) -
        ((depthLongGapResidues depth).card : ℤ) =
          if depth % 2 = 1 then 1 else -1 := by
  rcases depthGapBurstResidues_eq_disjoint_union depth with ⟨hDisj, hUnion⟩
  rcases card_depthShort_and_Long_gapResidues hDepth with ⟨hShort, hLong⟩
  have hPosPow : 1 ≤ 2 ^ (depth - 4) := Nat.one_le_pow _ _ (by decide)
  have hDouble : 2 ^ (depth - 3) = 2 * 2 ^ (depth - 4) := by
    have hEq : depth - 3 = (depth - 4) + 1 := by omega
    rw [hEq, pow_succ']
  rw [hUnion, Finset.card_union_of_disjoint hDisj, hShort, hLong]
  by_cases hOdd : depth % 2 = 1 <;> simp only [hOdd, ↓reduceIte] <;> omega

end CollatzBurstMixingAndParadoxicalCollapse
