module

public import TruthMines.Results.StochasticVotingAcyclicity.BinomialBounds

/-!
# Two-Zone Monotone Central-Binomial Barriers

Proves the three structural barrier theorems driving unconditional acyclicity under simple majority:
1. **Transfer Polarity (`no_polar_reversal_transfer`)**: a strictly beneficial intergroup transfer
   never originates in the strictly larger group (`small < large` implies
   `large * Q(small + 1, large - 1)^2 ≤ (small + 1) * Q(large, small)^2`).
2. **Upper-Zone Entry Barrier (`upperZone_entry_barrier_rat`, `upperZone_entry_barrier`)**:
   completely square-root-free inequality
   `groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1) ≤ 2 * indEcgRat popSize (grp - 1) large`,
   ruling out `I → smaller` transitions into or inside the upper zone.
3. **Lower-Zone Large-Exit Barrier (`lowerZone_largeExit_barrier`)**:
   in the lower zone `inLowerZone popSize small`, no `large → I` exit is strictly beneficial.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.StochasticVotingAcyclicity

open Finset

/-! ## The two-zone partition -/

/-- A smaller-group size `small` lies in the lower zone for population `popSize` when either it is
empty or `small * centralBinom (popSize - 2 * small + 1)^2 < 1`. -/
def inLowerZone (popSize small : ℕ) : Prop :=
  small = 0 ∨ (small : ℚ) * (centralBinom (popSize - 2 * small + 1)) ^ 2 < 1

/-- The lower zone is downward-closed in `small` for `2 * small ≤ popSize`. -/
theorem inLowerZone_downward {popSize lo hi : ℕ}
    (hLe : lo ≤ hi) (hHalf : 2 * hi ≤ popSize) (hHigh : inLowerZone popSize hi) :
    inLowerZone popSize lo := by
  by_cases hLo : lo = 0
  · exact Or.inl hLo
  · right
    rcases hHigh with hHiEmpty | hHiLt
    · omega
    · have hIndexLe : popSize - 2 * hi + 1 ≤ popSize - 2 * lo + 1 := by omega
      have hBinLe : centralBinom (popSize - 2 * lo + 1) ≤ centralBinom (popSize - 2 * hi + 1) :=
        centralBinom_anti hIndexLe
      have hBinPos : 0 < centralBinom (popSize - 2 * lo + 1) := centralBinom_pos _
      have hSqLe :
          (centralBinom (popSize - 2 * lo + 1)) ^ 2 ≤ (centralBinom (popSize - 2 * hi + 1)) ^ 2 := by
        nlinarith
      have hLoLeHi : (lo : ℚ) ≤ (hi : ℚ) := by exact_mod_cast hLe
      have hLoNonneg : (0 : ℚ) ≤ (lo : ℚ) := by positivity
      have hSqHiNonneg : (0 : ℚ) ≤ (centralBinom (popSize - 2 * hi + 1)) ^ 2 := by positivity
      nlinarith

/-! ## Unified sum form for `groupNumerRat` and Transfer Polarity (Lemma A) -/

/-- Effective number of Bernoulli trials unifying even and odd populations for `groupNumerRat`. -/
def effTrials (popSize sumSize : ℕ) : ℕ :=
  if popSize % 2 = 0 then popSize - sumSize + 1 else popSize - sumSize

theorem groupNumerRat_eq_double_effSum {popSize grp other : ℕ} (hSum : grp + other ≤ popSize) :
    groupNumerRat popSize grp other =
      2 * ∑ offset ∈ Finset.range grp,
        binomProb (effTrials popSize (grp + other)) (((popSize / 2 : ℕ) : ℤ) - (offset : ℤ)) := by
  rw [groupNumerRat_eq_sum]
  set ind : ℕ := popSize - grp - other
  set thresh : ℤ := ((popSize / 2 : ℕ) : ℤ)
  have hRight :
      upperTail (thresh - (grp : ℤ)) ind - upperTail thresh ind =
        ∑ offset ∈ Finset.range grp, binomProb ind (thresh - (offset : ℤ)) :=
    upperTail_sub_eq_sum_range_desc grp ind
  have hLeft :
      upperTail (thresh - (grp : ℤ) - (other : ℤ)) ind - upperTail (thresh - (other : ℤ)) ind =
        ∑ offset ∈ Finset.range grp,
          binomProb ind (thresh - (grp : ℤ) - (other : ℤ) + 1 + (offset : ℤ)) := by
    have hCut : thresh - (other : ℤ) = (thresh - (grp : ℤ) - (other : ℤ)) + (grp : ℤ) := by omega
    conv_lhs => rhs; rw [hCut]
    exact upperTail_sub_eq_sum_range_asc grp ind
  have hLeftRefl :
      ∑ offset ∈ Finset.range grp,
          binomProb ind (thresh - (grp : ℤ) - (other : ℤ) + 1 + (offset : ℤ)) =
        ∑ offset ∈ Finset.range grp,
          binomProb ind (((popSize - popSize / 2 : ℕ) : ℤ) - 1 - (offset : ℤ)) := by
    apply Finset.sum_congr rfl
    intro offset _
    rw [binomProb_symm]
    congr 1
    omega
  rw [hRight, hLeft, hLeftRefl]
  unfold effTrials
  have hIndEq : popSize - (grp + other) = ind := by omega
  rw [hIndEq]
  by_cases hEven : popSize % 2 = 0
  · rw [ite_eq_left hEven, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro offset _
    have hPas := binomProb_pascal ind (thresh - (offset : ℤ))
    have hSub : ((popSize - popSize / 2 : ℕ) : ℤ) - 1 - (offset : ℤ) =
        thresh - (offset : ℤ) - 1 := by omega
    rw [hSub]
    linarith
  · rw [ite_eq_right hEven]
    have hSame :
        ∑ offset ∈ Finset.range grp,
            binomProb ind (((popSize - popSize / 2 : ℕ) : ℤ) - 1 - (offset : ℤ)) =
          ∑ offset ∈ Finset.range grp, binomProb ind (thresh - (offset : ℤ)) := by
      apply Finset.sum_congr rfl
      intro offset _
      congr 1
      omega
    rw [hSame]
    ring

/-- **Transfer Polarity (Lemma A)**: under simple majority, a one-agent transfer from the strictly
larger group to the smaller group (`small < large`) is never strictly beneficial (including when
the smaller group is empty). -/
theorem no_polar_reversal_transfer {popSize small large : ℕ}
    (hLt : small < large) (hSum : small + large ≤ popSize) :
    (large : ℚ) * (groupNumerRat popSize (small + 1) (large - 1)) ^ 2 ≤
      ((small + 1 : ℕ) : ℚ) * (groupNumerRat popSize large small) ^ 2 := by
  set raisedSmall : ℕ := small + 1
  set reducedLarge : ℕ := large - 1
  have hSumEq : raisedSmall + reducedLarge = small + large := by omega
  have hSumSwap : large + small = small + large := by omega
  rw [groupNumerRat_eq_double_effSum (by omega), groupNumerRat_eq_double_effSum (by omega),
    hSumEq, hSumSwap]
  set trials : ℕ := effTrials popSize (small + large)
  set thresh : ℤ := ((popSize / 2 : ℕ) : ℤ)
  set sumSmall : ℚ := ∑ offset ∈ Finset.range raisedSmall, binomProb trials (thresh - (offset : ℤ))
  set sumLarge : ℚ := ∑ offset ∈ Finset.range large, binomProb trials (thresh - (offset : ℤ))
  have hLinear : (large : ℚ) * sumSmall ≤ (raisedSmall : ℚ) * sumLarge := by
    by_cases hEq : raisedSmall = large
    · dsimp only [sumSmall, sumLarge]
      rw [hEq]
    · have hStrict : raisedSmall < large := by omega
      have hSplit :
          sumLarge = sumSmall +
            ∑ offset ∈ Finset.Ico raisedSmall large, binomProb trials (thresh - (offset : ℤ)) := by
        have hRange : Finset.range large = Finset.range raisedSmall ∪ Finset.Ico raisedSmall large := by
          ext idx
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hDisj : Disjoint (Finset.range raisedSmall) (Finset.Ico raisedSmall large) := by
          rw [Finset.disjoint_left]
          intro idx hL hR
          simp only [Finset.mem_range, Finset.mem_Ico] at hL hR
          omega
        change ∑ offset ∈ Finset.range large, _ = _
        rw [hRange, Finset.sum_union hDisj]
      have hTrialsEq : (trials : ℤ) + ((small + large : ℕ) : ℤ) = 2 * thresh + 1 := by
        change (effTrials popSize (small + large) : ℤ) + _ = _
        unfold effTrials
        split_ifs <;> omega
      have hPairwise :
          ∀ lo ∈ Finset.range raisedSmall, ∀ hi ∈ Finset.Ico raisedSmall large,
            binomProb trials (thresh - (lo : ℤ)) ≤ binomProb trials (thresh - (hi : ℤ)) := by
        intro lo hLo hi hHi
        simp only [Finset.mem_range] at hLo
        simp only [Finset.mem_Ico] at hHi
        rw [binomProb_symm trials (thresh - (lo : ℤ))]
        apply binomProb_le_of_between_symm
        · omega
        · omega
      have hCross :
          ((large - raisedSmall : ℕ) : ℚ) * sumSmall ≤
            (raisedSmall : ℚ) *
              ∑ hi ∈ Finset.Ico raisedSmall large, binomProb trials (thresh - (hi : ℤ)) := by
        have hCardIco : (Finset.Ico raisedSmall large).card = large - raisedSmall := Nat.card_Ico _ _
        have hCardRange : (Finset.range raisedSmall).card = raisedSmall := Finset.card_range _
        calc
          ((large - raisedSmall : ℕ) : ℚ) * sumSmall
              = ∑ _hi ∈ Finset.Ico raisedSmall large, sumSmall := by
                  rw [Finset.sum_const, hCardIco, nsmul_eq_mul]
          _ = ∑ hi ∈ Finset.Ico raisedSmall large,
                ∑ lo ∈ Finset.range raisedSmall, binomProb trials (thresh - (lo : ℤ)) := rfl
          _ ≤ ∑ hi ∈ Finset.Ico raisedSmall large,
                ∑ _lo ∈ Finset.range raisedSmall, binomProb trials (thresh - (hi : ℤ)) := by
                  apply Finset.sum_le_sum
                  intro hi hHi
                  apply Finset.sum_le_sum
                  intro lo hLo
                  exact hPairwise lo hLo hi hHi
          _ = ∑ hi ∈ Finset.Ico raisedSmall large,
                (raisedSmall : ℚ) * binomProb trials (thresh - (hi : ℤ)) := by
                  apply Finset.sum_congr rfl
                  intro hi _
                  rw [Finset.sum_const, hCardRange, nsmul_eq_mul]
          _ = (raisedSmall : ℚ) *
                ∑ hi ∈ Finset.Ico raisedSmall large, binomProb trials (thresh - (hi : ℤ)) := by
                  rw [← Finset.mul_sum]
      have hSubCast : ((large - raisedSmall : ℕ) : ℚ) = (large : ℚ) - (raisedSmall : ℚ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hSubCast] at hCross
      rw [hSplit]
      linarith
  have hSumSmallNonneg : 0 ≤ sumSmall :=
    Finset.sum_nonneg (fun _ _ => binomProb_nonneg _ _)
  have hSumLargeNonneg : 0 ≤ sumLarge :=
    Finset.sum_nonneg (fun _ _ => binomProb_nonneg _ _)
  have hLargePos : (0 : ℚ) < (large : ℚ) := by exact_mod_cast (show 0 < large by omega)
  have hRaisedLeLarge : (raisedSmall : ℚ) ≤ (large : ℚ) := by exact_mod_cast (show raisedSmall ≤ large by omega)
  have hSq : (large : ℚ) ^ 2 * sumSmall ^ 2 ≤ (raisedSmall : ℚ) ^ 2 * sumLarge ^ 2 := by
    have hL : 0 ≤ (large : ℚ) * sumSmall := by positivity
    nlinarith
  have hScaled :
      (large : ℚ) * ((large : ℚ) * (2 * sumSmall) ^ 2) ≤
        (large : ℚ) * ((raisedSmall : ℚ) * (2 * sumLarge) ^ 2) := by
    have hRaisedNonneg : (0 : ℚ) ≤ (raisedSmall : ℚ) := by positivity
    have hSumLargeSqNonneg : (0 : ℚ) ≤ sumLarge ^ 2 := by positivity
    have hProd : (raisedSmall : ℚ) * (raisedSmall : ℚ) ≤ (large : ℚ) * (raisedSmall : ℚ) :=
      mul_le_mul_of_nonneg_right hRaisedLeLarge hRaisedNonneg
    have hCmp : (raisedSmall : ℚ) ^ 2 * sumLarge ^ 2 ≤ (large : ℚ) * (raisedSmall : ℚ) * sumLarge ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hProd hSumLargeSqNonneg
    linarith [hSq, hCmp]
  exact le_of_mul_le_mul_left hScaled hLargePos

/-! ## Upper-Zone Entry Barrier (Lemma B) -/

/-- **Upper-Zone Entry Barrier (square-root-free rational form, Lemma B)**:
for every `1 ≤ grp ≤ large` with `grp + large ≤ popSize`,
`groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1) ≤ 2 * indEcgRat popSize (grp - 1) large`. -/
theorem upperZone_entry_barrier_rat {popSize grp large : ℕ}
    (hGrpPos : 1 ≤ grp) (hLe : grp ≤ large) (hSum : grp + large ≤ popSize) :
    groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1) ≤
      2 * indEcgRat popSize (grp - 1) large := by
  set ind : ℕ := popSize - grp - large
  set thresh : ℤ := ((popSize / 2 : ℕ) : ℤ)
  have hRem : popSize - (grp - 1) - large - 1 = ind := by omega
  have hIndEcg :
      2 * indEcgRat popSize (grp - 1) large =
        (binomProb ind thresh +
         binomProb ind (thresh - ((grp - 1 : ℕ) : ℤ)) +
         binomProb ind (thresh - (large : ℤ)) +
         binomProb ind (thresh - ((grp - 1 : ℕ) : ℤ) - (large : ℤ))) / 2 := by
    rw [indEcgRat_eq_avg_sum, hRem]
    ring
  have hSubGrp : thresh - ((grp - 1 : ℕ) : ℤ) = thresh - (grp : ℤ) + 1 := by omega
  by_cases hEvenEq : popSize % 2 = 0 ∧ grp = large
  · rcases hEvenEq with ⟨hEven, rfl⟩
    have hIndEven : ind = 2 * (popSize / 2 - grp) := by omega
    have hIdxEq : popSize - 2 * grp + 1 = ind + 1 := by omega
    have hNumerLe : groupNumerRat popSize grp grp ≤ 1 := by
      rw [groupNumerRat_eq_sum]
      have hCancel :
          (upperTail (thresh - (grp : ℤ)) ind - upperTail thresh ind) +
          (upperTail (thresh - (grp : ℤ) - (grp : ℤ)) ind - upperTail (thresh - (grp : ℤ)) ind) =
            upperTail (thresh - (grp : ℤ) - (grp : ℤ)) ind - upperTail thresh ind := by ring
      rw [hCancel, upperTail_sub_eq_sum_filter (by omega)]
      calc
        ∑ idx ∈ Finset.range (ind + 1),
            (if thresh - (grp : ℤ) - (grp : ℤ) < (idx : ℤ) ∧ (idx : ℤ) ≤ thresh then
              binomProb ind (idx : ℤ) else 0)
            ≤ ∑ idx ∈ Finset.range (ind + 1), binomProb ind (idx : ℤ) := by
                apply Finset.sum_le_sum
                intro idx _
                split_ifs
                · exact le_rfl
                · exact binomProb_nonneg _ _
        _ = 1 := binomProb_total_mass ind
    have hEcgGe : centralBinom (ind + 1) ≤ 2 * indEcgRat popSize (grp - 1) grp := by
      rw [hIndEcg, hSubGrp]
      have hNonnegA := binomProb_nonneg ind thresh
      have hNonnegD := binomProb_nonneg ind (thresh - (grp : ℤ) + 1 - (grp : ℤ))
      have hPas := binomProb_pascal ind (thresh - (grp : ℤ) + 1)
      have hSubShift : thresh - (grp : ℤ) + 1 - 1 = thresh - (grp : ℤ) := by omega
      rw [hSubShift] at hPas
      have hCentEq : binomProb (ind + 1) (thresh - (grp : ℤ) + 1) = centralBinom (ind + 1) := by
        unfold centralBinom
        rw [binomProb_symm (ind + 1)]
        congr 1
        omega
      rw [hCentEq] at hPas
      linarith
    have hBinPos : 0 ≤ centralBinom (ind + 1) := (centralBinom_pos _).le
    rw [hIdxEq]
    nlinarith
  · have hRightAboveHalf : ind < 2 * (popSize / 2 - grp + 1) := by omega
    have hLeftAboveHalf : ind < 2 * (popSize - popSize / 2 - grp) := by omega
    set rightCut : ℕ := popSize / 2 - grp + 1
    set leftCut : ℕ := popSize - popSize / 2 - grp
    have hRightTailLe :
        upperTail (thresh - (grp : ℤ)) ind - upperTail thresh ind ≤
          ∑ pos ∈ Finset.Icc rightCut ind, binomProb ind (pos : ℤ) := by
      rw [upperTail_sub_eq_sum_filter (by omega), ← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro idx hMem
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hMem ⊢
        omega
      · intro idx _ _
        exact binomProb_nonneg _ _
    have hLeftTailLe :
        upperTail (thresh - (grp : ℤ) - (large : ℤ)) ind - upperTail (thresh - (large : ℤ)) ind ≤
          ∑ pos ∈ Finset.Icc leftCut ind, binomProb ind (pos : ℤ) := by
      rw [upperTail_sub_eq_sum_filter (by omega), ← Finset.sum_filter]
      have hReflSum :
          ∑ idx ∈ Finset.filter
              (fun idx : ℕ => thresh - (grp : ℤ) - (large : ℤ) < (idx : ℤ) ∧
                (idx : ℤ) ≤ thresh - (large : ℤ))
              (Finset.range (ind + 1)),
            binomProb ind (idx : ℤ) =
          ∑ pos ∈ Finset.filter
              (fun pos : ℕ => thresh - (grp : ℤ) - (large : ℤ) < ((ind - pos : ℕ) : ℤ) ∧
                ((ind - pos : ℕ) : ℤ) ≤ thresh - (large : ℤ))
              (Finset.range (ind + 1)),
            binomProb ind (pos : ℤ) := by
        apply Finset.sum_nbij' (fun idx => ind - idx) (fun pos => ind - pos)
        · intro idx hMem
          simp only [Finset.mem_filter, Finset.mem_range] at hMem ⊢
          refine ⟨by omega, ?_⟩
          have hInv : ind - (ind - idx) = idx := by omega
          rw [hInv]
          exact hMem.2
        · intro pos hMem
          simp only [Finset.mem_filter, Finset.mem_range] at hMem ⊢
          exact ⟨by omega, hMem.2⟩
        · intro idx hMem
          simp only [Finset.mem_filter, Finset.mem_range] at hMem
          omega
        · intro pos hMem
          simp only [Finset.mem_filter, Finset.mem_range] at hMem
          omega
        · intro idx hMem
          simp only [Finset.mem_filter, Finset.mem_range] at hMem
          rw [binomProb_symm]
          congr 1
          omega
      rw [hReflSum]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro pos hMem
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hMem ⊢
        omega
      · intro pos _ _
        exact binomProb_nonneg _ _
    have hMillsRight := upperTailSum_mul_double_centralBinom_le hRightAboveHalf
    have hMillsLeft := upperTailSum_mul_double_centralBinom_le hLeftAboveHalf
    have hRightProb : binomProb ind (rightCut : ℤ) = binomProb ind (thresh - (grp : ℤ) + 1) := by
      congr 1
      omega
    have hLeftProb : binomProb ind (leftCut : ℤ) = binomProb ind (thresh - (large : ℤ)) := by
      rw [binomProb_symm]
      congr 1
      omega
    rw [hRightProb] at hMillsRight
    rw [hLeftProb] at hMillsLeft
    have hBinAnti : centralBinom (popSize - 2 * grp + 1) ≤ centralBinom ind :=
      centralBinom_anti (by omega)
    have hBinIndPos : 0 < 2 * centralBinom ind := by
      have := centralBinom_pos ind
      linarith
    have hNumerNonneg : 0 ≤ groupNumerRat popSize grp large := groupNumerRat_nonneg _ _ _
    have hSumBound :
        groupNumerRat popSize grp large * (2 * centralBinom ind) ≤
          binomProb ind (thresh - (grp : ℤ) + 1) + binomProb ind (thresh - (large : ℤ)) := by
      rw [groupNumerRat_eq_sum]
      nlinarith
    have hEcgBound :
        binomProb ind (thresh - (grp : ℤ) + 1) + binomProb ind (thresh - (large : ℤ)) ≤
          4 * indEcgRat popSize (grp - 1) large := by
      have hNonnegA := binomProb_nonneg ind thresh
      have hNonnegD := binomProb_nonneg ind (thresh - (grp : ℤ) + 1 - (large : ℤ))
      rw [hSubGrp] at hIndEcg
      linarith
    nlinarith

/-- **Upper-Zone Entry Barrier (squared rational form)**: whenever `grp` lies in the upper zone
(`¬ inLowerZone popSize grp`), joining a group of size `grp - 1` facing a group of size `large ≥ grp`
is never strictly beneficial. -/
theorem upperZone_entry_barrier {popSize grp large : ℕ}
    (hGrpPos : 1 ≤ grp) (hLe : grp ≤ large) (hSum : grp + large ≤ popSize)
    (hUpper : ¬ inLowerZone popSize grp) :
    (groupNumerRat popSize grp large) ^ 2 ≤
      4 * (grp : ℚ) * (indEcgRat popSize (grp - 1) large) ^ 2 := by
  have hGe : (1 : ℚ) ≤ (grp : ℚ) * (centralBinom (popSize - 2 * grp + 1)) ^ 2 := by
    unfold inLowerZone at hUpper
    push Not at hUpper
    exact hUpper.2
  have hRat := upperZone_entry_barrier_rat hGrpPos hLe hSum
  have hNumerNonneg : 0 ≤ groupNumerRat popSize grp large := groupNumerRat_nonneg _ _ _
  have hBinPos : 0 < centralBinom (popSize - 2 * grp + 1) := centralBinom_pos _
  have hLhsNonneg : 0 ≤ groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1) := by
    positivity
  have hSq :
      (groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1)) ^ 2 ≤
        (2 * indEcgRat popSize (grp - 1) large) ^ 2 := by
    nlinarith
  have hGrpNonneg : (0 : ℚ) ≤ (grp : ℚ) := by positivity
  calc
    (groupNumerRat popSize grp large) ^ 2
        ≤ (groupNumerRat popSize grp large) ^ 2 *
            ((grp : ℚ) * (centralBinom (popSize - 2 * grp + 1)) ^ 2) := by
            have hSqNonneg : 0 ≤ (groupNumerRat popSize grp large) ^ 2 := by positivity
            nlinarith
    _ = (grp : ℚ) * (groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1)) ^ 2 := by
            ring
    _ ≤ (grp : ℚ) * (2 * indEcgRat popSize (grp - 1) large) ^ 2 := by nlinarith
    _ = 4 * (grp : ℚ) * (indEcgRat popSize (grp - 1) large) ^ 2 := by ring

/-! ## Lower-Zone Large-Exit Barrier (Lemma C) -/

private theorem lowerZone_largeExit_emptySmall {popSize large : ℕ}
    (hLargePos : 1 ≤ large) (hLe : large ≤ popSize) :
    4 * (large : ℚ) * (indEcgRat popSize 0 (large - 1)) ^ 2 ≤
      (groupNumerRat popSize large 0) ^ 2 := by
  set ind : ℕ := popSize - large
  set thresh : ℤ := ((popSize / 2 : ℕ) : ℤ)
  have hRem : popSize - 0 - (large - 1) - 1 = ind := by omega
  have hIndEq :
      2 * indEcgRat popSize 0 (large - 1) =
        binomProb ind thresh + binomProb ind (thresh - ((large - 1 : ℕ) : ℤ)) := by
    rw [indEcgRat_eq_avg_sum, hRem]
    simp only [Nat.cast_zero, sub_zero]
    ring
  have hGrpEq :
      groupNumerRat popSize large 0 =
        2 * ∑ offset ∈ Finset.range large, binomProb ind (thresh - (offset : ℤ)) := by
    rw [groupNumerRat_eq_sum]
    simp only [Nat.cast_zero, sub_zero]
    have hSub : popSize - large - 0 = ind := by omega
    rw [hSub, upperTail_sub_eq_sum_range_desc large ind]
    ring
  have hLin :
      (large : ℚ) * (2 * indEcgRat popSize 0 (large - 1)) ≤ groupNumerRat popSize large 0 := by
    rw [hIndEq, hGrpEq]
    by_cases hOdd : popSize % 2 = 1
    · have hSymEnd : binomProb ind (thresh - ((large - 1 : ℕ) : ℤ)) = binomProb ind thresh := by
        rw [binomProb_symm]
        congr 1
        omega
      rw [hSymEnd]
      have hTerm : ∀ offset ∈ Finset.range large,
          binomProb ind thresh ≤ binomProb ind (thresh - (offset : ℤ)) := by
        intro offset hMem
        have hLt := Finset.mem_range.mp hMem
        rw [binomProb_symm ind thresh]
        apply binomProb_le_of_between_symm <;> omega
      have hSumGe :
          (large : ℚ) * binomProb ind thresh ≤
            ∑ offset ∈ Finset.range large, binomProb ind (thresh - (offset : ℤ)) := by
        calc
          (large : ℚ) * binomProb ind thresh
              = ∑ _offset ∈ Finset.range large, binomProb ind thresh := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ offset ∈ Finset.range large, binomProb ind (thresh - (offset : ℤ)) :=
                  Finset.sum_le_sum hTerm
      linarith
    · by_cases hSingle : large = 1
      · subst hSingle
        simp only [Nat.sub_self, Nat.cast_zero, sub_zero, Finset.range_one, Finset.sum_singleton,
          Nat.cast_one, one_mul]
        linarith
      · have hLargeGe : 2 ≤ large := by omega
        have hSymEnd : binomProb ind (thresh - ((large - 1 : ℕ) : ℤ)) = binomProb ind (thresh - 1) := by
          rw [binomProb_symm]
          congr 1
          omega
        rw [hSymEnd]
        have hSplit :
            ∑ offset ∈ Finset.range large, binomProb ind (thresh - (offset : ℤ)) =
              binomProb ind thresh +
              ∑ offset ∈ Finset.Ico 1 large, binomProb ind (thresh - (offset : ℤ)) := by
          have hSet : Finset.range large = insert 0 (Finset.Ico 1 large) := by
            ext idx
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            omega
          have hNotMem : 0 ∉ Finset.Ico 1 large := by simp
          rw [hSet, Finset.sum_insert hNotMem]
          simp
        have hTermGe : ∀ offset ∈ Finset.Ico 1 large,
            binomProb ind (thresh - 1) ≤ binomProb ind (thresh - (offset : ℤ)) := by
          intro offset hMem
          have hBounds := Finset.mem_Ico.mp hMem
          rw [binomProb_symm ind (thresh - 1)]
          apply binomProb_le_of_between_symm <;> omega
        have hIcoGe :
            ((large - 1 : ℕ) : ℚ) * binomProb ind (thresh - 1) ≤
              ∑ offset ∈ Finset.Ico 1 large, binomProb ind (thresh - (offset : ℤ)) := by
          calc
            ((large - 1 : ℕ) : ℚ) * binomProb ind (thresh - 1)
                = ∑ _offset ∈ Finset.Ico 1 large, binomProb ind (thresh - 1) := by
                    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ ∑ offset ∈ Finset.Ico 1 large, binomProb ind (thresh - (offset : ℤ)) :=
                    Finset.sum_le_sum hTermGe
        have hThreshGe : binomProb ind thresh ≤ binomProb ind (thresh - 1) := by
          rw [binomProb_symm ind thresh]
          apply binomProb_le_of_between_symm <;> omega
        have hCastSub : ((large - 1 : ℕ) : ℚ) = (large : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        have hLargeCast : (2 : ℚ) ≤ (large : ℚ) := by exact_mod_cast hLargeGe
        rw [hSplit]
        rw [hCastSub] at hIcoGe
        nlinarith
  have hEcgNonneg : 0 ≤ 2 * indEcgRat popSize 0 (large - 1) := by
    have := indEcgRat_nonneg popSize 0 (large - 1)
    linarith
  have hLargeGeUnit : (1 : ℚ) ≤ (large : ℚ) := by exact_mod_cast hLargePos
  have hProdNonneg : 0 ≤ (large : ℚ) * (2 * indEcgRat popSize 0 (large - 1)) := by positivity
  have hSq :
      ((large : ℚ) * (2 * indEcgRat popSize 0 (large - 1))) ^ 2 ≤
        (groupNumerRat popSize large 0) ^ 2 := by
    nlinarith [hLin, hProdNonneg]
  have hSqNonneg : 0 ≤ (indEcgRat popSize 0 (large - 1)) ^ 2 := by positivity
  have hLargeSq : (large : ℚ) ≤ (large : ℚ) ^ 2 := by nlinarith
  have hExpand :
      ((large : ℚ) * (2 * indEcgRat popSize 0 (large - 1))) ^ 2 =
        4 * (large : ℚ) ^ 2 * (indEcgRat popSize 0 (large - 1)) ^ 2 := by ring
  nlinarith

/-- Helper unimodality bounds for Lemma C when `1 ≤ small < large`. -/
private theorem lowerZone_unimodality_bounds {popSize small large : ℕ}
    (hSmallPos : 1 ≤ small) (hLt : small < large) (hSum : small + large ≤ popSize) :
    let ind : ℕ := popSize - small - large
    let thresh : ℤ := (popSize / 2 : ℕ)
    let outerPair : ℚ := binomProb ind thresh + binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1)
    let innerPair : ℚ := binomProb ind (thresh - (small : ℤ)) + binomProb ind (thresh - (large : ℤ) + 1)
    let outerSum : ℚ := upperTail (thresh - (small : ℤ) - (large : ℤ)) ind - upperTail thresh ind
    let innerSum : ℚ := upperTail (thresh - (large : ℤ)) ind - upperTail (thresh - (small : ℤ)) ind
    groupNumerRat popSize large small = outerSum + innerSum ∧
    outerPair ≤ innerPair ∧
    ((large - small : ℕ) : ℚ) * innerPair ≤ 2 * innerSum ∧
    (small : ℚ) * outerPair + ((large - small : ℕ) : ℚ) * innerPair ≤ outerSum + innerSum := by
  intro ind thresh outerPair innerPair outerSum innerSum
  have hIndEq : popSize - large - small = ind := by omega
  have hDecomp : groupNumerRat popSize large small = outerSum + innerSum := by
    rw [groupNumerRat_eq_sum, hIndEq]
    dsimp only [outerSum, innerSum]
    have hSubEq : thresh - (large : ℤ) - (small : ℤ) = thresh - (small : ℤ) - (large : ℤ) := by omega
    rw [hSubEq]
    ring
  have hOuterLeInner : outerPair ≤ innerPair := by
    dsimp only [outerPair, innerPair]
    have hRight : binomProb ind thresh ≤ binomProb ind (thresh - (small : ℤ)) := by
      rw [binomProb_symm ind thresh]
      apply binomProb_le_of_between_symm <;> omega
    have hLeft : binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1) ≤
        binomProb ind (thresh - (large : ℤ) + 1) := by
      apply binomProb_le_of_between_symm <;> omega
    linarith
  have hGapInner : ((large - small : ℕ) : ℚ) * innerPair ≤ 2 * innerSum := by
    have hInnerDesc :
        innerSum = ∑ offset ∈ Finset.range (large - small),
          binomProb ind (thresh - (small : ℤ) - (offset : ℤ)) := by
      dsimp only [innerSum]
      have hCut : thresh - (large : ℤ) = thresh - (small : ℤ) - ((large - small : ℕ) : ℤ) := by
        omega
      rw [hCut]
      exact upperTail_sub_eq_sum_range_desc (large - small) ind
    have hInnerAsc :
        innerSum = ∑ offset ∈ Finset.range (large - small),
          binomProb ind (thresh - (large : ℤ) + 1 + (offset : ℤ)) := by
      dsimp only [innerSum]
      have hCut : thresh - (small : ℤ) = thresh - (large : ℤ) + ((large - small : ℕ) : ℤ) := by
        omega
      conv_lhs => rhs; rw [hCut]
      exact upperTail_sub_eq_sum_range_asc (large - small) ind
    have hDouble :
        2 * innerSum =
          ∑ offset ∈ Finset.range (large - small),
            (binomProb ind (thresh - (small : ℤ) - (offset : ℤ)) +
             binomProb ind (thresh - (large : ℤ) + 1 + (offset : ℤ))) := by
      rw [Finset.sum_add_distrib, ← hInnerDesc, ← hInnerAsc]
      ring
    rw [hDouble]
    calc
      ((large - small : ℕ) : ℚ) * innerPair
          = ∑ _offset ∈ Finset.range (large - small), innerPair := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ offset ∈ Finset.range (large - small),
            (binomProb ind (thresh - (small : ℤ) - (offset : ℤ)) +
             binomProb ind (thresh - (large : ℤ) + 1 + (offset : ℤ))) := by
              apply Finset.sum_le_sum
              intro offset hMem
              have hOffLt := Finset.mem_range.mp hMem
              dsimp only [innerPair]
              by_cases hOffsetNil : offset = 0
              · subst hOffsetNil
                simp
              · by_cases hMaxOffset : offset = large - small - 1
                · have hA : thresh - (small : ℤ) - (offset : ℤ) = thresh - (large : ℤ) + 1 := by
                    omega
                  have hB : thresh - (large : ℤ) + 1 + (offset : ℤ) = thresh - (small : ℤ) := by
                    omega
                  rw [hA, hB]
                  linarith
                · have hP : binomProb ind (thresh - (small : ℤ)) ≤
                      binomProb ind (thresh - (small : ℤ) - (offset : ℤ)) := by
                    rw [binomProb_symm ind (thresh - (small : ℤ))]
                    apply binomProb_le_of_between_symm <;> omega
                  have hQ : binomProb ind (thresh - (large : ℤ) + 1) ≤
                      binomProb ind (thresh - (large : ℤ) + 1 + (offset : ℤ)) := by
                    apply binomProb_le_of_between_symm <;> omega
                  linarith
  have hWings : (small : ℚ) * outerPair ≤ outerSum - innerSum := by
    have hDiff :
        outerSum - innerSum =
          (upperTail (thresh - (small : ℤ)) ind - upperTail thresh ind) +
          (upperTail (thresh - (small : ℤ) - (large : ℤ)) ind -
           upperTail (thresh - (large : ℤ)) ind) := by
      dsimp only [outerSum, innerSum]
      ring
    rw [hDiff, upperTail_sub_eq_sum_range_desc small ind]
    have hLeftWing :
        upperTail (thresh - (small : ℤ) - (large : ℤ)) ind -
          upperTail (thresh - (large : ℤ)) ind =
        ∑ offset ∈ Finset.range small,
          binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1 + (offset : ℤ)) := by
      have hCut : thresh - (large : ℤ) = (thresh - (small : ℤ) - (large : ℤ)) + (small : ℤ) := by
        omega
      conv_lhs => rhs; rw [hCut]
      exact upperTail_sub_eq_sum_range_asc small ind
    rw [hLeftWing, ← Finset.sum_add_distrib]
    calc
      (small : ℚ) * outerPair
          = ∑ _offset ∈ Finset.range small, outerPair := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ offset ∈ Finset.range small,
            (binomProb ind (thresh - (offset : ℤ)) +
             binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1 + (offset : ℤ))) := by
              apply Finset.sum_le_sum
              intro offset hMem
              have hOffLt := Finset.mem_range.mp hMem
              dsimp only [outerPair]
              have hR : binomProb ind thresh ≤ binomProb ind (thresh - (offset : ℤ)) := by
                rw [binomProb_symm ind thresh]
                apply binomProb_le_of_between_symm <;> omega
              have hL : binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1) ≤
                  binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1 + (offset : ℤ)) := by
                apply binomProb_le_of_between_symm <;> omega
              linarith
  exact ⟨hDecomp, hOuterLeInner, hGapInner, by linarith⟩

/-- Concave-quadratic polynomial bound for the small-tail regime (`ind ≥ 5`) of Lemma C. -/
private theorem regime_smallTail_poly {ind gap small : ℕ}
    (hIndGe : 5 ≤ ind) (hGapPos : 1 ≤ gap)
    (hGapSq : 4 * gap ^ 2 < small + gap) (hSmallUb : small < 2 * (ind + gap + 1) + 3) :
    ((small : ℚ) * ((gap : ℚ) + 2) + ((gap : ℚ) + (gap : ℚ) ^ 2) * ((ind + gap + 2 : ℕ) : ℚ)) ^ 2 ≤
      4 * (gap : ℚ) ^ 2 * ((small + gap : ℕ) : ℚ) * ((ind + gap + 2 : ℕ) : ℚ) ^ 2 := by
  set span : ℚ := ((ind + gap + 2 : ℕ) : ℚ)
  set cLo : ℚ := 4 * (gap : ℚ) ^ 2 - (gap : ℚ)
  set cHi : ℚ := 2 * span
  set cVal : ℚ := (small : ℚ)
  let poly : ℚ → ℚ := fun x =>
    4 * (gap : ℚ) ^ 2 * (x + (gap : ℚ)) * span ^ 2 -
      (x * ((gap : ℚ) + 2) + ((gap : ℚ) + (gap : ℚ) ^ 2) * span) ^ 2
  have hSmallLo : cLo < cVal := by
    have hNat : 4 * gap ^ 2 ≤ small + gap - 1 := by omega
    have hRat : (4 * (gap : ℚ) ^ 2 : ℚ) < (small : ℚ) + (gap : ℚ) := by exact_mod_cast hGapSq
    dsimp only [cLo, cVal]
    linarith
  have hSmallHi : cVal ≤ cHi := by
    have hNat : small ≤ 2 * (ind + gap + 2) := by omega
    have hRat : (small : ℚ) ≤ 2 * ((ind + gap + 2 : ℕ) : ℚ) := by exact_mod_cast hNat
    exact hRat
  have hLoLeHi : cLo < cHi := lt_of_lt_of_le hSmallLo hSmallHi
  have hSpanLo : 4 * (gap : ℚ) ^ 2 - (gap : ℚ) + 1 ≤ 2 * span := by
    have hNat : 4 * gap ^ 2 + 1 ≤ 2 * (ind + gap + 2) + gap := by omega
    have hRat : 4 * (gap : ℚ) ^ 2 + 1 ≤ 2 * ((ind + gap + 2 : ℕ) : ℚ) + (gap : ℚ) := by
      exact_mod_cast hNat
    dsimp only [span]
    linarith
  have hGapRat : (1 : ℚ) ≤ (gap : ℚ) := by exact_mod_cast hGapPos
  have hIndRat : (5 : ℚ) ≤ (ind : ℚ) := by exact_mod_cast hIndGe
  have hSpanDef : span = (ind : ℚ) + (gap : ℚ) + 2 := by
    dsimp only [span]
    push_cast
    ring
  have hPolyLo : 0 ≤ poly cLo := by
    dsimp only [poly, cLo]
    have hLin :
        (4 * (gap : ℚ) ^ 2 - (gap : ℚ)) * ((gap : ℚ) + 2) + ((gap : ℚ) + (gap : ℚ) ^ 2) * span ≤
          4 * (gap : ℚ) ^ 2 * span := by
      by_cases hGapUnit : gap = 1
      · subst hGapUnit
        norm_num at hSpanDef ⊢
        linarith
      · have hGapGe : (2 : ℚ) ≤ (gap : ℚ) := by exact_mod_cast (show 2 ≤ gap by omega)
        have hAux : 0 ≤ (3 * (gap : ℚ) - 1) * (2 * span - (4 * (gap : ℚ) ^ 2 - (gap : ℚ) + 1)) := by
          nlinarith
        have hCubic :
            0 ≤ 12 * (gap : ℚ) ^ 3 - 15 * (gap : ℚ) ^ 2 - 10 * (gap : ℚ) + 3 := by
          have hQuad : 0 ≤ (gap : ℚ) ^ 2 * (12 * (gap : ℚ) - 15) - 10 * (gap : ℚ) + 3 := by
            nlinarith
          linarith
        nlinarith
    have hNonnegLhs :
        0 ≤ (4 * (gap : ℚ) ^ 2 - (gap : ℚ)) * ((gap : ℚ) + 2) +
              ((gap : ℚ) + (gap : ℚ) ^ 2) * span := by
      nlinarith
    nlinarith
  have hPolyHi : 0 ≤ poly cHi := by
    dsimp only [poly, cHi]
    have hFactor :
        4 * (gap : ℚ) ^ 2 * (2 * span + (gap : ℚ)) * span ^ 2 -
          (2 * span * ((gap : ℚ) + 2) + ((gap : ℚ) + (gap : ℚ) ^ 2) * span) ^ 2 =
        span ^ 2 * (8 * (gap : ℚ) ^ 2 * span + 4 * (gap : ℚ) ^ 3 -
          ((gap : ℚ) ^ 2 + 3 * (gap : ℚ) + 4) ^ 2) := by ring
    rw [hFactor]
    have hSpanSqNonneg : 0 ≤ span ^ 2 := by positivity
    have hInner :
        0 ≤ 8 * (gap : ℚ) ^ 2 * span + 4 * (gap : ℚ) ^ 3 -
              ((gap : ℚ) ^ 2 + 3 * (gap : ℚ) + 4) ^ 2 := by
      by_cases hGapUnit : gap = 1
      · subst hGapUnit
        norm_num at hSpanDef ⊢
        linarith
      · have hGapGe : (2 : ℚ) ≤ (gap : ℚ) := by exact_mod_cast (show 2 ≤ gap by omega)
        have hQuart :
            0 ≤ 15 * (gap : ℚ) ^ 4 - 6 * (gap : ℚ) ^ 3 - 13 * (gap : ℚ) ^ 2 -
                  24 * (gap : ℚ) - 16 := by
          nlinarith [sq_nonneg ((gap : ℚ) - 2)]
        nlinarith
    nlinarith
  have hConcave :
      (cHi - cLo) * poly cVal =
        (cHi - cVal) * poly cLo + (cVal - cLo) * poly cHi +
          ((gap : ℚ) + 2) ^ 2 * (cHi - cLo) * (cVal - cLo) * (cHi - cVal) := by
    dsimp only [poly]
    ring
  have hProdNonneg :
      0 ≤ ((gap : ℚ) + 2) ^ 2 * (cHi - cLo) * (cVal - cLo) * (cHi - cVal) := by
    have hA : 0 ≤ cHi - cLo := by linarith
    have hB : 0 ≤ cVal - cLo := by linarith
    have hC : 0 ≤ cHi - cVal := by linarith
    have hD : 0 ≤ ((gap : ℚ) + 2) ^ 2 := by positivity
    positivity
  have hPolyVal : 0 ≤ poly cVal := by
    have hScaled : 0 ≤ (cHi - cLo) * poly cVal := by
      rw [hConcave]
      nlinarith
    nlinarith
  have hGoalEq :
      4 * (gap : ℚ) ^ 2 * ((small + gap : ℕ) : ℚ) * ((ind + gap + 2 : ℕ) : ℚ) ^ 2 -
        ((small : ℚ) * ((gap : ℚ) + 2) +
          ((gap : ℚ) + (gap : ℚ) ^ 2) * ((ind + gap + 2 : ℕ) : ℚ)) ^ 2 =
      poly cVal := by
    dsimp only [poly, cVal, span]
    push_cast
    ring
  linarith

/-- Helper for the small-tail regime (`ind + 1 < popSize - popSize / 2`) of Lemma C. -/
private theorem regime_smallTail_bound {ind gap small : ℕ}
    (hIndPos : 1 ≤ ind) (hGapPos : 1 ≤ gap)
    (hGapSq : 4 * gap ^ 2 < small + gap)
    (hLowZone : (small : ℚ) * (centralBinom (ind + gap + 1)) ^ 2 < 1) :
    (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) * (centralBinom ind : ℝ) ≤ 1 := by
  have hWallis := centralBinom_sq_lower (ind + gap + 1)
  have hSmallPos : (0 : ℚ) < (small : ℚ) := by
    have : 1 ≤ small := by nlinarith
    positivity
  have hSmallUb : small < 2 * (ind + gap + 1) + 3 := by
    have hDenPos : (0 : ℚ) < 2 * ((ind + gap + 1 : ℕ) : ℚ) + 3 := by positivity
    have hMul : (small : ℚ) / (2 * ((ind + gap + 1 : ℕ) : ℚ) + 3) < 1 := by
      have hMulA : (small : ℚ) * (1 / (2 * ((ind + gap + 1 : ℕ) : ℚ) + 3)) ≤
          (small : ℚ) * (centralBinom (ind + gap + 1)) ^ 2 := by nlinarith
      rw [mul_one_div] at hMulA
      linarith
    rw [div_lt_one hDenPos] at hMul
    have hRat : (small : ℚ) < ((2 * (ind + gap + 1) + 3 : ℕ) : ℚ) := by
      push_cast at hMul ⊢
      linarith
    exact_mod_cast hRat
  have hBinPos : (0 : ℝ) < (centralBinom ind : ℝ) := Rat.cast_pos.mpr (centralBinom_pos ind)
  by_cases hIndGe : 5 ≤ ind
  · have hRatio : (centralBinom ind / centralBinom (ind + gap + 1)) ^ 2 ≤
        ((ind + gap + 2 : ℕ) : ℚ) / (ind : ℚ) := by
      have hEq : ind + gap + 1 + 1 = ind + gap + 2 := by omega
      rw [← hEq]
      exact centralBinom_ratio_sq_le hIndPos (by omega)
    have hPoly := regime_smallTail_poly hIndGe hGapPos hGapSq hSmallUb
    have hRootLargePos : (0 : ℝ) < Real.sqrt ((small + gap : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hRootSq : (Real.sqrt ((small + gap : ℕ) : ℝ)) ^ 2 = ((small + gap : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hRealPoly :
        ((small : ℝ) * ((gap : ℝ) + 2) +
          ((gap : ℝ) + (gap : ℝ) ^ 2) * ((ind + gap + 2 : ℕ) : ℝ)) ^ 2 ≤
        (2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) * ((ind + gap + 2 : ℕ) : ℝ)) ^ 2 := by
      have hPolyR :
          ((small : ℝ) * ((gap : ℝ) + 2) +
            ((gap : ℝ) + (gap : ℝ) ^ 2) * ((ind + gap + 2 : ℕ) : ℝ)) ^ 2 ≤
          4 * (gap : ℝ) ^ 2 * ((small + gap : ℕ) : ℝ) * ((ind + gap + 2 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hPoly
      calc
        ((small : ℝ) * ((gap : ℝ) + 2) +
          ((gap : ℝ) + (gap : ℝ) ^ 2) * ((ind + gap + 2 : ℕ) : ℝ)) ^ 2
            ≤ 4 * (gap : ℝ) ^ 2 * ((small + gap : ℕ) : ℝ) * ((ind + gap + 2 : ℕ) : ℝ) ^ 2 :=
                hPolyR
        _ = 4 * (gap : ℝ) ^ 2 * (Real.sqrt ((small + gap : ℕ) : ℝ)) ^ 2 *
              ((ind + gap + 2 : ℕ) : ℝ) ^ 2 := by rw [hRootSq]
        _ = (2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) * ((ind + gap + 2 : ℕ) : ℝ)) ^ 2 := by
              ring
    have hLhsNonneg :
        (0 : ℝ) ≤ (small : ℝ) * ((gap : ℝ) + 2) +
          ((gap : ℝ) + (gap : ℝ) ^ 2) * ((ind + gap + 2 : ℕ) : ℝ) := by positivity
    have hRhsNonneg :
        (0 : ℝ) ≤ 2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) *
          ((ind + gap + 2 : ℕ) : ℝ) := by positivity
    have hLinR :
        (small : ℝ) * ((gap : ℝ) + 2) +
          ((gap : ℝ) + (gap : ℝ) ^ 2) * ((ind + gap + 2 : ℕ) : ℝ) ≤
        2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) * ((ind + gap + 2 : ℕ) : ℝ) := by
      nlinarith
    have hSqRatioR :
        (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) ^ 2 * ((ind + gap + 2 : ℕ) : ℝ) ≤
          (small : ℝ) * (ind : ℝ) := by
      have hExpand :
          (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) ^ 2 * ((ind + gap + 2 : ℕ) : ℝ) -
            (small : ℝ) * (ind : ℝ) =
          ((small : ℝ) * ((gap : ℝ) + 2) +
            ((gap : ℝ) + (gap : ℝ) ^ 2) * ((ind + gap + 2 : ℕ) : ℝ)) -
          2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) * ((ind + gap + 2 : ℕ) : ℝ) := by
        have hCastSum : ((small + gap : ℕ) : ℝ) = (small : ℝ) + (gap : ℝ) := by push_cast; ring
        have hCastSpan : ((ind + gap + 2 : ℕ) : ℝ) = (ind : ℝ) + (gap : ℝ) + 2 := by
          push_cast; ring
        calc
          (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) ^ 2 * ((ind + gap + 2 : ℕ) : ℝ) -
              (small : ℝ) * (ind : ℝ)
              = ((Real.sqrt ((small + gap : ℕ) : ℝ)) ^ 2 -
                  2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) + (gap : ℝ) ^ 2) *
                  ((ind + gap + 2 : ℕ) : ℝ) - (small : ℝ) * (ind : ℝ) := by ring
          _ = (((small : ℝ) + (gap : ℝ)) -
                  2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) + (gap : ℝ) ^ 2) *
                  ((ind + gap + 2 : ℕ) : ℝ) - (small : ℝ) * (ind : ℝ) := by
                rw [hRootSq, hCastSum]
          _ = ((small : ℝ) * ((gap : ℝ) + 2) +
                ((gap : ℝ) + (gap : ℝ) ^ 2) * ((ind + gap + 2 : ℕ) : ℝ)) -
              2 * (gap : ℝ) * Real.sqrt ((small + gap : ℕ) : ℝ) * ((ind + gap + 2 : ℕ) : ℝ) := by
                rw [hCastSpan]; ring
      linarith
    have hIndPosR : (0 : ℝ) < (ind : ℝ) := by positivity
    have hRatioR :
        ((centralBinom ind : ℝ) / (centralBinom (ind + gap + 1) : ℝ)) ^ 2 ≤
          ((ind + gap + 2 : ℕ) : ℝ) / (ind : ℝ) := by
      have hCast := (Rat.cast_le (K := ℝ)).mpr hRatio
      simpa using hCast
    have hLowZoneR :
        (small : ℝ) * (centralBinom (ind + gap + 1) : ℝ) ^ 2 < 1 := by
      have hCast := (Rat.cast_lt (K := ℝ)).mpr hLowZone
      simpa using hCast
    have hBinShiftedPos : (0 : ℝ) < (centralBinom (ind + gap + 1) : ℝ) :=
      Rat.cast_pos.mpr (centralBinom_pos _)
    have hTargetSq :
        ((Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) * (centralBinom ind : ℝ)) ^ 2 ≤ 1 := by
      have hMulA :
          (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) ^ 2 *
            (((ind + gap + 2 : ℕ) : ℝ) / (ind : ℝ)) ≤ (small : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hIndPosR]
        exact hSqRatioR
      have hDiffSqNonneg : 0 ≤ (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) ^ 2 := by
        positivity
      have hMulB :
          (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) ^ 2 *
            ((centralBinom ind : ℝ) / (centralBinom (ind + gap + 1) : ℝ)) ^ 2 ≤ (small : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hRatioR hDiffSqNonneg) hMulA
      have hMulC :
          ((Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) * (centralBinom ind : ℝ)) ^ 2 =
            ((Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) ^ 2 *
              ((centralBinom ind : ℝ) / (centralBinom (ind + gap + 1) : ℝ)) ^ 2) *
            (centralBinom (ind + gap + 1) : ℝ) ^ 2 := by
        field_simp [hBinShiftedPos.ne']
      rw [hMulC]
      have hSqShiftedPos : 0 ≤ (centralBinom (ind + gap + 1) : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  · have hIndSmall : ind ≤ 4 := by omega
    have hGapSmall : gap = 1 := by
      by_contra hNe
      have hGapGe : 2 ≤ gap := by omega
      have hGapLe : gap ≤ 2 := by nlinarith
      have hGapEq : gap = 2 := by omega
      subst hGapEq
      have hSmallGe : 15 ≤ small := by omega
      have hBinGe : centralBinom 7 ≤ centralBinom (ind + 2 + 1) := centralBinom_anti (by omega)
      have hBinVal : centralBinom 7 = 35 / 128 := by
        rw [centralBinom, binomProb_nat (by omega)]
        norm_num [Nat.choose]
      have hSmallRat : (15 : ℚ) ≤ (small : ℚ) := by exact_mod_cast hSmallGe
      have hBinPosQ : (0 : ℚ) ≤ centralBinom 7 := (centralBinom_pos 7).le
      rw [hBinVal] at hBinGe hBinPosQ
      nlinarith
    subst hGapSmall
    have hSqBound : ((small + 1 : ℕ) : ℚ) * (centralBinom ind) ^ 2 ≤ (1 + centralBinom ind) ^ 2 := by
      have hSmallRat : (small : ℚ) * (centralBinom (ind + 2)) ^ 2 < 1 := by
        simpa [add_assoc] using hLowZone
      rcases (show ind = 1 ∨ ind = 2 ∨ ind = 3 ∨ ind = 4 by omega) with rfl | rfl | rfl | rfl
      · have hB : centralBinom 1 = 1 / 2 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        have hBN : centralBinom 3 = 3 / 8 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        rw [hBN] at hSmallRat
        rw [hB]
        push_cast
        nlinarith
      · have hB : centralBinom 2 = 1 / 2 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        have hBN : centralBinom 4 = 3 / 8 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        rw [hBN] at hSmallRat
        rw [hB]
        push_cast
        nlinarith
      · have hB : centralBinom 3 = 3 / 8 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        have hBN : centralBinom 5 = 5 / 16 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        rw [hBN] at hSmallRat
        rw [hB]
        push_cast
        nlinarith
      · have hB : centralBinom 4 = 3 / 8 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        have hBN : centralBinom 6 = 5 / 16 := by
          rw [centralBinom, binomProb_nat (by omega)]; norm_num [Nat.choose]
        rw [hBN] at hSmallRat
        rw [hB]
        push_cast
        nlinarith
    have hSqBoundR :
        ((small + 1 : ℕ) : ℝ) * (centralBinom ind : ℝ) ^ 2 ≤ (1 + (centralBinom ind : ℝ)) ^ 2 := by
      exact_mod_cast hSqBound
    have hRootSq : (Real.sqrt ((small + 1 : ℕ) : ℝ)) ^ 2 = ((small + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hProdSq :
        (Real.sqrt ((small + 1 : ℕ) : ℝ) * (centralBinom ind : ℝ)) ^ 2 ≤
          (1 + (centralBinom ind : ℝ)) ^ 2 := by
      calc
        (Real.sqrt ((small + 1 : ℕ) : ℝ) * (centralBinom ind : ℝ)) ^ 2
            = (Real.sqrt ((small + 1 : ℕ) : ℝ)) ^ 2 * (centralBinom ind : ℝ) ^ 2 := by ring
        _ = ((small + 1 : ℕ) : ℝ) * (centralBinom ind : ℝ) ^ 2 := by rw [hRootSq]
        _ ≤ (1 + (centralBinom ind : ℝ)) ^ 2 := hSqBoundR
    have hLhsPos : 0 ≤ Real.sqrt ((small + 1 : ℕ) : ℝ) * (centralBinom ind : ℝ) := by positivity
    have hRhsPos : 0 ≤ 1 + (centralBinom ind : ℝ) := by positivity
    have hLe : Real.sqrt ((small + 1 : ℕ) : ℝ) * (centralBinom ind : ℝ) ≤
        1 + (centralBinom ind : ℝ) := by nlinarith
    have hSub :
        (Real.sqrt ((small + 1 : ℕ) : ℝ) - (1 : ℕ)) * (centralBinom ind : ℝ) =
          Real.sqrt ((small + 1 : ℕ) : ℝ) * (centralBinom ind : ℝ) - (centralBinom ind : ℝ) := by
      push_cast
      ring
    linarith

/-- Helper for the large-tail regime (`popSize - popSize / 2 ≤ ind + 1`, so `2 * small - 1 ≤ ind`)
of Lemma C. -/
private theorem regime_largeTail_bound {ind gap small : ℕ}
    (hGapPos : 1 ≤ gap) (hSmallGe : 4 ≤ small) (hIndGe : 2 * small - 1 ≤ ind)
    {outerPair innerPair : ℝ}
    (hOuterNonneg : 0 ≤ outerPair)
    (hInnerLe : innerPair ≤ 2 * (centralBinom ind : ℝ))
    (hUnimFail :
      (2 * (small : ℝ) - Real.sqrt ((small + gap : ℕ) : ℝ)) * outerPair <
        (Real.sqrt ((small + gap : ℕ) : ℝ) - 2 * (gap : ℝ)) * innerPair)
    (hGapSq : 4 * gap ^ 2 < small + gap) :
    outerPair * (1 / (2 * (centralBinom ind : ℝ)) + Real.sqrt ((small + gap : ℕ) : ℝ) / 2 - 1) +
      innerPair * (Real.sqrt ((small + gap : ℕ) : ℝ) - (gap : ℝ)) / 2 ≤ 1 := by
  set rootLarge : ℝ := Real.sqrt ((small + gap : ℕ) : ℝ)
  set binR : ℝ := (centralBinom ind : ℝ)
  have hBinPos : 0 < binR := Rat.cast_pos.mpr (centralBinom_pos ind)
  have hBinSqUbQ : (centralBinom ind) ^ 2 ≤ (1 : ℚ) / (3 * (small : ℚ) + 1) := by
    have hLeEven : centralBinom ind ≤ centralBinom (2 * small) := by
      by_cases hEq : ind = 2 * small - 1
      · subst hEq
        have hSucc : 2 * (small - 1) + 1 = 2 * small - 1 := by omega
        have hEven : 2 * (small - 1) + 2 = 2 * small := by omega
        rw [← hSucc, ← hEven, centralBinom_odd_succ]
      · exact centralBinom_anti (by omega)
    have hPosInd : 0 < centralBinom ind := centralBinom_pos ind
    have hSq : (centralBinom ind) ^ 2 ≤ (centralBinom (2 * small)) ^ 2 := by nlinarith
    exact le_trans hSq (centralBinom_even_sq_upper small)
  have hBinSqUb : binR ^ 2 ≤ 1 / (3 * (small : ℝ) + 1) := by
    have hCast := (Rat.cast_le (K := ℝ)).mpr hBinSqUbQ
    simpa [binR] using hCast
  have hSmallR : (4 : ℝ) ≤ (small : ℝ) := by exact_mod_cast hSmallGe
  have hGapR : (1 : ℝ) ≤ (gap : ℝ) := by exact_mod_cast hGapPos
  have hRootSq : rootLarge ^ 2 = (small : ℝ) + (gap : ℝ) := by
    dsimp only [rootLarge]
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hRootPos : 0 < rootLarge := Real.sqrt_pos.mpr (by positivity)
  have hRootGtDouble : 2 < rootLarge := by nlinarith
  have hDenPos : 0 < 2 * (small : ℝ) - rootLarge := by
    have hGapLtSmall : (gap : ℝ) < (small : ℝ) := by
      have : gap < small := by nlinarith
      exact_mod_cast this
    nlinarith
  have hGapLtRoot : 2 * (gap : ℝ) < rootLarge := by
    have hRat : 4 * (gap : ℝ) ^ 2 < (small : ℝ) + (gap : ℝ) := by
      have : (4 * gap ^ 2 : ℝ) < ((small + gap : ℕ) : ℝ) := by exact_mod_cast hGapSq
      push_cast at this
      linarith
    nlinarith
  have hCoeffPos : 0 < 1 / (2 * binR) + rootLarge / 2 - 1 := by
    have hBinHalf : binR ≤ 1 / 2 := by
      have hQ := centralBinom_le_half (show 1 ≤ ind by omega)
      have hCast := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa [binR] using hCast
    have hInvGe : 1 ≤ 1 / (2 * binR) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hRatioBound :
      outerPair ≤ ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * innerPair := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hDenPos]
    linarith
  have hRatioNonneg : 0 ≤ (rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge) :=
    div_nonneg (by linarith) hDenPos.le
  have hInnerNonneg : 0 ≤ innerPair := by
    by_contra hNeg
    push Not at hNeg
    nlinarith only [hOuterNonneg, hDenPos, hGapLtRoot, hUnimFail, hNeg]
  have hReduceA :
      outerPair * (1 / (2 * binR) + rootLarge / 2 - 1) + innerPair * (rootLarge - (gap : ℝ)) / 2 ≤
        ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) +
          binR * (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * (rootLarge - 2) +
            (rootLarge - (gap : ℝ))) := by
    have hPartA :
        outerPair * (1 / (2 * binR)) ≤
          (rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge) := by
      have hQuotLe : innerPair / (2 * binR) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hInnerLe
      calc
        outerPair * (1 / (2 * binR))
            ≤ (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * innerPair) *
                (1 / (2 * binR)) := by
                have hInvPos : 0 ≤ 1 / (2 * binR) := by positivity
                nlinarith
        _ = ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) *
              (innerPair / (2 * binR)) := by ring
        _ ≤ ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * 1 :=
              mul_le_mul_of_nonneg_left hQuotLe hRatioNonneg
        _ = (rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge) := by ring
    have hPartB :
        outerPair * (rootLarge / 2 - 1) + innerPair * (rootLarge - (gap : ℝ)) / 2 ≤
          binR * (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * (rootLarge - 2) +
            (rootLarge - (gap : ℝ))) := by
      have hTermA :
          outerPair * (rootLarge / 2 - 1) ≤
            (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * innerPair) *
              (rootLarge / 2 - 1) := by nlinarith
      have hFactorNonneg :
          0 ≤ ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * (rootLarge / 2 - 1) +
                (rootLarge - (gap : ℝ)) / 2 := by
        have hSubPos : 0 ≤ rootLarge - (gap : ℝ) := by linarith
        nlinarith
      have hComb :
          outerPair * (rootLarge / 2 - 1) + innerPair * (rootLarge - (gap : ℝ)) / 2 ≤
            innerPair * (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) *
              (rootLarge / 2 - 1) + (rootLarge - (gap : ℝ)) / 2) := by linarith
      have hMulB :
          innerPair * (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) *
              (rootLarge / 2 - 1) + (rootLarge - (gap : ℝ)) / 2) ≤
            (2 * binR) * (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) *
              (rootLarge / 2 - 1) + (rootLarge - (gap : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_right hInnerLe hFactorNonneg
      linarith
    linarith
  have hNumerSimpl :
      ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * (rootLarge - 2) +
          (rootLarge - (gap : ℝ)) =
        ((2 * (small : ℝ) - (gap : ℝ) - 2) * rootLarge - 2 * (small : ℝ) * (gap : ℝ) +
            4 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge) := by
    field_simp [hDenPos.ne']
    nlinarith [hRootSq]
  have hDropNeg :
      ((2 * (small : ℝ) - (gap : ℝ) - 2) * rootLarge - 2 * (small : ℝ) * (gap : ℝ) +
          4 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge) ≤
        (2 * (small : ℝ) * rootLarge) / (2 * (small : ℝ) - rootLarge) := by
    apply div_le_div_of_nonneg_right _ hDenPos.le
    nlinarith
  have hTarget :
      ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) +
        binR * ((2 * (small : ℝ) * rootLarge) / (2 * (small : ℝ) - rootLarge)) ≤ 1 := by
    rw [← mul_div_assoc, ← add_div, div_le_one hDenPos]
    have hCore : (small : ℝ) * rootLarge * binR ≤ (small : ℝ) + (gap : ℝ) - rootLarge := by
      set rootDen : ℝ := Real.sqrt (3 * (small : ℝ) + 1)
      have hRootDenPos : 0 < rootDen := Real.sqrt_pos.mpr (by positivity)
      have hRootDenSq : rootDen ^ 2 = 3 * (small : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hBinUbSqrt : binR ≤ 1 / rootDen := by
        rw [le_div_iff₀ hRootDenPos]
        have hDenP : 0 < 3 * (small : ℝ) + 1 := by positivity
        have hMul := (le_div_iff₀ hDenP).mp hBinSqUb
        have hSq : (binR * rootDen) ^ 2 ≤ 1 := by
          calc
            (binR * rootDen) ^ 2 = binR ^ 2 * rootDen ^ 2 := by ring
            _ = binR ^ 2 * (3 * (small : ℝ) + 1) := by rw [hRootDenSq]
            _ ≤ 1 := hMul
        have hProdPos : 0 ≤ binR * rootDen := by positivity
        nlinarith only [hSq, hProdPos]
      have hGoalSqrt : (small : ℝ) + rootDen ≤ rootLarge * rootDen := by
        have hSqBound : (2 * (small : ℝ) * rootDen) ^ 2 ≤ (2 * (small : ℝ) ^ 2 + (small : ℝ)) ^ 2 := by
          have hExpand : (2 * (small : ℝ) * rootDen) ^ 2 = 4 * (small : ℝ) ^ 2 * (3 * (small : ℝ) + 1) := by
            calc
              (2 * (small : ℝ) * rootDen) ^ 2 = 4 * (small : ℝ) ^ 2 * rootDen ^ 2 := by ring
              _ = 4 * (small : ℝ) ^ 2 * (3 * (small : ℝ) + 1) := by rw [hRootDenSq]
          rw [hExpand]
          nlinarith only [hSmallR]
        have hLinBound : 2 * (small : ℝ) * rootDen ≤ 2 * (small : ℝ) ^ 2 + (small : ℝ) := by
          have hLP : 0 ≤ 2 * (small : ℝ) * rootDen := by positivity
          have hRP : 0 ≤ 2 * (small : ℝ) ^ 2 + (small : ℝ) := by positivity
          nlinarith only [hSqBound, hLP, hRP]
        have hFullSq : ((small : ℝ) + rootDen) ^ 2 ≤ (rootLarge * rootDen) ^ 2 := by
          have hLhs : ((small : ℝ) + rootDen) ^ 2 =
              (small : ℝ) ^ 2 + 2 * (small : ℝ) * rootDen + (3 * (small : ℝ) + 1) := by
            nlinarith only [hRootDenSq]
          have hRhs : (rootLarge * rootDen) ^ 2 = ((small : ℝ) + (gap : ℝ)) * (3 * (small : ℝ) + 1) := by
            calc
              (rootLarge * rootDen) ^ 2 = rootLarge ^ 2 * rootDen ^ 2 := by ring
              _ = ((small : ℝ) + (gap : ℝ)) * (3 * (small : ℝ) + 1) := by rw [hRootSq, hRootDenSq]
          rw [hLhs, hRhs]
          nlinarith only [hLinBound, hGapR, hSmallR]
        have hLP : 0 ≤ (small : ℝ) + rootDen := by positivity
        have hRP : 0 ≤ rootLarge * rootDen := by positivity
        nlinarith only [hFullSq, hLP, hRP]
      have hMulRoot : (small : ℝ) * rootLarge ≤ ((small : ℝ) + (gap : ℝ) - rootLarge) * rootDen := by
        have hTimes := mul_le_mul_of_nonneg_left hGoalSqrt hRootPos.le
        have hEqR : rootLarge * (rootLarge * rootDen) = ((small : ℝ) + (gap : ℝ)) * rootDen := by
          rw [← mul_assoc, ← sq, hRootSq]
        rw [hEqR] at hTimes
        linarith only [hTimes]
      have hDiv : (small : ℝ) * rootLarge / rootDen ≤ (small : ℝ) + (gap : ℝ) - rootLarge :=
        (div_le_iff₀ hRootDenPos).mpr hMulRoot
      have hProdNonneg : 0 ≤ (small : ℝ) * rootLarge := by positivity
      calc
        (small : ℝ) * rootLarge * binR
            ≤ (small : ℝ) * rootLarge * (1 / rootDen) :=
                mul_le_mul_of_nonneg_left hBinUbSqrt hProdNonneg
        _ = (small : ℝ) * rootLarge / rootDen := by ring
        _ ≤ (small : ℝ) + (gap : ℝ) - rootLarge := hDiv
    have hRing : binR * (2 * (small : ℝ) * rootLarge) = 2 * ((small : ℝ) * rootLarge * binR) := by
      ring
    linarith only [hCore, hRing]
  calc
    outerPair * (1 / (2 * binR) + rootLarge / 2 - 1) + innerPair * (rootLarge - (gap : ℝ)) / 2
        ≤ ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) +
            binR * (((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) * (rootLarge - 2) +
              (rootLarge - (gap : ℝ))) := hReduceA
    _ = ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) +
          binR * (((2 * (small : ℝ) - (gap : ℝ) - 2) * rootLarge - 2 * (small : ℝ) * (gap : ℝ) +
            4 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) := by rw [hNumerSimpl]
    _ ≤ ((rootLarge - 2 * (gap : ℝ)) / (2 * (small : ℝ) - rootLarge)) +
          binR * ((2 * (small : ℝ) * rootLarge) / (2 * (small : ℝ) - rootLarge)) := by
          have hScaled := mul_le_mul_of_nonneg_left hDropNeg hBinPos.le
          linarith only [hScaled]
    _ ≤ 1 := hTarget

/-- Strong Mill's-ratio lower bound on the outer sum `outerSum` in Lemma C. -/
private theorem lowerZone_outerSum_mills_bound {popSize small large : ℕ}
    (hSmallPos : 1 ≤ small) (hLt : small < large) (hSum : small + large ≤ popSize) :
    let ind : ℕ := popSize - small - large
    let thresh : ℤ := ((popSize / 2 : ℕ) : ℤ)
    let outerPair : ℚ := binomProb ind thresh + binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1)
    let outerSum : ℚ := upperTail (thresh - (small : ℤ) - (large : ℤ)) ind - upperTail thresh ind
    (1 - outerSum) * (2 * centralBinom ind) ≤ outerPair * (1 - 2 * centralBinom ind) := by
  intro ind thresh outerPair outerSum
  have hRightTail :
      (∑ pos ∈ Finset.Icc (popSize / 2 + 1) ind, binomProb ind (pos : ℤ)) *
          (2 * centralBinom ind) ≤
        binomProb ind thresh * (1 - 2 * centralBinom ind) := by
    have hAboveHalf : ind < 2 * (popSize / 2) := by omega
    have hMills := upperTailSum_mul_double_centralBinom_le hAboveHalf
    by_cases hLeInd : popSize / 2 ≤ ind
    · have hSplit :
          ∑ pos ∈ Finset.Icc (popSize / 2) ind, binomProb ind (pos : ℤ) =
            binomProb ind thresh +
            ∑ pos ∈ Finset.Icc (popSize / 2 + 1) ind, binomProb ind (pos : ℤ) := by
        have hSet : Finset.Icc (popSize / 2) ind =
            insert (popSize / 2) (Finset.Icc (popSize / 2 + 1) ind) := by
          ext idx
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hNotMem : popSize / 2 ∉ Finset.Icc (popSize / 2 + 1) ind := by
          simp only [Finset.mem_Icc]
          omega
        rw [hSet, Finset.sum_insert hNotMem]
      rw [hSplit] at hMills
      linarith
    · have hEmpty : Finset.Icc (popSize / 2 + 1) ind = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hEmpty, Finset.sum_empty, zero_mul, binomProb_vanish_of_gt (by omega), zero_mul]
  have hLeftTail :
      (∑ pos ∈ Finset.Icc (popSize - popSize / 2) ind, binomProb ind (pos : ℤ)) *
          (2 * centralBinom ind) ≤
        binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1) *
          (1 - 2 * centralBinom ind) := by
    have hAboveHalf : ind < 2 * (popSize - popSize / 2 - 1) := by omega
    have hMills := upperTailSum_mul_double_centralBinom_le hAboveHalf
    have hProbEq :
        binomProb ind ((popSize - popSize / 2 - 1 : ℕ) : ℤ) =
          binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1) := by
      rw [binomProb_symm]
      congr 1
      omega
    rw [hProbEq] at hMills
    by_cases hLeInd : popSize - popSize / 2 - 1 ≤ ind
    · have hSplit :
          ∑ pos ∈ Finset.Icc (popSize - popSize / 2 - 1) ind, binomProb ind (pos : ℤ) =
            binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1) +
            ∑ pos ∈ Finset.Icc (popSize - popSize / 2) ind, binomProb ind (pos : ℤ) := by
        have hSet : Finset.Icc (popSize - popSize / 2 - 1) ind =
            insert (popSize - popSize / 2 - 1) (Finset.Icc (popSize - popSize / 2) ind) := by
          ext idx
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hNotMem :
            popSize - popSize / 2 - 1 ∉ Finset.Icc (popSize - popSize / 2) ind := by
          simp only [Finset.mem_Icc]
          omega
        rw [hSet, Finset.sum_insert hNotMem, hProbEq]
      rw [hSplit] at hMills
      linarith
    · have hEmpty : Finset.Icc (popSize - popSize / 2) ind = ∅ :=
        Finset.Icc_eq_empty (by omega)
      rw [hEmpty, Finset.sum_empty, zero_mul]
      have hVan : binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1) = 0 :=
        binomProb_vanish_of_neg (by omega)
      rw [hVan, zero_mul]
  have hComplement :
      1 - outerSum =
        (∑ pos ∈ Finset.Icc (popSize / 2 + 1) ind, binomProb ind (pos : ℤ)) +
        (∑ pos ∈ Finset.Icc (popSize - popSize / 2) ind, binomProb ind (pos : ℤ)) := by
    have hMass := binomProb_total_mass ind
    have hOuterFilt :
        outerSum = ∑ idx ∈ Finset.range (ind + 1),
          (if thresh - (small : ℤ) - (large : ℤ) < (idx : ℤ) ∧ (idx : ℤ) ≤ thresh then
            binomProb ind (idx : ℤ) else 0) :=
      upperTail_sub_eq_sum_filter (by omega) ind
    have hDiff :
        1 - outerSum =
          (∑ idx ∈ Finset.filter (fun idx : ℕ => thresh < (idx : ℤ)) (Finset.range (ind + 1)),
            binomProb ind (idx : ℤ)) +
          (∑ idx ∈ Finset.filter
              (fun idx : ℕ => (idx : ℤ) ≤ thresh - (small : ℤ) - (large : ℤ))
              (Finset.range (ind + 1)),
            binomProb ind (idx : ℤ)) := by
      rw [← hMass, hOuterFilt, ← Finset.sum_sub_distrib]
      have hSubSum :
          ∑ idx ∈ Finset.range (ind + 1),
            (binomProb ind (idx : ℤ) -
              if thresh - (small : ℤ) - (large : ℤ) < (idx : ℤ) ∧ (idx : ℤ) ≤ thresh then
                binomProb ind (idx : ℤ) else 0) =
          ∑ idx ∈ Finset.range (ind + 1),
            ((if thresh < (idx : ℤ) then binomProb ind (idx : ℤ) else 0) +
             (if (idx : ℤ) ≤ thresh - (small : ℤ) - (large : ℤ) then
                binomProb ind (idx : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro idx _
        split_ifs <;> try omega
        all_goals ring
      rw [hSubSum, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hDiff]
    congr 1
    · apply Finset.sum_congr
      · ext idx
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      · intro _ _; rfl
    · apply Finset.sum_nbij' (fun idx => ind - idx) (fun pos => ind - pos)
      · intro idx hMem
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hMem ⊢
        omega
      · intro pos hMem
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hMem ⊢
        omega
      · intro idx hMem
        simp only [Finset.mem_filter, Finset.mem_range] at hMem
        omega
      · intro pos hMem
        simp only [Finset.mem_Icc] at hMem
        omega
      · intro idx hMem
        simp only [Finset.mem_filter, Finset.mem_range] at hMem
        rw [binomProb_symm]
        congr 1
        omega
  rw [hComplement]
  dsimp only [outerPair]
  linarith

/-- **Lower-Zone Large-Exit Barrier (Lemma C)**: for every `small < large` with
`small + large ≤ popSize` and `inLowerZone popSize small`, exiting the larger group to become an
individualist is never strictly beneficial. -/
theorem lowerZone_largeExit_barrier {popSize small large : ℕ}
    (hLt : small < large) (hSum : small + large ≤ popSize)
    (hLow : inLowerZone popSize small) :
    4 * (large : ℚ) * (indEcgRat popSize small (large - 1)) ^ 2 ≤
      (groupNumerRat popSize large small) ^ 2 := by
  by_cases hSmallEmpty : small = 0
  · subst hSmallEmpty
    exact lowerZone_largeExit_emptySmall (by omega) (by omega)
  · have hSmallPos : 1 ≤ small := by omega
    have hLowStrict : (small : ℚ) * (centralBinom (popSize - 2 * small + 1)) ^ 2 < 1 := by
      rcases hLow with hZ | hS
      · omega
      · exact hS
    set gap : ℕ := large - small
    have hGapPos : 1 ≤ gap := by omega
    have hLargeEq : large = small + gap := by omega
    set ind : ℕ := popSize - small - large
    set thresh : ℤ := ((popSize / 2 : ℕ) : ℤ)
    set outerPair : ℚ := binomProb ind thresh + binomProb ind (thresh - (small : ℤ) - (large : ℤ) + 1)
    set innerPair : ℚ := binomProb ind (thresh - (small : ℤ)) + binomProb ind (thresh - (large : ℤ) + 1)
    set outerSum : ℚ := upperTail (thresh - (small : ℤ) - (large : ℤ)) ind - upperTail thresh ind
    set innerSum : ℚ := upperTail (thresh - (large : ℤ)) ind - upperTail (thresh - (small : ℤ)) ind
    have hUnim := lowerZone_unimodality_bounds hSmallPos hLt hSum
    rcases hUnim with ⟨hDecompRaw, hOuterLeInnerRaw, hGapInnerRaw, hUnimSumRaw⟩
    have hDecomp : groupNumerRat popSize large small = outerSum + innerSum := hDecompRaw
    have hOuterLeInner : outerPair ≤ innerPair := hOuterLeInnerRaw
    have hGapInner : (gap : ℚ) * innerPair ≤ 2 * innerSum := hGapInnerRaw
    have hUnimSum : (small : ℚ) * outerPair + (gap : ℚ) * innerPair ≤ outerSum + innerSum :=
      hUnimSumRaw
    have hEcgSum : 4 * indEcgRat popSize small (large - 1) = outerPair + innerPair := by
      rw [indEcgRat_eq_avg_sum]
      have hRem : popSize - small - (large - 1) - 1 = ind := by omega
      have hSubA : thresh - ((large - 1 : ℕ) : ℤ) = thresh - (large : ℤ) + 1 := by omega
      have hSubB : thresh - (small : ℤ) - ((large - 1 : ℕ) : ℤ) =
          thresh - (small : ℤ) - (large : ℤ) + 1 := by omega
      rw [hRem, hSubA, hSubB]
      dsimp only [outerPair, innerPair]
      ring
    have hOuterNonneg : 0 ≤ outerPair :=
      add_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _)
    have hInnerNonneg : 0 ≤ innerPair :=
      add_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _)
    have hNumerNonneg : 0 ≤ groupNumerRat popSize large small := groupNumerRat_nonneg _ _ _
    have hGoalEquiv :
        4 * (large : ℚ) * (indEcgRat popSize small (large - 1)) ^ 2 ≤
          (groupNumerRat popSize large small) ^ 2 ↔
        Real.sqrt (large : ℝ) * ((outerPair : ℝ) + (innerPair : ℝ)) / 2 ≤
          (groupNumerRat popSize large small : ℝ) := by
      have hRootSq : (Real.sqrt (large : ℝ)) ^ 2 = (large : ℝ) := Real.sq_sqrt (by positivity)
      have hLhsNonneg : 0 ≤ Real.sqrt (large : ℝ) * ((outerPair : ℝ) + (innerPair : ℝ)) / 2 := by
        have hOP : (0 : ℝ) ≤ (outerPair : ℝ) := by exact_mod_cast hOuterNonneg
        have hIP : (0 : ℝ) ≤ (innerPair : ℝ) := by exact_mod_cast hInnerNonneg
        positivity
      have hRhsNonneg : (0 : ℝ) ≤ (groupNumerRat popSize large small : ℝ) := by
        exact_mod_cast hNumerNonneg
      have hEcgR : 4 * (indEcgRat popSize small (large - 1) : ℝ) =
          (outerPair : ℝ) + (innerPair : ℝ) := by exact_mod_cast hEcgSum
      have hSqId :
          (Real.sqrt (large : ℝ) * ((outerPair : ℝ) + (innerPair : ℝ)) / 2) ^ 2 =
            4 * (large : ℝ) * (indEcgRat popSize small (large - 1) : ℝ) ^ 2 := by
        calc
          (Real.sqrt (large : ℝ) * ((outerPair : ℝ) + (innerPair : ℝ)) / 2) ^ 2
              = (Real.sqrt (large : ℝ)) ^ 2 * ((outerPair : ℝ) + (innerPair : ℝ)) ^ 2 / 4 := by ring
          _ = (large : ℝ) * (4 * (indEcgRat popSize small (large - 1) : ℝ)) ^ 2 / 4 := by
                rw [hRootSq, hEcgR]
          _ = 4 * (large : ℝ) * (indEcgRat popSize small (large - 1) : ℝ) ^ 2 := by ring
      constructor
      · intro hRat
        have hReal : 4 * (large : ℝ) * (indEcgRat popSize small (large - 1) : ℝ) ^ 2 ≤
            (groupNumerRat popSize large small : ℝ) ^ 2 := by exact_mod_cast hRat
        rw [← hSqId] at hReal
        nlinarith
      · intro hReal
        have hSq : (Real.sqrt (large : ℝ) * ((outerPair : ℝ) + (innerPair : ℝ)) / 2) ^ 2 ≤
            (groupNumerRat popSize large small : ℝ) ^ 2 := by nlinarith
        rw [hSqId] at hSq
        exact_mod_cast hSq
    rw [hGoalEquiv]
    set rootLarge : ℝ := Real.sqrt (large : ℝ)
    have hUnimR :
        (small : ℝ) * (outerPair : ℝ) + (gap : ℝ) * (innerPair : ℝ) ≤
          (groupNumerRat popSize large small : ℝ) := by
      have hQ : (small : ℚ) * outerPair + (gap : ℚ) * innerPair ≤ groupNumerRat popSize large small := by
        rw [hDecomp]
        exact hUnimSum
      have hCast := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa using hCast
    by_cases hUnimWin :
        rootLarge * ((outerPair : ℝ) + (innerPair : ℝ)) / 2 ≤
          (small : ℝ) * (outerPair : ℝ) + (gap : ℝ) * (innerPair : ℝ)
    · exact le_trans hUnimWin hUnimR
    · push Not at hUnimWin
      have hOuterLeInnerR : (outerPair : ℝ) ≤ (innerPair : ℝ) := (Rat.cast_le (K := ℝ)).mpr hOuterLeInner
      have hOuterNonnegR : (0 : ℝ) ≤ (outerPair : ℝ) := by exact_mod_cast hOuterNonneg
      have hRootSq : rootLarge ^ 2 = (large : ℝ) := Real.sq_sqrt (by positivity)
      have hLargePosR : (0 : ℝ) < (large : ℝ) := by exact_mod_cast (show 0 < large by omega)
      have hRootPos : 0 < rootLarge := Real.sqrt_pos.mpr hLargePosR
      have hGapSq : 4 * gap ^ 2 < small + gap := by
        by_contra hNot
        push Not at hNot
        have hDoubleGapGe : rootLarge ≤ 2 * (gap : ℝ) := by
          have hRat : (large : ℝ) ≤ 4 * (gap : ℝ) ^ 2 := by
            have : large ≤ 4 * gap ^ 2 := by omega
            exact_mod_cast this
          nlinarith
        have hLargeGeRoot : rootLarge ≤ (large : ℝ) := by
          have hUnit : (1 : ℝ) ≤ (large : ℝ) := by exact_mod_cast (show 1 ≤ large by omega)
          nlinarith
        have hSumEqR : (small : ℝ) + (gap : ℝ) = (large : ℝ) := by exact_mod_cast hLargeEq.symm
        by_cases hDoubleSmall : rootLarge ≤ 2 * (small : ℝ)
        · nlinarith
        · push Not at hDoubleSmall
          nlinarith
      have hSmallGe : 4 ≤ small := by nlinarith
      have hIndIdx : popSize - 2 * small + 1 = ind + gap + 1 := by omega
      have hLowZone : (small : ℚ) * (centralBinom (ind + gap + 1)) ^ 2 < 1 := by
        rwa [hIndIdx] at hLowStrict
      have hIndPos : 1 ≤ ind := by
        by_contra hIndEmpty
        have hIZ : ind = 0 := by omega
        have hWallis := centralBinom_sq_lower (gap + 1)
        have hDenPos : (0 : ℚ) < 2 * ((gap + 1 : ℕ) : ℚ) + 3 := by positivity
        have hSmallPosQ : (0 : ℚ) < (small : ℚ) := by positivity
        have hLowEmpty : (small : ℚ) * (centralBinom (gap + 1)) ^ 2 < 1 := by
          simpa [hIZ] using hLowZone
        have hSmallLt : small < 2 * (gap + 1) + 3 := by
          have hMul : (small : ℚ) * (1 / (2 * ((gap + 1 : ℕ) : ℚ) + 3)) < 1 := by nlinarith
          have hDiv : (small : ℚ) / (2 * ((gap + 1 : ℕ) : ℚ) + 3) < 1 := by
            rw [mul_one_div] at hMul
            exact hMul
          rw [div_lt_one hDenPos] at hDiv
          have hCast : (small : ℚ) < ((2 * (gap + 1) + 3 : ℕ) : ℚ) := by push_cast at hDiv ⊢; linarith
          exact_mod_cast hCast
        by_cases hGapUnit : gap = 1
        · rw [hGapUnit] at hLowEmpty
          have hBinEval : centralBinom 2 = 1 / 2 := by
            rw [centralBinom, binomProb_nat (by omega)]
            norm_num [Nat.choose]
          rw [show (1 + 1 : ℕ) = 2 by omega, hBinEval] at hLowEmpty
          have hSmallMin : (4 : ℚ) ≤ (small : ℚ) := by exact_mod_cast hSmallGe
          nlinarith
        · have hGapGe : 2 ≤ gap := by omega
          nlinarith
      have hInnerUbQ : innerPair ≤ 2 * centralBinom ind := by
        dsimp only [innerPair]
        have hA := binomProb_le_centralBinom ind (thresh - (small : ℤ))
        have hB := binomProb_le_centralBinom ind (thresh - (large : ℤ) + 1)
        linarith
      have hInnerUbR : (innerPair : ℝ) ≤ 2 * (centralBinom ind : ℝ) := by
        have hCast := (Rat.cast_le (K := ℝ)).mpr hInnerUbQ
        rw [Rat.cast_mul, Rat.cast_ofNat] at hCast
        exact hCast
      have hGapInnerR : (gap : ℝ) * (innerPair : ℝ) / 2 ≤ (innerSum : ℝ) := by
        have hQ : (gap : ℚ) * innerPair / 2 ≤ innerSum := by linarith only [hGapInner]
        have hCast := (Rat.cast_le (K := ℝ)).mpr hQ
        rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] at hCast
        exact hCast
      have hDecompR : (groupNumerRat popSize large small : ℝ) = (outerSum : ℝ) + (innerSum : ℝ) := by
        rw [hDecomp]
        exact Rat.cast_add outerSum innerSum
      rw [hDecompR]
      by_cases hSmallTail : ind + 1 < popSize - popSize / 2
      · have hOuterPairNil : outerPair = 0 := by
          dsimp only [outerPair]
          rw [binomProb_vanish_of_gt (by omega), binomProb_vanish_of_neg (by omega)]
          ring
        have hOuterSumUnit : outerSum = 1 := by
          dsimp only [outerSum]
          rw [upperTail_sub_eq_sum_filter (by omega)]
          have hAll :
              ∑ idx ∈ Finset.range (ind + 1),
                  (if thresh - (small : ℤ) - (large : ℤ) < (idx : ℤ) ∧ (idx : ℤ) ≤ thresh then
                    binomProb ind (idx : ℤ) else 0) =
                ∑ idx ∈ Finset.range (ind + 1), binomProb ind (idx : ℤ) := by
            apply Finset.sum_congr rfl
            intro idx hMem
            have hLtIdx := Finset.mem_range.mp hMem
            rw [ite_eq_left (by omega)]
          rw [hAll, binomProb_total_mass]
        have hSmallTailBound := regime_smallTail_bound hIndPos hGapPos hGapSq hLowZone
        have hRootEq : Real.sqrt ((small + gap : ℕ) : ℝ) = rootLarge := by
          dsimp only [rootLarge]
          rw [hLargeEq]
        rw [hRootEq] at hSmallTailBound
        rw [hOuterPairNil, hOuterSumUnit, Rat.cast_zero, Rat.cast_one]
        have hDiffNonneg : 0 ≤ rootLarge - (gap : ℝ) := by
          have hGapSqR : 4 * (gap : ℝ) ^ 2 < (large : ℝ) := by
            exact_mod_cast (show 4 * gap ^ 2 < large by omega)
          have hGapNonneg : (0 : ℝ) ≤ (gap : ℝ) := by positivity
          nlinarith only [hGapSqR, hRootSq, hRootPos, hGapNonneg]
        have hGapBound :
            (rootLarge - (gap : ℝ)) * (innerPair : ℝ) / 2 ≤
              (rootLarge - (gap : ℝ)) * (centralBinom ind : ℝ) := by
          nlinarith only [hDiffNonneg, hInnerUbR]
        linarith only [hSmallTailBound, hGapBound, hGapInnerR]
      · have hIndGe : 2 * small - 1 ≤ ind := by omega
        have hSumTail :
            (1 - outerSum) * (2 * centralBinom ind) ≤
              outerPair * (1 - 2 * centralBinom ind) :=
          lowerZone_outerSum_mills_bound hSmallPos hLt hSum
        have hOuterLower :
            1 - (outerPair : ℝ) * (1 / (2 * (centralBinom ind : ℝ)) - 1) ≤ (outerSum : ℝ) := by
          have hSumTailR :
              (1 - (outerSum : ℝ)) * (2 * (centralBinom ind : ℝ)) ≤
                (outerPair : ℝ) * (1 - 2 * (centralBinom ind : ℝ)) := by
            have hCast := (Rat.cast_le (K := ℝ)).mpr hSumTail
            simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] at hCast
            exact hCast
          have hBinPosR : (0 : ℝ) < 2 * (centralBinom ind : ℝ) := by
            have hBP : (0 : ℝ) < (centralBinom ind : ℝ) := Rat.cast_pos.mpr (centralBinom_pos ind)
            linarith only [hBP]
          have hDiv : 1 - (outerSum : ℝ) ≤
              (outerPair : ℝ) * (1 - 2 * (centralBinom ind : ℝ)) / (2 * (centralBinom ind : ℝ)) :=
            (le_div_iff₀ hBinPosR).mpr hSumTailR
          have hEqFrac :
              (outerPair : ℝ) * (1 - 2 * (centralBinom ind : ℝ)) / (2 * (centralBinom ind : ℝ)) =
                (outerPair : ℝ) * (1 / (2 * (centralBinom ind : ℝ)) - 1) := by
            have hBinNe : (centralBinom ind : ℝ) ≠ 0 := (Rat.cast_pos.mpr (centralBinom_pos ind)).ne'
            field_simp [hBinNe]
          linarith only [hDiv, hEqFrac]
        have hRootEq : Real.sqrt ((small + gap : ℕ) : ℝ) = rootLarge := by
          dsimp only [rootLarge]
          rw [hLargeEq]
        have hUnimFailArg :
            (2 * (small : ℝ) - Real.sqrt ((small + gap : ℕ) : ℝ)) * (outerPair : ℝ) <
              (Real.sqrt ((small + gap : ℕ) : ℝ) - 2 * (gap : ℝ)) * (innerPair : ℝ) := by
          rw [hRootEq]
          linarith only [hUnimWin]
        have hLargeTail :=
          regime_largeTail_bound hGapPos hSmallGe hIndGe hOuterNonnegR hInnerUbR hUnimFailArg hGapSq
        rw [hRootEq] at hLargeTail
        linarith only [hOuterLower, hGapInnerR, hLargeTail]

end TruthMines.Results.StochasticVotingAcyclicity
