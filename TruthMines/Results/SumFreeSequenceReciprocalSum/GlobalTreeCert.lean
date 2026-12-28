module

public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalAllTemplates
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalBranchHeaders
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalSliceSoundness
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice1
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice2
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice3
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice4
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice5
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice6
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice7
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice8
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice9
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice10
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice11
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice12
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice13
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice14
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice15
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice16
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice17
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice18
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice19
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice20
public import TruthMines.Results.SumFreeSequenceReciprocalSum.GlobalTreeSlice21

/-!
# Compositional Pure-Kernel Global Prefix Tree Certificate (`target = 2680000000`)
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

namespace TruthMines.SumFreeSequenceReciprocalSum

private theorem stepGap_3_3_4 :
    SliceSound 2680000000 2 15 1500000000 3 4 :=
  sliceSound_of_verifyGapRange (by decide)

private theorem stepSlice_1 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 255 1750000000 5 11 :=
  let ⟨_, h⟩ := globalSlice1_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_2 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 255 1750000000 11 14 :=
  let ⟨_, h⟩ := globalSlice2_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_3 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 255 1750000000 14 18 :=
  let ⟨_, h⟩ := globalSlice3_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_4 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 255 1750000000 18 23 :=
  let ⟨_, h⟩ := globalSlice4_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h


private theorem branchChildren_4_sound (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 255 1750000000 5 23 :=
  (sliceSound_merge (sliceSound_merge (sliceSound_merge (stepSlice_1 hbt) (stepSlice_2 hbt)) (stepSlice_3 hbt)) (stepSlice_4 hbt))

private theorem stepBranch_3_4 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 4 5 :=
  let ⟨_, hh⟩ := branchHead_4_verified
  sliceSound_of_splitBranch hbt (by norm_num) (by norm_num) (by decide) (by unfold recipUpper certScale; norm_num) (by norm_num) hh (branchChildren_4_sound hbt)

private theorem stepSlice_5 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 6 14 :=
  let ⟨_, h⟩ := globalSlice5_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_6 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 14 16 :=
  let ⟨_, h⟩ := globalSlice6_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_7 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 16 18 :=
  let ⟨_, h⟩ := globalSlice7_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_8 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 18 21 :=
  let ⟨_, h⟩ := globalSlice8_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_9 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 21 25 :=
  let ⟨_, h⟩ := globalSlice9_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_10 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 25 31 :=
  let ⟨_, h⟩ := globalSlice10_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_11 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 31 65 :=
  let ⟨_, h⟩ := globalSlice11_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_12 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 65 84 :=
  let ⟨_, h⟩ := globalSlice12_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h


private theorem branchChildren_5_sound (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 495 1700000000 6 84 :=
  (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge (stepSlice_5 hbt) (stepSlice_6 hbt)) (stepSlice_7 hbt)) (stepSlice_8 hbt)) (stepSlice_9 hbt)) (stepSlice_10 hbt)) (stepSlice_11 hbt)) (stepSlice_12 hbt))

private theorem stepBranch_3_5 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 5 6 :=
  let ⟨_, hh⟩ := branchHead_5_verified
  sliceSound_of_splitBranch hbt (by norm_num) (by norm_num) (by decide) (by unfold recipUpper certScale; norm_num) (by norm_num) hh (branchChildren_5_sound hbt)

private theorem stepSlice_13 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 975 1666666667 7 19 :=
  let ⟨_, h⟩ := globalSlice13_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_14 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 975 1666666667 19 56 :=
  let ⟨_, h⟩ := globalSlice14_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h


private theorem branchChildren_6_sound (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 975 1666666667 7 56 :=
  (sliceSound_merge (stepSlice_13 hbt) (stepSlice_14 hbt))

private theorem stepBranch_3_6 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 6 7 :=
  let ⟨_, hh⟩ := branchHead_6_verified
  sliceSound_of_splitBranch hbt (by norm_num) (by norm_num) (by decide) (by unfold recipUpper certScale; norm_num) (by norm_num) hh (branchChildren_6_sound hbt)

private theorem stepSlice_15 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 1935 1642857143 8 21 :=
  let ⟨_, h⟩ := globalSlice15_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_16 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 1935 1642857143 21 50 :=
  let ⟨_, h⟩ := globalSlice16_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h


private theorem branchChildren_7_sound (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 3 1935 1642857143 8 50 :=
  (sliceSound_merge (stepSlice_15 hbt) (stepSlice_16 hbt))

private theorem stepBranch_3_7 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 7 8 :=
  let ⟨_, hh⟩ := branchHead_7_verified
  sliceSound_of_splitBranch hbt (by norm_num) (by norm_num) (by decide) (by unfold recipUpper certScale; norm_num) (by norm_num) hh (branchChildren_7_sound hbt)

private theorem stepSlice_17 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 8 9 :=
  let ⟨_, h⟩ := globalSlice17_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_18 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 9 12 :=
  let ⟨_, h⟩ := globalSlice18_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h

private theorem stepSlice_19 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 12 29 :=
  let ⟨_, h⟩ := globalSlice19_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h


private theorem branchChildren_3_sound (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 2 15 1500000000 3 29 :=
  (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge (sliceSound_merge stepGap_3_3_4 (stepBranch_3_4 hbt)) (stepBranch_3_5 hbt)) (stepBranch_3_6 hbt)) (stepBranch_3_7 hbt)) (stepSlice_17 hbt)) (stepSlice_18 hbt)) (stepSlice_19 hbt))

private theorem stepBranch_2_2 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 1 3 1000000000 2 3 :=
  let ⟨_, hh⟩ := branchHead_3_verified
  sliceSound_of_splitBranch hbt (by norm_num) (by norm_num) (by decide) (by unfold recipUpper certScale; norm_num) (by norm_num) hh (branchChildren_3_sound hbt)

private theorem stepSlice_20 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 1 3 1000000000 3 17 :=
  let ⟨_, h⟩ := globalSlice20_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h


private theorem branchChildren_2_sound (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 1 3 1000000000 2 17 :=
  (sliceSound_merge (stepBranch_2_2 hbt) (stepSlice_20 hbt))

private theorem stepBranch_1_1 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 0 1 0 1 2 :=
  let ⟨_, hh⟩ := branchHead_2_verified
  sliceSound_of_splitBranch hbt (by norm_num) (by norm_num) (by decide) (by unfold recipUpper certScale; norm_num) (by norm_num) hh (branchChildren_2_sound hbt)

private theorem stepSlice_21 (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 0 1 0 2 3 :=
  let ⟨_, h⟩ := globalSlice21_verified
  sliceSound_of_verifyPrefixSlice hbt (by decide) h


private theorem branchChildren_1_sound (hbt : IsVerifiedBTree globalTmplBTree) :
    SliceSound 2680000000 0 1 0 1 3 :=
  (sliceSound_merge (stepBranch_1_1 hbt) (stepSlice_21 hbt))

/-- **Global Certified Finite Upper Bound**:
Every finite positive sum-free set `F : Finset ℕ` satisfies
`finsetReciprocalSum F < 2680000000 / certScale = 67 / 25 = 2.68`. -/
theorem finsetReciprocalSum_lt_global_target
    {F : Finset ℕ} (hF : IsPositiveSumFreeFinset F) :
    finsetReciprocalSum F < (2680000000 : ℝ) / (certScale : ℝ) := by
  have hbt : IsVerifiedBTree globalTmplBTree :=
    isVerifiedBTree_build globalAllTmplSpecs_verified
  obtain ⟨_, hhead⟩ := branchHead_1_verified
  exact finsetReciprocalSum_lt_of_rootSplit hbt hhead (branchChildren_1_sound hbt) hF hF.1

end TruthMines.SumFreeSequenceReciprocalSum
