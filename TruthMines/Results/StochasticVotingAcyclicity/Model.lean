module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.StochasticVotingAcyclicity.Statement

/-!
# Stochastic Voting Society Model under Simple Majority

Exact rational and real formalization of the `I|G1|G2` utilitarian voting model in a neutral
Gaussian environment (`μ = 0`, `σ > 0`) under simple majority (`thresh = popSize / 2`), following
Theorem `th:GaussRes` (Equations `e:egoN`, `e:vsN`, `e:dgr1N`) and Conjecture
`conj:strict-majority-acyclic` of Pavel Chebotarev and Anastasia Ivanova, *Cooperation,
Competition, and Social Dynamics in Voting on Stochastic Reforms* (`arXiv:2612.00058`).

All expected capital gains (ECGs) are scaled by the strictly positive constant `√(2π) / σ`, which
preserves every strict ECG comparison. We prove exact equivalence between strict real-valued ECG
comparisons (involving `Real.sqrt`) and exact squared rational inequalities.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.StochasticVotingAcyclicity

open Finset

/-! ## Binomial probabilities and upper tails over `ℚ` -/

theorem binomProb_nonneg (trials : ℕ) (idx : ℤ) : 0 ≤ binomProb trials idx := by
  unfold binomProb
  split_ifs
  · positivity
  · exact le_rfl

theorem upperTail_anti_cut {cutLo cutHi : ℤ} (hCut : cutLo ≤ cutHi) (trials : ℕ) :
    upperTail cutHi trials ≤ upperTail cutLo trials := by
  unfold upperTail
  apply Finset.sum_le_sum
  intro idx _
  split_ifs with hHi hLo
  · exact le_rfl
  · omega
  · exact binomProb_nonneg trials (idx : ℤ)
  · exact le_rfl

/-! ## Society macrostates and expected capital gains -/

namespace SocietyState

/-- Number of individualists in the society. -/
def indSize {popSize : ℕ} (st : SocietyState popSize) : ℕ :=
  popSize - st.leftSize - st.rightSize

/-- Size of the smaller utilitarian group. -/
def smallSize {popSize : ℕ} (st : SocietyState popSize) : ℕ :=
  min st.leftSize st.rightSize

/-- Size of the larger utilitarian group. -/
def largeSize {popSize : ℕ} (st : SocietyState popSize) : ℕ :=
  max st.leftSize st.rightSize

theorem smallSize_le_largeSize {popSize : ℕ} (st : SocietyState popSize) :
    st.smallSize ≤ st.largeSize :=
  min_le_max

theorem smallSize_add_largeSize {popSize : ℕ} (st : SocietyState popSize) :
    st.smallSize + st.largeSize = st.leftSize + st.rightSize :=
  min_add_max st.leftSize st.rightSize

theorem smallSize_add_largeSize_le {popSize : ℕ} (st : SocietyState popSize) :
    st.smallSize + st.largeSize ≤ popSize := by
  rw [st.smallSize_add_largeSize]
  exact st.sum_le

end SocietyState

/-- Simplified symmetric form of `indEcgRat` eliminating `halfWeight` case splits. -/
theorem indEcgRat_eq_avg_sum (popSize leftSize rightSize : ℕ) :
    indEcgRat popSize leftSize rightSize =
      (binomProb (popSize - leftSize - rightSize - 1) ((popSize / 2 : ℕ) : ℤ) +
       binomProb (popSize - leftSize - rightSize - 1)
         (((popSize / 2 : ℕ) : ℤ) - (leftSize : ℤ)) +
       binomProb (popSize - leftSize - rightSize - 1)
         (((popSize / 2 : ℕ) : ℤ) - (rightSize : ℤ)) +
       binomProb (popSize - leftSize - rightSize - 1)
         (((popSize / 2 : ℕ) : ℤ) - (leftSize : ℤ) - (rightSize : ℤ))) / 4 := by
  unfold indEcgRat halfWeight
  by_cases hLeft : leftSize = 0 <;> by_cases hRight : rightSize = 0 <;> simp [hLeft, hRight] <;> ring

/-- Simplified symmetric form of `groupNumerRat` eliminating `halfWeight` case splits. -/
theorem groupNumerRat_eq_sum (popSize grp other : ℕ) :
    groupNumerRat popSize grp other =
      (upperTail (((popSize / 2 : ℕ) : ℤ) - (grp : ℤ)) (popSize - grp - other) -
       upperTail ((popSize / 2 : ℕ) : ℤ) (popSize - grp - other)) +
      (upperTail (((popSize / 2 : ℕ) : ℤ) - (grp : ℤ) - (other : ℤ)) (popSize - grp - other) -
       upperTail (((popSize / 2 : ℕ) : ℤ) - (other : ℤ)) (popSize - grp - other)) := by
  unfold groupNumerRat halfWeight
  by_cases hOther : other = 0 <;> simp [hOther] <;> ring

theorem indEcgRat_comm (popSize leftSize rightSize : ℕ) :
    indEcgRat popSize leftSize rightSize = indEcgRat popSize rightSize leftSize := by
  rw [indEcgRat_eq_avg_sum, indEcgRat_eq_avg_sum]
  have hRem : popSize - leftSize - rightSize - 1 = popSize - rightSize - leftSize - 1 := by omega
  have hSub :
      ((popSize / 2 : ℕ) : ℤ) - (leftSize : ℤ) - (rightSize : ℤ) =
      ((popSize / 2 : ℕ) : ℤ) - (rightSize : ℤ) - (leftSize : ℤ) := by omega
  rw [hRem, hSub]
  ring

theorem indEcgRat_nonneg (popSize leftSize rightSize : ℕ) :
    0 ≤ indEcgRat popSize leftSize rightSize := by
  rw [indEcgRat_eq_avg_sum]
  have hA := binomProb_nonneg (popSize - leftSize - rightSize - 1) ((popSize / 2 : ℕ) : ℤ)
  have hB := binomProb_nonneg (popSize - leftSize - rightSize - 1)
    (((popSize / 2 : ℕ) : ℤ) - (leftSize : ℤ))
  have hC := binomProb_nonneg (popSize - leftSize - rightSize - 1)
    (((popSize / 2 : ℕ) : ℤ) - (rightSize : ℤ))
  have hD := binomProb_nonneg (popSize - leftSize - rightSize - 1)
    (((popSize / 2 : ℕ) : ℤ) - (leftSize : ℤ) - (rightSize : ℤ))
  linarith

theorem groupNumerRat_nonneg (popSize grp other : ℕ) :
    0 ≤ groupNumerRat popSize grp other := by
  rw [groupNumerRat_eq_sum]
  have hLeft :
      upperTail ((popSize / 2 : ℕ) : ℤ) (popSize - grp - other) ≤
      upperTail (((popSize / 2 : ℕ) : ℤ) - (grp : ℤ)) (popSize - grp - other) :=
    upperTail_anti_cut (by omega) _
  have hRight :
      upperTail (((popSize / 2 : ℕ) : ℤ) - (other : ℤ)) (popSize - grp - other) ≤
      upperTail (((popSize / 2 : ℕ) : ℤ) - (grp : ℤ) - (other : ℤ)) (popSize - grp - other) :=
    upperTail_anti_cut (by omega) _
  linarith

/-! ## Real-valued ECGs and exact rational comparison equivalence -/

theorem real_div_double_sqrt_lt_iff {lhs rhs : ℚ} {denom : ℕ}
    (hLhs : 0 ≤ lhs) (hRhs : 0 ≤ rhs) (hDen : 0 < denom) :
    (lhs : ℝ) < (rhs : ℝ) / (2 * Real.sqrt (denom : ℝ)) ↔
      4 * (denom : ℚ) * lhs ^ 2 < rhs ^ 2 := by
  have hDenPos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hDen
  have hSqrtPos : (0 : ℝ) < Real.sqrt (denom : ℝ) := Real.sqrt_pos.mpr hDenPos
  have hDenSqrtPos : (0 : ℝ) < 2 * Real.sqrt (denom : ℝ) := by positivity
  have hLhsR : (0 : ℝ) ≤ (lhs : ℝ) := Rat.cast_nonneg.mpr hLhs
  have hRhsR : (0 : ℝ) ≤ (rhs : ℝ) := Rat.cast_nonneg.mpr hRhs
  rw [lt_div_iff₀ hDenSqrtPos]
  have hProdNonneg : (0 : ℝ) ≤ (lhs : ℝ) * (2 * Real.sqrt (denom : ℝ)) := by positivity
  constructor
  · intro hLt
    have hSq : ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2 < (rhs : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hLt hProdNonneg (by norm_num)
    have hSimpl :
        ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2 = 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 := by
      have hSqSqrt : (Real.sqrt (denom : ℝ)) ^ 2 = (denom : ℝ) := Real.sq_sqrt hDenPos.le
      calc
        ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2
            = 4 * (Real.sqrt (denom : ℝ)) ^ 2 * (lhs : ℝ) ^ 2 := by ring
        _ = 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 := by rw [hSqSqrt]
    rw [hSimpl] at hSq
    exact_mod_cast hSq
  · intro hRat
    have hSq : ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2 < (rhs : ℝ) ^ 2 := by
      have hSqR : 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 < (rhs : ℝ) ^ 2 := by exact_mod_cast hRat
      have hSqSqrt : (Real.sqrt (denom : ℝ)) ^ 2 = (denom : ℝ) := Real.sq_sqrt hDenPos.le
      calc
        ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2
            = 4 * (Real.sqrt (denom : ℝ)) ^ 2 * (lhs : ℝ) ^ 2 := by ring
        _ = 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 := by rw [hSqSqrt]
        _ < (rhs : ℝ) ^ 2 := hSqR
    nlinarith [hProdNonneg, hRhsR, hSq]

theorem real_div_double_sqrt_gt_iff {lhs rhs : ℚ} {denom : ℕ}
    (hLhs : 0 ≤ lhs) (hRhs : 0 ≤ rhs) (hDen : 0 < denom) :
    (rhs : ℝ) / (2 * Real.sqrt (denom : ℝ)) < (lhs : ℝ) ↔
      rhs ^ 2 < 4 * (denom : ℚ) * lhs ^ 2 := by
  have hDenPos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hDen
  have hSqrtPos : (0 : ℝ) < Real.sqrt (denom : ℝ) := Real.sqrt_pos.mpr hDenPos
  have hDenSqrtPos : (0 : ℝ) < 2 * Real.sqrt (denom : ℝ) := by positivity
  have hLhsR : (0 : ℝ) ≤ (lhs : ℝ) := Rat.cast_nonneg.mpr hLhs
  have hRhsR : (0 : ℝ) ≤ (rhs : ℝ) := Rat.cast_nonneg.mpr hRhs
  rw [div_lt_iff₀ hDenSqrtPos]
  have hProdNonneg : (0 : ℝ) ≤ (lhs : ℝ) * (2 * Real.sqrt (denom : ℝ)) := by positivity
  constructor
  · intro hLt
    have hSq : (rhs : ℝ) ^ 2 < ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ hLt hRhsR (by norm_num)
    have hSimpl :
        ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2 = 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 := by
      have hSqSqrt : (Real.sqrt (denom : ℝ)) ^ 2 = (denom : ℝ) := Real.sq_sqrt hDenPos.le
      calc
        ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2
            = 4 * (Real.sqrt (denom : ℝ)) ^ 2 * (lhs : ℝ) ^ 2 := by ring
        _ = 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 := by rw [hSqSqrt]
    rw [hSimpl] at hSq
    exact_mod_cast hSq
  · intro hRat
    have hSq : (rhs : ℝ) ^ 2 < ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2 := by
      have hSqR : (rhs : ℝ) ^ 2 < 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 := by exact_mod_cast hRat
      have hSqSqrt : (Real.sqrt (denom : ℝ)) ^ 2 = (denom : ℝ) := Real.sq_sqrt hDenPos.le
      calc
        (rhs : ℝ) ^ 2 < 4 * (denom : ℝ) * (lhs : ℝ) ^ 2 := hSqR
        _ = 4 * (Real.sqrt (denom : ℝ)) ^ 2 * (lhs : ℝ) ^ 2 := by rw [hSqSqrt]
        _ = ((lhs : ℝ) * (2 * Real.sqrt (denom : ℝ))) ^ 2 := by ring
    nlinarith [hProdNonneg, hRhsR, hSq]

theorem real_group_lt_group_iff {srcNum dstNum : ℚ} {srcSize dstSize : ℕ}
    (hSrcNum : 0 ≤ srcNum) (hDstNum : 0 ≤ dstNum)
    (hSrcPos : 0 < srcSize) (hDstPos : 0 < dstSize) :
    (srcNum : ℝ) / (2 * Real.sqrt (srcSize : ℝ)) <
      (dstNum : ℝ) / (2 * Real.sqrt (dstSize : ℝ)) ↔
      (dstSize : ℚ) * srcNum ^ 2 < (srcSize : ℚ) * dstNum ^ 2 := by
  have hSrcR : (0 : ℝ) < (srcSize : ℝ) := Nat.cast_pos.mpr hSrcPos
  have hDstR : (0 : ℝ) < (dstSize : ℝ) := Nat.cast_pos.mpr hDstPos
  have hSqrtSrc : (0 : ℝ) < Real.sqrt (srcSize : ℝ) := Real.sqrt_pos.mpr hSrcR
  have hSqrtDst : (0 : ℝ) < Real.sqrt (dstSize : ℝ) := Real.sqrt_pos.mpr hDstR
  have hDenSrc : (0 : ℝ) < 2 * Real.sqrt (srcSize : ℝ) := by positivity
  have hDenDst : (0 : ℝ) < 2 * Real.sqrt (dstSize : ℝ) := by positivity
  rw [div_lt_div_iff₀ hDenSrc hDenDst]
  have hSrcNumR : (0 : ℝ) ≤ (srcNum : ℝ) := Rat.cast_nonneg.mpr hSrcNum
  have hDstNumR : (0 : ℝ) ≤ (dstNum : ℝ) := Rat.cast_nonneg.mpr hDstNum
  have hLhsNonneg : (0 : ℝ) ≤ (srcNum : ℝ) * (2 * Real.sqrt (dstSize : ℝ)) := by positivity
  have hRhsNonneg : (0 : ℝ) ≤ (dstNum : ℝ) * (2 * Real.sqrt (srcSize : ℝ)) := by positivity
  have hSqLhs :
      ((srcNum : ℝ) * (2 * Real.sqrt (dstSize : ℝ))) ^ 2 =
      4 * ((dstSize : ℝ) * (srcNum : ℝ) ^ 2) := by
    have hSq : (Real.sqrt (dstSize : ℝ)) ^ 2 = (dstSize : ℝ) := Real.sq_sqrt hDstR.le
    calc
      ((srcNum : ℝ) * (2 * Real.sqrt (dstSize : ℝ))) ^ 2
          = 4 * ((Real.sqrt (dstSize : ℝ)) ^ 2 * (srcNum : ℝ) ^ 2) := by ring
      _ = 4 * ((dstSize : ℝ) * (srcNum : ℝ) ^ 2) := by rw [hSq]
  have hSqRhs :
      ((dstNum : ℝ) * (2 * Real.sqrt (srcSize : ℝ))) ^ 2 =
      4 * ((srcSize : ℝ) * (dstNum : ℝ) ^ 2) := by
    have hSq : (Real.sqrt (srcSize : ℝ)) ^ 2 = (srcSize : ℝ) := Real.sq_sqrt hSrcR.le
    calc
      ((dstNum : ℝ) * (2 * Real.sqrt (srcSize : ℝ))) ^ 2
          = 4 * ((Real.sqrt (srcSize : ℝ)) ^ 2 * (dstNum : ℝ) ^ 2) := by ring
      _ = 4 * ((srcSize : ℝ) * (dstNum : ℝ) ^ 2) := by rw [hSq]
  constructor
  · intro hLt
    have hSq :
        ((srcNum : ℝ) * (2 * Real.sqrt (dstSize : ℝ))) ^ 2 <
        ((dstNum : ℝ) * (2 * Real.sqrt (srcSize : ℝ))) ^ 2 :=
      pow_lt_pow_left₀ hLt hLhsNonneg (by norm_num)
    rw [hSqLhs, hSqRhs] at hSq
    have hCancel : (dstSize : ℝ) * (srcNum : ℝ) ^ 2 < (srcSize : ℝ) * (dstNum : ℝ) ^ 2 := by
      linarith
    exact_mod_cast hCancel
  · intro hRat
    have hReal : (dstSize : ℝ) * (srcNum : ℝ) ^ 2 < (srcSize : ℝ) * (dstNum : ℝ) ^ 2 := by
      exact_mod_cast hRat
    have hSq :
        ((srcNum : ℝ) * (2 * Real.sqrt (dstSize : ℝ))) ^ 2 <
        ((dstNum : ℝ) * (2 * Real.sqrt (srcSize : ℝ))) ^ 2 := by
      rw [hSqLhs, hSqRhs]
      linarith
    nlinarith [hLhsNonneg, hRhsNonneg, hSq]

theorem indEcg_lt_leftGroupEcg_iff {popSize : ℕ}
    (src dst : SocietyState popSize) (hPos : 0 < dst.leftSize) :
    indEcg popSize src < leftGroupEcg popSize dst ↔
      4 * (dst.leftSize : ℚ) * (indEcgRat popSize src.leftSize src.rightSize) ^ 2 <
        (groupNumerRat popSize dst.leftSize dst.rightSize) ^ 2 :=
  real_div_double_sqrt_lt_iff
    (indEcgRat_nonneg popSize src.leftSize src.rightSize)
    (groupNumerRat_nonneg popSize dst.leftSize dst.rightSize)
    hPos

theorem indEcg_lt_rightGroupEcg_iff {popSize : ℕ}
    (src dst : SocietyState popSize) (hPos : 0 < dst.rightSize) :
    indEcg popSize src < rightGroupEcg popSize dst ↔
      4 * (dst.rightSize : ℚ) * (indEcgRat popSize src.leftSize src.rightSize) ^ 2 <
        (groupNumerRat popSize dst.rightSize dst.leftSize) ^ 2 :=
  real_div_double_sqrt_lt_iff
    (indEcgRat_nonneg popSize src.leftSize src.rightSize)
    (groupNumerRat_nonneg popSize dst.rightSize dst.leftSize)
    hPos

theorem leftGroupEcg_lt_indEcg_iff {popSize : ℕ}
    (src dst : SocietyState popSize) (hPos : 0 < src.leftSize) :
    leftGroupEcg popSize src < indEcg popSize dst ↔
      (groupNumerRat popSize src.leftSize src.rightSize) ^ 2 <
        4 * (src.leftSize : ℚ) * (indEcgRat popSize dst.leftSize dst.rightSize) ^ 2 :=
  real_div_double_sqrt_gt_iff
    (indEcgRat_nonneg popSize dst.leftSize dst.rightSize)
    (groupNumerRat_nonneg popSize src.leftSize src.rightSize)
    hPos

theorem rightGroupEcg_lt_indEcg_iff {popSize : ℕ}
    (src dst : SocietyState popSize) (hPos : 0 < src.rightSize) :
    rightGroupEcg popSize src < indEcg popSize dst ↔
      (groupNumerRat popSize src.rightSize src.leftSize) ^ 2 <
        4 * (src.rightSize : ℚ) * (indEcgRat popSize dst.leftSize dst.rightSize) ^ 2 :=
  real_div_double_sqrt_gt_iff
    (indEcgRat_nonneg popSize dst.leftSize dst.rightSize)
    (groupNumerRat_nonneg popSize src.rightSize src.leftSize)
    hPos

theorem leftGroupEcg_lt_rightGroupEcg_iff {popSize : ℕ}
    (src dst : SocietyState popSize) (hSrc : 0 < src.leftSize) (hDst : 0 < dst.rightSize) :
    leftGroupEcg popSize src < rightGroupEcg popSize dst ↔
      (dst.rightSize : ℚ) * (groupNumerRat popSize src.leftSize src.rightSize) ^ 2 <
        (src.leftSize : ℚ) * (groupNumerRat popSize dst.rightSize dst.leftSize) ^ 2 :=
  real_group_lt_group_iff
    (groupNumerRat_nonneg popSize src.leftSize src.rightSize)
    (groupNumerRat_nonneg popSize dst.rightSize dst.leftSize)
    hSrc hDst

theorem rightGroupEcg_lt_leftGroupEcg_iff {popSize : ℕ}
    (src dst : SocietyState popSize) (hSrc : 0 < src.rightSize) (hDst : 0 < dst.leftSize) :
    rightGroupEcg popSize src < leftGroupEcg popSize dst ↔
      (dst.leftSize : ℚ) * (groupNumerRat popSize src.rightSize src.leftSize) ^ 2 <
        (src.rightSize : ℚ) * (groupNumerRat popSize dst.leftSize dst.rightSize) ^ 2 :=
  real_group_lt_group_iff
    (groupNumerRat_nonneg popSize src.rightSize src.leftSize)
    (groupNumerRat_nonneg popSize dst.leftSize dst.rightSize)
    hSrc hDst

/-- Scaling all ECGs by any positive factor `scale` (in particular `σ / √(2π)` for any `σ > 0`)
preserves strict inequalities identically. -/
theorem mul_lt_mul_of_scale_pos {scale lhs rhs : ℝ} (hScale : 0 < scale) :
    scale * lhs < scale * rhs ↔ lhs < rhs :=
  mul_lt_mul_iff_right₀ hScale

end TruthMines.Results.StochasticVotingAcyclicity
