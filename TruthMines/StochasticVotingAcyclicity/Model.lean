import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

set_option autoImplicit false

namespace TruthMines.StochasticVotingAcyclicity

open Finset

/-! ## Binomial probabilities and upper tails over `ℚ` -/

/-- Exact probability `P(Bin(trials, 1/2) = idx)` over `ℚ`, vanishing outside `[0, trials]`. -/
def binomProb (trials : ℕ) (idx : ℤ) : ℚ :=
  if 0 ≤ idx ∧ idx ≤ (trials : ℤ) then
    (Nat.choose trials idx.toNat : ℚ) / (2 : ℚ) ^ trials
  else
    0

/-- Central binomial probability `P(Bin(trials, 1/2) = ⌊trials / 2⌋)`. -/
def centralBinom (trials : ℕ) : ℚ :=
  binomProb trials ((trials / 2 : ℕ) : ℤ)

/-- Strict upper tail probability `P(Bin(trials, 1/2) > cut)` over `ℚ`. -/
def upperTail (cut : ℤ) (trials : ℕ) : ℚ :=
  ∑ idx ∈ Finset.range (trials + 1), if cut < (idx : ℤ) then binomProb trials (idx : ℤ) else 0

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

/-- Macrostate of an `I|G1|G2` society of size `popSize`, recording the sizes of the two
utilitarian groups; the remaining `popSize - leftSize - rightSize` agents are individualists. -/
structure SocietyState (popSize : ℕ) where
  leftSize : ℕ
  rightSize : ℕ
  sum_le : leftSize + rightSize ≤ popSize
  deriving DecidableEq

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

/-- Probability that a group of size `grp` casts zero votes (certain when empty, `1/2` when
nonempty under a neutral symmetric distribution). -/
def halfWeight (grp : ℕ) : ℚ :=
  if grp = 0 then 1 else (1 : ℚ) / 2

/-- Scaled expected capital gain of an individualist in a society of size `popSize` with group
sizes `leftSize` and `rightSize` under simple majority `thresh = popSize / 2`. In
`arXiv:2612.00058v1` (Theorems `th:GenRes` and `th:GaussRes`, Equations `e:egoN` and `e:vsN`),
this formula applies only when the individualist category is non-empty
(`leftSize + rightSize < popSize`), where it matches `E_I` multiplied by `√(2π) / σ`. Lean defines
this helper as a total function returning a value on all `ℕ` arguments; every constructor of
`StrictTransition` enforces non-emptiness of both the departure category (before the move) and the
arrival category (after the move). -/
def indEcgRat (popSize leftSize rightSize : ℕ) : ℚ :=
  let thresh : ℤ := (popSize / 2 : ℕ)
  let rem : ℕ := popSize - leftSize - rightSize - 1
  let hLeft : ℚ := halfWeight leftSize
  let hRight : ℚ := halfWeight rightSize
  hLeft * hRight * binomProb rem thresh +
  (1 - hLeft) * hRight * binomProb rem (thresh - (leftSize : ℤ)) +
  hLeft * (1 - hRight) * binomProb rem (thresh - (rightSize : ℤ)) +
  (1 - hLeft) * (1 - hRight) * binomProb rem (thresh - (leftSize : ℤ) - (rightSize : ℤ))

/-- Numerator of the scaled expected capital gain of a member of a group of size `grp` facing a
competing group of size `other` under simple majority `thresh = popSize / 2`. In
`arXiv:2612.00058v1` (Theorems `th:GenRes` and `th:GaussRes`, Equation `e:dgr1N`), the group ECG
formula applies only when that group is non-empty (`0 < grp` and `grp + other ≤ popSize`), where
this numerator matches the group ECG multiplied by `2 * √grp * √(2π) / σ`. Lean defines this
helper as a total function returning a value on all `ℕ` arguments; every constructor of
`StrictTransition` enforces non-emptiness of both the departure category (before the move) and the
arrival category (after the move). -/
def groupNumerRat (popSize grp other : ℕ) : ℚ :=
  let thresh : ℤ := (popSize / 2 : ℕ)
  let ind : ℕ := popSize - grp - other
  let hOther : ℚ := halfWeight other
  2 * (hOther * (upperTail (thresh - (grp : ℤ)) ind - upperTail thresh ind) +
       (1 - hOther) *
         (upperTail (thresh - (grp : ℤ) - (other : ℤ)) ind -
          upperTail (thresh - (other : ℤ)) ind))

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

/-- Scaled real-valued ECG of an individualist (`(√(2π) / σ) * E_I`). In `arXiv:2612.00058v1`
(Theorems `th:GenRes` and `th:GaussRes`), this formula applies only when the individualist category
is non-empty (`0 < st.indSize`). Lean defines a totalized helper on all `SocietyState popSize`,
while every constructor of `StrictTransition` enforces non-emptiness of both the departure category
(before the move) and the arrival category (after the move). -/
noncomputable def indEcg (popSize : ℕ) (st : SocietyState popSize) : ℝ :=
  (indEcgRat popSize st.leftSize st.rightSize : ℝ)

/-- Scaled real-valued ECG of a left-group member (`(√(2π) / σ) * E_{G1}`). In `arXiv:2612.00058v1`
(Theorems `th:GenRes` and `th:GaussRes`), this formula applies only when the left group is non-empty
(`0 < st.leftSize`). Lean defines a totalized helper on all `SocietyState popSize`, while every
constructor of `StrictTransition` enforces non-emptiness of both the departure category (before the
move) and the arrival category (after the move). -/
noncomputable def leftGroupEcg (popSize : ℕ) (st : SocietyState popSize) : ℝ :=
  (groupNumerRat popSize st.leftSize st.rightSize : ℝ) / (2 * Real.sqrt (st.leftSize : ℝ))

/-- Scaled real-valued ECG of a right-group member (`(√(2π) / σ) * E_{G2}`). In
`arXiv:2612.00058v1` (Theorems `th:GenRes` and `th:GaussRes`), this formula applies only when the
right group is non-empty (`0 < st.rightSize`). Lean defines a totalized helper on all
`SocietyState popSize`, while every constructor of `StrictTransition` enforces non-emptiness of
both the departure category (before the move) and the arrival category (after the move). -/
noncomputable def rightGroupEcg (popSize : ℕ) (st : SocietyState popSize) : ℝ :=
  (groupNumerRat popSize st.rightSize st.leftSize : ℝ) / (2 * Real.sqrt (st.rightSize : ℝ))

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

/-! ## Strictly beneficial one-agent open-group transitions -/

/-- A strictly beneficial one-agent structural transition in an `I|G1|G2` society with two open
groups under simple majority in a neutral Gaussian environment (`μ = 0`, `σ > 0`). All six
structural moves (`I → left`, `I → right`, `left → I`, `right → I`, `left → right`,
`right → left`) are included, each requiring strict ECG improvement for the moving agent and
enforcing non-emptiness of both the departure category (before the move) and the arrival category
(after the move), so every ECG comparison occurs strictly inside the valid non-empty domain of
Theorems `th:GenRes` and `th:GaussRes` of `arXiv:2612.00058v1`. -/
inductive StrictTransition (popSize : ℕ) : SocietyState popSize → SocietyState popSize → Prop
  | joinLeft {src dst : SocietyState popSize}
      (hInd : src.leftSize + src.rightSize < popSize)
      (hLeft : dst.leftSize = src.leftSize + 1)
      (hRight : dst.rightSize = src.rightSize)
      (hGain : indEcg popSize src < leftGroupEcg popSize dst) :
      StrictTransition popSize src dst
  | joinRight {src dst : SocietyState popSize}
      (hInd : src.leftSize + src.rightSize < popSize)
      (hLeft : dst.leftSize = src.leftSize)
      (hRight : dst.rightSize = src.rightSize + 1)
      (hGain : indEcg popSize src < rightGroupEcg popSize dst) :
      StrictTransition popSize src dst
  | leaveLeft {src dst : SocietyState popSize}
      (hPos : 0 < src.leftSize)
      (hLeft : dst.leftSize = src.leftSize - 1)
      (hRight : dst.rightSize = src.rightSize)
      (hGain : leftGroupEcg popSize src < indEcg popSize dst) :
      StrictTransition popSize src dst
  | leaveRight {src dst : SocietyState popSize}
      (hPos : 0 < src.rightSize)
      (hLeft : dst.leftSize = src.leftSize)
      (hRight : dst.rightSize = src.rightSize - 1)
      (hGain : rightGroupEcg popSize src < indEcg popSize dst) :
      StrictTransition popSize src dst
  | transferLeftToRight {src dst : SocietyState popSize}
      (hPos : 0 < src.leftSize)
      (hLeft : dst.leftSize = src.leftSize - 1)
      (hRight : dst.rightSize = src.rightSize + 1)
      (hGain : leftGroupEcg popSize src < rightGroupEcg popSize dst) :
      StrictTransition popSize src dst
  | transferRightToLeft {src dst : SocietyState popSize}
      (hPos : 0 < src.rightSize)
      (hLeft : dst.leftSize = src.leftSize + 1)
      (hRight : dst.rightSize = src.rightSize - 1)
      (hGain : rightGroupEcg popSize src < leftGroupEcg popSize dst) :
      StrictTransition popSize src dst

/-- The strictly beneficial transition digraph for population `popSize` has a nonempty directed
cycle (closed walk of length at least one). -/
def HasDirectedCycle (popSize : ℕ) : Prop :=
  ∃ st : SocietyState popSize, Relation.TransGen (StrictTransition popSize) st st

/-- Scaling all ECGs by any positive factor `scale` (in particular `σ / √(2π)` for any `σ > 0`)
preserves strict inequalities identically. -/
theorem mul_lt_mul_of_scale_pos {scale lhs rhs : ℝ} (hScale : 0 < scale) :
    scale * lhs < scale * rhs ↔ lhs < rhs :=
  mul_lt_mul_iff_right₀ hScale

end TruthMines.StochasticVotingAcyclicity
