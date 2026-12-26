module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Results.StochasticVotingAcyclicity.Model

/-!
# Elementary Rational Binomial and Central-Binomial Bounds

Purely rational identities and inequalities for `Bin(trials, 1/2)` used in the acyclicity proof:
symmetry, Pascal recurrence, unimodality, exact central-binomial recurrences, Wallis polynomial
bounds `1 / (2m + 3) ≤ b_m^2 ≤ 2 / (3m + 2)`, central-binomial ratio bounds
`(b_lo / b_hi)^2 ≤ (hi + 1) / lo` for all `1 ≤ lo ≤ hi`, and strong Mill's-ratio (hazard-rate)
monotonicity `(∑_{j ≥ k} p_m(j)) * (2 * b_m) ≤ p_m(k)` for all `m < 2 * k`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.StochasticVotingAcyclicity

open Finset

/-! ## Basic identities for `binomProb` -/

theorem binomProb_nat {trials idx : ℕ} (hLe : idx ≤ trials) :
    binomProb trials (idx : ℤ) = (Nat.choose trials idx : ℚ) / (2 : ℚ) ^ trials := by
  unfold binomProb
  have hCond : (0 : ℤ) ≤ (idx : ℤ) ∧ (idx : ℤ) ≤ (trials : ℤ) := ⟨by omega, by omega⟩
  rw [ite_eq_left hCond]
  simp

theorem binomProb_vanish_of_neg {trials : ℕ} {idx : ℤ} (hNeg : idx < 0) :
    binomProb trials idx = 0 := by
  unfold binomProb
  have hNot : ¬ (0 ≤ idx ∧ idx ≤ (trials : ℤ)) := by omega
  rw [ite_eq_right hNot]

theorem binomProb_vanish_of_gt {trials : ℕ} {idx : ℤ} (hGt : (trials : ℤ) < idx) :
    binomProb trials idx = 0 := by
  unfold binomProb
  have hNot : ¬ (0 ≤ idx ∧ idx ≤ (trials : ℤ)) := by omega
  rw [ite_eq_right hNot]

theorem binomProb_pos {trials : ℕ} {idx : ℤ} (hLo : 0 ≤ idx) (hHi : idx ≤ (trials : ℤ)) :
    0 < binomProb trials idx := by
  unfold binomProb
  rw [ite_eq_left ⟨hLo, hHi⟩]
  have hLe : idx.toNat ≤ trials := by omega
  have hChoosePos : (0 : ℚ) < (Nat.choose trials idx.toNat : ℚ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hLe)
  positivity

theorem binomProb_symm (trials : ℕ) (idx : ℤ) :
    binomProb trials idx = binomProb trials ((trials : ℤ) - idx) := by
  unfold binomProb
  by_cases hIn : 0 ≤ idx ∧ idx ≤ (trials : ℤ)
  · have hRefl : 0 ≤ (trials : ℤ) - idx ∧ (trials : ℤ) - idx ≤ (trials : ℤ) := by omega
    rw [ite_eq_left hIn, ite_eq_left hRefl]
    have hToNat : ((trials : ℤ) - idx).toNat = trials - idx.toNat := by omega
    rw [hToNat, Nat.choose_symm (by omega : idx.toNat ≤ trials)]
  · have hNotRefl : ¬ (0 ≤ (trials : ℤ) - idx ∧ (trials : ℤ) - idx ≤ (trials : ℤ)) := by omega
    rw [ite_eq_right hIn, ite_eq_right hNotRefl]

theorem binomProb_total_mass (trials : ℕ) :
    ∑ idx ∈ Finset.range (trials + 1), binomProb trials (idx : ℤ) = 1 := by
  have hRewrite :
      ∑ idx ∈ Finset.range (trials + 1), binomProb trials (idx : ℤ) =
        ∑ idx ∈ Finset.range (trials + 1),
          (Nat.choose trials idx : ℚ) / (2 : ℚ) ^ trials := by
    apply Finset.sum_congr rfl
    intro idx hMem
    exact binomProb_nat (Nat.lt_succ_iff.mp (Finset.mem_range.mp hMem))
  rw [hRewrite]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have hSumNat : ∑ idx ∈ Finset.range (trials + 1), Nat.choose trials idx = 2 ^ trials :=
    Nat.sum_range_choose trials
  have hSumRat : ∑ idx ∈ Finset.range (trials + 1), (Nat.choose trials idx : ℚ) = (2 : ℚ) ^ trials := by
    exact_mod_cast hSumNat
  rw [hSumRat]
  have hPowNe : (2 : ℚ) ^ trials ≠ 0 := by positivity
  exact mul_inv_cancel₀ hPowNe

theorem binomProb_pascal (trials : ℕ) (idx : ℤ) :
    binomProb (trials + 1) idx = (binomProb trials idx + binomProb trials (idx - 1)) / 2 := by
  by_cases hNeg : idx < 0
  · rw [binomProb_vanish_of_neg hNeg, binomProb_vanish_of_neg hNeg,
      binomProb_vanish_of_neg (by omega)]
    ring
  · by_cases hGt : ((trials + 1 : ℕ) : ℤ) < idx
    · rw [binomProb_vanish_of_gt hGt, binomProb_vanish_of_gt (by omega),
        binomProb_vanish_of_gt (by omega)]
      ring
    · by_cases hEqLo : idx = 0
      · subst hEqLo
        have hNegPred : binomProb trials ((0 : ℤ) - 1) = 0 := binomProb_vanish_of_neg (by omega)
        have hL := binomProb_nat (trials := trials + 1) (idx := 0) (by omega)
        have hR := binomProb_nat (trials := trials) (idx := 0) (by omega)
        simp only [Nat.cast_zero] at hL hR
        rw [hNegPred, hL, hR, Nat.choose_zero_right, Nat.choose_zero_right]
        push_cast
        ring
      · by_cases hEqHi : idx = ((trials + 1 : ℕ) : ℤ)
        · subst hEqHi
          have hOver : binomProb trials ((trials + 1 : ℕ) : ℤ) = 0 :=
            binomProb_vanish_of_gt (by omega)
          have hL := binomProb_nat (trials := trials + 1) (idx := trials + 1) le_rfl
          have hR := binomProb_nat (trials := trials) (idx := trials) le_rfl
          have hSub : ((trials + 1 : ℕ) : ℤ) - 1 = (trials : ℤ) := by omega
          rw [hOver, hL, hSub, hR, Nat.choose_self, Nat.choose_self]
          push_cast
          ring
        · obtain ⟨predIdx, hIdx⟩ : ∃ predIdx : ℕ, idx = ((predIdx + 1 : ℕ) : ℤ) :=
            ⟨(idx - 1).toNat, by omega⟩
          have hPredLt : predIdx < trials := by omega
          have hPredLe : predIdx ≤ trials := by omega
          have hSuccLe : predIdx + 1 ≤ trials := by omega
          have hSub : ((predIdx + 1 : ℕ) : ℤ) - 1 = (predIdx : ℤ) := by omega
          rw [hIdx, hSub,
            binomProb_nat (trials := trials + 1) (idx := predIdx + 1) (by omega),
            binomProb_nat (trials := trials) (idx := predIdx + 1) hSuccLe,
            binomProb_nat (trials := trials) (idx := predIdx) hPredLe,
            Nat.choose_succ_succ]
          push_cast
          ring

theorem binomProb_succ_mul (trials idx : ℕ) (hLt : idx < trials) :
    ((idx + 1 : ℕ) : ℚ) * binomProb trials ((idx + 1 : ℕ) : ℤ) =
      ((trials - idx : ℕ) : ℚ) * binomProb trials (idx : ℤ) := by
  rw [binomProb_nat (by omega : idx + 1 ≤ trials), binomProb_nat (by omega : idx ≤ trials)]
  have hNat : Nat.choose trials (idx + 1) * (idx + 1) = Nat.choose trials idx * (trials - idx) := by
    have hId := Nat.choose_succ_right_eq trials idx
    linarith
  have hRat : (Nat.choose trials (idx + 1) : ℚ) * ((idx + 1 : ℕ) : ℚ) =
      (Nat.choose trials idx : ℚ) * ((trials - idx : ℕ) : ℚ) := by
    exact_mod_cast hNat
  have hPowNe : (2 : ℚ) ^ trials ≠ 0 := by positivity
  field_simp [hPowNe]
  linarith

/-! ## Unimodality of `binomProb` -/

theorem binomProb_le_succ_of_double_lt {trials idx : ℕ} (hLt : 2 * idx < trials) :
    binomProb trials (idx : ℤ) ≤ binomProb trials ((idx + 1 : ℕ) : ℤ) := by
  have hIdxLt : idx < trials := by omega
  have hRec := binomProb_succ_mul trials idx hIdxLt
  have hPos : (0 : ℚ) < ((idx + 1 : ℕ) : ℚ) := by positivity
  have hNonneg := binomProb_nonneg trials (idx : ℤ)
  have hCmp : ((idx + 1 : ℕ) : ℚ) ≤ ((trials - idx : ℕ) : ℚ) := by
    exact_mod_cast (show idx + 1 ≤ trials - idx by omega)
  nlinarith

theorem binomProb_succ_le_of_le_double {trials idx : ℕ} (hGe : trials ≤ 2 * idx + 1) :
    binomProb trials ((idx + 1 : ℕ) : ℤ) ≤ binomProb trials (idx : ℤ) := by
  by_cases hLt : idx < trials
  · have hRec := binomProb_succ_mul trials idx hLt
    have hPos : (0 : ℚ) < ((idx + 1 : ℕ) : ℚ) := by positivity
    have hNonneg := binomProb_nonneg trials (idx : ℤ)
    have hCmp : ((trials - idx : ℕ) : ℚ) ≤ ((idx + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show trials - idx ≤ idx + 1 by omega)
    nlinarith
  · rw [binomProb_vanish_of_gt (by omega)]
    exact binomProb_nonneg trials (idx : ℤ)

theorem binomProb_mono_left {trials lo hi : ℕ} (hLe : lo ≤ hi) (hBelowHalf : 2 * hi ≤ trials) :
    binomProb trials (lo : ℤ) ≤ binomProb trials (hi : ℤ) := by
  induction hLe with
  | refl => exact le_rfl
  | @step val hLoVal ih =>
    have hValBelowHalf : 2 * val < trials := by omega
    exact le_trans (ih (by omega)) (binomProb_le_succ_of_double_lt hValBelowHalf)

theorem binomProb_anti_right {trials lo hi : ℕ} (hLe : lo ≤ hi) (hAboveHalf : trials ≤ 2 * lo) :
    binomProb trials (hi : ℤ) ≤ binomProb trials (lo : ℤ) := by
  induction hLe with
  | refl => exact le_rfl
  | @step val hLoVal ih =>
    have hLoValLe : lo ≤ val := hLoVal
    have hValAboveHalf : trials ≤ 2 * val + 1 := by omega
    exact le_trans (binomProb_succ_le_of_le_double hValAboveHalf) ih

theorem binomProb_le_centralBinom (trials : ℕ) (idx : ℤ) :
    binomProb trials idx ≤ centralBinom trials := by
  unfold centralBinom
  by_cases hNeg : idx < 0
  · rw [binomProb_vanish_of_neg hNeg]
    exact binomProb_nonneg trials _
  · by_cases hGt : (trials : ℤ) < idx
    · rw [binomProb_vanish_of_gt hGt]
      exact binomProb_nonneg trials _
    · obtain ⟨natIdx, rfl⟩ : ∃ natIdx : ℕ, idx = (natIdx : ℤ) := ⟨idx.toNat, by omega⟩
      by_cases hLeft : natIdx ≤ trials / 2
      · exact binomProb_mono_left hLeft (by omega)
      · have hGe : trials / 2 ≤ natIdx := by omega
        by_cases hEven : trials % 2 = 0
        · exact binomProb_anti_right hGe (by omega)
        · have hSym : binomProb trials ((trials / 2 : ℕ) : ℤ) =
              binomProb trials (((trials / 2 + 1 : ℕ) : ℤ)) := by
            rw [binomProb_symm]
            congr 1
            omega
          rw [hSym]
          exact binomProb_anti_right (by omega) (by omega)

theorem binomProb_le_of_between_symm {trials : ℕ} {lo inner : ℤ}
    (hLo : lo ≤ inner) (hHi : inner ≤ (trials : ℤ) - lo) :
    binomProb trials lo ≤ binomProb trials inner := by
  by_cases hNeg : lo < 0
  · rw [binomProb_vanish_of_neg hNeg]
    exact binomProb_nonneg trials inner
  · by_cases hGt : (trials : ℤ) < lo
    · rw [binomProb_vanish_of_gt hGt]
      exact binomProb_nonneg trials inner
    · obtain ⟨natLo, rfl⟩ : ∃ natLo : ℕ, lo = (natLo : ℤ) := ⟨lo.toNat, by omega⟩
      obtain ⟨natInner, rfl⟩ : ∃ natInner : ℕ, inner = (natInner : ℤ) := ⟨inner.toNat, by omega⟩
      by_cases hHalf : 2 * natInner ≤ trials
      · exact binomProb_mono_left (by omega) hHalf
      · rw [binomProb_symm trials (natInner : ℤ)]
        have hRefl : (trials : ℤ) - (natInner : ℤ) = ((trials - natInner : ℕ) : ℤ) := by omega
        rw [hRefl]
        exact binomProb_mono_left (by omega) (by omega)

/-! ## Interval sum identities for `upperTail` -/

theorem upperTail_sub_eq_sum_filter {cutLo cutHi : ℤ} (hLe : cutLo ≤ cutHi) (trials : ℕ) :
    upperTail cutLo trials - upperTail cutHi trials =
      ∑ idx ∈ Finset.range (trials + 1),
        if cutLo < (idx : ℤ) ∧ (idx : ℤ) ≤ cutHi then binomProb trials (idx : ℤ) else 0 := by
  unfold upperTail
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro idx _
  split_ifs <;> try omega
  · ring
  · ring
  · ring

theorem upperTail_sub_eq_sum_range_asc {cutLo : ℤ} (count trials : ℕ) :
    upperTail cutLo trials - upperTail (cutLo + (count : ℤ)) trials =
      ∑ offset ∈ Finset.range count, binomProb trials (cutLo + 1 + (offset : ℤ)) := by
  rw [upperTail_sub_eq_sum_filter (by omega : cutLo ≤ cutLo + (count : ℤ))]
  have hFilt :
      ∑ idx ∈ Finset.range (trials + 1),
        (if cutLo < (idx : ℤ) ∧ (idx : ℤ) ≤ cutLo + (count : ℤ) then
          binomProb trials (idx : ℤ) else 0) =
      ∑ offset ∈ Finset.range count,
        (if 0 ≤ cutLo + 1 + (offset : ℤ) ∧ cutLo + 1 + (offset : ℤ) ≤ (trials : ℤ) then
          binomProb trials (cutLo + 1 + (offset : ℤ)) else 0) := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    apply Finset.sum_nbij'
      (fun idx : ℕ => ((idx : ℤ) - (cutLo + 1)).toNat)
      (fun offset : ℕ => (cutLo + 1 + (offset : ℤ)).toNat)
    · intro idx hMem
      simp only [Finset.mem_filter, Finset.mem_range] at hMem ⊢
      omega
    · intro offset hMem
      simp only [Finset.mem_filter, Finset.mem_range] at hMem ⊢
      omega
    · intro idx hMem
      simp only [Finset.mem_filter, Finset.mem_range] at hMem
      omega
    · intro offset hMem
      simp only [Finset.mem_filter, Finset.mem_range] at hMem
      omega
    · intro idx hMem
      simp only [Finset.mem_filter, Finset.mem_range] at hMem
      congr 1
      omega
  rw [hFilt]
  apply Finset.sum_congr rfl
  intro offset _
  split_ifs with hIn
  · rfl
  · symm
    unfold binomProb
    rw [ite_eq_right hIn]

theorem upperTail_sub_eq_sum_range_desc {cutHi : ℤ} (count trials : ℕ) :
    upperTail (cutHi - (count : ℤ)) trials - upperTail cutHi trials =
      ∑ offset ∈ Finset.range count, binomProb trials (cutHi - (offset : ℤ)) := by
  have hRewrite : cutHi = (cutHi - (count : ℤ)) + (count : ℤ) := by omega
  conv_lhs => rhs; rw [hRewrite]
  rw [upperTail_sub_eq_sum_range_asc count trials]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro offset hMem
  have hLt : offset < count := Finset.mem_range.mp hMem
  congr 1
  omega

theorem upperTail_eq_sum_Icc (cut : ℕ) (trials : ℕ) :
    upperTail (cut : ℤ) trials =
      ∑ idx ∈ Finset.Icc (cut + 1) trials, binomProb trials (idx : ℤ) := by
  unfold upperTail
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext idx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  · intro _ _
    rfl

/-! ## Central binomial identities, monotonicity, and Wallis bounds -/

theorem centralBinom_pos (trials : ℕ) : 0 < centralBinom trials := by
  unfold centralBinom
  exact binomProb_pos (by omega) (by omega)

theorem centralBinom_even_succ (half : ℕ) :
    centralBinom (2 * half + 1) =
      ((2 * (half : ℚ) + 1) / (2 * (half : ℚ) + 2)) * centralBinom (2 * half) := by
  unfold centralBinom
  have hDivOdd : (2 * half + 1) / 2 = half := by omega
  have hDivEven : (2 * half) / 2 = half := by omega
  rw [hDivOdd, hDivEven, binomProb_nat (by omega), binomProb_nat (by omega)]
  have hNat : Nat.choose (2 * half + 1) half * (half + 1) =
      Nat.choose (2 * half) half * (2 * half + 1) := by
    have hCompl : 2 * half + 1 - half = half + 1 := by omega
    have hPas : Nat.choose (2 * half + 1) (half + 1) =
        Nat.choose (2 * half) half + Nat.choose (2 * half) (half + 1) :=
      Nat.choose_succ_succ (2 * half) half
    have hRightRec : Nat.choose (2 * half) (half + 1) * (half + 1) =
        Nat.choose (2 * half) half * half := by
      have hRec := Nat.choose_succ_right_eq (2 * half) half
      have hSub : 2 * half - half = half := by omega
      rw [hSub] at hRec
      linarith
    have hSymOdd : Nat.choose (2 * half + 1) (half + 1) = Nat.choose (2 * half + 1) half := by
      have hSym := Nat.choose_symm (by omega : half ≤ 2 * half + 1)
      simpa [hCompl] using hSym
    nlinarith
  have hRat : (Nat.choose (2 * half + 1) half : ℚ) * ((half : ℚ) + 1) =
      (Nat.choose (2 * half) half : ℚ) * (2 * (half : ℚ) + 1) := by
    exact_mod_cast hNat
  have hPowNe : (2 : ℚ) ^ (2 * half) ≠ 0 := by positivity
  have hDenNe : 2 * (half : ℚ) + 2 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [hPowNe, hDenNe]
  linarith

theorem centralBinom_odd_succ (half : ℕ) :
    centralBinom (2 * half + 2) = centralBinom (2 * half + 1) := by
  unfold centralBinom
  have hDivEven : (2 * half + 2) / 2 = half + 1 := by omega
  have hDivOdd : (2 * half + 1) / 2 = half := by omega
  rw [hDivEven, hDivOdd]
  have hPas := binomProb_pascal (2 * half + 1) ((half + 1 : ℕ) : ℤ)
  have hSub : ((half + 1 : ℕ) : ℤ) - 1 = (half : ℤ) := by omega
  have hSym : binomProb (2 * half + 1) ((half + 1 : ℕ) : ℤ) =
      binomProb (2 * half + 1) (half : ℤ) := by
    rw [binomProb_symm]
    congr 1
    omega
  rw [hSub, hSym] at hPas
  linarith

theorem centralBinom_even_double_succ (half : ℕ) :
    centralBinom (2 * half + 2) =
      ((2 * (half : ℚ) + 1) / (2 * (half : ℚ) + 2)) * centralBinom (2 * half) := by
  rw [centralBinom_odd_succ, centralBinom_even_succ]

theorem centralBinom_succ_le (trials : ℕ) :
    centralBinom (trials + 1) ≤ centralBinom trials := by
  rcases Nat.even_or_odd trials with ⟨half, hEven⟩ | ⟨half, hOdd⟩
  · have hEq : trials = 2 * half := by omega
    subst hEq
    rw [centralBinom_even_succ]
    have hPos := centralBinom_pos (2 * half)
    have hFrac : (2 * (half : ℚ) + 1) / (2 * (half : ℚ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  · subst hOdd
    rw [show 2 * half + 1 + 1 = 2 * half + 2 by omega, centralBinom_odd_succ]

theorem centralBinom_anti {lo hi : ℕ} (hLe : lo ≤ hi) :
    centralBinom hi ≤ centralBinom lo := by
  induction hLe with
  | refl => exact le_rfl
  | @step val _ ih => exact le_trans (centralBinom_succ_le val) ih

theorem centralBinom_le_half {trials : ℕ} (hPos : 1 ≤ trials) :
    centralBinom trials ≤ (1 : ℚ) / 2 := by
  have hAnti := centralBinom_anti hPos
  have hBase : centralBinom 1 = (1 : ℚ) / 2 := by
    unfold centralBinom binomProb
    norm_num
  linarith

theorem centralBinom_even_mul_succ_ge (half : ℕ) :
    (1 : ℚ) ≤ ((half + 1 : ℕ) : ℚ) * centralBinom (2 * half) := by
  induction half with
  | zero =>
    unfold centralBinom binomProb
    norm_num
  | succ idx ih =>
    have hEq : 2 * (idx + 1) = 2 * idx + 2 := by omega
    rw [hEq, centralBinom_even_double_succ]
    have hNonneg : (0 : ℚ) ≤ centralBinom (2 * idx) := (centralBinom_pos _).le
    have hDenPos : (0 : ℚ) < 2 * (idx : ℚ) + 2 := by positivity
    have hFactor : ((idx + 1 : ℕ) : ℚ) ≤
        ((idx + 1 + 1 : ℕ) : ℚ) * ((2 * (idx : ℚ) + 1) / (2 * (idx : ℚ) + 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ hDenPos]
      push_cast
      nlinarith
    calc
      (1 : ℚ) ≤ ((idx + 1 : ℕ) : ℚ) * centralBinom (2 * idx) := ih
      _ ≤ (((idx + 1 + 1 : ℕ) : ℚ) * ((2 * (idx : ℚ) + 1) / (2 * (idx : ℚ) + 2))) *
            centralBinom (2 * idx) := by nlinarith
      _ = ((idx + 1 + 1 : ℕ) : ℚ) *
            (((2 * (idx : ℚ) + 1) / (2 * (idx : ℚ) + 2)) * centralBinom (2 * idx)) := by ring

theorem centralBinom_even_sq_lower (half : ℕ) :
    (1 : ℚ) / (4 * (half : ℚ) + 1) ≤ (centralBinom (2 * half)) ^ 2 := by
  induction half with
  | zero =>
    unfold centralBinom binomProb
    norm_num
  | succ idx ih =>
    have hEq : 2 * (idx + 1) = 2 * idx + 2 := by omega
    rw [hEq, centralBinom_even_double_succ, mul_pow]
    have hDenA : (0 : ℚ) < 4 * (idx : ℚ) + 1 := by positivity
    have hDenB : (0 : ℚ) < 4 * ((idx + 1 : ℕ) : ℚ) + 1 := by positivity
    have hDenC : (0 : ℚ) < (2 * (idx : ℚ) + 2) ^ 2 := by positivity
    have hFactor :
        (1 : ℚ) / (4 * ((idx + 1 : ℕ) : ℚ) + 1) ≤
          ((2 * (idx : ℚ) + 1) / (2 * (idx : ℚ) + 2)) ^ 2 *
            ((1 : ℚ) / (4 * (idx : ℚ) + 1)) := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hDenB (by positivity)]
      push_cast
      nlinarith
    have hSqNonneg : (0 : ℚ) ≤ ((2 * (idx : ℚ) + 1) / (2 * (idx : ℚ) + 2)) ^ 2 := by positivity
    nlinarith

theorem centralBinom_even_sq_upper (half : ℕ) :
    (centralBinom (2 * half)) ^ 2 ≤ (1 : ℚ) / (3 * (half : ℚ) + 1) := by
  induction half with
  | zero =>
    unfold centralBinom binomProb
    norm_num
  | succ idx ih =>
    have hEq : 2 * (idx + 1) = 2 * idx + 2 := by omega
    rw [hEq, centralBinom_even_double_succ, mul_pow]
    have hDenA : (0 : ℚ) < 3 * (idx : ℚ) + 1 := by positivity
    have hDenB : (0 : ℚ) < 3 * ((idx + 1 : ℕ) : ℚ) + 1 := by positivity
    have hFactor :
        ((2 * (idx : ℚ) + 1) / (2 * (idx : ℚ) + 2)) ^ 2 *
          ((1 : ℚ) / (3 * (idx : ℚ) + 1)) ≤
        (1 : ℚ) / (3 * ((idx + 1 : ℕ) : ℚ) + 1) := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) hDenB]
      push_cast
      nlinarith
    have hSqNonneg : (0 : ℚ) ≤ ((2 * (idx : ℚ) + 1) / (2 * (idx : ℚ) + 2)) ^ 2 := by positivity
    nlinarith

theorem centralBinom_sq_lower (trials : ℕ) :
    (1 : ℚ) / (2 * (trials : ℚ) + 3) ≤ (centralBinom trials) ^ 2 := by
  rcases Nat.even_or_odd trials with ⟨half, hEven⟩ | ⟨half, hOdd⟩
  · have hEq : trials = 2 * half := by omega
    subst hEq
    have hLow := centralBinom_even_sq_lower half
    have hMon : (1 : ℚ) / (2 * ((2 * half : ℕ) : ℚ) + 3) ≤ (1 : ℚ) / (4 * (half : ℚ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith
    exact le_trans hMon hLow
  · subst hOdd
    rw [← centralBinom_odd_succ]
    have hEq : 2 * half + 2 = 2 * (half + 1) := by omega
    rw [hEq]
    have hLow := centralBinom_even_sq_lower (half + 1)
    have hDenEq : (4 * ((half + 1 : ℕ) : ℚ) + 1) = (2 * ((2 * half + 1 : ℕ) : ℚ) + 3) := by
      push_cast
      ring
    rwa [hDenEq] at hLow

theorem centralBinom_sq_upper (trials : ℕ) :
    (centralBinom trials) ^ 2 ≤ (2 : ℚ) / (3 * (trials : ℚ) + 2) := by
  rcases Nat.even_or_odd trials with ⟨half, hEven⟩ | ⟨half, hOdd⟩
  · have hEq : trials = 2 * half := by omega
    subst hEq
    have hUp := centralBinom_even_sq_upper half
    have hEqFrac : (1 : ℚ) / (3 * (half : ℚ) + 1) = (2 : ℚ) / (3 * ((2 * half : ℕ) : ℚ) + 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      push_cast
      ring
    rwa [hEqFrac] at hUp
  · subst hOdd
    rw [← centralBinom_odd_succ]
    have hEq : 2 * half + 2 = 2 * (half + 1) := by omega
    rw [hEq]
    have hUp := centralBinom_even_sq_upper (half + 1)
    have hMon : (1 : ℚ) / (3 * ((half + 1 : ℕ) : ℚ) + 1) ≤
        (2 : ℚ) / (3 * ((2 * half + 1 : ℕ) : ℚ) + 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith
    exact le_trans hUp hMon

theorem centralBinom_even_ratio_sq_le {lo hi : ℕ} (hPos : 1 ≤ lo) (hLe : lo ≤ hi) :
    (centralBinom (2 * lo) / centralBinom (2 * hi)) ^ 2 ≤ (hi : ℚ) / (lo : ℚ) := by
  induction hLe with
  | refl =>
    have hBNe : centralBinom (2 * lo) ≠ 0 := (centralBinom_pos _).ne'
    have hLoNe : (lo : ℚ) ≠ 0 := by positivity
    rw [div_self hBNe, div_self hLoNe]
    norm_num
  | @step val hLoVal ih =>
    have hValGe : 1 ≤ val := le_trans hPos hLoVal
    have hValPos : (0 : ℚ) < (val : ℚ) := by positivity
    have hEq : 2 * (val + 1) = 2 * val + 2 := by omega
    rw [hEq, centralBinom_even_double_succ]
    have hBPos : 0 < centralBinom (2 * val) := centralBinom_pos _
    have hFracPos : (0 : ℚ) < (2 * (val : ℚ) + 1) / (2 * (val : ℚ) + 2) := by positivity
    have hSplit :
        (centralBinom (2 * lo) /
          (((2 * (val : ℚ) + 1) / (2 * (val : ℚ) + 2)) * centralBinom (2 * val))) ^ 2 =
        (centralBinom (2 * lo) / centralBinom (2 * val)) ^ 2 *
          ((2 * (val : ℚ) + 2) / (2 * (val : ℚ) + 1)) ^ 2 := by
      field_simp [hBPos.ne']
    rw [hSplit]
    have hLocal :
        ((2 * (val : ℚ) + 2) / (2 * (val : ℚ) + 1)) ^ 2 ≤
          ((val + 1 : ℕ) : ℚ) / (val : ℚ) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hValPos]
      push_cast
      nlinarith
    have hSqNonneg : (0 : ℚ) ≤ ((2 * (val : ℚ) + 2) / (2 * (val : ℚ) + 1)) ^ 2 := by positivity
    have hLoPos : (0 : ℚ) < (lo : ℚ) := by positivity
    calc
      (centralBinom (2 * lo) / centralBinom (2 * val)) ^ 2 *
          ((2 * (val : ℚ) + 2) / (2 * (val : ℚ) + 1)) ^ 2
          ≤ ((val : ℚ) / (lo : ℚ)) * ((2 * (val : ℚ) + 2) / (2 * (val : ℚ) + 1)) ^ 2 := by
            nlinarith
      _ ≤ ((val : ℚ) / (lo : ℚ)) * (((val + 1 : ℕ) : ℚ) / (val : ℚ)) := by
            have hQuotNonneg : (0 : ℚ) ≤ (val : ℚ) / (lo : ℚ) := by positivity
            nlinarith
      _ = ((val + 1 : ℕ) : ℚ) / (lo : ℚ) := by
            field_simp [hValPos.ne', hLoPos.ne']

theorem centralBinom_ratio_sq_le {lo hi : ℕ} (hPos : 1 ≤ lo) (hLe : lo ≤ hi) :
    (centralBinom lo / centralBinom hi) ^ 2 ≤ ((hi + 1 : ℕ) : ℚ) / (lo : ℚ) := by
  let halfLo : ℕ := (lo + 1) / 2
  let halfHi : ℕ := (hi + 1) / 2
  have hHalfLoPos : 1 ≤ halfLo := by omega
  have hHalfLe : halfLo ≤ halfHi := by omega
  have hEqLo : centralBinom lo = centralBinom (2 * halfLo) := by
    rcases Nat.even_or_odd lo with ⟨half, hEven⟩ | ⟨half, hOdd⟩
    · have hH : 2 * halfLo = lo := by omega
      rw [hH]
    · have hH : 2 * halfLo = 2 * half + 2 := by omega
      rw [hH, hOdd, centralBinom_odd_succ]
  have hEqHi : centralBinom hi = centralBinom (2 * halfHi) := by
    rcases Nat.even_or_odd hi with ⟨half, hEven⟩ | ⟨half, hOdd⟩
    · have hH : 2 * halfHi = hi := by omega
      rw [hH]
    · have hH : 2 * halfHi = 2 * half + 2 := by omega
      rw [hH, hOdd, centralBinom_odd_succ]
  rw [hEqLo, hEqHi]
  have hEvenBound := centralBinom_even_ratio_sq_le hHalfLoPos hHalfLe
  have hFracLe : (halfHi : ℚ) / (halfLo : ℚ) ≤ ((hi + 1 : ℕ) : ℚ) / (lo : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hLoBound : lo ≤ 2 * halfLo := by omega
    have hHiBound : 2 * halfHi ≤ hi + 1 := by omega
    have hNat : 2 * (halfHi * lo) ≤ 2 * ((hi + 1) * halfLo) := by nlinarith
    have hNat' : halfHi * lo ≤ (hi + 1) * halfLo := by omega
    exact_mod_cast hNat'
  exact le_trans hEvenBound hFracLe

/-! ## Log-concavity and strong Mill's-ratio bound -/

theorem binomProb_logConcave_shift {trials idx shift : ℕ} (hLt : idx + shift < trials) :
    binomProb trials (idx : ℤ) * binomProb trials ((idx + 1 + shift : ℕ) : ℤ) ≤
      binomProb trials ((idx + 1 : ℕ) : ℤ) * binomProb trials ((idx + shift : ℕ) : ℤ) := by
  have hIdxLt : idx < trials := by omega
  have hRecA := binomProb_succ_mul trials idx hIdxLt
  have hRecB := binomProb_succ_mul trials (idx + shift) hLt
  have hEqShift : idx + shift + 1 = idx + 1 + shift := by omega
  rw [hEqShift] at hRecB
  have hPosA : (0 : ℚ) < ((idx + 1 : ℕ) : ℚ) := by positivity
  have hPosB : (0 : ℚ) < ((idx + 1 + shift : ℕ) : ℚ) := by positivity
  have hProdPos : (0 : ℚ) < ((idx + 1 : ℕ) : ℚ) * ((idx + 1 + shift : ℕ) : ℚ) := by positivity
  have hPNonneg : 0 ≤ binomProb trials (idx : ℤ) * binomProb trials ((idx + shift : ℕ) : ℤ) :=
    mul_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _)
  have hCoeff :
      ((idx + 1 : ℕ) : ℚ) * ((trials - (idx + shift) : ℕ) : ℚ) ≤
        ((trials - idx : ℕ) : ℚ) * ((idx + 1 + shift : ℕ) : ℚ) := by
    have hNat : (idx + 1) * (trials - (idx + shift)) ≤ (trials - idx) * (idx + 1 + shift) := by
      have hSub : trials - (idx + shift) ≤ trials - idx := by omega
      have hAdd : idx + 1 ≤ idx + 1 + shift := by omega
      nlinarith
    exact_mod_cast hNat
  have hScaled :
      (((idx + 1 : ℕ) : ℚ) * ((idx + 1 + shift : ℕ) : ℚ)) *
          (binomProb trials (idx : ℤ) * binomProb trials ((idx + 1 + shift : ℕ) : ℤ)) ≤
      (((idx + 1 : ℕ) : ℚ) * ((idx + 1 + shift : ℕ) : ℚ)) *
          (binomProb trials ((idx + 1 : ℕ) : ℤ) * binomProb trials ((idx + shift : ℕ) : ℤ)) := by
    calc
      (((idx + 1 : ℕ) : ℚ) * ((idx + 1 + shift : ℕ) : ℚ)) *
          (binomProb trials (idx : ℤ) * binomProb trials ((idx + 1 + shift : ℕ) : ℤ))
          = ((idx + 1 : ℕ) : ℚ) *
              (((idx + 1 + shift : ℕ) : ℚ) * binomProb trials ((idx + 1 + shift : ℕ) : ℤ)) *
              binomProb trials (idx : ℤ) := by ring
      _ = ((idx + 1 : ℕ) : ℚ) * ((trials - (idx + shift) : ℕ) : ℚ) *
            (binomProb trials (idx : ℤ) * binomProb trials ((idx + shift : ℕ) : ℤ)) := by
            rw [hRecB]; ring
      _ ≤ ((trials - idx : ℕ) : ℚ) * ((idx + 1 + shift : ℕ) : ℚ) *
            (binomProb trials (idx : ℤ) * binomProb trials ((idx + shift : ℕ) : ℤ)) := by
            nlinarith
      _ = (((trials - idx : ℕ) : ℚ) * binomProb trials (idx : ℤ)) *
            (((idx + 1 + shift : ℕ) : ℚ) * binomProb trials ((idx + shift : ℕ) : ℤ)) := by ring
      _ = (((idx + 1 : ℕ) : ℚ) * binomProb trials ((idx + 1 : ℕ) : ℤ)) *
            (((idx + 1 + shift : ℕ) : ℚ) * binomProb trials ((idx + shift : ℕ) : ℤ)) := by
            rw [← hRecA]
      _ = (((idx + 1 : ℕ) : ℚ) * ((idx + 1 + shift : ℕ) : ℚ)) *
            (binomProb trials ((idx + 1 : ℕ) : ℤ) * binomProb trials ((idx + shift : ℕ) : ℤ)) := by
            ring
  nlinarith

theorem millsRatio_antitone {trials idx : ℕ} (hLt : idx < trials) :
    binomProb trials (idx : ℤ) *
        (∑ pos ∈ Finset.Icc (idx + 1) trials, binomProb trials (pos : ℤ)) ≤
      binomProb trials ((idx + 1 : ℕ) : ℤ) *
        (∑ pos ∈ Finset.Icc idx trials, binomProb trials (pos : ℤ)) := by
  have hSumA :
      ∑ pos ∈ Finset.Icc (idx + 1) trials, binomProb trials (pos : ℤ) =
        ∑ shift ∈ Finset.range (trials - idx), binomProb trials ((idx + 1 + shift : ℕ) : ℤ) := by
    apply Finset.sum_nbij' (fun pos => pos - (idx + 1)) (fun shift => idx + 1 + shift)
    · intro pos hMem
      simp only [Finset.mem_Icc, Finset.mem_range] at hMem ⊢
      omega
    · intro shift hMem
      simp only [Finset.mem_range, Finset.mem_Icc] at hMem ⊢
      omega
    · intro pos hMem
      simp only [Finset.mem_Icc] at hMem
      omega
    · intro shift _
      omega
    · intro pos hMem
      simp only [Finset.mem_Icc] at hMem
      congr 1
      omega
  have hSumB :
      ∑ pos ∈ Finset.Icc idx trials, binomProb trials (pos : ℤ) =
        (∑ shift ∈ Finset.range (trials - idx), binomProb trials ((idx + shift : ℕ) : ℤ)) +
          binomProb trials (trials : ℤ) := by
    have hSplit : Finset.Icc idx trials =
        insert trials (Finset.Icc idx (trials - 1)) := by
      ext pos
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hNotMem : trials ∉ Finset.Icc idx (trials - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hSplit, Finset.sum_insert hNotMem, add_comm]
    congr 1
    apply Finset.sum_nbij' (fun pos => pos - idx) (fun shift => idx + shift)
    · intro pos hMem
      simp only [Finset.mem_Icc, Finset.mem_range] at hMem ⊢
      omega
    · intro shift hMem
      simp only [Finset.mem_range, Finset.mem_Icc] at hMem ⊢
      omega
    · intro pos hMem
      simp only [Finset.mem_Icc] at hMem
      omega
    · intro shift _
      omega
    · intro pos hMem
      simp only [Finset.mem_Icc] at hMem
      congr 1
      omega
  rw [hSumA, hSumB, Finset.mul_sum, mul_add, Finset.mul_sum]
  have hTailNonneg :
      0 ≤ binomProb trials ((idx + 1 : ℕ) : ℤ) * binomProb trials (trials : ℤ) :=
    mul_nonneg (binomProb_nonneg _ _) (binomProb_nonneg _ _)
  have hTermwise :
      ∑ shift ∈ Finset.range (trials - idx),
        binomProb trials (idx : ℤ) * binomProb trials ((idx + 1 + shift : ℕ) : ℤ) ≤
      ∑ shift ∈ Finset.range (trials - idx),
        binomProb trials ((idx + 1 : ℕ) : ℤ) * binomProb trials ((idx + shift : ℕ) : ℤ) := by
    apply Finset.sum_le_sum
    intro shift hMem
    have hShiftLt : idx + shift < trials := by
      have := Finset.mem_range.mp hMem
      omega
    exact binomProb_logConcave_shift hShiftLt
  linarith

theorem upperTailSum_odd_base (half : ℕ) :
    ∑ pos ∈ Finset.Icc (half + 1) (2 * half + 1), binomProb (2 * half + 1) (pos : ℤ) =
      (1 : ℚ) / 2 := by
  have hTotal := binomProb_total_mass (2 * half + 1)
  have hPart :
      ∑ idx ∈ Finset.range (2 * half + 1 + 1), binomProb (2 * half + 1) (idx : ℤ) =
        (∑ idx ∈ Finset.Icc 0 half, binomProb (2 * half + 1) (idx : ℤ)) +
        (∑ idx ∈ Finset.Icc (half + 1) (2 * half + 1), binomProb (2 * half + 1) (idx : ℤ)) := by
    have hUnion : Finset.range (2 * half + 1 + 1) =
        Finset.Icc 0 half ∪ Finset.Icc (half + 1) (2 * half + 1) := by
      ext idx
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hDisj : Disjoint (Finset.Icc 0 half) (Finset.Icc (half + 1) (2 * half + 1)) := by
      rw [Finset.disjoint_left]
      intro idx hL hR
      simp only [Finset.mem_Icc] at hL hR
      omega
    rw [hUnion, Finset.sum_union hDisj]
  have hSymSum :
      ∑ idx ∈ Finset.Icc 0 half, binomProb (2 * half + 1) (idx : ℤ) =
        ∑ idx ∈ Finset.Icc (half + 1) (2 * half + 1), binomProb (2 * half + 1) (idx : ℤ) := by
    apply Finset.sum_nbij' (fun idx => 2 * half + 1 - idx) (fun idx => 2 * half + 1 - idx)
    · intro idx hMem
      simp only [Finset.mem_Icc] at hMem ⊢
      omega
    · intro idx hMem
      simp only [Finset.mem_Icc] at hMem ⊢
      omega
    · intro idx hMem
      simp only [Finset.mem_Icc] at hMem
      omega
    · intro idx hMem
      simp only [Finset.mem_Icc] at hMem
      omega
    · intro idx hMem
      simp only [Finset.mem_Icc] at hMem
      rw [binomProb_symm]
      congr 1
      omega
  linarith

theorem upperTailSum_even_base (half : ℕ) :
    ∑ pos ∈ Finset.Icc (half + 1) (2 * half), binomProb (2 * half) (pos : ℤ) =
      (1 - centralBinom (2 * half)) / 2 := by
  have hTotal := binomProb_total_mass (2 * half)
  have hPart :
      ∑ idx ∈ Finset.range (2 * half + 1), binomProb (2 * half) (idx : ℤ) =
        (∑ idx ∈ Finset.range half, binomProb (2 * half) (idx : ℤ)) +
        binomProb (2 * half) (half : ℤ) +
        (∑ idx ∈ Finset.Icc (half + 1) (2 * half), binomProb (2 * half) (idx : ℤ)) := by
    have hUnionA : Finset.range (2 * half + 1) =
        insert half (Finset.range half ∪ Finset.Icc (half + 1) (2 * half)) := by
      ext idx
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hNotMem : half ∉ Finset.range half ∪ Finset.Icc (half + 1) (2 * half) := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
      omega
    have hDisj : Disjoint (Finset.range half) (Finset.Icc (half + 1) (2 * half)) := by
      rw [Finset.disjoint_left]
      intro idx hL hR
      simp only [Finset.mem_range, Finset.mem_Icc] at hL hR
      omega
    rw [hUnionA, Finset.sum_insert hNotMem, Finset.sum_union hDisj]
    ring
  have hSymSum :
      ∑ idx ∈ Finset.range half, binomProb (2 * half) (idx : ℤ) =
        ∑ idx ∈ Finset.Icc (half + 1) (2 * half), binomProb (2 * half) (idx : ℤ) := by
    apply Finset.sum_nbij' (fun idx => 2 * half - idx) (fun idx => 2 * half - idx)
    · intro idx hMem
      simp only [Finset.mem_range, Finset.mem_Icc] at hMem ⊢
      omega
    · intro idx hMem
      simp only [Finset.mem_range, Finset.mem_Icc] at hMem ⊢
      omega
    · intro idx hMem
      simp only [Finset.mem_range] at hMem
      omega
    · intro idx hMem
      simp only [Finset.mem_Icc] at hMem
      omega
    · intro idx hMem
      simp only [Finset.mem_range] at hMem
      rw [binomProb_symm]
      congr 1
      omega
  have hCenterEq : binomProb (2 * half) (half : ℤ) = centralBinom (2 * half) := by
    unfold centralBinom
    congr 1
    omega
  linarith

theorem upperTailSum_mul_double_centralBinom_base (trials : ℕ) :
    (∑ pos ∈ Finset.Icc (trials / 2 + 1) trials, binomProb trials (pos : ℤ)) *
        (2 * centralBinom trials) ≤
      binomProb trials ((trials / 2 + 1 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd trials with ⟨half, hEven⟩ | ⟨half, hOdd⟩
  · have hEq : trials = 2 * half := by omega
    subst hEq
    have hDiv : (2 * half) / 2 = half := by omega
    rw [hDiv, upperTailSum_even_base]
    by_cases hHalf : half = 0
    · subst hHalf
      unfold centralBinom binomProb
      norm_num
    · have hRec := binomProb_succ_mul (2 * half) half (by omega)
      have hSub : 2 * half - half = half := by omega
      have hCenterEq : binomProb (2 * half) (half : ℤ) = centralBinom (2 * half) := by
        unfold centralBinom
        congr 1
        omega
      rw [hSub, hCenterEq] at hRec
      have hGe := centralBinom_even_mul_succ_ge half
      have hBPos : 0 < centralBinom (2 * half) := centralBinom_pos (2 * half)
      have hDenPos : (0 : ℚ) < ((half + 1 : ℕ) : ℚ) := by positivity
      have hLhsSimpl :
          (1 - centralBinom (2 * half)) / 2 * (2 * centralBinom (2 * half)) =
            (1 - centralBinom (2 * half)) * centralBinom (2 * half) := by ring
      rw [hLhsSimpl]
      have hScaled :
          ((half + 1 : ℕ) : ℚ) * ((1 - centralBinom (2 * half)) * centralBinom (2 * half)) ≤
            ((half + 1 : ℕ) : ℚ) * binomProb (2 * half) ((half + 1 : ℕ) : ℤ) := by
        rw [hRec]
        have hDiff : ((half + 1 : ℕ) : ℚ) * (1 - centralBinom (2 * half)) ≤ (half : ℚ) := by
          push_cast at hGe ⊢
          linarith
        nlinarith
      nlinarith
  · subst hOdd
    have hDiv : (2 * half + 1) / 2 = half := by omega
    rw [hDiv, upperTailSum_odd_base]
    have hSym : binomProb (2 * half + 1) ((half + 1 : ℕ) : ℤ) = centralBinom (2 * half + 1) := by
      unfold centralBinom
      rw [hDiv, binomProb_symm]
      congr 1
      omega
    rw [hSym]
    linarith

/-- Strong Mill's-ratio bound: for every `trials` and every `cut` strictly above the midpoint
(`trials < 2 * cut`), `(∑_{j = cut}^{trials} p(j)) * (2 * centralBinom trials) ≤ p(cut)`. -/
theorem upperTailSum_mul_double_centralBinom_le {trials cut : ℕ} (hAboveHalf : trials < 2 * cut) :
    (∑ pos ∈ Finset.Icc cut trials, binomProb trials (pos : ℤ)) * (2 * centralBinom trials) ≤
      binomProb trials (cut : ℤ) := by
  by_cases hGt : trials < cut
  · have hEmpty : Finset.Icc cut trials = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty, zero_mul]
    exact binomProb_nonneg trials (cut : ℤ)
  · have hBaseLe : trials / 2 + 1 ≤ cut := by omega
    have hCutLe : cut ≤ trials := by omega
    induction hBaseLe with
    | refl => exact upperTailSum_mul_double_centralBinom_base trials
    | @step val hLeVal ih =>
      have hLeValNat : trials / 2 + 1 ≤ val := hLeVal
      have hValLt : val < trials := by omega
      have hIndHyp := ih (by omega) (by omega) (by omega)
      have hAnti := millsRatio_antitone hValLt
      have hValPos : 0 < binomProb trials (val : ℤ) := binomProb_pos (by omega) (by omega)
      have hSuccNonneg : 0 ≤ binomProb trials ((val + 1 : ℕ) : ℤ) := binomProb_nonneg _ _
      have hBPos : 0 < 2 * centralBinom trials := by
        have := centralBinom_pos trials
        linarith
      have hMul :
          binomProb trials (val : ℤ) *
            ((∑ pos ∈ Finset.Icc (val + 1) trials, binomProb trials (pos : ℤ)) *
              (2 * centralBinom trials)) ≤
          binomProb trials (val : ℤ) * binomProb trials ((val + 1 : ℕ) : ℤ) := by
        calc
          binomProb trials (val : ℤ) *
              ((∑ pos ∈ Finset.Icc (val + 1) trials, binomProb trials (pos : ℤ)) *
                (2 * centralBinom trials))
              = (binomProb trials (val : ℤ) *
                  ∑ pos ∈ Finset.Icc (val + 1) trials, binomProb trials (pos : ℤ)) *
                  (2 * centralBinom trials) := by ring
          _ ≤ (binomProb trials ((val + 1 : ℕ) : ℤ) *
                  ∑ pos ∈ Finset.Icc val trials, binomProb trials (pos : ℤ)) *
                  (2 * centralBinom trials) := by nlinarith
          _ = binomProb trials ((val + 1 : ℕ) : ℤ) *
                ((∑ pos ∈ Finset.Icc val trials, binomProb trials (pos : ℤ)) *
                  (2 * centralBinom trials)) := by ring
          _ ≤ binomProb trials ((val + 1 : ℕ) : ℤ) * binomProb trials (val : ℤ) := by nlinarith
          _ = binomProb trials (val : ℤ) * binomProb trials ((val + 1 : ℕ) : ℤ) := by ring
      nlinarith

end TruthMines.Results.StochasticVotingAcyclicity
