/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.RealAGM.RootChart
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Certified convergence of the real AGM ratio from arbitrary positive starting values -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

open WeierstrassCurve
open Filter
open scoped Matrix Topology BigOperators NNReal
open TateKummer

noncomputable section

/-- Mathlib’s geometric and arithmetic AGM pair, with the original pair at index zero. -/
def agmPair (b a : ℝ≥0) : ℕ → ℝ≥0 × ℝ≥0
  | 0 => (b,a)
  | n+1 => NNReal.agmSequences b a n

/-- The arithmetic component of Mathlib’s AGM sequence, reindexed to retain the initial value. -/
def aStage (b a : ℝ≥0) (n : ℕ) : ℝ := (agmPair b a n).2

/-- The geometric component of Mathlib’s AGM sequence, reindexed to retain the initial value. -/
def bStage (b a : ℝ≥0) (n : ℕ) : ℝ := (agmPair b a n).1

/-- The arithmetic step of the reindexed AGM. -/
theorem aStage_succ (b a : ℝ≥0) (n : ℕ) :
    aStage b a (n+1) = (aStage b a n+bStage b a n)/2 := by
  cases n with
  | zero => simp [aStage,bStage,agmPair,add_comm]
  | succ n => simp [aStage,bStage,agmPair,NNReal.agmSequences_succ',add_comm]

/-- The geometric step of the reindexed AGM. -/
theorem bStage_succ (b a : ℝ≥0) (n : ℕ) :
    bStage b a (n+1) = Real.sqrt (aStage b a n*bStage b a n) := by
  cases n with
  | zero => simp [aStage,bStage,agmPair,mul_comm]
  | succ n => simp [aStage,bStage,agmPair,NNReal.agmSequences_succ',mul_comm]

/-- Positive strictly ordered input remains positive and strictly ordered. -/
theorem bStage_pos_lt (b a : ℝ≥0) (hb : 0 < b) (hba : b < a) (n : ℕ) :
    0 < bStage b a n ∧ bStage b a n < aStage b a n := by
  cases n with
  | zero => exact ⟨hb,hba⟩
  | succ n =>
    have ha : 0 < a := hb.trans hba
    have h0 : 0 < (NNReal.agmSequences b a 0).1 := by
      simp only [NNReal.agmSequences_zero]
      positivity
    have h1 : 0 < (NNReal.agmSequences b a n).1 :=
      h0.trans_le (NNReal.agmSequences_fst_monotone (Nat.zero_le n))
    have h2 := NNReal.agmSequences_fst_lt_snd_of_ne hba.ne n n
    exact ⟨h1,h2⟩

/-- The arithmetic-to-geometric ratio at a step of the AGM. -/
def stageRatio (b a : ℝ≥0) (n : ℕ) : ℝ := aStage b a n / bStage b a n

private theorem stepRatioPoly (q : ℝ) (hq : 1 ≤ q) :
    1 ≤ (q ^ 2 + 1)/(2*q) ∧
    (q ^ 2 + 1)/(2*q) ≤ q ∧
    (q ^ 2 + 1)/(2*q)-1 ≤ (q ^ 2 - 1)^2/8 := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hp : 0 < 2*q := by positivity
  have hq2 : 1 ≤ q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ q+1 by positivity)]
  refine ⟨(le_div_iff₀ hp).2 (by nlinarith [sq_nonneg (q-1)]),
    (div_le_iff₀ hp).2 (by nlinarith),?_⟩
  have hm : (q ^ 2 + 1)/(2*q)-1 = (q-1)^2/(2*q) := by field_simp; ring
  rw [hm]
  calc
    _ ≤ (q-1)^2/2 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    _ = ((q-1)^2 * 4)/8 := by ring
    _ ≤ ((q-1)^2*(q+1)^2)/8 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (q-1)]) (sq_nonneg _)
    _ = _ := by ring

private theorem realStageRatio_contract (b a : ℝ≥0) (hb : 0 < b) (hba : b < a) (n : ℕ) :
    1 ≤ stageRatio b a (n+1) ∧
    stageRatio b a (n+1)^2 ≤ stageRatio b a n ∧
    stageRatio b a (n+1)-1 ≤ (stageRatio b a n-1)^2/8 := by
  obtain ⟨hB,hbaN⟩ := bStage_pos_lt b a hb hba n
  have hA : 0 < aStage b a n := hB.trans hbaN
  let q := Real.sqrt (stageRatio b a n)
  have hR : 1 ≤ stageRatio b a n := (le_div_iff₀ hB).mpr (by simpa using hbaN.le)
  have hq : 1 ≤ q := by
    change 1 ≤ Real.sqrt (stageRatio b a n)
    exact (Real.le_sqrt (by norm_num) (zero_le_one.trans hR)).2 (by simpa using hR)
  have hq2 : q^2 = stageRatio b a n := Real.sq_sqrt (zero_le_one.trans hR)
  have hAq : aStage b a n = q^2*bStage b a n :=
    ((eq_div_iff hB.ne').mp hq2).symm
  have hBQ : bStage b a (n+1) = q*bStage b a n := by
    rw [bStage_succ,hAq]
    rw [show q^2*bStage b a n*bStage b a n = (q*bStage b a n)^2 by ring,
      Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg (zero_le_one.trans hq) hB.le)]
  have hRQ : stageRatio b a (n+1) = (q^2+1)/(2*q) := by
    rw [stageRatio,aStage_succ,hBQ,hAq]
    have hqp : 0 < q := zero_lt_one.trans_le hq
    field_simp [hB.ne',hqp.ne']
  obtain ⟨h0,h1,h2⟩ := stepRatioPoly q hq
  rw [hRQ, ← hq2]
  exact ⟨h0,pow_le_pow_left₀ (zero_le_one.trans h0) h1 2,h2⟩

private theorem agmRatio_power_le (b a : ℝ≥0) (hb : 0 < b) (hba : b < a) (n : ℕ) :
    stageRatio b a n^(2^n : ℕ) ≤ stageRatio b a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := realStageRatio_contract b a hb hba n
    rw [show (2 : ℕ)^(n+1) = 2 * 2 ^ n by rw [pow_succ'],pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hp.2.1 _).trans ih

private theorem agmRatio_after_burnin (b a : ℝ≥0) (hb : 0 < b) (hba : b < a) (m k : ℕ)
    (h : stageRatio b a m ≤ 2) :
    stageRatio b a (m+k)-1 ≤ 8*(1/8 : ℝ)^(2^k : ℕ) := by
  induction k with
  | zero => norm_num; linarith
  | succ k ih =>
    have hv := realStageRatio_contract b a hb hba (m+k)
    rw [Nat.add_succ]
    have hn : 0 ≤ stageRatio b a (m+k)-1 := by
      obtain ⟨hB,hBA⟩ := bStage_pos_lt b a hb hba (m+k)
      exact sub_nonneg.mpr ((le_div_iff₀ hB).mpr (by simpa using hBA.le))
    calc
      _ ≤ (stageRatio b a (m+k)-1)^2/8 := hv.2.2
      _ ≤ (8*(1/8 : ℝ)^(2^k : ℕ))^2/8 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hn ih 2) (by norm_num)
      _ = _ := by rw [show (2 : ℕ)^(k+1) = 2 ^ k * 2 by rw [pow_succ],pow_mul]; ring

/-- The Bost–Mestre Weierstrass equation at a step of Mathlib’s AGM. -/
abbrev stageModel (b a : ℝ≥0) (n : ℕ) : WeierstrassCurve ℝ :=
  splitModel (aStage b a n) (bStage b a n)

/-- Every stage of the strictly ordered AGM chain is a genuine elliptic curve. -/
theorem stageModel_isElliptic (b a : ℝ≥0) (hb : 0 < b) (hba : b < a) (n : ℕ) :
    (stageModel b a n).IsElliptic :=
  splitProper _ _ (bStage_pos_lt b a hb hba n).1 (bStage_pos_lt b a hb hba n).2

/-- The certified local-height truncation allowance at a given step. -/
def agmError (b a : ℝ≥0) (N : ℕ) : ℝ :=
  (4/3 : ℝ)*(2:ℝ)^N*(stageRatio b a N-1)

/-- A bound on the input ratio certifies entry to the quadratic regime. -/
theorem stageRatio_le_two_of_initial_bound (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (m : ℕ) (h : stageRatio b a 0 ≤ (2:ℝ)^(2^m : ℕ)) :
    stageRatio b a m ≤ 2 := by
  by_contra! hg
  have h1 : (2:ℝ)^(2^m : ℕ) < stageRatio b a m^(2^m : ℕ) :=
    pow_lt_pow_left₀ hg (by norm_num) (pow_ne_zero _ (by decide))
  exact (lt_irrefl _) (h1.trans_le ((agmRatio_power_le b a hb hba m).trans h))

/-- Every initial AGM ratio satisfies the explicit sufficient burn-in bound at some index. -/
theorem stageRatio_initial_bound_exists (b a : ℝ≥0) :
    ∃ m : ℕ, stageRatio b a 0 ≤ (2:ℝ)^(2^m : ℕ) := by
  obtain ⟨m,h⟩ := pow_unbounded_of_one_lt (stageRatio b a 0) (by norm_num : (1:ℝ)<2)
  have h0 : (2:ℝ)^m ≤ (2:ℝ)^(2^m : ℕ) :=
    pow_le_pow_right₀ (by norm_num) m.lt_two_pow_self.le
  exact ⟨m, h.le.trans h0⟩

/-- The local-height allowance is doubly exponentially small after the AGM ratio reaches two. -/
theorem agmError_after_burnin (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (m k : ℕ) (hm : stageRatio b a m ≤ 2) :
    agmError b a (m+k) ≤ (32/3:ℝ)*(2:ℝ)^(m+k)*(1/8:ℝ)^(2^k : ℕ) := by
  have h := agmRatio_after_burnin b a hb hba m k hm
  unfold agmError
  calc
    _ ≤ (4/3:ℝ)*(2:ℝ)^(m+k)*(8*(1/8:ℝ)^(2^k : ℕ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- For every positive tolerance there is a stage below it. -/
theorem agmError_small (b a : ℝ≥0) (hb : 0 < b) (hba : b < a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, agmError b a N ≤ ε := by
  obtain ⟨m,hm₀⟩ := stageRatio_initial_bound_exists b a
  have hm := stageRatio_le_two_of_initial_bound b a hb hba m hm₀
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) < 1)).const_mul
      ((32/3 : ℝ)*(2:ℝ)^m)
  have he := hl.eventually (gt_mem_nhds (show ((32/3:ℝ)*2^m)*0 < ε by simpa using hε))
  obtain ⟨k,hk⟩ := eventually_atTop.mp he
  refine ⟨m+k,?_⟩
  calc
    _ ≤ (32/3:ℝ)*2^(m+k)*(1/8:ℝ)^(2^k : ℕ) := agmError_after_burnin b a hb hba m k hm
    _ ≤ (32/3:ℝ)*2^(m+k)*(1/8:ℝ)^k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) k.lt_two_pow_self.le)
        (by positivity)
    _ = ((32/3:ℝ)*2^m)*(1/4:ℝ)^k := by
      rw [pow_add]
      rw [show (1/4:ℝ)^k= (2*(1/8:ℝ))^k by norm_num, mul_pow]
      ring
    _ ≤ ε := (hk k le_rfl).le

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.RealAGM

end
