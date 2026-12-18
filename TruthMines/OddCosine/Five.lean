module

public import TruthMines.OddCosine.Rate
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Explicit rate bound `0.356262` bits per coordinate for binary five-subset-sum designs
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddCosine

open Real
open TruthMines.Core.InformationTheory.SubsetSum TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

private theorem sqrt_five_bounds : 2.2360679774 < √5 ∧ √5 < 2.2360679776 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360679774)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.2360679776)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem rCos_three_eq : rCos 3 = (√5 - 1) / 2 := by
  unfold rCos
  change 1 / (2 * Real.cos (π / 5)) = (√5 - 1) / 2
  rw [Real.cos_pi_div_five]
  have hpos : 0 < 1 + √5 := by linarith [sqrt_five_bounds.1]
  have hsq : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  field_simp [hpos.ne']
  nlinarith

private theorem rCos_three_bounds : 0.6180339887 < rCos 3 ∧ rCos 3 < 0.6180339888 := by
  rw [rCos_three_eq]
  have h := sqrt_five_bounds
  constructor <;> linarith

private theorem log_LCos_three : 0.655990843 ≤ log (LCos 3) ∧ log (LCos 3) ≤ 0.655990848 := by
  have hlo := log_lower (n := 1927050983) (d := 1000000000) (x := 655990843) (by decide +kernel)
  have hhi := log_upper (n := 1927050984) (d := 1000000000) (x := 655990848) (by decide +kernel)
  have h1 : (1927050983 : ℝ) / 1000000000 ≤ LCos 3 := by
    unfold LCos
    push_cast
    linarith [rCos_three_bounds.1]
  have h2 : LCos 3 ≤ (1927050984 : ℝ) / 1000000000 := by
    unfold LCos
    push_cast
    linarith [rCos_three_bounds.2]
  norm_num [Grid.val, Grid.scale] at hlo hhi h1 h2 ⊢
  exact ⟨hlo.trans (log_le_log (by norm_num) h1),
    (log_le_log (LCos_pos (by decide : 1 ≤ 3)) h2).trans hhi⟩

private theorem log_base_three_upper : log (base 3) ≤ 1.163150811 := by
  have hbase : base 3 = (16 : ℝ) / 5 := by norm_num [base, Nat.choose]
  have hhi := log_upper (n := 16) (d := 5) (x := 1163150811) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hhi
  rw [hbase]
  linarith

private theorem SCos_three_upper : SCos 3 ≤ 0.767142168 := by
  have hbeta : betaCos 3 ≤ 0.160357457 := by
    have hr := rCos_pos (by decide : 1 ≤ 3)
    unfold betaCos
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [rCos_three_bounds.2]
  have htilt : tilt 3 = log 2 := by
    unfold tilt
    norm_num
  have hlog2 := log_upper (n := 2) (d := 1) (x := 693147182) (by decide +kernel)
  norm_num [Grid.val, Grid.scale] at hlog2
  have hmul := mul_le_mul hbeta (htilt.le.trans hlog2)
    (tilt_pos (by decide : 2 ≤ 3)).le (by norm_num)
  unfold SCos
  linarith [log_LCos_three.2]

/-- Distinguishing all five-element subsets of a binary code by their coordinatewise
integer sums forces an asymptotic rate at most `0.356262` bits per coordinate. -/
theorem five_design_rate :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests 5 f → (Fintype.card A : ℝ) ≤ exp ((n : ℝ) * (0.356262 * log 2)) := by
  have hs : 2 ≤ 3 := by decide
  have hrate : oddCosineBound 3 < 0.356262 * log 2 := by
    have hlog2 := log_lower (n := 2) (d := 1) (x := 693147180) (by decide +kernel)
    norm_num [Grid.val, Grid.scale] at hlog2
    have hSpos := SCos_pos hs
    have hLlog := log_LCos_three.1
    have hB := log_base_three_upper
    have hSup := SCos_three_upper
    unfold oddCosineBound
    push_cast
    apply max_lt
    · have hden : 0 < (3 : ℝ) * SCos 3 + ((3 : ℝ) - 1) * log (LCos 3) := by linarith
      rw [div_lt_iff₀ hden]
      nlinarith
    · linarith
  simpa using odd_cosine_rate hs hrate

end TruthMines.OddCosine
