module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode

/-!
# Decay of thermal trace ratios from a subdominant eigenvalue bound
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : ThermalTransfer H)

/-- The relative trace of the excited spectrum on a fixed spatial box. -/
def excess (p : ℕ) (i : T.Index) : ℝ := T.Z p / T.value i ^ p - 1

theorem excess_nonneg {i : T.Index} (hi : 0 < T.value i) {p : ℕ} (hp : 0 < p) :
    0 ≤ T.excess p i := by
  apply sub_nonneg.mpr
  apply (one_le_div (pow_pos hi _)).mpr
  exact le_hasSum (T.powers p hp) i (fun j _ => pow_nonneg (T.nonneg j) _)

theorem excess_le_defect {i : T.Index} (hi : 0 < T.value i)
    (htop : ∀ j, T.value j ≤ T.value i) {p : ℕ} (hp : 0 < p) :
    T.excess p i ≤ T.defect p := by
  have h : T.Z (2*p) ≤ T.Z p * T.value i ^ p := by
    refine hasSum_le (fun j => ?_) (T.powers (2*p) (by omega))
      ((T.powers p hp).mul_right (T.value i ^ p))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (T.nonneg _) (htop _) p)
      (pow_nonneg (T.nonneg _) _)
  unfold excess defect
  refine sub_le_sub ?_ le_rfl
  rw [div_le_div_iff₀ (pow_pos hi _) (T.pos _ (by omega)), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (T.pos _ hp).le

theorem defect_le_excess {i : T.Index} (hi : 0 < T.value i) {p : ℕ} (hp : 0 < p) :
    T.defect p ≤ (2 + T.excess p i) * T.excess p i := by
  have h : (T.value i ^ p)^2 ≤ T.Z (2*p) := by
    rw [← pow_mul, Nat.mul_comm]
    exact le_hasSum (T.powers (2*p) (by omega)) i (fun j _ => pow_nonneg (T.nonneg j) _)
  unfold defect
  refine (sub_le_sub (div_le_div_of_nonneg_left (sq_nonneg (T.Z p))
    (pow_pos (pow_pos hi p) 2) h) (le_refl 1)).trans_eq ?_
  rw [← div_pow, excess]
  ring

theorem excess_decay {i : T.Index} (hi : 0 < T.value i)
    {b : ℝ} (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    T.excess (p+n) i ≤ b^n * T.excess p i := by
  classical
  have hs (r : ℕ) (hr : 0 < r) :
      HasSum (fun j => if j = i then 0 else (T.value j / T.value i)^r) (T.excess r i) := by
    have he := hasSum_ite_sub_hasSum ((T.powers r hr).div_const (T.value i ^ r)) i
    simpa only [excess, div_pow, div_self (pow_pos hi r).ne'] using he
  refine hasSum_le (fun j => ?_) (hs _ (by omega)) ((hs _ hp).mul_left _)
  by_cases hj : j = i
  · simp only [ite_eq_left hj, mul_zero, le_refl]
  rw [ite_eq_right hj, ite_eq_right hj, pow_add, mul_comm]
  have hv := div_nonneg (T.nonneg j) hi.le
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv ((div_le_iff₀ hi).mpr (hrest j hj)) n)
    (pow_nonneg hv p)

/-- Period extension on one spatial volume, without a multiplicity factor
or a finite-rank cutoff. -/
theorem defect_decay {i : T.Index} (hi : 0 < T.value i)
    (htop : ∀ j, T.value j ≤ T.value i) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hrest : ∀ j, j ≠ i → T.value j ≤ b * T.value i)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    T.defect (p+n) ≤ (2 + T.defect p) * (b^n * T.defect p) := by
  have he := (T.excess_decay hi hrest hp n).trans
    (mul_le_mul_of_nonneg_left (T.excess_le_defect hi htop hp) (pow_nonneg hb _))
  have he' := he.trans (mul_le_of_le_one_left (T.defect_nonneg hp) (pow_le_one₀ hb hb'))
  exact (T.defect_le_excess hi (by omega : 0 < p+n)).trans
    (mul_le_mul (add_le_add le_rfl he') he (T.excess_nonneg hi (by omega))
      (add_nonneg (by norm_num) (T.defect_nonneg hp)))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer
