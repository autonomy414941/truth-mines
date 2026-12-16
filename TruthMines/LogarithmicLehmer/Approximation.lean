module

public import TruthMines.LogarithmicLehmer.Parseval

/-!
# Small-norm polynomial multiples with a prescribed initial segment
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

variable {R : ℂ[X]} {b : ℂ} {m : ℕ}

def Starts (N : ℕ) (P : ℂ[X]) := ∀ n ≤ N, P.coeff n = (1:ℂ[X]).coeff n

/-- At every accuracy one may prescribe any finite prefix of 1. -/
def Approx (R : ℂ[X]) :=
  ∀ (N : ℕ) (u : ℝ), 1 < u → ∃ P : ℂ[X], R ∣ P ∧ Starts N P ∧ squares P ≤ u

theorem approx_one : Approx 1 := by
  intro N u hu
  exact ⟨1,one_dvd _,fun _ _ => rfl,by
    simpa [squares,sum_sq_norm_coeff_eq_circleAverage,Real.circleAverage_const] using hu.le⟩

theorem Approx.scale (h : Approx R) {a : ℂ} (ha : a ≠ 0) : Approx (C a * R) := by
  intro N u hu
  obtain ⟨P,hP,h₀,he⟩ := h N u hu
  exact ⟨P,by
    simpa only [one_mul] using mul_dvd_mul
      ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd : C a ∣ (1:ℂ[X])) hP,h₀,he⟩

/-- Every new translate lies past the desired prefix and the previous
translates. Its value at b removes exactly 1/m from the multiplier. -/
private theorem translates (hb : 1 ≤ ‖b‖) (hm : 0 < m) (P : ℂ[X]) (N t : ℕ) :
    ∃ U : ℂ[X], U.eval b = 1 - (t:ℂ) / m ∧
      (∀ i ≤ N, (U*P).coeff i = P.coeff i) ∧
      squares (U*P) ≤ squares P + t * ((1/(m:ℝ))^2 * squares P) := by
  induction t with
  | zero => exact ⟨1,by simp,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨U,hu,h₀,he⟩ := ih
    let d := N + (U*P).natDegree + 1
    let c := -((1:ℂ)/m) / b^d
    have hn : b ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hb)
    have hc : ‖c‖ ≤ 1/(m:ℝ) := by
      rw [show c = -((1:ℂ)/m) / b^d from rfl,norm_div,norm_neg,norm_div,norm_one,
        Complex.norm_natCast,norm_pow]
      exact div_le_self (by positivity) (one_le_pow₀ hb)
    refine ⟨U + C c * X^d,?_,?_,?_⟩
    · rw [eval_add,eval_mul,eval_C,eval_pow,eval_X,hu,
        show c * b^d = -(1:ℂ)/m by unfold c; rw [div_mul_cancel₀ _ (pow_ne_zero d hn),neg_div],
        Nat.cast_succ]
      ring
    · intro i hi
      have hh : ¬d ≤ i := by unfold d; omega
      rw [add_mul,coeff_add,h₀ i hi,mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_right hh,
        mul_zero,add_zero]
    · have hlt : (U*P).natDegree < d := by unfold d; omega
      rw [add_mul,separated hlt,Nat.cast_succ]
      linarith only [he,mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hc 2) (squares_nonneg P)]

theorem Approx.adjoin (h : Approx R) (hb : 1 ≤ ‖b‖) : Approx ((X-C b)*R) := by
  intro N u hu
  obtain ⟨P,hP,h₀,he⟩ := h N ((1+u)/2) (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt ((1+u)/(u-1))
  have hs : 0 < (m:ℝ) := lt_trans (div_pos (by linarith) (by linarith)) hm
  obtain ⟨U,hb',hv,ht⟩ := translates hb (Nat.cast_pos.mp hs) P N m
  have hd : X-C b ∣ U := dvd_iff_isRoot.mpr (by
    rw [IsRoot,hb',div_self (by exact_mod_cast (Nat.cast_pos.mp hs).ne'),sub_self])
  refine ⟨U*P,mul_dvd_mul hd hP,fun i hi => (hv i hi).trans (h₀ i hi),ht.trans ?_⟩
  rw [show (m:ℝ)*((1/(m:ℝ))^2 * squares P) = squares P / m by field_simp]
  have hr := (div_lt_iff₀ (by linarith : 0 < u-1)).mp hm
  have hh : squares P / m ≤ (u-1)/2 := (div_le_iff₀ hs).mpr (by linarith)
  linarith

end TruthMines.LogarithmicLehmer
