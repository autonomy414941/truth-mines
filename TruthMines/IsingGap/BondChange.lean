module

public import TruthMines.IsingGap.BondResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Changing one coupling tilts the Gibbs weights by an affine function
of the product of the two spins. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Add t to the two symmetric entries for the edge {i,j}. -/
def strengthen (J : Bonds V) (i j : V) (t : ℝ) : Bonds V := fun a b =>
  J a b + (if a = i ∧ b = j then t else 0) + (if a = j ∧ b = i then t else 0)

variable {J : Bonds V} {i j : V} {t s : ℝ}

omit [Fintype V] in
theorem Ferromagnetic.strengthen (hJ : Ferromagnetic J) (hne : i ≠ j) (ht : 0 ≤ t) :
    Ferromagnetic (strengthen J i j t) := by
  constructor
  · intro a b
    simp only [IsingGap.strengthen, hJ.symm a b, show (b = i ∧ a = j) ↔ (a = j ∧ b = i) from and_comm,
      show (b = j ∧ a = i) ↔ (a = i ∧ b = j) from and_comm]
    ring
  · intro a
    by_cases h : a = i
    · subst a; simp [IsingGap.strengthen, hJ.diag, hne]
    · simp [IsingGap.strengthen, hJ.diag, h]
  · intro a b
    unfold IsingGap.strengthen
    split_ifs <;> linarith [hJ.nonneg a b]

theorem log_strengthen (J : Bonds V) (i j : V) (t : ℝ) (x : State V) :
    logWeight (strengthen J i j t) x = logWeight J x + bond i j x * t := by
  have he (k : V) : fieldAt (strengthen J i j t) k x = fieldAt J k x +
      (if k = i then t * spin j x else 0) + (if k = j then t * spin i x else 0) := by
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp only [fieldAt, strengthen, hi, hj, add_mul, sum_add_distrib, ite_mul, zero_mul,
        true_and, false_and, ↓reduceIte, sum_const_zero, sum_ite_eq', mem_univ]
    all_goals simp_all
  simp only [logWeight, he, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte, bond, Pi.mul_apply]
  ring

theorem gibbs_strengthen (J : Bonds V) (i j : V) (t : ℝ) (x : State V) :
    gibbs (strengthen J i j t) x =
      Real.cosh t * (gibbs J x + Real.tanh t * (gibbs J x * bond i j x)) := by
  rw [gibbs, log_strengthen, Real.exp_add, exp_spin _ _ (by simp [bond, abs_mul]), gibbs]
  ring

theorem pairing_strengthen (J : Bonds V) (i j : V) (t : ℝ) (f g : Obs V) :
    pairing (strengthen J i j t) f g =
      Real.cosh t * (pairing J f g + Real.tanh t * pairing J (bond i j * f) g) := by
  simp only [pairing, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [gibbs_strengthen, Pi.mul_apply]
  ring

theorem tanh_pos (h : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by positivity)

theorem tanh_lt (h : s < t) : Real.tanh s < Real.tanh t := by
  have hb : |Real.tanh t * Real.tanh s| < 1 := by
    rw [abs_mul]
    simpa using mul_lt_mul_of_nonneg_of_pos (Real.abs_tanh_lt_one t)
      (Real.abs_tanh_lt_one s).le (abs_nonneg _) zero_lt_one
  rw [← sub_pos, tanh_difference]
  exact mul_pos (tanh_pos (sub_pos.mpr h)) (sub_pos.mpr (abs_lt.mp hb).2)

theorem tanh_le (h : s ≤ t) : Real.tanh s ≤ Real.tanh t :=
  h.eq_or_lt.elim (fun e => (congrArg _ e).le) (fun u => (tanh_lt u).le)

theorem pairing_growth (J : Bonds V) (i j : V) (f : Obs V) (ht : 0 ≤ t) :
    pairing (strengthen J i j t) f f ≤ Real.cosh t * (2 * pairing J f f) := by
  have hb : pairing J (bond i j * f) f ≤ pairing J f f := by
    apply sum_le_sum
    intro x _
    have hl : bond i j x ≤ 1 := (le_abs_self _).trans (by simp [bond, abs_mul])
    rw [Pi.mul_apply]
    linarith [mul_le_mul_of_nonneg_right hl (mul_nonneg (gibbs_pos J x).le (mul_self_nonneg (f x)))]
  rw [pairing_strengthen]
  apply mul_le_mul_of_nonneg_left _ (Real.cosh_pos t).le
  linarith [mul_le_mul_of_nonneg_left hb (tanh_nonneg ht),
    mul_le_mul_of_nonneg_right (Real.tanh_lt_one t).le (pairing_nonneg J f)]

end TruthMines.IsingGap
