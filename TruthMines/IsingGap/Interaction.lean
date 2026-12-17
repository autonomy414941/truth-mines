module

public import TruthMines.IsingGap.Cube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Symmetric zero-diagonal couplings describe arbitrary finite interaction
graphs. The single-site conditional mean is tanh of the local field. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.IsingGap

variable {V : Type*}

abbrev Bonds (V : Type*) := V → V → ℝ

structure Ferromagnetic (J : Bonds V) : Prop where
  symm : ∀ i j, J i j = J j i
  diag : ∀ i, J i i = 0
  nonneg : ∀ i j, 0 ≤ J i j

def strength (J : Bonds V) (i j : V) := Real.tanh (J i j)

theorem tanh_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ Real.tanh a := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

theorem Ferromagnetic.strength_nonneg {J : Bonds V} (h : Ferromagnetic J) (i j : V) :
    0 ≤ strength J i j := tanh_nonneg (h.nonneg i j)

theorem tanh_difference (a b : ℝ) :
    Real.tanh a - Real.tanh b = Real.tanh (a - b) * (1 - Real.tanh a * Real.tanh b) := by
  simp only [Real.tanh_eq_sinh_div_cosh]
  have ha := Real.cosh_pos a
  have hb := Real.cosh_pos b
  have hc := Real.cosh_pos (a - b)
  field_simp
  rw [Real.sinh_sub, Real.cosh_sub]

private theorem tanh_twice (a : ℝ) :
    Real.tanh (2 * a) / 2 = Real.tanh a / (1 + Real.tanh a ^ 2) := by
  have h := tanh_difference a (-a)
  rw [Real.tanh_neg, show a - -a = 2 * a by ring] at h
  field_simp
  linarith

variable [Fintype V]

def fieldAt (J : Bonds V) (i : V) (x : State V) := ∑ j, J i j * spin j x

def bias (J : Bonds V) (i : V) : Obs V := fun x => Real.tanh (fieldAt J i x)

theorem bias_abs (J : Bonds V) (i : V) (x : State V) : |bias J i x| < 1 :=
  Real.abs_tanh_lt_one _

theorem bias_rev (J : Bonds V) (i : V) (x : State V) : bias J i (rev x) = -bias J i x := by
  simp [bias, fieldAt, sum_neg_distrib]

variable [DecidableEq V]

theorem field_flip (J : Bonds V) (i j : V) (x : State V) :
    fieldAt J i x - fieldAt J i (flipAt j x) = 2 * J i j * spin j x := by
  rw [fieldAt, fieldAt, ← sum_sub_distrib, sum_eq_single j]
  · rw [spin_flip]; ring
  · intro k _ h
    rw [spin_other (Ne.symm h), sub_self]
  · simp

theorem Ferromagnetic.bias_flip {J : Bonds V} (h : Ferromagnetic J) (i : V) (x : State V) :
    bias J i (flipAt i x) = bias J i x := by
  have he := field_flip J i i x
  rw [h.diag] at he
  exact congrArg Real.tanh (by linarith : fieldAt J i (flipAt i x) = fieldAt J i x)

omit [Fintype V] [DecidableEq V] in
theorem spin_tanh (i : V) (x : State V) (a : ℝ) :
    Real.tanh (a * spin i x) = spin i x * Real.tanh a := by
  unfold spin
  split <;> simp [Real.tanh_neg]

theorem diff_bias (J : Bonds V) (i j : V) :
    diff j (bias J i) = (strength J i j / (1 + strength J i j ^ 2)) •
      (1 - bias J i * refl j (bias J i)) := by
  ext x
  simp only [diff_apply, bias, refl, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, Pi.mul_apply,
    smul_eq_mul, strength]
  rw [tanh_difference, field_flip, spin_tanh, ← tanh_twice (J i j)]
  unfold spin
  split <;> ring

end TruthMines.IsingGap
