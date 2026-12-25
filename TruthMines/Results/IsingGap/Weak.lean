module

public import TruthMines.Results.IsingGap.SlowMode
public import TruthMines.Results.IsingGap.Differentiated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform high-temperature hypothesis. Only the background must
satisfy this condition. The additional interaction can be arbitrarily
strong. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {J : Bonds V}

theorem mass_flat (f : Obs V) (x : State V) : |f x| ≤ mass (fun _ => 1) f := by
  calc
    _ = |∑ S, coeff f S * word S x| := by rw [expansion]
    _ ≤ ∑ S, |coeff f S * word S x| := abs_sum_le_sum_abs ..
    _ = _ := by simp [mass, abs_mul, word_abs]

theorem Weak.bias_bound (h : Weak J) (hJ : Ferromagnetic J) (i : V) (x : State V) :
    |bias J i x| ≤ 1 / 10 := by
  have hh := multiplier_small hJ (flat_controlled h) i 1
  rw [mul_one, show mass (fun _ => 1) (1 : Obs V) = 1 by
    simp [mass, coeff_one, apply_ite abs]] at hh
  simpa [multiplier, abs_mul] using (mass_flat _ x).trans hh

theorem Weak.increment_lower (h : Weak J) (hJ : Ferromagnetic J) (i j : V) (x : State V) :
    strength J j i / 4 ≤ diff i (bias J j) x := by
  have ht := hJ.strength_nonneg j i
  have ht' : strength J j i < 1 := Real.tanh_lt_one _
  have hb : strength J j i / 2 ≤ strength J j i / (1 + strength J j i ^ 2) :=
    div_le_div_of_nonneg_left ht (by positivity) (by nlinarith)
  have he := mul_le_mul (h.bias_bound hJ j x) (h.bias_bound hJ j (flipAt i x))
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at he
  rw [diff_bias, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, refl]
  have h' : (1 : ℝ) / 2 ≤ 1 - bias J j x * bias J j (flipAt i x) := by
    linarith [(abs_le.mp he).2]
  linarith [mul_le_mul hb h' (by norm_num) (by positivity)]

end TruthMines.Results.IsingGap
