module

public import TruthMines.Results.IsingGap.Interaction
public import TruthMines.Results.IsingGap.Multipliers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Product representation of the conditional bias, allowing weighted
estimates by finite algebra without power-series truncation. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V]

def localFactor (J : Bonds V) (i : V) (a : ℝ) (j : V) :=
  (a * strength J i j) • (spin i * spin j)

def productAt (J : Bonds V) (i : V) (a : ℝ) :=
  ∏ j, (1 + localFactor J i a j)

theorem exp_spin (a s : ℝ) (hs : |s| = 1) :
    Real.exp (s * a) = Real.cosh a * (1 + s * Real.tanh a) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos a
  rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
  rcases eq_or_eq_neg_of_abs_eq (show |s| = |(1 : ℝ)| by simpa) with h | h <;>
    rw [h, Real.cosh_eq, Real.sinh_eq] <;> simp <;> ring

private theorem product_exp (J : Bonds V) (i : V) (x : State V) {a : ℝ} (ha : |a| = 1) :
    (∏ j, Real.cosh (J i j)) * productAt J i a x =
      Real.exp (a * spin i x * fieldAt J i x) := by
  simp only [productAt, Finset.prod_apply, Pi.add_apply, Pi.one_apply,
    localFactor, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, strength,
    ← prod_mul_distrib, fieldAt, mul_sum, Real.exp_sum]
  apply prod_congr rfl
  intro j _
  rw [show a * spin i x * (J i j * spin j x) = (a * spin i x * spin j x) * J i j by ring,
    exp_spin _ _ (by simp [abs_mul, ha])]
  ring

theorem product_identity (J : Bonds V) (i : V) :
    (productAt J i 1 + productAt J i (-1)) * (spin i * bias J i) =
      productAt J i 1 - productAt J i (-1) := by
  ext x
  have hc := prod_pos (s := univ) (fun j _ => Real.cosh_pos (J i j))
  apply (mul_left_cancel₀ hc.ne')
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  have hp := product_exp J i x (show |(1 : ℝ)| = 1 by simp)
  have hn := product_exp J i x (show |(-1 : ℝ)| = 1 by simp)
  rw [← mul_assoc, mul_add, mul_sub, hp, hn]
  simp only [one_mul, neg_mul, bias]
  rw [← spin_tanh, mul_comm (fieldAt J i x), Real.tanh_eq]
  exact mul_div_cancel₀ _ (by positivity)

end TruthMines.Results.IsingGap
