import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scale comparison in Growth.md. Here d is the positive cube root
of one plus the squared loss. The functions P and F are primitives
of the exponential weight and of the quantity being tested against
the delayed estimate, respectively.
-/

open Set Real

namespace RadialRegularity
noncomputable section

theorem cubic {c d z : ℝ} (hd : 1 ≤ d) (hz : 0 ≤ z)
    (h : c ≤ z + 4*d^3*z^3) :
    min 1 (c/5) ≤ d * min 1 z := by
  by_cases h₁ : 1 ≤ z
  · rw [min_eq_left h₁, mul_one]
    exact (min_le_left _ _).trans hd
  rw [min_eq_right (le_of_not_ge h₁)]
  by_cases h₂ : 1 ≤ d*z
  · exact (min_le_left _ _).trans h₂
  have h₃ := le_mul_of_one_le_left hz hd
  have h₄ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hz.trans h₃) (le_of_not_ge h₂) 2) (hz.trans h₃)
  refine (min_le_right 1 (c/5)).trans ?_
  linarith only [h, h₃, h₄]

/-- Keep the loss from the earlier scale with no control on the increment. -/
theorem earlier {v w z : ℝ} (hv : 0 ≤ v) (hw : v ≤ w) :
    w * min 1 z ≤ v * z + (w-v) := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_right 1 z) hv
  have h₂ := mul_le_mul_of_nonneg_left (min_le_left 1 z) (sub_nonneg.mpr hw)
  linarith only [h₁, h₂]

def weight (q : ℝ → ℝ) (b x : ℝ) : ℝ := exp (-b * q x)

/-- A finite-interval bound independent of the upper endpoint. -/
theorem delayed {q P F : ℝ → ℝ} {a b R t : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (ht : R < t)
    (hq : MonotoneOn q (Ici (R-a)))
    (hP : MonotoneOn P (Ici (R-a)))
    (hP' : ∀ x, R-a ≤ x → HasDerivAt P (weight q b x) x)
    (hq' : ∀ x, R ≤ x → DifferentiableAt ℝ q x)
    (hF : ∀ x, R ≤ x → DifferentiableAt ℝ F x)
    (h : ∀ x, R ≤ x → deriv F x ≤ weight q b (x-a) * min 1 (deriv q x)) :
    b * (F t - F R) ≤ weight q b R + b * (P R - P (R-a)) := by
  let w := weight q b
  let u := fun x => w x + b * (F x + (P x - P (x-a)))
  let u' := fun x => w x * (-b * deriv q x) +
    b * (deriv F x + (w x - w (x-a)))
  have hu : ∀ x, R ≤ x → HasDerivAt u (u' x) x := by
    intro x hx
    have hw : HasDerivAt w (w x * (-b * deriv q x)) x :=
      (((hq' x hx).hasDerivAt.const_mul (-b)).exp)
    have he : HasDerivAt (fun y => y-a) 1 x := (hasDerivAt_id' _).sub_const _
    have hp : HasDerivAt (fun y => P (y-a)) (w (x-a)) x := by
      have hh := (hP' (x-a) (by linarith)).comp x he
      rw [mul_one] at hh
      exact hh
    exact hw.fun_add (((hF x hx).hasDerivAt.fun_add
      ((hP' x (by linarith)).fun_sub hp)).const_mul _)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope u u' ht
    (fun y hy => (hu y hy.1).continuousAt.continuousWithinAt)
    (fun y hy => hu y hy.1.le)
  have hl : q (x-a) ≤ q x :=
    hq (mem_Ici.mpr (by linarith [hx.1])) (mem_Ici.mpr (by linarith [hx.1]))
      (sub_le_self _ ha)
  have hw : w x ≤ w (x-a) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (by linarith))
  have hcomp := (h x hx.1.le).trans (earlier (exp_pos _).le hw)
  change deriv F x ≤ w x * deriv q x + (w (x-a) - w x) at hcomp
  have hsign : u' x ≤ 0 := by
    unfold u'
    linarith only [mul_le_mul_of_nonneg_left hcomp hb.le]
  rw [he] at hsign
  have hu₀ := (div_le_iff₀ (sub_pos.mpr ht)).mp hsign
  have hp : P (t-a) ≤ P t :=
    hP (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) (sub_le_self _ ha)
  have hw₀ : 0 ≤ w t := (exp_pos _).le
  unfold u at hu₀
  change b * (F t - F R) ≤ w R + b * (P R - P (R-a))
  linarith only [hu₀, hw₀, mul_le_mul_of_nonneg_left hp hb.le]

end
end RadialRegularity
