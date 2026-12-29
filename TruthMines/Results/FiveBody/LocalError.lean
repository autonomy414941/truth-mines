module

public import TruthMines.Results.FiveBody.Change
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Module

/-!
# Local errors of the drift and kick

The acceleration need only be Lipschitz near the exact position
curve, with a radius which may depend on the regular segment.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Splitting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x u : ℝ → E} {F : E → E} {a b h T A r : ℝ}

lemma remainder (hab : a ≤ b) {v : E} (hx : ∀ t ∈ Icc a b, HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a b, ‖u t - v‖ ≤ A) :
    ‖(b-a) • v + x a - x b‖ ≤ (b-a)*A := by
  let f (t : ℝ) := x t - t • v
  have he : ‖f b - f a‖ ≤ (b-a)*A := by
    refine change_le_const hab ?_
    intro t ht
    have hh := (hasDerivAt_id' t).smul_const v
    rw [one_smul] at hh
    exact ⟨_,(hx t ht).sub hh,hu t ht⟩
  rw [norm_sub_rev] at he
  rwa [show (b-a) • v + x a - x b = f a - f b by unfold f; module]

lemma drift_remainder (hA : 0 ≤ A) (hh : 0 ≤ h)
    (hx : ∀ t ∈ Icc a (a+h), HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a (a+h), HasDerivAt u (F (x t)) t)
    (hb : ∀ t ∈ Icc a (a+h), ‖F (x t)‖ ≤ A) :
    ‖h • u a + x a - x (a+h)‖ ≤ A*h^2 := by
  have he : ∀ t ∈ Icc a (a+h), ‖u t - u a‖ ≤ h*A := by
    intro t ht
    refine (change_le_const ht.1 (C := A) ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith [ht.2]) hA)
    intro s hs
    have h' := (show s ∈ Icc a (a+h) from Icc_subset_Icc_right ht.2 hs)
    exact ⟨_,hu s h',hb s h'⟩
  have h₁ := remainder (le_add_of_nonneg_right hh) hx he
  rw [add_sub_cancel_left] at h₁
  exact h₁.trans_eq (by ring)

lemma kick_remainder (hA : 0 ≤ A) (hh : 0 ≤ h) (hr : A*h ≤ r)
    (hx : ∀ t ∈ Icc a (a+h), HasDerivAt x (u t) t)
    (hu : ∀ t ∈ Icc a (a+h), HasDerivAt u (F (x t)) t)
    (hb : ∀ t ∈ Icc a (a+h), ‖u t‖ ≤ A)
    (hl : ∀ y, ‖y - x (a+h)‖ ≤ r → ‖F y - F (x (a+h))‖ ≤ A*‖y-x (a+h)‖) :
    ‖h • F (x (a+h)) + u a - u (a+h)‖ ≤ A^2*h^2 := by
  have he : ∀ t ∈ Icc a (a+h), ‖F (x t) - F (x (a+h))‖ ≤ A*(A*h) := by
    intro t ht
    have hd : ‖x t - x (a+h)‖ ≤ A*h := by
      rw [norm_sub_rev,mul_comm A]
      refine (change_le_const ht.2 (C := A) ?_).trans
        (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hA)
      intro s hs
      have h' := (show s ∈ Icc a (a+h) from Icc_subset_Icc_left ht.1 hs)
      exact ⟨_,hx s h',hb s h'⟩
    exact (hl _ (hd.trans hr)).trans (mul_le_mul_of_nonneg_left hd hA)
  have h₁ := remainder (le_add_of_nonneg_right hh) (u := fun t => F (x t)) hu he
  rw [add_sub_cancel_left] at h₁
  exact h₁.trans_eq (by ring)

end Splitting
end TruthMines.FiveBody
