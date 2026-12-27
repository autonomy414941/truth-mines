module

public import TruthMines.Results.VacuumCurvatureContinuation.Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dual tests on the unit spatial ball -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Average

variable {f g h : Space → ℝ} {a b : ℝ}

theorem two_product (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) :
    two (fun x => f x * g x) ≤ four f * four g := by
  apply le_of_sq_le_sq _ (mul_nonneg (four_nn _) (four_nn _))
  rw [two_sq,mul_pow,four_sq,four_sq]
  simp_rw [mul_pow]
  exact cs (hf.pow _) (hg.pow _)

theorem dual (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) :
    (∫ x in ball, f x ^ 3 * g x) ≤ four f ^ 3 * four g := by
  simp only [show ∀ x : ℝ, x^3 = x^2*x from fun x => pow_succ _ _,mul_assoc]
  refine (cs (hf.pow 2) (hf.mul hg)).trans ?_
  rw [four_sq]
  change two (f ^ 2) * two (f * g) ≤ two (f ^ 2) * (four f * four g)
  exact mul_le_mul_of_nonneg_left (two_product hf hg) (two_nn _)

theorem four_test
    (he : (∫ x in ball, f x^3 * f x) ≤ four f ^ 3 * a)
    (ha : 0 ≤ a) : four f ≤ a := by
  rcases (four_nn f).eq_or_lt with h|h
  · exact h.symm.trans_le ha
  apply le_of_mul_le_mul_left _ (pow_pos h 3)
  simp only [← pow_succ] at he ⊢
  rwa [four_pow]

theorem four_combine (hf : ContinuousOn f ball) (hg : ContinuousOn g ball)
    (hh : ContinuousOn h ball) (hn : ∀ x ∈ ball, 0 ≤ h x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ∀ x ∈ ball, h x ≤ a*f x+b*g x) :
    four h ≤ a*four f+b*four g := by
  apply four_test _ (add_nonneg (mul_nonneg ha (four_nn _)) (mul_nonneg hb (four_nn _)))
  have hi := (((hh.pow 3).mul hf).const_mul a).integrableOn_compact (μ := volume) ball_compact
  have hj := (((hh.pow 3).mul hg).const_mul b).integrableOn_compact (μ := volume) ball_compact
  simp only [Pi.mul_apply,Pi.pow_apply] at hi hj
  have h₁ : (∫ x in ball, h x^3*h x) ≤
      ∫ x in ball, (a*(h x^3*f x)+b*(h x^3*g x)) := by
    refine setIntegral_mono_on (((hh.pow 3).mul hh).integrableOn_compact ball_compact)
      (hi.add hj) ball_compact.measurableSet fun x hx => ?_
    exact (mul_le_mul_of_nonneg_left (he x hx) (pow_nonneg (hn x hx) 3)).trans_eq (by ring)
  rw [integral_add hi hj,integral_const_mul,integral_const_mul] at h₁
  exact (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (dual hh hf) ha)
    (mul_le_mul_of_nonneg_left (dual hh hg) hb))).trans_eq (by ring)

theorem four_scale (f : Space → ℝ) (ha : 0 ≤ a) :
    four (fun x => a*f x) = a*four f := by
  have he : four (fun x => a*f x)^4 = (a*four f)^4 := by
    rw [four_pow,mul_pow,four_pow]
    simp_rw [mul_pow]
    rw [integral_const_mul]
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
    (mul_nonneg ha (four_nn f)) he.le)
    (le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (four_nn _) he.ge)

end Average

end TruthMines.Results.VacuumCurvatureContinuation
