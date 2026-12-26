module

public import TruthMines.Results.PositiveTwists.Remove
public import TruthMines.Results.PositiveTwists.Jump

/-! # The reflected expression after cancellation of the moving poles -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


open scoped Classical

variable {a : ℝ}

/-- The new middle function is defined by divided differences even at the
two original zeros, so a pole is never assigned an arbitrary value. -/
def adjusted (D : Rows ι) (move : Bool) (a : ℝ) (B : ι → ℂ → ℂ) (i : ι) : ℂ → ℂ :=
  if move = true ∧ i = D.key then
    quadratic a * cutPair (D.original B i) (D.pole B)
  else D.original B i

theorem Driven.clean (h : D.Driven L A B) (i : ι) :
    ∀ z ∈ middle, Clean (D.original B i) z := by
  intro z hz
  have ht : |z.re| < 1/8 := hz
  exact ⟨(h.original_deriv i ht.le).differentiableAt, h.original_simple i ht.le⟩

theorem pole_mem (D : Rows ι) (B : ι → ℂ → ℂ) : D.pole B ∈ middle := by
  norm_num [middle]

theorem Driven.quotient_clean (h : D.Driven L A B) {z : ℂ} (hz : z ∈ middle) :
    Clean (cutPair (D.original B D.key) (D.pole B)) z ∧
    (z = D.pole B ∨ z = -D.pole B → cutPair (D.original B D.key) (D.pole B) z ≠ 0) :=
  clean_quotient h.pole_ne (D.pole_mem B) h.at_pole h.at_neg_pole (h.clean _) hz

theorem Driven.quotient_ne (h : D.Driven L A B) {z : ℂ} (hz : z ∈ middle) (he : z.re ≠ 0) :
    cutPair (D.original B D.key) (D.pole B) z ≠ 0 := by
  intro hn
  have hx : |z.re| < 1/8 := hz
  apply h.off D.key hx.le he
  have hc := congrFun (cutPair_eq h.pole_ne h.at_pole h.at_neg_pole) z
  simpa [hn] using hc.symm

theorem re_ne_target (ha : 0 < a) {z : ℂ} (he : quadratic a z = 0) : z.re ≠ 0 := by
  rcases (quadratic_zero _ _).mp he with rfl|rfl <;> simp [ha.ne']

theorem Driven.adjusted_clean (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (i : ι) {z : ℂ} (hz : z ∈ middle) :
    Clean (D.adjusted move a B i) z := by
  unfold adjusted
  split
  · next hei =>
      rw [hei.2]
      refine (quadratic_clean (ofReal_ne_zero.mpr ha.ne') z).mul (h.quotient_clean hz).1 ?_
      exact or_iff_not_imp_left.mpr fun he =>
        h.quotient_ne hz (re_ne_target ha (not_not.mp he))
  · exact h.clean i _ hz

theorem Driven.adjusted_zeros (h : D.Driven L A B) (move : Bool)
    (a : ℝ) (i : ι) {z : ℂ} (hz : z ∈ middle) (hr : z.re ≠ 0) :
    D.adjusted move a B i z = 0 ↔
      move = true ∧ i = D.key ∧ (z = (a:ℂ) ∨ z = -(a:ℂ)) := by
  unfold adjusted
  split
  · next hei =>
      rw [hei.1, hei.2, Pi.mul_apply, mul_eq_zero, quadratic_zero]
      simp [h.quotient_ne hz hr]
  · next hei =>
      have ht : |z.re| < 1/8 := hz
      rw [iff_false_intro (h.off i ht.le hr)]
      exact iff_of_false id (fun he => hei ⟨he.1, he.2.1⟩)

theorem Driven.adjusted_fe (h : D.Driven L A B) (move : Bool)
    (a : ℝ) (i : ι) {z : ℂ} (hz : z ∈ middle) :
    D.adjusted move a B i z = D.sign i * D.adjusted move a B (D.dual i) (-z) := by
  simp only [adjusted, dual_key_iff]
  split
  · next hei =>
      rw [hei.2, fixed, Pi.mul_apply, Pi.mul_apply]
      have hfe (w : ℂ) : D.original B D.key w = D.sign D.key * D.original B D.key (-w) := by
        simpa only [fixed] using D.original_fe B D.key w
      rw [cutPair_even h.pole_ne (D.pole_mem B) h.at_pole h.at_neg_pole _ (h.clean _) hfe hz,
        quadratic, quadratic, neg_sq]
      ring
  exact D.original_fe B i z

theorem pole_quadratic (D : Rows ι) (B : ι → ℂ → ℂ) (z : ℂ) :
    quadratic (D.pole B) z = z^2 + (D.ordinate B : ℂ)^2 := by
  rw [quadratic, pole, mul_pow, I_sq]
  ring

theorem Driven.jump_factor (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) {z : ℂ} (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    D.adjusted move a B i z = exp (B i z) * exp (D.jump move a B i z) := by
  rw [jump, exp_add, exp_log (slitPlane_ne_zero (branch (h.ratio_short i hx hz))),
    ← mul_assoc, ← original_factor]
  unfold adjusted correction
  split
  · next hei =>
      rw [hei.2, Pi.mul_apply, exp_sub, shift_exp (target_sq ha hu) hx, shift_exp h.ord_sq hx,
        ofReal_neg, ofReal_pow, ofReal_pow, ← sub_eq_add_neg]
      have hn : quadratic (D.pole B) z ≠ 0 := by
        intro he
        rcases (quadratic_zero _ _).mp he with rfl|rfl <;> norm_num at hx
      have hh := congrFun (cutPair_eq h.pole_ne h.at_pole h.at_neg_pole) z
      rw [Pi.mul_apply, pole_quadratic] at hh
      rw [pole_quadratic] at hn
      rw [← hh, quadratic]
      have hzn := axis_ne hx
      field_simp
  · rw [exp_zero, mul_one]

end Rows

end TruthMines.Results.PositiveTwists
