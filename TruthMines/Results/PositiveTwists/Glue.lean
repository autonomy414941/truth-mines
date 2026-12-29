module

public import TruthMines.Results.PositiveTwists.Pair
public import TruthMines.Results.PositiveTwists.Residue

/-! # The entire completion from the fixed regular part -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


variable {move : Bool} {a : ℝ} {z : ℂ}

def center (D : Rows ι) (move : Bool) (a : ℝ) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :=
  D.adjusted move a B i z * exp (D.polar (1/8) (D.jump move a B) i z)

def outside (D : Rows ι) (move : Bool) (a : ℝ) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :=
  exp (B i z) * exp (D.polar (1/9) (D.jump move a B) i z)

def glued (D : Rows ι) (move : Bool) (a : ℝ) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) :=
  if |z.re| < 1/8 then D.center move a B i z
  else if 0 < z.re then D.outside move a B i z
  else D.sign i * D.outside move a B (D.dual i) (-z)

theorem Driven.overlap (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hx : 1/9 < z.re) (hz : z.re < 1/8) :
    D.center move a B i z = D.outside move a B i z := by
  rw [center, outside, h.jump_factor move ha hu i hx.le hz.le,
    D.polar_jump (h.window move ha hu) i hx hz, exp_add]
  ring

theorem Driven.glue_right (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hx : 1/9 < z.re) :
    D.glued move a B i z = D.outside move a B i z := by
  rw [glued]
  split
  · next ht => exact h.overlap move ha hu i hx (abs_lt.mp ht).2
  · rw [ite_eq_left (by linarith)]

theorem Driven.glue_initial (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hx : 1/8 < z.re) :
    D.glued move a B i z =
      exp (B i z) * exp (D.polar (1/8) (D.jump move a B) i z) := by
  rw [h.glue_right move ha hu i (by linarith), outside, D.polar_same (h.window move ha hu) i hx]

theorem Driven.fe (h : D.Driven L A B) (move : Bool)
    (a : ℝ) (i : ι) (z : ℂ) :
    D.glued move a B i z = D.sign i * D.glued move a B (D.dual i) (-z) := by
  rw [glued, glued, neg_re, abs_neg, neg_neg, dual_dual]
  split
  · next ht =>
      rw [center, center, h.adjusted_fe move a i ht, polar_fe, mul_assoc]
  · next ht =>
      rcases (le_abs.mp (le_of_not_gt ht)) with hp | hn
      · rw [ite_eq_left (by linarith), ite_eq_right (by linarith), ← mul_assoc, sign_mul, one_mul]
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]

theorem Driven.right_diff (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hx : 1/9 < z.re) :
    DifferentiableAt ℂ (D.glued move a B i) z := by
  have hg : D.glued move a B i =ᶠ[𝓝 z] D.outside move a B i := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hx] with w hw
    exact h.glue_right move ha hu i hw
  apply DifferentiableAt.congr_of_eventuallyEq _ hg
  exact (h.diff i z (by linarith)).cexp.mul (D.polar_diff (h.window move ha hu) i
    (by norm_num : (1/9 : ℝ) ∈ Icc (1/9) (1/8)) (by linarith) (by linarith)).cexp

theorem Driven.mid_clean (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hz : z ∈ middle) :
    Clean (D.glued move a B i) z := by
  have ht : |z.re| < 1/8 := hz
  have hg : D.glued move a B i =ᶠ[𝓝 z] D.center move a B i := by
    filter_upwards [open_middle.mem_nhds hz] with w hw
    exact ite_eq_left (show |w.re| < 1/8 from hw)
  have hd := h.adjusted_clean move ha i hz
  have he := (D.polar_diff (h.window move ha hu) i
    (by norm_num : (1/8 : ℝ) ∈ Icc (1/9) (1/8))
    (abs_lt.mp ht).2.ne (by linarith [(abs_lt.mp ht).1])).cexp
  have hp : Clean (D.center move a B i) z :=
    hd.mul ⟨he, fun hh => False.elim (exp_ne_zero _ hh)⟩ (Or.inr (exp_ne_zero _))
  exact ⟨hp.diff.congr_of_eventuallyEq hg, fun h0 =>
    hg.deriv_eq.symm ▸ hp.simple (hg.eq_of_nhds.symm.trans h0)⟩

theorem Driven.outer_ne (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) (hr : 1/8 ≤ |z.re|) :
    D.glued move a B i z ≠ 0 ∧ DifferentiableAt ℂ (D.glued move a B i) z := by
  rcases le_abs.mp hr with hp|hn
  · refine ⟨?_, h.right_diff move ha hu i (by linarith)⟩
    rw [h.glue_right move ha hu i (by linarith), outside]
    exact mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  · have hm : 1/9 < (-z).re := by rw [neg_re]; linarith
    have he : D.glued move a B i =
        (fun w => D.sign i * D.glued move a B (D.dual i) (-w)) :=
      funext (h.fe move a i)
    constructor
    · rw [h.fe, h.glue_right move ha hu (D.dual i) hm, outside]
      exact mul_ne_zero (norm_pos_iff.mp (by rw [sign_unit]; norm_num))
        (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
    · rw [he]
      exact ((h.right_diff move ha hu (D.dual i) hm).comp z differentiableAt_id.neg).const_mul _

theorem Driven.reflected (h : D.Driven L A B) (move : Bool)
    (ha : 0 < a) (hu : a ≤ 1/10) : D.Reflected move a (D.glued move a B) := by
  have hc (i : ι) (w : ℂ) : Clean (D.glued move a B i) w := by
    rcases lt_or_ge |w.re| (1/8) with hw|hw
    · exact h.mid_clean move ha hu i hw
    · obtain ⟨hn,hd⟩ := h.outer_ne move ha hu i hw
      exact ⟨hd, fun hh => False.elim (hn hh)⟩
  refine ⟨fun i w => (hc i w).diff, h.fe move a, fun i w => (hc i w).simple, ?_⟩
  intro i w hw
  rcases lt_or_ge |w.re| (1/8) with hx|hx
  · rw [glued, ite_eq_left hx, center, mul_eq_zero, or_iff_left (exp_ne_zero _)]
    exact h.adjusted_zeros move a i hx hw
  · refine iff_of_false (h.outer_ne move ha hu i hx).1 ?_
    rintro ⟨_,_,rfl|rfl⟩ <;> simp only [neg_re, ofReal_re, abs_neg, abs_of_pos ha] at hx <;>
      linarith

end Rows

end TruthMines.Results.PositiveTwists
