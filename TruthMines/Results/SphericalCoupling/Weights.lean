module

public import TruthMines.Results.SphericalCoupling.Frames
public import TruthMines.Results.SphericalSlicing.Homogeneous

/-!
# Square decay at infinity controls both edges of an open semicircle
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

def spanWeight (t : ℝ) := 1 + |t|

lemma weight_ge (t : ℝ) : 1 ≤ spanWeight t := le_add_of_nonneg_right (abs_nonneg _)

lemma weight_pos (t : ℝ) : 0 < spanWeight t := zero_lt_one.trans_le (weight_ge _)

lemma weight_triangle (t u : ℝ) : spanWeight u ≤ spanWeight t + |t-u| := by
  unfold spanWeight
  have he := abs_add_le t (u-t)
  rw [add_sub_cancel,abs_sub_comm u] at he
  linarith

structure Decay (H : ℝ → ℝ) (A : ℝ) : Prop where
  nn : 0 ≤ A
  size : ∀ t, |H t| * spanWeight t ^ 2 ≤ A
  variation : ∀ t u, |t-u| ≤ 1 → |H t - H u| * spanWeight t ^ 2 ≤ A * |t-u|

namespace Decay

variable {H : ℝ → ℝ} {A : ℝ} (h : Decay H A)

include h

lemma edge (t : ℝ) : |H t| * spanWeight t ≤ A :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ (weight_ge _) (by decide : (2:ℕ) ≠ 0))
    (abs_nonneg _)).trans (h.size t)

lemma bound (t : ℝ) : |H t| ≤ A :=
  (le_mul_of_one_le_right (abs_nonneg _) (weight_ge _)).trans (h.edge t)

private lemma far (t u : ℝ) (ht : 1 ≤ |t-u|) :
    |H t| * (spanWeight t * spanWeight u) ≤ 2 * A * |t-u| := by
  have hp := weight_pos t
  have e : spanWeight u ≤ 2 * |t-u| * spanWeight t := by
    have := weight_ge t
    nlinarith [weight_triangle t u]
  calc
    _ ≤ |H t| * (spanWeight t * (2 * |t-u| * spanWeight t)) := by gcongr
    _ = 2 * (|H t| * spanWeight t ^ 2) * |t-u| := by ring
    _ ≤ _ := by gcongr; exact h.size t

lemma difference (t u : ℝ) :
    |H t - H u| * (spanWeight t * spanWeight u) ≤ 4 * A * |t-u| := by
  have hp := weight_pos t
  have hq := weight_pos u
  rcases le_total |t-u| 1 with ht|ht
  · have e : spanWeight u ≤ 4 * spanWeight t := by linarith [weight_ge t,weight_triangle t u]
    calc
      _ ≤ |H t - H u| * (spanWeight t * (4 * spanWeight t)) := by gcongr
      _ = 4 * (|H t - H u| * spanWeight t ^ 2) := by ring
      _ ≤ _ := by linarith [h.variation t u ht]
  have e := h.far u t (by rwa [abs_sub_comm])
  rw [mul_comm (spanWeight u), abs_sub_comm u] at e
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (mul_pos hp hq).le).trans ?_
  linarith [h.far t u ht]

end Decay

def liftLine (H : ℝ → ℝ) (x : ℂ) := if 0 < x.re then H (x.im/x.re) else 0

lemma reach {x : ℂ} (hx : ‖x‖ = 1) (hr : 0 < x.re) :
    1 ≤ spanWeight (x.im/x.re) * x.re := by
  have h := Complex.norm_le_abs_re_add_abs_im x
  rw [hx, abs_of_pos hr] at h
  rw [spanWeight,add_mul,one_mul, abs_div,abs_of_pos hr,div_mul_cancel₀ _ hr.ne']
  exact h

lemma chord_bound {x y : ℂ} (hx : ‖x‖ = 1) :
    |x.im * y.re - y.im * x.re| ≤ 2 * ‖x-y‖ := by
  have he := Complex.abs_im_le_norm (x-y)
  have hf := Complex.abs_re_le_norm (x-y)
  rw [Complex.sub_im] at he
  rw [Complex.sub_re] at hf
  rw [show x.im*y.re - y.im*x.re = x.im*(y.re-x.re)+(x.im-y.im)*x.re by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_sub_comm y.re, two_mul]
  exact add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_im_le_norm x).trans_eq hx)).trans hf)
    ((mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_re_le_norm x).trans_eq hx)).trans he)

end TruthMines.SphericalCoupling
