module
public import TruthMines.Results.WilsonAdjointEdge.Mirror
import Mathlib.Tactic.Linarith

/-! Two-point rearrangement and increments. -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge.Mirror

@[expose] public section
noncomputable section

variable (p : Mirror)

def polar (f : X → ℝ) (x : X) : ℝ :=
  if 0 ≤ p.side x then max (f x) (f (p.flip x)) else min (f x) (f (p.flip x))

theorem fixed {x : X} (hx : p.side x = 0) : p.flip x = x := by
  simp [flip, hx]

theorem near (f : X → ℝ) {x : X} (hx : 0 ≤ p.side x) :
    p.polar f x = max (f x) (f (p.flip x)) := ite_eq_left hx

theorem far (f : X → ℝ) {x : X} (hx : p.side x ≤ 0) :
    p.polar f x = min (f x) (f (p.flip x)) := by
  rcases hx.eq_or_lt with h|h
  · simp [polar, p.fixed h]
  · exact ite_eq_right h.not_ge

theorem near_flip (f : X → ℝ) {x : X} (hx : 0 ≤ p.side x) :
    p.polar f (p.flip x) = min (f x) (f (p.flip x)) := by
  rw [p.far f (by simpa using hx : p.side (p.flip x) ≤ 0), flip_flip, min_comm]

theorem dist_near {x y : X} (hx : 0 ≤ p.side x) (hy : 0 ≤ p.side y) :
    dist x y ≤ dist x (p.flip y) := by
  nlinarith [p.dist_change x y, mul_nonneg hx hy, dist_nonneg (x := x) (y := p.flip y)]

theorem cross_dist (x y : X) : dist (p.flip x) y = dist x (p.flip y) := by
  simpa using p.isometry.dist_eq x (p.flip y)

theorem polar_pair {M : Type} [AddCommMonoid M] (f g : X → ℝ) (x : X) (F : ℝ → M)
    (hg : g = p.polar f) :
    F (g x) + F (g (p.flip x)) = F (f x) + F (f (p.flip x)) := by
  subst g
  rcases le_total 0 (p.side x) with hx|hx
  · rw [p.near f hx, p.near_flip f hx]
    rcases le_total (f x) (f (p.flip x)) with h|h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  · rw [p.far f hx, p.near f (by simpa using hx : 0 ≤ p.side (p.flip x)), flip_flip]
    rcases le_total (f x) (f (p.flip x)) with h|h
    · rw [min_eq_left h, max_eq_left h]
    · rw [min_eq_right h, max_eq_right h, add_comm]

def stepCost (t : ℝ) (f : X → ℝ) (x y : X) : ℝ :=
  if dist x y ≤ t then (f x - f y)^2 else 0

def pairCost (t : ℝ) (f : X → ℝ) (x y : X) : ℝ :=
  stepCost t f x y + stepCost t f (p.flip x) y +
    (stepCost t f x (p.flip y) + stepCost t f (p.flip x) (p.flip y))

theorem pair_flip_left (t : ℝ) (f : X → ℝ) (x y : X) :
    p.pairCost t f (p.flip x) y = p.pairCost t f x y := by
  simp only [pairCost, flip_flip]
  ac_rfl

theorem pair_flip_right (t : ℝ) (f : X → ℝ) (x y : X) :
    p.pairCost t f x (p.flip y) = p.pairCost t f x y := by
  simp only [pairCost, flip_flip]
  ac_rfl

private theorem sort_cost (a b c d : ℝ) :
    (max a b - max c d)^2 + (min a b - min c d)^2 ≤ (a-c)^2 + (b-d)^2 := by
  rcases le_total a b with h|h <;> rcases le_total c d with k|k
  · rw [max_eq_right h, min_eq_left h, max_eq_right k, min_eq_left k, add_comm]
  · rw [max_eq_right h, min_eq_left h, max_eq_left k, min_eq_right k]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [max_eq_left h, min_eq_right h, max_eq_right k, min_eq_left k]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [max_eq_left h, min_eq_right h, max_eq_left k, min_eq_right k]

theorem pair_near (t : ℝ) (f : X → ℝ) {x y : X}
    (hx : 0 ≤ p.side x) (hy : 0 ≤ p.side y) :
    p.pairCost t (p.polar f) x y ≤ p.pairCost t f x y := by
  simp only [pairCost, stepCost, p.cross_dist x y, p.isometry.dist_eq x y,
    p.near f hx, p.near f hy, p.near_flip f hx, p.near_flip f hy]
  by_cases h : dist x (p.flip y) ≤ t
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
    simp only [ite_eq_left ((p.dist_near hx hy).trans h)]
    rcases le_total (f x) (f (p.flip x)) with a|a <;>
      rcases le_total (f y) (f (p.flip y)) with b|b <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, a, b] <;> linarith
  · simp only [ite_eq_right h, zero_add, add_zero]
    by_cases k : dist x y ≤ t
    · simp only [ite_eq_left k]
      exact sort_cost _ _ _ _
    · simp [k]

theorem polar_cost (t : ℝ) (f : X → ℝ) (x y : X) :
    p.pairCost t (p.polar f) x y ≤ p.pairCost t f x y := by
  rcases le_total 0 (p.side x) with hx|hx <;> rcases le_total 0 (p.side y) with hy|hy
  · exact p.pair_near t f hx hy
  · simpa only [pair_flip_right] using
      p.pair_near t f hx (by simpa using hy : 0 ≤ p.side (p.flip y))
  · simpa only [pair_flip_left] using
      p.pair_near t f (by simpa using hx : 0 ≤ p.side (p.flip x)) hy
  · simpa only [pair_flip_left, pair_flip_right] using p.pair_near t f
      (by simpa using hx : 0 ≤ p.side (p.flip x)) (by simpa using hy : 0 ≤ p.side (p.flip y))

theorem polar_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ p.polar f x := by
  unfold polar
  split
  · exact le_max_of_le_left (h x)
  · exact le_min (h x) (h _)

theorem polar_vanish {f : X → ℝ} {R : ℝ} (h : ∀ x, 0 ≤ f x)
    (hf : ∀ x, R ≤ ‖x‖ → f x = 0) (x : X) (hx : R ≤ ‖x‖) : p.polar f x = 0 := by
  rcases le_total 0 (p.side x) with a|a
  · have hx' : ‖x‖ ≤ ‖p.flip x‖ := by
      nlinarith [p.radius_change x, mul_nonneg p.pos.le a, norm_nonneg (p.flip x)]
    rw [p.near f a, hf x hx, hf _ (hx.trans hx'), max_self]
  · rw [p.far f a, hf x hx, min_eq_left (h _)]

private theorem lip_pair {f : X → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x y, f x - f y ≤ K * dist x y) {x y : X} (hx : 0 ≤ p.side x)
    (hy : 0 ≤ p.side y) :
    max (f x) (f (p.flip x)) - min (f y) (f (p.flip y)) ≤ K * dist x (p.flip y) := by
  have a := mul_le_mul_of_nonneg_left (p.dist_near hx hy) hk
  have b := h (p.flip x) (p.flip y)
  have c := h (p.flip x) y
  rw [p.isometry.dist_eq] at b
  rw [p.cross_dist] at c
  rcases le_total (f x) (f (p.flip x)) with i|i <;>
    rcases le_total (f y) (f (p.flip y)) with j|j <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, i, j] <;>
    linarith [h x y, h x (p.flip y)]

theorem polar_lip {f : X → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x y, f x - f y ≤ K * dist x y) (x y : X) :
    p.polar f x - p.polar f y ≤ K * dist x y := by
  have b := h (p.flip x) (p.flip y)
  rw [p.isometry.dist_eq] at b
  rcases le_total 0 (p.side x) with hx|hx <;> rcases le_total 0 (p.side y) with hy|hy
  · rw [p.near f hx, p.near f hy, sub_le_iff_le_add, max_le_iff]
    constructor
    · linarith [h x y, le_max_left (f y) (f (p.flip y))]
    · linarith [le_max_right (f y) (f (p.flip y))]
  · rw [p.near f hx, p.far f hy]
    simpa only [flip_flip, min_comm (f (p.flip y))] using
      p.lip_pair hk h hx (by simpa using hy : 0 ≤ p.side (p.flip y))
  · rw [p.far f hx, p.near f hy]
    linarith [h x y, min_le_left (f x) (f (p.flip x)), le_max_left (f y) (f (p.flip y))]
  · rw [p.far f hx, p.far f hy, sub_le_comm, le_min_iff]
    constructor
    · linarith [h x y, min_le_left (f x) (f (p.flip x))]
    · linarith [min_le_right (f x) (f (p.flip x))]

theorem moment_gain (f : X → ℝ) {x : X} (hx : 0 ≤ p.side x) :
    ‖x‖^2 * f x + ‖p.flip x‖^2 * f (p.flip x) -
      (‖x‖^2 * p.polar f x + ‖p.flip x‖^2 * p.polar f (p.flip x)) =
      (‖p.flip x‖^2 - ‖x‖^2) * max (f (p.flip x) - f x) 0 := by
  rw [p.near f hx, p.near_flip f hx]
  rcases le_total (f x) (f (p.flip x)) with h|h
  · rw [max_eq_right h, min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, max_eq_right (sub_nonpos.mpr h)]
    ring

end
end
end TruthMines.Results.WilsonAdjointEdge.Mirror
