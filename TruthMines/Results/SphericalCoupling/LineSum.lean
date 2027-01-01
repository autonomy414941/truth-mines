module

public import TruthMines.Results.SphericalCoupling.AbelTail
public import TruthMines.Results.SphericalCoupling.Layer

/-!
# Decay of a finite difference of translated line profiles
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalCoupling

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual

open Finset

namespace Abel

def scan (n : ℕ) (h : ℝ) (F : ℝ → ℝ) :=
  ∑ i ∈ range (n+1+1), signBin (n+1) i * ∫ a : ℝ, F (i*h+a^2)

def line (n : ℕ) (h : ℝ) (H : ℝ → ℝ) (t : ℝ) :=
  scan n h (fun s => H (t+√s))

variable {n : ℕ} {h : ℝ}

lemma shift {t c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) (s : ℝ)
    (hs : 7 < abs (|t|-√s)) : 6 < abs (|t|-√(c+s)) := by
  have ha : √s ≤ √(c+s) := sqrt_le_sqrt (by linarith)
  have hb : √(c+s) ≤ √s + 1 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith [sqrt_nonneg s,show √s^2 = max s 0 from sq_sqrt',le_max_left s 0]
  by_contra! hz
  rw [abs_le] at hz
  exact hs.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem scan_bound (hh : 0 < h) (hu : (n+1:ℕ)*h ≤ (1:ℝ))
    {t M : ℝ} (hm : 0 ≤ M) {F : ℝ → ℝ}
    (hf : Continuous F) (hb : ∀ s, 0 ≤ s → |F s| ≤ M)
    (hs : ∀ s, 6 < abs (|t|-√s) → F s = 0) :
    |scan n h F| * spanWeight t ^ 2 ≤ 2^n * (2000 * √h * M) := by
  have hu' : h ≤ 1 := by push_cast at hu; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply WeakSlicing.difference_bound n (h := h) (sq_nonneg _)
    (fun s => ∫ a : ℝ, F (s+a^2))
  intro i hi
  have hc : i*h ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (mem_range.mp hi).le) hh.le).trans hu
  have e := weighted hh hu' hm (t := t) (F := fun u => F (i*h+u)) (by fun_prop)
    (fun u _ => hb _ (by positivity)) (fun s hz => hs _ (shift (by positivity) hc s hz))
  simpa only [add_assoc,add_left_comm,add_comm] using e

variable {H : ℝ → ℝ} {L : ℝ} (b : Band H L)

include b

lemma high {t u s : ℝ} (htu : |t-u| ≤ 1) (hs : 6 < abs (|t|-√s)) :
    H (u+√s) = 0 := by
  apply b.high
  by_contra! he
  have ha := abs_add_le (t-u) (u+√s)
  rw [← add_assoc,sub_add_cancel] at ha
  have hc := abs_sub_abs_le_abs_sub t (-√s)
  rw [abs_neg,abs_of_nonneg (sqrt_nonneg _),sub_neg_eq_add] at hc
  have hd := abs_sub_abs_le_abs_sub (-√s) t
  rw [abs_neg,abs_of_nonneg (sqrt_nonneg _),abs_sub_comm,sub_neg_eq_add] at hd
  exact hs.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma int (t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun a : ℝ => H (t+√(c+a^2))) volume := by
  have := b.cont
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (|t|+4)) fun a ha => ?_
  simp only [mem_closedBall, dist_zero_right,Real.norm_eq_abs,not_le] at ha
  have he : |a| ≤ √(c+a^2) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  exact b.high _ (by linarith [neg_le_abs t,le_abs_self (t+√(c+a^2))])

theorem decay (hh : 0 < h) (hu : (n+1:ℕ)*h ≤ (1:ℝ)) :
    Decay (line n h H) (2^n * (20000 * √h * L)) := by
  have hp := b.pos
  have := b.cont
  have he : ∀ t : ℝ, |t-t| ≤ 1 := fun t => by simp
  refine ⟨by positivity,fun t => ?_,fun t u htu => ?_⟩
  · exact (scan_bound hh hu (M := 10*L) (t := t)
      (F := fun s => H (t+√s)) (by positivity) (by fun_prop) (fun s _ => b.size _)
      (fun s hs => high b (he t) hs)).trans_eq (by ring)
  have e : line n h H t - line n h H u =
      scan n h (fun s => H (t+√s) - H (u+√s)) := by
    unfold line scan
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub,← integral_sub (int b t (by positivity)) (int b u (by positivity))]
  rw [e]
  refine (scan_bound hh hu (M := 10 * L * |t-u|) (by positivity) (by fun_prop) ?_ ?_).trans_eq
    (by ring)
  · intro s _
    have hl := b.lip (t+√s) (u+√s)
    rw [add_sub_add_right_eq_sub] at hl
    linarith [mul_nonneg hp.le (abs_nonneg (t-u))]
  intro s hs
  rw [high b (he t) hs,high b htu hs,sub_zero]

end Abel

end TruthMines.SphericalCoupling
