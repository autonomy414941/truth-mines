module

public import TruthMines.Results.CramerWold.Patch

/-!
# Separate a Lipschitz probe into compact pieces
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {R : ℝ} (p : Probe d)

def cut (R : ℝ) (x : Space d) := window d R x * p.f x

def shell (R : ℝ) (x : Space d) := cut p (2*R) x - cut p R x

lemma cut_zero (hR : 0 < R) (x : Space d) (hx : 3*R < ‖x‖) : cut p R x = 0 := by
  rw [cut,window_eval,max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hR.le),min_eq_right zero_le_one,zero_mul]

lemma cut_bound (R : ℝ) (x : Space d) : |cut p R x| ≤ ‖x‖ := by
  rw [cut,abs_mul,abs_of_nonneg (window_bounds R x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (window_bounds R x).2).trans
    (by simpa [Real.norm_eq_abs] using p.bound x)

lemma cut_size (hR : 0 < R) (x : Space d) : |cut p R x| ≤ 3*R := by
  rcases le_or_gt ‖x‖ (3*R) with hx|hx
  · exact (cut_bound p R x).trans hx
  rw [cut_zero p hR x hx,abs_zero]
  positivity

private lemma cut_lip_aux (hR : 0 < R) (x y : Space d) (hy : ‖y‖ ≤ 3*R) :
    |cut p R x - cut p R y| ≤ 4 * dist x y := by
  unfold cut
  rw [show ∀ a b c e : ℝ, a*b-c*e = a*(b-e)+(a-c)*e by intros;ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (window_bounds R x).1]
  have hb : |p.f y| ≤ 3*R := (by simpa [Real.norm_eq_abs] using (p.bound y).trans hy)
  refine (add_le_add (mul_le_mul (window_bounds R x).2 (p.lip x y) (abs_nonneg _) zero_le_one)
    (mul_le_mul (window_lip hR x y) hb (abs_nonneg _) (div_nonneg dist_nonneg hR.le))).trans_eq ?_
  field_simp
  ring

lemma cut_lip (hR : 0 < R) (x y : Space d) :
    |cut p R x - cut p R y| ≤ 4 * dist x y := by
  rcases le_or_gt ‖y‖ (3*R) with hy|hy
  · exact cut_lip_aux p hR x y hy
  rcases le_or_gt ‖x‖ (3*R) with hx|hx
  · rw [abs_sub_comm,dist_comm]
    exact cut_lip_aux p hR y x hx
  rw [cut_zero p hR x hx,cut_zero p hR y hy,sub_zero,abs_zero]
  positivity

lemma cut_patch (hR : 0 < R) : Patch 0 R (cut p R) where
  lip x y := (cut_lip p hR x y).trans (by linarith [dist_nonneg (x := x) (y := y)])
  size x := (cut_size p hR x).trans (by linarith)
  outer x hx := cut_zero p hR x (by linarith)
  inner x hx := False.elim ((norm_nonneg x).not_gt hx)

lemma shell_patch (hR : 0 < R) : Patch R R (shell p R) where
  lip x y := by
    unfold shell
    rw [show ∀ a b c e : ℝ, a-b-(c-e)=a-c-(b-e) by intros;ring]
    have h := cut_lip p (show 0 < 2*R by positivity) x y
    exact (abs_sub ..).trans (by linarith [cut_lip p hR x y])
  size x := by
    have h := cut_size p (show 0 < 2*R by positivity) x
    exact (abs_sub ..).trans (by linarith [cut_size p hR x])
  outer x hx := by
    rw [shell,cut_zero p (show 0 < 2*R by positivity) x (by linarith),
      cut_zero p hR x (by linarith),sub_zero]
  inner x hx y hy := by
    have h : ‖y‖ ≤ 2*R := by rw [dist_eq_norm_sub] at hy; linarith [norm_sub_norm_le y x]
    rw [shell,cut,cut,window_one hR h,window_one (show 0 < 2*R by positivity) (by linarith),sub_self]

lemma split_cut (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hR : 0 < R) :
    gap μ ν (cut p (2*R)) = gap μ ν (cut p R) + gap μ ν (shell p R) := by
  have ha := cut_patch p hR
  have hb := cut_patch p (show 0 < 2*R by positivity)
  unfold gap shell
  rw [integral_sub (hb.int μ) (ha.int μ),integral_sub (hb.int ν) (ha.int ν)]
  ring

end TruthMines.CramerWold
