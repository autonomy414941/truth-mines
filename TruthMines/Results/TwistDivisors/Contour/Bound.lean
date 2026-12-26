module

public import TruthMines.Results.TwistDivisors.Contour.Zeros

/-! # One bound valid on the whole right half-plane -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

def contourCost (h : ℝ) := 2 * (2 / (h / 10) * K2)

lemma both_norm (i : Twist) {z : ℂ} (hz : 0 ≤ z.re) (h' : z.re ≤ h) :
    ‖A.both F V i z‖ ≤ 2 * ‖A.side F V i z‖ := by
  have hs : lo < z.re := by unfold lo; linarith
  have hq : ‖A.quotient F V i z‖ ≤ 1 :=
    (A.quotient_decay F V i hz h').trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg (div_nonneg (by norm_num) (mul_pos (by norm_num) A.pos).le)
          (zero_le_one.trans (A.base.one _ _)))))
  rw [quotient,norm_div,div_le_iff₀ (norm_pos_iff.mpr (A.side_ne F V i hs)),one_mul] at hq
  rw [both,two_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hq)

lemma half_plane (i : Twist) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A.whole F V i z‖ ≤ 2 * Real.exp (contourCost h + 1/8 * ℓ L i z.im) * ‖F.factor i z‖ := by
  have hh := A.pos
  have hd : 0 < h/10 := by positivity
  have step {g u : ℂ} (hg : ‖g‖ ≤ 2 * ‖A.side F V i z‖) (hu : ‖u‖ ≤ contourCost h) :
      ‖g * cexp u‖ ≤ 2 * Real.exp (contourCost h + 1/8 * ℓ L i z.im) * ‖F.factor i z‖ := by
    have h₁ := (re_le_norm _).trans (A.adjustment_le V i (z := z) (by unfold lo;linarith))
    have h₂ : (A.adjustment V i z).re ≤ 1/8 * ℓ L i z.im := by linarith [A.base.one i z.im]
    rw [norm_mul,norm_exp]
    refine (mul_le_mul hg (Real.exp_le_exp.mpr ((re_le_norm _).trans hu)) (Real.exp_pos _).le
      (by positivity)).trans ?_
    rw [side,norm_mul,norm_exp,Real.exp_add]
    have ha := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₂)
      (show 0 ≤ 2 * Real.exp (contourCost h) * ‖F.factor i z‖ by positivity)
    linarith
  by_cases hs : z.re ≤ 9*h/10
  · have he : |z.re| < h := by rw [abs_of_nonneg hz];linarith
    rw [A.central F V i he,middle]
    exact step (A.both_norm F V i hz (by linarith)) (A.paired_bound F V i A.inner_lt.le le_rfl hd
      ((show h/10 ≤ -(z.re-h) by linarith).trans (neg_le_abs _))
      ((show h/10 ≤ -(-z.re-h) by linarith).trans (neg_le_abs _)))
  · have he : inner h < z.re := by unfold inner;linarith
    rw [A.on_right F V i he,right]
    exact step (by linarith [norm_nonneg (A.side F V i z)])
      (A.paired_bound F V i le_rfl A.inner_lt.le hd
        ((show h/10 ≤ z.re-inner h by unfold inner;linarith).trans (le_abs_self _))
        ((show h/10 ≤ -(-z.re-inner h) by unfold inner;linarith).trans (neg_le_abs _)))

end TruthMines.Results.TwistDivisors.Boundary.System
