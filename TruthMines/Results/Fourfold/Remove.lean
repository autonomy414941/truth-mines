module

public import TruthMines.Results.Fourfold.Primitive
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Removal of zeros and a one-sided bound for the logarithmic derivative -/

noncomputable section

namespace TruthMines.Results.Fourfold

open Metric Set Complex

variable {f : ℂ → ℂ} {L : ℝ}

private def Budget (f : ℂ → ℂ) (K : ℝ) : Prop :=
  ∀ z ∈ closedBall (1 : ℂ) 12, ‖f z‖ ≤ K * ‖f 1‖

private lemma factor (hf : Regular L f) {ρ : ℂ} (hr : ρ ∈ ball (1 : ℂ) 4)
    (hz : f ρ = 0) :
    ∃ g, Regular L g ∧ (∀ K : ℝ, 0 ≤ K → Budget f K → Budget g (K / 2)) ∧
      ∀ w ∈ ball (1 : ℂ) 12, 0 < w.re →
        deriv f w / f w = (w - ρ)⁻¹ + deriv g w / g w := by
  let g := dslope f ρ
  have e (w : ℂ) : f w = (w - ρ) * g w := by
    simpa only [g, smul_eq_mul, hz, sub_zero] using (sub_smul_dslope f ρ w).symm
  have hu : ρ ∈ ball (1 : ℂ) 12 := ball_subset_ball (by norm_num : (4 : ℝ) ≤ 12) hr
  have hd : DifferentiableOn ℂ g (closedBall 1 12) :=
    (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hu)).mpr hf.1
  have hn : ∀ w ∈ closedBall (1 : ℂ) 12, 0 < w.re → g w ≠ 0 := by
    intro w hw hw' h
    exact hf.2.1 w hw hw' (by rw [e w,h,mul_zero])
  have half (K : ℝ) (hK : 0 ≤ K) (h : Budget f K) : Budget g (K/2) := by
    intro z hz'
    have hc : DiffContOnCl ℂ g (ball 1 12) := by
      apply DifferentiableOn.diffContOnCl
      rwa [closure_ball _ (by norm_num : (12 : ℝ) ≠ 0)]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc _
      (show z ∈ closure (ball (1 : ℂ) 12) by
        rwa [closure_ball _ (by norm_num : (12 : ℝ) ≠ 0)])
    intro w hw
    rw [frontier_ball _ (by norm_num : (12 : ℝ) ≠ 0), mem_sphere] at hw
    have hb := h w (mem_closedBall.mpr hw.le)
    rw [e w, norm_mul, e 1, norm_mul] at hb
    have hc₁ : ‖(1 : ℂ) - ρ‖ ≤ 4 := by
      rw [← dist_eq_norm, dist_comm]
      exact (mem_ball.mp hr).le
    have hcw : 8 ≤ ‖w - ρ‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w ρ 1, mem_ball.mp hr]
    have hmul := mul_le_mul_of_nonneg_right hcw (norm_nonneg (g w))
    have hcenter := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg (g 1))) hK
    linarith only [hb, hmul, hcenter]
  refine ⟨g,⟨hd,hn,fun w hw => ?_⟩,half,?_⟩
  · refine (half _ (Real.exp_pos L).le hf.2.2 w hw).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos L]) (norm_nonneg _)
  intro w hw hwp
  have hh := hf.2.1 w (ball_subset_closedBall hw) hwp
  rw [e w] at hh
  have hwρ : w - ρ ≠ 0 := left_ne_zero_of_mul hh
  have hgw : g w ≠ 0 := right_ne_zero_of_mul hh
  have hp : HasDerivAt f (1 * g w + (w - ρ) * deriv g w) w := by
    have eq : f = (fun z : ℂ => z - ρ) * g := funext e
    rw [eq]
    exact ((hasDerivAt_id' w).sub_const ρ).mul
      (hd.differentiableAt (closedBall_mem_nhds_of_mem hw)).hasDerivAt
  rw [hp.deriv,e w]
  field_simp

private lemma center (hf : Regular L f) : 0 < ‖f 1‖ :=
  norm_pos_iff.mpr (hf.2.1 _ (mem_closedBall_self (by norm_num)) (by simp))

/-- Division by each linear factor halves the relative bound, keeping
the original growth inequality. This supplies a finite termination
argument without enumerating zeros or assuming their multiplicities. -/
private lemma budget_bound (hL : 0 < L) {w : ℂ} (hw : dist w 1 ≤ 1) (hwp : 0 < w.re)
    (n : ℕ) (hf : Regular L f) (hb : Budget f (2 ^ n)) :
    -(10 * L) ≤ (deriv f w / f w).re := by
  induction n generalizing f with
  | zero =>
    by_cases h : ∀ z ∈ ball (1 : ℂ) 4, f z ≠ 0
    · exact small_log_derivative hf hL h hw
    push Not at h
    obtain ⟨ρ,hρ,hz⟩ := h
    obtain ⟨g,hg,step,_⟩ := factor hf hρ hz
    have hbad := step _ (by norm_num) hb 1 (mem_closedBall_self (by norm_num))
    norm_num at hbad
    linarith [center hg]
  | succ n ih =>
    by_cases h : ∀ z ∈ ball (1 : ℂ) 4, f z ≠ 0
    · exact small_log_derivative hf hL h hw
    push Not at h
    obtain ⟨ρ,hρ,hz⟩ := h
    obtain ⟨g,hg,step,eq⟩ := factor hf hρ hz
    have hle : ρ.re ≤ 0 := by
      by_contra! hh
      exact hf.2.1 ρ (mem_closedBall.mpr (by linarith [mem_ball.mp hρ])) hh hz
    have hp : 0 ≤ ((w - ρ)⁻¹).re := by
      rw [Complex.inv_re, Complex.sub_re]
      exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
    have hh := step _ (by positivity) hb
    rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hh
    rw [eq w (mem_ball.mpr (by linarith)) hwp, Complex.add_re]
    exact (ih hg hh).trans (le_add_of_nonneg_left hp)

private lemma point {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) : dist (u : ℂ) 1 ≤ 1 := by
  rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The upper bound on a negative logarithmic derivative does not
require any zero-free information on or to the left of the boundary. -/
public lemma log_estimate (hf : Regular L f) (hL : 0 < L) {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) : -(10 * L) ≤ (deriv f (u : ℂ) / f u).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp L) (by norm_num : (1 : ℝ) < 2)
  exact budget_bound hL (point hu hu') hu n hf (fun z hz =>
    (hf.2.2 z hz).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)))

/-- A real zero gives the full reciprocal-distance improvement. -/
public lemma zero_estimate (hf : Regular L f) (hL : 0 < L) {u h : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) (hz : f (-(h : ℂ)) = 0) :
    1 / (u + h) - 10 * L ≤ (deriv f (u : ℂ) / f u).re := by
  have hx : -(h : ℂ) ∈ ball (1 : ℂ) 4 := by
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_neg,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith
  obtain ⟨g,hg,_,eq⟩ := factor hf hx hz
  have hp : (u : ℂ) ∈ ball (1 : ℂ) 12 := mem_ball.mpr (by linarith [point hu hu'])
  rw [eq u hp hu, Complex.add_re, sub_neg_eq_add, ← Complex.ofReal_add,
    ← Complex.ofReal_inv, Complex.ofReal_re, one_div, sub_eq_add_neg]
  exact add_le_add le_rfl (log_estimate hg hL hu hu')

end TruthMines.Results.Fourfold
