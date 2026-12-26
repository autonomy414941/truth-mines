module

public import TruthMines.Results.TwistDivisors.Contour.Jump

/-! # Differentiation and uniform bounds for the paired Cauchy integral -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary.System

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch MeasureTheory TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

variable {L : ℕ} {h : ℝ} (A : System L h) (F : Frame L h) (V : Profile)

lemma gap_le (z : ℂ) (c t : ℝ) : |z.re - c| ≤ ‖z - pt c t‖ := by
  simpa using abs_re_le_norm (z - pt c t)

lemma gap_ne {z : ℂ} {c : ℝ} (hz : z.re ≠ c) (t : ℝ) : z - pt c t ≠ 0 := by
  intro h
  exact hz (by rw [sub_eq_zero.mp h, pt_re])

lemma cauchy_pointwise (i : Twist) {c : ℝ} (hc : inner h ≤ c) (hc' : c ≤ h)
    {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : d ≤ |z.re - c|) (t : ℝ) :
    ‖A.jump F V i (pt c t) / (z - pt c t)‖ ≤ 2 / d * (2 + |t|) ^ (-(2:ℝ)) := by
  have hj := A.jump_decay F V i (z := pt c t) (by rwa [pt_re]) (by rwa [pt_re])
  rw [pt_im] at hj
  rw [norm_div, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    div_right_comm]
  exact div_le_div₀ (by positivity) hj hd (hz.trans (gap_le z c t))

lemma cauchy_bound (i : Twist) {c : ℝ} (hc : inner h ≤ c) (hc' : c ≤ h)
    {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : d ≤ |z.re - c|) :
    ‖A.cauchy F V c i z‖ ≤ 2 / d * K2 := by
  rw [cauchy, norm_mul, K2, ← integral_const_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) κ_norm).trans
    (norm_integral_le_of_norm_le ((integrable_two_add_rpow (by norm_num : (1:ℝ) < 2)).const_mul _)
      (.of_forall (A.cauchy_pointwise F V i hc hc' hd hz)))

lemma cauchy_diff (i : Twist) {c : ℝ} (hc : inner h ≤ c) (hc' : c ≤ h)
    {z : ℂ} (hz : z.re ≠ c) : DifferentiableAt ℂ (A.cauchy F V c i) z := by
  let d := |z.re - c| / 2
  have hd : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr hz))
  have hU : {w : ℂ | d < |w.re - c|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_re.sub continuous_const).abs).mem_nhds (by
      change d < |z.re - c|; unfold d at *; linarith)
  have hn (w : ℂ) (hw : d < |w.re - c|) (t : ℝ) : w - pt c t ≠ 0 :=
    gap_ne (sub_ne_zero.mp (abs_pos.mp (hd.trans hw))) t
  have hj : Continuous (fun t => A.jump F V i (pt c t)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (A.jump_diff F V i (z := pt c t) (by rw [pt_re]; exact A.inner_pos.trans_le hc)
      (by rwa [pt_re])).continuousAt.comp (f := pt c) (pt_cont c).continuousAt
  apply DifferentiableAt.const_mul
  exact HolomorphicIntegral.differentiableAt_integral hU
    (fun w hw => (hj.div (continuous_const.sub (pt_cont c)) (hn w hw)).aestronglyMeasurable)
    ((integrable_two_add_rpow (by norm_num : (1:ℝ) < 2)).const_mul (2/d))
    (Eventually.of_forall fun t w hw => ⟨differentiableAt_const _ |>.div
      (differentiableAt_id.sub_const _) (hn w hw t), A.cauchy_pointwise F V i hc hc' hd
        (le_of_lt hw) t⟩)

lemma paired_diff (i : Twist) {c : ℝ} (hc : inner h ≤ c) (hc' : c ≤ h)
    {z : ℂ} (hz : z.re ≠ c) (hz' : -z.re ≠ c) :
    DifferentiableAt ℂ (A.paired F V c i) z :=
  (A.cauchy_diff F V i hc hc' hz).add
    ((A.cauchy_diff F V (dual i) hc hc' (z := -z) hz').comp z differentiableAt_id.neg)

lemma paired_bound (i : Twist) {c : ℝ} (hc : inner h ≤ c) (hc' : c ≤ h)
    {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : d ≤ |z.re - c|) (hz' : d ≤ |-z.re - c|) :
    ‖A.paired F V c i z‖ ≤ 2 * (2 / d * K2) := by
  rw [paired, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (A.cauchy_bound F V i hc hc' hd hz)
    (A.cauchy_bound F V (dual i) hc hc' hd (z := -z) hz'))

end TruthMines.Results.TwistDivisors.Boundary.System
