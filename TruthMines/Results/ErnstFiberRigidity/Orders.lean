module

public import TruthMines.Results.ErnstFiberRigidity.Level
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # Vanishing orders on a disk from radial derivative bounds -/

variable {E : Type} [NormedAddCommGroup E]
variable {n : ℕ} {F : Plane → E}

def Order (n : ℕ) (F : Plane → E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 (0 : Plane), ‖F w‖ ≤ C * ‖w‖ ^ n

def Flat (F : Plane → E) : Prop := ∀ n, Order n F

lemma Order.congr {G : Plane → E} (h : Order n F) (he : F =ᶠ[𝓝 0] G) :
    Order n G := by
  obtain ⟨C, hc, hh⟩ := h
  exact ⟨C, hc, (hh.and he).mono fun _ hw => hw.2 ▸ hw.1⟩

lemma order_zero (hc : ContinuousAt F 0) : Order 0 F := by
  refine ⟨‖F 0‖ + 1, by positivity, ?_⟩
  have h := hc.norm.eventually (gt_mem_nhds (lt_add_one (‖F 0‖)))
  filter_upwards [h] with w hw
  simpa only [pow_zero, mul_one] using (le_of_lt hw)

lemma Order.add {G : Plane → E} (h : Order n F) (hg : Order n G) :
    Order n (fun w => F w + G w) := by
  obtain ⟨C, hc, hh⟩ := h
  obtain ⟨B, hb, he⟩ := hg
  refine ⟨C+B, add_nonneg hc hb, ?_⟩
  filter_upwards [hh, he] with w hw hw'
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hw hw')

lemma Order.times {G B : Plane → ℝ} (h : Order n G) (hb : ContinuousAt B 0) :
    Order n (fun w => G w * B w) := by
  obtain ⟨C, hc, hh⟩ := h
  obtain ⟨D, hd, he⟩ := order_zero hb
  refine ⟨C*D, mul_nonneg hc hd, ?_⟩
  filter_upwards [hh, he] with w hw hw'
  simp only [pow_zero, mul_one] at hw'
  rw [norm_mul, mul_right_comm C D]
  exact mul_le_mul hw hw' (norm_nonneg _) (by positivity)

lemma segment_small {P : Plane → Prop} (h : ∀ᶠ v in 𝓝 (0 : Plane), P v) :
    ∀ᶠ w in 𝓝 (0 : Plane), ∀ t ∈ Icc (0 : ℝ) 1, P (t • w) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) hr] with w hw t ht
  apply hs
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hw

variable [NormedSpace ℝ E]

lemma segment_deriv (w : Plane) {s : ℝ} (hd : DifferentiableAt ℝ F (s • w)) :
    HasDerivAt (fun t : ℝ => F (t • w)) (along w F (s • w)) s := by
  have hu : HasDerivAt (fun t : ℝ => t • w) w s := by
    simpa using (hasDerivAt_id' s).smul_const w
  exact hd.hasFDerivAt.comp_hasDerivAt s hu

lemma radial_order {f : Plane → ℝ} (hf : ∀ᶠ w in 𝓝 (0 : Plane), DifferentiableAt ℝ f w)
    (hz : f 0 = 0) (he : Order (n+1) (fun w => along w f w)) :
    Order (n+1) f := by
  obtain ⟨C,hc,hs⟩ := he
  refine ⟨C,hc,?_⟩
  filter_upwards [segment_small (hf.and hs)] with w hw
  let d := fun t : ℝ => along w f (t • w)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => f (x • w)) (d t) t := segment_deriv w (hw t ht).1
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ d zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  simp only [one_smul, zero_smul, hz, sub_zero, div_one] at he
  have ha : along (t • w) f (t • w) = t * d t := map_smul _ t w
  have hb := (hw t (Ioo_subset_Icc_self ht)).2
  change ‖along (t • w) f (t • w)‖ ≤ _ at hb
  rw [ha, he, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_pow] at hb
  apply le_of_mul_le_mul_left _ ht.1
  have hn : t^(n+1) ≤ t := by
    rw [pow_succ]
    exact mul_le_of_le_one_left ht.1.le (pow_le_one₀ ht.1.le ht.2.le)
  exact hb.trans (by
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (by positivity))

/-- The extra zeroth-order term is the derivative of the radial factor. -/
lemma euler_order (hf : ∀ᶠ w in 𝓝 (0 : Plane), DifferentiableAt ℝ F w)
    (he : Order n (fun w => along w F w + F w)) : Order n F := by
  obtain ⟨C,hc,hs⟩ := he
  refine ⟨C,hc,?_⟩
  filter_upwards [segment_small (hf.and hs)] with w hw
  let d := fun t : ℝ => along (t • w) F (t • w) + F (t • w)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x : ℝ => x • F (x • w)) (d t) t := by
    simpa only [d, along, map_smul, one_smul, add_comm] using
      (hasDerivAt_id' t).fun_smul (segment_deriv w (hw t ht).1)
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : ‖d t‖ ≤ C * ‖w‖ ^ n := by
    apply (hw t (Ico_subset_Icc_self ht)).2.trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  simpa only [one_smul, zero_smul, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hd t ht).hasDerivWithinAt) hb

end TruthMines.Results.ErnstFiberRigidity
end
