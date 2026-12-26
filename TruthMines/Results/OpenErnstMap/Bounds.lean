module

public import TruthMines.Results.OpenErnstMap.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # Calculus of finite-order remainders on the lifted plane -/

variable {E B : Type} [NormedAddCommGroup E] [NormedAddCommGroup B]
  {n k : ℕ} {F G : Plane → E}

lemma weaker (h : Order n F) (hkn : k ≤ n) : Order k F := by
  obtain ⟨C,hc,hh⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [hh,Metric.ball_mem_nhds (0 : Plane) one_pos] with w hw he
  rw [Metric.mem_ball, dist_zero_right] at he
  exact hw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (norm_nonneg _) he.le hkn) hc)

lemma first_zero (h : Order (n+1) F) : F 0 = 0 := by
  obtain ⟨_,_,hh⟩ := h
  simpa using hh.self_of_nhds

lemma diff_order (h : Order n F) (hg : Order n G) :
    Order n (fun w => F w - G w) := by
  obtain ⟨C,hc,hh⟩ := h
  obtain ⟨D,hd,he⟩ := hg
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  filter_upwards [hh,he] with w hw hv
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hw hv)

lemma mul_order {f g : Plane → ℂ} (h : Order n f) (hg : Order k g) :
    Order (n+k) (fun w => f w * g w) := by
  obtain ⟨C,hc,hh⟩ := h
  obtain ⟨D,hd,he⟩ := hg
  refine ⟨C*D,mul_nonneg hc hd,?_⟩
  filter_upwards [hh,he] with w hw hv
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul hw hv (norm_nonneg _) (by positivity)

lemma left_order {f g : Plane → ℂ} (h : ContinuousAt f 0) (hg : Order k g) :
    Order k (fun w => f w * g w) := by
  simpa only [zero_add] using mul_order (order_zero h) hg

lemma pair_order {f : Plane → ℂ} (hr : Order n (fun w => (f w).re))
    (hi : Order n (fun w => (f w).im)) : Order n f := by
  obtain ⟨C,hc,hh⟩ := hr
  obtain ⟨D,hd,he⟩ := hi
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  filter_upwards [hh,he] with w hw hv
  rw [add_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hw hv)

variable [NormedSpace ℝ E] [NormedSpace ℝ B]

lemma mapped (h : Order n F) (L : E →L[ℝ] B) :
    Order n (fun w => L (F w)) := by
  obtain ⟨C,hc,hh⟩ := h
  refine ⟨‖L‖*C, by positivity,?_⟩
  filter_upwards [hh] with w hw
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))

lemma order_along (hs : DiscSmooth F) (h : Order (n+1) F) (L : E →L[ℝ] ℝ) (v : Plane) :
    Order n (fun w => L (along v F w)) := by
  have hc : DiscSmooth (L ∘ F) := hs.mono fun w hw => L.contDiff.contDiffAt.comp w hw
  apply (order_diff hc (mapped h L) v).congr
  filter_upwards [hs] with w hw
  rw [along,(L.hasFDerivAt.comp w (hw.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma complex_diff {f : Plane → ℂ} (hs : DiscSmooth f) (h : Order (n+1) f) (v : Plane) :
    Order n (along v f) :=
  pair_order (order_along hs h Complex.reCLM v) (order_along hs h Complex.imCLM v)

lemma gradient_raise (hs : DiscSmooth F) (hz : F 0 = 0)
    (hx : Order n (along ex F)) (hy : Order n (along ey F)) :
    Order (n+1) F := by
  obtain ⟨C,hc,hc'⟩ := hx
  obtain ⟨D,hd,hd'⟩ := hy
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  filter_upwards [segment_small (hs.and (hc'.and hd'))] with w hw
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖along w F (t • w)‖ ≤ (C+D) * ‖w‖ ^ (n+1) := by
    have he := (hw t (Ico_subset_Icc_self ht)).2
    have hp : ‖t • w‖ ^ n ≤ ‖w‖ ^ n := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    rw [decomp]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,pow_succ]
    have hi := mul_le_mul (norm_fst_le w)
      (he.1.trans (mul_le_mul_of_nonneg_left hp hc)) (norm_nonneg _) (norm_nonneg _)
    have hj := mul_le_mul (norm_snd_le w)
      (he.2.trans (mul_le_mul_of_nonneg_left hp hd)) (norm_nonneg _) (norm_nonneg _)
    linarith only [hi,hj]
  simpa only [one_smul, zero_smul, hz, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (segment_deriv w ((hw t ht).1.differentiableAt
        (by simp))).hasDerivWithinAt) hb

lemma one_of_zero (hs : DiscSmooth F) (hz : F 0 = 0) : Order 1 F :=
  gradient_raise (n := 0) hs hz
    (order_zero (along_smooth hs.self_of_nhds _).continuousAt)
    (order_zero (along_smooth hs.self_of_nhds _).continuousAt)

end TruthMines.Results.OpenErnstMap
end
