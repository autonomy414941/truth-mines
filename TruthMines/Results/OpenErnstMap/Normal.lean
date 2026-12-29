module

public import TruthMines.Results.OpenErnstMap.Capture
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Uniform transverse remainder and linear normalization -/

lemma quadratic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {p : E} (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ f q) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 (p,(0 : ℝ)),
      ‖f (y.1 + y.2 • v) - f y.1 - y.2 • fderiv ℝ f y.1 v‖ ≤ C * y.2 ^ 2 := by
  let g := fun q => fderiv ℝ f q v
  have hg : ContDiffAt ℝ 1 g p :=
    (hs.self_of_nhds.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
  obtain ⟨K,S,hS,hL⟩ := hg.exists_lipschitzOnWith
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((eventually_mem_set.mpr hS).and hs)
  have hm : ∀ᶠ y in 𝓝 (p,(0:ℝ)), dist y.1 p + |y.2| * ‖v‖ < r := by
    have hc : ContinuousAt (fun y : E × ℝ => dist y.1 p + |y.2| * ‖v‖) (p,0) := by
      fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa using hr))
  refine ⟨K * ‖v‖, by positivity, ?_⟩
  filter_upwards [hm] with y hy
  let x := fun t : ℝ => y.1 + (t*y.2) • v
  have hx (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist (x t) y.1 ≤ |y.2| * ‖v‖ := by
    rw [dist_eq_norm,show x t - y.1 = (t*y.2) • v from add_sub_cancel_left _ _,
      norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ht.2)
      (norm_nonneg _)
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      x t ∈ S ∧ ContDiffAt ℝ ∞ f (x t) := by
    apply hb
    rw [Metric.mem_ball]
    exact (dist_triangle (x t) y.1 p).trans_lt (by linarith only [hx t ht,hy])
  have h0 : y.1 ∈ S := by simpa [x] using (hi 0 ⟨le_rfl,zero_le_one⟩).1
  let w := fun t : ℝ => f (x t) - (t*y.2) • g y.1
  let d := fun t : ℝ => y.2 • (g (x t) - g y.1)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt w (d t) t := by
    have hu : HasDerivAt (fun t => t*y.2) y.2 t := by
      simpa using (hasDerivAt_id' t).mul_const y.2
    have ht' : HasDerivAt x (y.2 • v) t := (hu.smul_const v).const_add y.1
    have he := (((hi t ht).2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t ht').sub
      (hu.smul_const (g y.1))
    simpa only [d,w,g,Function.comp_def, Pi.sub_def, map_smul,smul_sub] using he
  have he (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖d t‖ ≤ (K:ℝ) * ‖v‖ * y.2 ^ 2 := by
    have ht' := Ico_subset_Icc_self ht
    have hl := (hL.dist_le_mul _ (hi t ht').1 _ h0).trans
      (mul_le_mul_of_nonneg_left (hx t ht') K.coe_nonneg)
    rw [dist_eq_norm] at hl
    unfold d
    rw [norm_smul,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left hl (abs_nonneg y.2)).trans
    rw [← sq_abs y.2]
    exact le_of_eq (by ring)
  have ht := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hd t ht).hasDerivWithinAt) he
  simpa only [w,x,g,one_mul,zero_mul,zero_smul,add_zero,sub_zero,
    sub_right_comm (f (y.1 + y.2 • v)) (y.2 • fderiv ℝ f y.1 v)] using ht

def inverse (a : ℂ) : ℂ →L[ℝ] Plane :=
  ((-a.im⁻¹) • Complex.imCLM).prod (Complex.reCLM - (a.re * a.im⁻¹) • Complex.imCLM)

lemma right_inv {a : ℂ} (ha : 0 < a.im) (z : ℂ) : lin a (inverse a z) = z := by
  apply Complex.ext
  · simp [lin,inverse]
    ring
  · simp [lin,inverse]
    field_simp

lemma scaled_small {n : ℕ} {f : Plane → ℂ} (h : Order (n+1) f) (a : ℂ)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ‖f (inverse a z)‖ ≤ δ * ‖z‖ ^ n := by
  obtain ⟨C,hC,hf⟩ := order_bound_iff.mp h
  have hc : ContinuousAt (fun z : ℂ => C * ‖inverse a‖^(n+1) * ‖z‖) 0 := by fun_prop
  have hv : Tendsto (inverse a) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (inverse a).continuous.tendsto 0
  filter_upwards [hv.eventually hf,hc.eventually (gt_mem_nhds (by simpa using hd))]
    with z hz he
  apply hz.trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((inverse a).le_opNorm z) (n+1)) hC).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he.le (by positivity : 0 ≤ ‖z‖^n))
  rw [mul_pow,pow_succ ‖z‖]
  exact le_of_eq (by ring)

end TruthMines.Results.OpenErnstMap
end
