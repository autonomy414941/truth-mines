module

public import TruthMines.Results.OpenErnstMap.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real Asymptotics
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Calculus of finite-order remainders on the lifted plane -/

variable {E B : Type} [NormedAddCommGroup E] [NormedAddCommGroup B]
  {n : ℕ} {F : Plane → E}

lemma pair_order {f : Plane → ℂ} (hr : Order n (fun w => (f w).re))
    (hi : Order n (fun w => (f w).im)) : Order n f := by
  obtain ⟨C,hc,hh⟩ := order_bound_iff.mp hr
  obtain ⟨D,hd,he⟩ := order_bound_iff.mp hi
  refine order_bound_iff.mpr ⟨C+D,add_nonneg hc hd,?_⟩
  filter_upwards [hh,he] with w hw hv
  rw [add_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hw hv)

variable [NormedSpace ℝ E] [NormedSpace ℝ B]

lemma mapped (h : Order n F) (L : E →L[ℝ] B) :
    Order n (fun w => L (F w)) :=
  (L.isBoundedLinearMap.isBigO_comp (f := F) (𝓝 (0 : Plane))).trans h

lemma order_along (hs : DiscSmooth F) (h : Order (n+1) F) (L : E →L[ℝ] ℝ) (v : Plane) :
    Order n (fun w => L (along v F w)) := by
  have hc : DiscSmooth (L ∘ F) := hs.mono fun w hw => L.contDiff.contDiffAt.comp w hw
  refine (order_diff hc (mapped h L) v).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [hs] with w hw
  rw [along,(L.hasFDerivAt.comp w (hw.differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

lemma complex_diff {f : Plane → ℂ} (hs : DiscSmooth f) (h : Order (n+1) f) (v : Plane) :
    Order n (along v f) :=
  pair_order (order_along hs h Complex.reCLM v) (order_along hs h Complex.imCLM v)

lemma gradient_raise (hs : DiscSmooth F) (hz : F 0 = 0)
    (hx : Order n (along ex F)) (hy : Order n (along ey F)) :
    Order (n+1) F := by
  obtain ⟨C,hc,hc'⟩ := order_bound_iff.mp hx
  obtain ⟨D,hd,hd'⟩ := order_bound_iff.mp hy
  refine order_bound_iff.mpr ⟨C+D,add_nonneg hc hd,?_⟩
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
