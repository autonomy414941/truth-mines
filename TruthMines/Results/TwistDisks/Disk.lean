module

public import TruthMines.Results.TwistClusters.Vector
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Keeping the disk free of zeros

If a coordinate vanishes near the center, divide it by its own linear
factor, scale back by the displacement, then sum. The maximum principle
bounds the contribution of all such coordinates to the first moment.
Only a second moment on the outer circle is needed.
-/

open TwistClusters Metric

variable {ι : Type*} {U S : Finset ι} {Q M R a r : ℝ} {c : ℂ}
  {g : ι → ℂ → ℂ}

private theorem cauchy (hU : U ⊆ S) {v : ι → ℂ} (h : ‖vec S v‖ ≤ M) :
    (∑ i ∈ U, ‖v i‖)^2 ≤ U.card * M^2 := by
  have hs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun i => ‖v i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [vec_sq] at he
  exact (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)).trans he

private theorem divided (g : ℂ → ℂ) {w z : ℂ} (hw : g w = 0) (hz : z ∈ sphere c R)
    (h : ‖w-c‖ ≤ r*R) (hr : 0 < r) (hr' : r ≤ 1/2) (hR : 0 < R) :
    ‖(c-w) * dslope g w z‖ ≤ 2*r * ‖g z‖ := by
  have he : (z-w) * dslope g w z = g z := by
    simpa [smul_eq_mul,hw] using sub_smul_dslope g w z
  have ht := norm_sub_le_norm_sub_add_norm_sub z w c
  rw [← dist_eq_norm z,mem_sphere.mp hz] at ht
  have hd : R/2 ≤ ‖z-w‖ := by nlinarith
  have hc : ‖c-w‖ ≤ 2*r * ‖z-w‖ := by
    rw [norm_sub_rev]
    nlinarith
  rw [norm_mul,← he,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem bad_mass (hU : U ⊆ S) (hS : (S.card:ℝ) ≤ Q^2) (hQ : 0 < Q)
    (hd : ∀ i ∈ S, Differentiable ℂ (g i)) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hR : 0 < R) (hM : 0 < M)
    (hb : ∀ z ∈ sphere c R, ‖vec S (fun i => g i z)‖ ≤ M * Q)
    (hw : ∀ i ∈ U, ∃ w : ℂ, ‖w-c‖ ≤ r*R ∧ g i w = 0) :
    ‖∑ i ∈ U, g i c‖ ≤ 2*r * M * Q^2 := by
  choose! w hdw hw using hw
  let f (i : ι) (z : ℂ) := (c-w i) * dslope (g i) (w i) z
  have hf (i : ι) (hi : i ∈ U) : Differentiable ℂ (f i) := by
    have hg : Differentiable ℂ (dslope (g i) (w i)) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (hd _ (hU hi)).differentiableOn)
    exact hg.const_mul _
  have he : (∑ i ∈ U, g i c) = ∑ i ∈ U, f i c := by
    refine sum_congr rfl fun i hi => ?_
    simpa [f,smul_eq_mul,hw i hi] using (sub_smul_dslope (g i) (w i) c).symm
  rw [he]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c R) isBounded_ball
    (Differentiable.fun_sum hf).diffContOnCl ?_ (subset_closure (mem_ball_self hR))
  rw [frontier_ball c hR.ne']
  intro z hz
  have hs : (U.card:ℝ) ≤ Q^2 := (Nat.cast_le.mpr (card_le_card hU)).trans hS
  have h1 : (∑ i ∈ U, ‖g i z‖) ≤ M * Q^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (cauchy hU (hb _ hz)).trans ((mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans
      (le_of_eq (by ring)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*r)).trans
    (le_of_eq (by ring)))
  rw [mul_sum]
  exact norm_sum_le_of_le _ fun i hi => divided _ (hw i hi) hz (hdw i hi) hr hr' hR

private theorem small_mass (hU : U ⊆ S) (hS : (S.card:ℝ) ≤ Q^2) (hQ : 0 < Q)
    (hd : ∀ i ∈ S, Differentiable ℂ (g i)) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hR : 0 < R) (hM : 0 < M)
    (hb : ∀ z ∈ sphere c R, ‖vec S (fun i => g i z)‖ ≤ M * Q)
    (ha : 0 < a) (hsmall : r ≤ a/(8*(M+a/4)))
    (hw : ∀ i ∈ U, ∃ w : ℂ, ‖w-c‖ ≤ r*R ∧ ‖g i w‖ < a/4) :
    ‖∑ i ∈ U, g i c‖ ≤ a/2 * Q^2 := by
  choose! w hdw hw using hw
  let f (i : ι) (z : ℂ) := g i z - g i (w i)
  have hu : (U.card:ℝ) ≤ Q^2 := (Nat.cast_le.mpr (card_le_card hU)).trans hS
  have h₁ (z : ℂ) (hz : z ∈ sphere c R) :
      ‖vec U (fun i => f i z)‖ ≤ (M+a/4)*Q := by
    have hv : ‖vec U (fun i => g i z)‖ ≤ M * Q := by
      apply le_of_sq_le_sq _ (by positivity)
      have he := pow_le_pow_left₀ (norm_nonneg _) (hb _ hz) 2
      rw [vec_sq] at he ⊢
      exact (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)).trans he
    unfold f
    rw [vec_sub,add_mul,mul_comm (a/4)]
    exact (norm_sub_le _ _).trans (add_le_add hv
      (vec_const_le (by positivity) hQ.le hu (fun i hi => (hw i hi).le)))
  have h₂ := bad_mass (g := f) (Subset.refl U) hu hQ
    (fun i hi => (hd i (hU hi)).sub_const _) hr hr' hR (by positivity) h₁
    (fun i hi => ⟨w i,hdw i hi,sub_self _⟩)
  have h₃ : ‖∑ i ∈ U, g i (w i)‖ ≤ (a/4)*Q^2 := by
    refine (norm_sum_le_of_le U (fun i hi => (hw i hi).le)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    gcongr
  have he := (le_div_iff₀ (by positivity : 0 < 8*(M+a/4))).mp hsmall
  unfold f at h₂
  rw [sum_sub_distrib] at h₂
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₂ h₃).trans ?_)
  linarith [mul_le_mul_of_nonneg_right he (sq_nonneg Q)]

theorem many (hS : (S.card:ℝ) ≤ Q^2) (hQ : 0 < Q)
    (hd : ∀ i ∈ S, Differentiable ℂ (g i)) (hR : 0 < R) (hM : 0 < M)
    (hb : ∀ z ∈ sphere c R, ‖vec S (fun i => g i z)‖ ≤ M * Q)
    (ha : 0 < a) (hl : a * Q^2 ≤ ‖∑ i ∈ S, g i c‖)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hsmall : r ≤ a/(8*(M+a/4))) :
    ∃ U ⊆ S, (a/(2*M))^2 * Q^2 ≤ (U.card:ℝ) ∧
      ∀ i ∈ U, ∀ z : ℂ, ‖z-c‖ ≤ r*R → a/4 ≤ ‖g i z‖ := by
  let p (i : ι) := ∀ z : ℂ, ‖z-c‖ ≤ r*R → a/4 ≤ ‖g i z‖
  let U := S.filter p
  let V := S.filter (fun i => ¬p i)
  have hU : U ⊆ S := filter_subset _ _
  have hV : V ⊆ S := filter_subset _ _
  have hv (i : ι) (hi : i ∈ V) : ∃ z : ℂ, ‖z-c‖ ≤ r*R ∧ ‖g i z‖ < a/4 := by
    have := (mem_filter.mp hi).2
    unfold p at this
    push Not at this
    exact this
  have hv' := small_mass hV hS hQ hd hr hr' hR hM hb ha hsmall hv
  have hsum : (∑ i ∈ U, g i c) + (∑ i ∈ V, g i c) = ∑ i ∈ S, g i c :=
    sum_filter_add_sum_filter_not S p _
  have hu : a/2 * Q^2 ≤ ∑ i ∈ U, ‖g i c‖ := by
    rw [← hsum] at hl
    have ht := hl.trans (norm_add_le _ _)
    exact le_trans (by linarith) (norm_sum_le U (fun i => g i c))
  refine ⟨U,hU,?_,fun i hi => (mem_filter.mp hi).2⟩
  have he : ‖vec S (fun i => g i c)‖ ≤ M*Q := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c R) isBounded_ball
      (vec_diff hd).diffContOnCl ?_ (subset_closure (mem_ball_self hR))
    rwa [frontier_ball c hR.ne']
  have hi := (pow_le_pow_left₀ (by positivity) hu 2).trans (cauchy hU he)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M*Q)^2)
  refine le_trans (le_of_eq ?_) hi
  field_simp

end TruthMines.Results.TwistDisks
