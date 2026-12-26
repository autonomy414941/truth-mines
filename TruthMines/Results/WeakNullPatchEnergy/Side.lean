module

public import TruthMines.Results.WeakNullPatchEnergy.BoxEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The two side fluxes of the unperturbed spatial integral -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical

variable {g : Optical} {P : Event → ℝ} {p : Event} {M C H r v u : ℝ}

lemma dv_cont (hf : ContDiffAt ℝ ∞ P p) : ContinuousAt (dv P) p :=
  (hf.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const

lemma advect_cont (hr : g.RegularAt p) (hf : ContDiffAt ℝ ∞ P p) :
    ContinuousAt (advect g P) p := by
  have hx : ContDiffAt ℝ ∞ (bx g P) p := hr.shift.fst.mul hf
  have hy : ContDiffAt ℝ ∞ (byFlux g P) p := hr.shift.snd.mul hf
  exact ((dv_cont hf).add ((hx.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
    continuousAt_const)).add ((hy.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply
      continuousAt_const)

lemma side_bound (hb : g.BoundedAt C H p) (hc : 1 ≤ C)
    (hf : |P p| ≤ M * g.size p) (hM : 0 < M) :
    |bx g P p| ≤ 3*C*M*H ∧ |byFlux g P p| ≤ 3*C*M*H := by
  have he : g.size p ≤ 3 * H := by
    have h1 := hb.optical ex ex
    have h2 := hb.optical ex ey
    have h3 := hb.optical ey ey
    simp only [norm_ex,norm_ey,mul_one] at h1 h2 h3
    unfold size
    linarith
  have h : |P p| ≤ M*(3*H) := hf.trans (mul_le_mul_of_nonneg_left he hM.le)
  have hh (b : ℝ) (hb : ‖b‖ ≤ C) : |b * P p| ≤ 3*C*M*H := by
    rw [abs_mul]
    rw [Real.norm_eq_abs] at hb
    exact (mul_le_mul hb h (abs_nonneg _) (by linarith)).trans_eq (by ring)
  exact ⟨hh _ ((norm_fst_le _).trans hb.shift), hh _ ((norm_snd_le _).trans hb.shift)⟩

lemma two_sides {F G : ℝ → ℝ}
    (hf : ∀ s ∈ seg r, |F s| ≤ H) (hg : ∀ s ∈ seg r, |G s| ≤ H) :
    |∫ s in seg r, F s - G s| ≤ (H + H) * volume.real (seg r) := by
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const (seg_compact _).measure_lt_top
  intro s hs
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (add_le_add (hf s hs) (hg s hs))

lemma angular_side_bound (hr : 0 < r)
    (hF : ∀ x ∈ disc r, ContDiffAt ℝ ∞ P (v,x,u))
    (hg : ∀ x ∈ disc r, g.RegularAt (v,x,u))
    (h : ∀ x ∈ disc r, |bx g P (v,x,u)| ≤ H ∧ |byFlux g P (v,x,u)| ≤ H) :
    |∫ x in disc r, (advect g P (v,x,u) - dv P (v,x,u))| ≤
      4 * H * volume.real (seg r) := by
  have h₁ : ContinuousOn (fun x => advect g P (v,x,u)) (disc r) :=
    fun x hx => ((advect_cont (hg _ hx) (hF _ hx)).comp
      (f := fun x => (v,x,u)) (ang_deriv v x u).continuousAt).continuousWithinAt
  have h₂ : ContinuousOn (fun x => dv P (v,x,u)) (disc r) :=
    fun x hx => ((dv_cont (hF _ hx)).comp
      (f := fun x => (v,x,u)) (ang_deriv v x u).continuousAt).continuousWithinAt
  rw [integral_sub (h₁.integrableOn_compact (disc_compact _))
    (h₂.integrableOn_compact (disc_compact _)),integral_angular_advect hr hF hg,
    add_assoc,add_sub_cancel_left]
  rw [disc_prod] at h
  have hr1 : r ∈ seg r := right_mem_Icc.mpr (neg_le_self hr.le)
  have hr2 : -r ∈ seg r := left_mem_Icc.mpr (neg_le_self hr.le)
  refine (abs_add_le _ _).trans ((add_le_add
    (two_sides (fun s hs => (h (r,s) ⟨hr1,hs⟩).1)
      (fun s hs => (h (-r,s) ⟨hr2,hs⟩).1))
    (two_sides (fun s hs => (h (s,r) ⟨hs,hr1⟩).2)
      (fun s hs => (h (s,-r) ⟨hs,hr2⟩).2))).trans_eq ?_)
  ring



lemma side_integrable (hg : g.admissible) (hr : r ∈ Ioo (0:ℝ) 1)
    (hM : 0 < M) (hP : ∀ p ∈ box r, ContDiffAt ℝ ∞ P p)
    (hb : ∀ p ∈ box r, |P p| ≤ M * g.size p) :
    IntegrableOn (spatial (fun p => advect g P p - dv P p) r) (Ico (-r) 0) := by
  obtain ⟨hreg,_,_,C,h,hC,_,_,hi,hg,_⟩ := hg
  let A := 12*C*M*(volume.real (seg r))^2
  have hc : ContinuousOn (fun p => advect g P p - dv P p) (box r) :=
    fun p hp => ((advect_cont (hreg p (box_slab hr.2.le hp)) (hP p hp)).sub
      (dv_cont (hP _ hp))).continuousWithinAt
  refine Integrable.mono' ((hi.mono_set (Ico_subset_Ico (neg_le_neg hr.2.le) le_rfl)
    ).const_mul A) ((spatial_cont hc).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  let F := fun x u => advect g P (v,x,u) - dv P (v,x,u)
  have ht : ContinuousOn (uncurry F) (disc r ×ˢ seg r) := spatial_fibre hc hv
  change ‖∫ z in disc r ×ˢ seg r, F z.1 z.2‖ ≤ A*h v
  rw [compact_fubini (disc_compact _) (seg_compact _) ht,
    compact_swap (disc_compact _) (seg_compact _) ht]
  have hp (u) (hu : u ∈ seg r) (x) (hx : x ∈ disc r) : (v,x,u) ∈ box r := ⟨hv,hx,hu⟩
  rw [show A * h v = (4 * (3*C*M*h v) * volume.real (seg r)) * volume.real (seg r)
    by unfold A; ring]
  apply norm_setIntegral_le_of_norm_le_const (seg_compact _).measure_lt_top
  intro u hu
  rw [Real.norm_eq_abs]
  apply angular_side_bound hr.1 (fun x hx => hP (v,x,u) (hp u hu x hx))
    (fun x hx => hreg _ (box_slab hr.2.le (hp u hu x hx)))
  intro x hx
  exact side_bound (hg _ (box_slab hr.2.le (hp u hu x hx))) hC
    (hb _ (hp u hu x hx)) hM

lemma spatial_sub {R S : Event → ℝ} (hR : ContinuousOn R (box r))
    (hS : ContinuousOn S (box r)) (hv : v ∈ Ico (-r) 0) :
    spatial (fun z => R z - S z) r v = spatial R r v - spatial S r v :=
  integral_sub ((spatial_fibre hR hv).integrableOn_compact (tile_compact _))
    ((spatial_fibre hS hv).integrableOn_compact (tile_compact _))

lemma spatial_error {R : Event → ℝ} (hg : g.admissible) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : IntegrableOn (density g) (box r)) (hM : 0 < M)
    (hR : ∀ p ∈ box r, ContDiffAt ℝ ∞ R p ∧ ContDiffAt ℝ ∞ P p ∧
      |P p| ≤ M * g.size p ∧ |R p - advect g P p| ≤ M * density g p) :
    IntegrableOn (fun v => spatial R r v - spatial (dv P) r v) (Ico (-r) 0) := by
  have hP (p) (hp : p ∈ box r) := (hR p hp).2.1
  have ha : ContinuousOn (advect g P) (box r) :=
    fun p hp => (advect_cont (hg.1 _ (box_slab hr.2.le hp)) (hP _ hp)).continuousWithinAt
  have hc : ContinuousOn R (box r) := fun p hp => (hR _ hp).1.continuousAt.continuousWithinAt
  have hu : ContinuousOn (dv P) (box r) := fun p hp =>
    (dv_cont (hP _ hp)).continuousWithinAt
  have hi : IntegrableOn (fun p => R p - advect g P p) (box r) := by
    refine Integrable.mono' (hd.const_mul M)
      ((hc.sub ha).aestronglyMeasurable (measurableSet_box _)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_box _)] with p hp
    rw [Real.norm_eq_abs]
    exact (hR _ hp).2.2.2
  have ht := side_integrable hg hr hM hP (fun p hp => (hR _ hp).2.2.1)
  refine ((spatial_integrable hi).add ht).congr_fun ?_ measurableSet_Ico
  intro v hv
  dsimp
  rw [spatial_sub hc ha hv,spatial_sub ha hu hv]
  ring

end TruthMines.Results.WeakNullPatchEnergy

