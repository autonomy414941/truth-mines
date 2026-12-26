module

public import TruthMines.Results.WeakNullPatchEnergy.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Finite connection energy excludes the averaged-curvature divergence test -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical

variable {g : Optical} {r v : ℝ} {P R : Event → ℝ}

lemma spatial_FTC (hP : ∀ p ∈ box r, ContDiffAt ℝ ∞ P p) (hv : v ∈ Ico (-r) 0) :
    (∫ t in Icc (-r) v, spatial (dv P) r t) =
      spatial P r v - spatial P r (-r) := by
  have hsub : Icc (-r) v ×ˢ tile r ⊆ box r :=
    Set.prod_mono (fun _ hz => ⟨hz.1,hz.2.trans_lt hv.2⟩) Subset.rfl
  apply time_FTC (f := fun t z => P (t,z)) (g := fun t z => dv P (t,z))
    hv.1 (tile_compact r)
  · intro p hp
    exact (hP p (hsub hp)).continuousAt.continuousWithinAt
  · intro p hp
    exact (dv_cont (hP p (hsub hp))).continuousWithinAt
  intro t ht z hz
  exact ((hP (t,z) (hsub ⟨ht,hz⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun s => (s,z)) t (along_v _ _ _)

lemma primitive_sum_sq {f h k : ℝ → ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Ico (-r) 0)) (hh : ContinuousOn h (Ico (-r) 0))
    (hk : ContinuousOn k (Ico (-r) 0))
    (hk2 : IntegrableOn (fun v => k v ^ 2) (Ico (-r) 0))
    (hi : IntegrableOn (fun v => f v - h v) (Ico (-r) 0))
    (ht : ∀ v ∈ Ico (-r) 0, (∫ t in Icc (-r) v, h t) = k v - k (-r)) :
    IntegrableOn (fun v => (∫ t in Icc (-r) v, f t) ^ 2) (Ico (-r) 0) := by
  let F (v : ℝ) := (∫ t in (-r)..v, f t - h t) - k (-r)
  have hc : ContinuousOn F (Icc (-r) 0) := by
    have hi' := (integrableOn_Icc_iff_integrableOn_Ico (by finiteness)).mpr hi
    rw [← uIcc_of_le (neg_nonpos.mpr hr.le)] at hi' ⊢
    exact (intervalIntegral.continuousOn_primitive_interval hi').sub continuousOn_const
  have hF : IntegrableOn (fun v => F v ^ 2) (Ico (-r) 0) :=
    ((hc.pow 2).integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hs : IntegrableOn (fun v => (F v + k v)^2) (Ico (-r) 0) := by
    refine Integrable.mono' ((hF.add hk2).const_mul 2)
      ((((hc.mono Ico_subset_Icc_self).add hk).pow 2).aestronglyMeasurable
        measurableSet_Ico) ?_
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (F v + k v)^2 ≤ 2 * (F v^2 + k v^2)
    nlinarith only [sq_nonneg (F v - k v)]
  refine hs.congr_fun ?_ measurableSet_Ico
  intro v hv
  have hsub : Icc (-r) v ⊆ Ico (-r) 0 := fun _ h => ⟨h.1,h.2.trans_lt hv.2⟩
  dsimp only [F]
  rw [intervalIntegral.integral_of_le hv.1,← integral_Icc_eq_integral_Ioc,
    integral_sub ((hf.mono hsub).integrableOn_compact isCompact_Icc)
      ((hh.mono hsub).integrableOn_compact isCompact_Icc), ht v hv]
  ring

lemma primitive_L2 (hg : g.admissible) (hr : r ∈ Ioo (0:ℝ) 1)
    (hd : IntegrableOn (density g) (box r)) (hR : Decomposes g R) :
    IntegrableOn (fun v => (∫ t in Icc (-r) v, spatial R r t) ^ 2) (Ico (-r) 0) := by
  obtain ⟨M,P,hM,he⟩ := hR
  have h (p) (hp : p ∈ box r) := he p (small_box_open hr.2 hp)
  have hP (p) (hp : p ∈ box r) := (h p hp).2.1
  have hc : ContinuousOn R (box r) := fun p hp =>
    (h _ hp).1.continuousAt.continuousWithinAt
  have hcP : ContinuousOn P (box r) := fun p hp =>
    (hP _ hp).continuousAt.continuousWithinAt
  have hdP : ContinuousOn (dv P) (box r) := fun p hp =>
    (dv_cont (hP _ hp)).continuousWithinAt
  exact primitive_sum_sq hr.1 (spatial_cont hc) (spatial_cont hdP) (spatial_cont hcP)
    (mean_L2 hcP (fun p hp => (h _ hp).2.2.1) hg.1 hr.2.le hd)
    (spatial_error hg hr hd hM h) (fun _ hv => spatial_FTC hP hv)

/-- The unperturbed case of the spatially averaged tidal test, with the square
outside both integrations. This conclusion only uses the finite cut energy. -/
lemma patch_forces_averages (hg : g.admissible) (hf : g.finitePatch) :
    g.finiteAverages := by
  obtain ⟨d,hd,h⟩ := optical_volume hg hf
  refine ⟨d,⟨hd.1,hd.2.le⟩,?_⟩
  intro r hr
  have he (i) := primitive_L2 hg ⟨hr.1,hr.2.trans_lt hd.2⟩ (h r hr) (tidal_decomposes hg i)
  exact (he 0).add (he 1)

/-- Necessity in arbitrary attached charts. -/
lemma necessary_conditions (g : Optical) (Y : Chart)
    (hg : g.admissible) (hy : Chart.finiteConnection g Y) :
    g.finitePatch ∧ g.finiteAverages := by
  have hf := attachment_forces_patch hg hy
  exact ⟨hf, patch_forces_averages hg hf⟩

end TruthMines.Results.WeakNullPatchEnergy

