module

public import TruthMines.Results.WeakNullPatchEnergy.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Positive averaged longitudinal time advance up to the face -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Chart Optical

variable {g : Optical} {Y : Chart} {d : Data g Y} {z : ℝ × Plane}

namespace Window

variable (W : Window d)

lemma advance (hz : z ∈ cut W.r) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) W.r) :
    (∫ u in seg s, k Y (z.1,z.2,u)) =
      time Y (z.1,z.2,s) - time Y (z.1,z.2,-s) := by
  apply FTC (neg_le_self hs.1.le) _ ((W.k_cont hz).mono (seg_mono hs.2))
  intro u hu
  have hp := W.slab_of hz (seg_mono hs.2 hu)
  have h := ((d.attach.time_smooth hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun w => (z.1,z.2,w)) u (along_u z.1 z.2 u)
  rw [d.attach.time_deriv hp] at h
  exact h

lemma separation (hz : z ∈ cut W.r) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) W.r) :
    ‖Y (z.1,z.2,s) - Y (z.1,z.2,-s)‖ ≤
      d.K * ∫ u in seg s, k Y (z.1,z.2,u) := by
  let y (u : ℝ) := Y (z.1,z.2,u)
  let y' (u : ℝ) := J Y (z.1,z.2,u) U
  have hd : ∀ u ∈ seg s, HasDerivAt y (y' u) u := by
    intro u hu
    have hp := W.slab_of hz (seg_mono hs.2 hu)
    exact ((d.attach.smooth _ hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun w => (z.1,z.2,w)) u (along_u z.1 z.2 u)
  have hc : ContinuousOn y' (seg s) := by
    intro u hu
    have hp := W.slab_of hz (seg_mono hs.2 hu)
    exact (((d.attach.J_smooth hp).continuousAt.comp (f := fun w => (z.1,z.2,w))
      (along_u z.1 z.2 u).continuousAt).clm_apply continuousAt_const).continuousWithinAt
  change ‖y s - y (-s)‖ ≤ _
  rw [← FTC (neg_le_self hs.1.le) hd hc, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on (hc.norm.integrableOn_compact (seg_compact _))
    ((((W.k_cont hz).mono (seg_mono hs.2)).integrableOn_compact (seg_compact _)).const_mul _)
    measurableSet_Icc
  intro u hu
  have h := d.unif _ (W.slab_of hz (seg_mono hs.2 hu))
  have hb := h.cone U (metric_UU _ _)
  rwa [abs_of_pos h.timeU] at hb

lemma mass_upper : ∃ B : ℝ, 0 < B ∧ ∀ z ∈ cut W.r, W.mass z.1 z.2 ≤ B := by
  obtain ⟨M, hM⟩ := capped_compact.exists_bound_of_continuousOn d.attach.continuous.fst
  refine ⟨2*|M|+1, by positivity, ?_⟩
  intro z hz
  have h1 := W.k_cont hz
  have h2 := W.ζ.continuous.continuousOn.mul h1
  calc
    _ ≤ ∫ u in seg W.r, k Y (z.1,z.2,u) := by
      refine setIntegral_mono_on (h2.integrableOn_compact (seg_compact _))
        (h1.integrableOn_compact (seg_compact _)) (seg_compact _).measurableSet ?_
      exact fun _ hu => mul_le_of_le_one_left (k_pos (d.unif _ (W.slab_of hz hu))).le W.ζ.le_one
    _ ≤ _ := by
      rw [W.advance hz ⟨W.pos,le_rfl⟩]
      have ht (u : ℝ) (hu : u ∈ seg W.r) : |time Y (z.1,z.2,u)| ≤ M :=
        hM _ (slab_capped (W.slab_of hz hu))
      have hh := neg_le_self W.pos.le
      linarith [(abs_le.mp (ht W.r ⟨hh, le_rfl⟩)).2,
        (abs_le.mp (ht (-W.r) ⟨le_rfl, hh⟩)).1, le_abs_self M]

/-- Two separated points of a longitudinal segment have uniformly separated
images even in the limit. This is where injectivity on the attached face is used. -/
lemma mass_lower : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ cut W.r, a ≤ W.mass z.1 z.2 := by
  let s := W.r / 2
  have hs : s ∈ Ioc (0 : ℝ) W.r := ⟨W.half_pos,W.half_lt.le⟩
  let K := band W.r (-W.r) 0
  let F (z : ℝ × Plane) := ‖Y (z.1,z.2,s) - Y (z.1,z.2,-s)‖
  have hk : (0 : ℝ × Plane) ∈ K :=
    ⟨⟨neg_nonpos.mpr W.pos.le,le_rfl⟩, disc_iff.mpr (by simpa using W.pos.le)⟩
  have hs' := neg_le_self hs.1.le
  have hB (u : ℝ) (hu : u ∈ seg s) (x : ℝ × Plane) (hx : x ∈ K) :
      (x.1,x.2,u) ∈ capped :=
    ⟨⟨(neg_le_neg W.le_one).trans hx.1.1,hx.1.2⟩,disc_mono W.le_one hx.2,
      seg_mono (hs.2.trans W.le_one) hu⟩
  have hC (u : ℝ) (hu : u ∈ seg s) :
      ContinuousOn (fun z : ℝ × Plane => Y (z.1,z.2,u)) K :=
    d.attach.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn (hB u hu)
  have hc : ContinuousOn F K :=
    ((hC s ⟨hs',le_rfl⟩).sub (hC (-s) ⟨le_rfl,hs'⟩)).norm
  obtain ⟨z,hz,hmin⟩ := (show IsCompact K from band_compact _ _ _).exists_isMinOn ⟨_,hk⟩ hc
  have hf : 0 < F z := by
    apply norm_sub_pos_iff.mpr
    intro h
    have he := d.attach.injective (hB s ⟨hs',le_rfl⟩ z hz) (hB (-s) ⟨le_rfl,hs'⟩ z hz) h
    have : s = -s := congrArg (fun p : Event => p.2.2) he
    linarith [hs.1]
  refine ⟨F z / d.K, div_pos hf d.kpos, ?_⟩
  intro x hx
  have hxK : x ∈ K := ⟨Ico_subset_Icc_self hx.1,hx.2⟩
  apply (div_le_iff₀' d.kpos).mpr
  refine ((hmin hxK).trans (W.separation hx hs)).trans (mul_le_mul_of_nonneg_left ?_ d.kpos.le)
  have h2 := W.ζ.continuous.continuousOn.mul (W.k_cont hx)
  calc
    _ = ∫ u in seg s, W.ζ u * k Y (x.1,x.2,u) := by
      apply setIntegral_congr_fun (seg_compact s).measurableSet
      intro u hu
      simp only [W.ζ_full hu,one_mul]
    _ ≤ _ := restrict_nonnegative (seg_compact _).measurableSet (seg_mono hs.2)
      (h2.integrableOn_compact (seg_compact _))
      (fun _ hu => mul_nonneg W.ζ.nonneg (k_pos (d.unif _ (W.slab_of hx hu))).le)

end Window
end TruthMines.Results.WeakNullPatchEnergy

