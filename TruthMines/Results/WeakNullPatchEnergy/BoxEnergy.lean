module

public import TruthMines.Results.WeakNullPatchEnergy.OpticalFlux
public import TruthMines.Results.WeakNullPatchEnergy.Absorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Propagation of the cut energy and its spatial mean -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical

variable {g : Optical} {r : ℝ}

/-- Extend a two-variable integral to a cylinder in the longitudinal direction. -/
lemma central_cylinder {f : ℝ × Plane → ℝ} (hf : IntegrableOn f (cut r)) :
    IntegrableOn (fun p : Event => f (p.1,p.2.1)) (box r) := by
  let _ : IsFiniteMeasure (volume.restrict (seg r)) :=
    isFiniteMeasure_restrict.mpr (seg_compact r).measure_lt_top.ne
  have hi := hf.comp_fst (volume.restrict (seg r))
  have h := measurePreserving_prodAssoc
    (volume.restrict (Ico (-r) 0)) (volume.restrict (disc r)) (volume.restrict (seg r))
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict,
    Measure.prod_restrict] at h
  rw [Measure.prod_restrict] at hi
  exact (h.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hi

def density (g : Optical) (p : Event) := 1 + g.size p ^ 2

lemma density_cont (hr : r ≤ 1) (hreg : g.regular) : ContinuousOn (density g) (box r) :=
  fun p hp => (continuousAt_const.add
    ((hreg p (box_slab hr hp)).size_cont.pow 2)).continuousWithinAt

lemma density_nonneg (g : Optical) (p : Event) : 0 ≤ density g p :=
  add_nonneg zero_le_one (sq_nonneg _)

/-- The relative control propagates finite total energy to smaller spacetime boxes. -/
lemma optical_volume (hg : g.admissible) (hf : g.finitePatch) :
    ∃ d ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) d, IntegrableOn (density g) (box r) := by
  obtain ⟨s,hs,hg0⟩ := hf
  obtain ⟨t,ht,hac⟩ := hg.2.2.1 1 zero_lt_one
  let d := min (1/2) (min s t)
  have hdp : 0 < d := lt_min (by norm_num) (lt_min hs.1 ht.1)
  have hd1 : d < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨d,⟨hdp,hd1⟩,?_⟩
  intro r hr
  have hr1 := hr.2.trans hd1.le
  have hst : r ≤ min s t := hr.2.trans (min_le_right _ _)
  have hr0 := central_cylinder (r := r)
    (hg0.mono_set (cut_mono (hst.trans (min_le_left _ _))))
  have hi : IntegrableOn (fun _ : Event => (1:ℝ)) (box r) :=
    integrableOn_const ((measure_mono (box_slab hr1)).trans_lt slab_finite).ne
  refine Integrable.mono' ((hi.add hr0).const_mul 100)
    ((density_cont hr1 hg.1).aestronglyMeasurable (measurableSet_box r)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_box r)] with p hp
  have hc := hac p (box_slab hr1 hp) (seg_mono (hst.trans (min_le_right _ _)) hp.2.2)
  let z : Event := (p.1,p.2.1,0)
  have h (i) (hi : i ∈ ({ex,ey} : Set Plane))
      (j) (hj : j ∈ ({ex,ey} : Set Plane)) :
      |g.Q p i j| ≤ 1 + g.size z + |g.Q z i j| := by
    have he : |g.Q p i j - g.Q z i j| ≤ 1 + g.size z := by
      simpa only [one_mul] using hc i hi j hj
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)
  have hsz : g.size p ≤ 3 + 4*g.size z := by
    have a := h ex (by simp) ex (by simp)
    have b := h ex (by simp) ey (by simp)
    have c := h ey (by simp) ey (by simp)
    unfold size at a b c ⊢
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _)]
  change 1 + g.size p ^ 2 ≤ (100:ℝ) * (1 + g.size z ^ 2)
  nlinarith only [sq_le_sq₀ (size_nonneg g p)
    (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (size_nonneg g z))) |>.mpr hsz,
    sq_nonneg (g.size z - 1), sq_nonneg (g.size z)]

def spatial (F : Event → ℝ) (r v : ℝ) := ∫ z in tile r, F (v,z)

lemma spatial_integrable {F : Event → ℝ} (hf : IntegrableOn F (box r)) :
    IntegrableOn (spatial F r) (Ico (-r) 0) := by
  change Integrable F ((volume.prod volume).restrict (Ico (-r) 0 ×ˢ tile r)) at hf
  rw [← Measure.prod_restrict] at hf
  exact hf.integral_prod_left



lemma spatial_cont {F : Event → ℝ} (hf : ContinuousOn F (box r)) :
    ContinuousOn (spatial F r) (Ico (-r) 0) := by
  intro v hv
  obtain ⟨w, hvw, hw⟩ := exists_between hv.2
  have h : Icc (-r) w ×ˢ tile r ⊆ box r :=
    Set.prod_mono (fun _ hz => ⟨hz.1,hz.2.trans_lt hw⟩) Subset.rfl
  have hc := compact_mean (f := fun v z => F (v,z))
    isCompact_Icc (tile_compact _) (hf.mono h)
  apply (hc v ⟨hv.1, hvw.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hvw)]
    with t ht ht'
  exact ⟨ht.1, le_of_lt ht'⟩

lemma spatial_fibre {F : Event → ℝ} (hf : ContinuousOn F (box r)) {v : ℝ}
    (hv : v ∈ Ico (-r) 0) : ContinuousOn (fun z => F (v,z)) (tile r) :=
  fixed_left (f := fun v z => F (v,z)) hf hv

lemma mean_L2 {P : Event → ℝ} {M : ℝ}
    (hP : ContinuousOn P (box r)) (hM : ∀ p ∈ box r, |P p| ≤ M * g.size p)
    (hreg : g.regular) (hr : r ≤ 1) (hd : IntegrableOn (density g) (box r)) :
    IntegrableOn (fun q => spatial P r q ^ 2) (Ico (-r) 0) := by
  have hc := (spatial_cont hP).pow 2
  let A := (volume.real (tile r) + 1)^2
  refine Integrable.mono' (((spatial_integrable hd).const_mul (M^2)).const_mul A)
    (hc.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  have hf := spatial_fibre hP hv
  have hb := spatial_fibre (density_cont hr hreg) hv
  have hk := tile_compact r
  have hi := (hf.pow 2).integrableOn_compact hk (μ := volume)
  have h1 := square_mean hk.measure_lt_top (hf.integrableOn_compact hk) hi
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold spatial
  rw [← integral_const_mul]
  refine setIntegral_mono_on hi ((hb.integrableOn_compact hk).const_mul _)
    hk.measurableSet ?_
  intro z hz
  have hh := hM (v,z) ⟨hv,hz⟩
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at h2
  unfold density
  linarith only [h2,sq_nonneg M]

end TruthMines.Results.WeakNullPatchEnergy

