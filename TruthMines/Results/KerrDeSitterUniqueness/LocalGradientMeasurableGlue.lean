/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicExhaustionLocal
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! # Gluing actual local L¹ vector limits

A.e. compatible integrable vector representatives on countably many
measurable sets admit a single measurable representative, without
requiring pointwise compatibility on null exceptional sets. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Restriction of actual vector-error L¹ convergence to a measurable
subset, by the existing scalar L¹ restriction lemma applied to the
nonnegative norm of the error. -/
theorem vector_l1_limit_subset {u : ℕ → Plane → Plane} {h : Plane → Plane}
    {s t : Set Plane} (hs : MeasurableSet s) (hst : s ⊆ t)
    (hi : ∀ᶠ n in atTop, IntegrableOn (fun x => ‖u n x-h x‖) t)
    (hl : Tendsto (fun n => ∫x in t, ‖u n x-h x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫x in s, ‖u n x-h x‖) atTop (𝓝 0) := by
  have eq (n : ℕ) (x : Plane) : |‖u n x-h x‖-(0:ℝ)| = ‖u n x-h x‖ := by
    simp [abs_of_nonneg (norm_nonneg _)]
  have h := l1_integral_tendsto_subset (μ := volume)
    (u := fun n x => ‖u n x-h x‖) (h := fun _ => 0) hs hst
    (by simpa only [eq] using hi) (by simpa only [eq] using hl)
  simpa only [eq] using h

/-- Two actual vector L¹ limits of one sequence agree almost everywhere
on the common measurable set. -/
theorem vector_l1_limit_ae_unique {u : ℕ → Plane → Plane} {g h : Plane → Plane}
    {s : Set Plane} (hs : MeasurableSet s) (hg : IntegrableOn g s) (hh : IntegrableOn h s)
    (hgi : ∀ᶠ n in atTop, IntegrableOn (fun x => ‖u n x-g x‖) s)
    (hhi : ∀ᶠ n in atTop, IntegrableOn (fun x => ‖u n x-h x‖) s)
    (hgL : Tendsto (fun n => ∫x in s, ‖u n x-g x‖) atTop (𝓝 0))
    (hhL : Tendsto (fun n => ∫x in s, ‖u n x-h x‖) atTop (𝓝 0)) :
    g =ᵐ[volume.restrict s] h := by
  let d (x : Plane) := ‖g x-h x‖
  have di : IntegrableOn d s := (hg.sub hh).norm
  have hev : ∀ᶠ n in atTop, (∫x in s,d x) ≤
      (∫x in s,‖u n x-g x‖)+(∫x in s,‖u n x-h x‖) := by
    filter_upwards [hgi,hhi] with n hn hm
    have hle := setIntegral_mono_on di (hn.add hm) hs (fun x _ => by
      change ‖g x-h x‖ ≤ ‖u n x-g x‖+‖u n x-h x‖
      simpa only [dist_eq_norm, norm_sub_rev (g x) (u n x)] using
        dist_triangle (g x) (u n x) (h x))
    rw [← integral_add hn hm]
    exact hle
  have hlim : Tendsto (fun n => (∫x in s,‖u n x-g x‖)+
      (∫x in s,‖u n x-h x‖)) atTop (𝓝 0) := by
    simpa only [add_zero] using hgL.add hhL
  have hz : (∫x in s,d x)=0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev)
    (setIntegral_nonneg hs (fun _ _ => norm_nonneg _))
  have hae : d =ᵐ[volume.restrict s] fun _ => 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>norm_nonneg _) di).mp hz
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp hx)

/-- Countably many compatible local Bochner L¹ functions have one
measurable almost-everywhere representative on all the sets. First take
measurable representatives separately; then discard the measurable null
exceptional sets of their overlaps and use the native measurable
piecewise existence theorem. No local continuity is required. -/
theorem measurable_local_vector_glue (s : ℕ → Set Plane)
    (hs : ∀ j, MeasurableSet (s j)) (v : ℕ → Plane → Plane)
    (hv : ∀ j, IntegrableOn (v j) (s j))
    (ha : ∀ j k, v j =ᵐ[volume.restrict (s j ∩ s k)] v k) :
    ∃ g : Plane → Plane, Measurable g ∧
      ∀ j, g =ᵐ[volume.restrict (s j)] v j := by
  classical
  let w (j : ℕ) := (hv j).aestronglyMeasurable.mk (v j)
  have hw (j : ℕ) : Measurable (w j) := (hv j).aestronglyMeasurable.measurable_mk
  have hvm (j : ℕ) : v j =ᵐ[volume.restrict (s j)] w j :=
    (hv j).aestronglyMeasurable.ae_eq_mk
  have hag (j k : ℕ) : w j =ᵐ[volume.restrict (s j ∩ s k)] w k := by
    have h₁ : v j =ᵐ[volume.restrict (s j∩s k)] w j :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hvm j)
    have h₂ : v k =ᵐ[volume.restrict (s j∩s k)] w k :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hvm k)
    filter_upwards [h₁,h₂,ha j k] with x hxj hxk hx
    exact hxj.symm.trans (hx.trans hxk)
  let t (j : ℕ) : Set Plane := s j ∩ ⋂ k, {x | x∈s k → w j x=w k x}
  have tm (j : ℕ) : MeasurableSet (t j) := by
    refine (hs j).inter (MeasurableSet.iInter fun k => ?_)
    have he : MeasurableSet {x | w j x=w k x} := measurableSet_eq_fun (hw j) (hw k)
    convert (hs k).compl.union he using 1
    ext x
    simp [imp_iff_not_or]
  have agree : Pairwise fun j k => EqOn (w j) (w k) (t j ∩ t k) := by
    intro j k _ x hx
    have hxj : x∈s j ∧ x∈⋂ k, {x | x∈s k → w j x=w k x} := hx.1
    have hxk : x∈s k := hx.2.1
    exact (mem_iInter.mp hxj.2 k) hxk
  obtain ⟨g,hgm,hg⟩:=exists_measurable_piecewise t tm w hw agree
  refine ⟨g,hgm,fun j => ?_⟩
  have hall : ∀ᵐ x ∂volume, ∀k, x∈s j∩s k → w j x=w k x :=
    ae_all_iff.2 fun k => (ae_restrict_iff' ((hs j).inter (hs k))).mp (hag j k)
  have hga : g =ᵐ[volume.restrict (s j)] w j := by
    filter_upwards [ae_restrict_mem (hs j), ae_restrict_of_ae hall] with x hx hxall
    apply hg j
    refine ⟨hx,mem_iInter.2 fun k => ?_⟩
    exact fun hxk => hxall k ⟨hx,hxk⟩
  exact hga.trans (hvm j).symm

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
