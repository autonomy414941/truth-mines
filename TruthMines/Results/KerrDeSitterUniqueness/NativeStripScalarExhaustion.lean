/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeStripMeanClosure
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicExhaustionLocal
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic

/-! # One actual scalar L¹ limit on nested strip windows

Use the same fixed positive-area reference set in every bounded
rectangle. The true local L¹ limits agree almost everywhere on all
overlaps, by restriction and uniqueness of the limit in measure.
A measurable representative then glues them together on the nested
exhaustion. The proof assumes the actual local gradient Cauchy
conditions and makes no subsequence or geometric selection.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

private theorem tendstoInMeasure_of_integral_abs {μ : Measure OrbitPlane}
    (f : ℕ→OrbitPlane→ℝ) (v : OrbitPlane→ℝ)
    (hi : ∀ n, Integrable (fun p=>f n p-v p) μ)
    (h : Tendsto (fun n=>∫ p,|f n p-v p| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop v := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  have E (n : ℕ) : eLpNorm (f n-v) 1 μ =
      ENNReal.ofReal (∫ p,|f n p-v p| ∂μ) := by
    have H : Integrable (f n-v) μ := hi n
    rw [eLpNorm_one_eq_lintegral_enorm H.aestronglyMeasurable,
      ←ofReal_integral_norm_eq_lintegral_enorm H]
    simp only [Pi.sub_apply,Real.norm_eq_abs]
  simp_rw [E]
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

private theorem measurable_scalar_glue (s : ℕ→Set OrbitPlane)
    (hs : ∀ k,MeasurableSet (s k)) (v : ℕ→OrbitPlane→ℝ)
    (hv : ∀ k,IntegrableOn (v k) (s k) volume)
    (ha : ∀ j k,v j=ᵐ[volume.restrict (s j∩s k)] v k) :
    ∃ g : OrbitPlane→ℝ,Measurable g ∧ ∀ j,g=ᵐ[volume.restrict (s j)] v j := by
  classical
  let w (j : ℕ) := (hv j).aestronglyMeasurable.mk (v j)
  have hw (j : ℕ) : Measurable (w j) := (hv j).aestronglyMeasurable.measurable_mk
  have hvm (j : ℕ) : v j=ᵐ[volume.restrict (s j)] w j :=
    (hv j).aestronglyMeasurable.ae_eq_mk
  have hag (j k : ℕ) : w j=ᵐ[volume.restrict (s j∩s k)] w k := by
    have h₁ : v j=ᵐ[volume.restrict (s j∩s k)] w j :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hvm j)
    have h₂ : v k=ᵐ[volume.restrict (s j∩s k)] w k :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hvm k)
    filter_upwards [h₁,h₂,ha j k] with x hxj hxk hx
    exact hxj.symm.trans (hx.trans hxk)
  let t (j : ℕ) : Set OrbitPlane := s j∩⋂ k,{x | x∈s k→w j x=w k x}
  have tm (j : ℕ) : MeasurableSet (t j) := by
    refine (hs j).inter (MeasurableSet.iInter fun k=>?_ )
    have he : MeasurableSet {x | w j x=w k x} := measurableSet_eq_fun (hw j) (hw k)
    convert (hs k).compl.union he using 1
    ext x
    simp [imp_iff_not_or]
  have agree : Pairwise fun j k=>EqOn (w j) (w k) (t j∩t k) := by
    intro j k _ x hx
    have hxj : x∈s j ∧ x∈⋂ k,{x | x∈s k→w j x=w k x} := hx.1
    have hxk : x∈s k := hx.2.1
    exact (mem_iInter.mp hxj.2 k) hxk
  obtain ⟨g,hgm,hg⟩ := exists_measurable_piecewise t tm w hw agree
  refine ⟨g,hgm,fun j=>?_⟩
  have hall : ∀ᵐ x ∂volume,∀ k,x∈s j∩s k→w j x=w k x :=
    ae_all_iff.2 fun k=>(ae_restrict_iff' ((hs j).inter (hs k))).mp (hag j k)
  have hga : g=ᵐ[volume.restrict (s j)] w j := by
    filter_upwards [ae_restrict_mem (hs j),ae_restrict_of_ae hall] with x hx hxall
    apply hg j
    exact ⟨hx,mem_iInter.2 fun k hxk=>hxall k ⟨hx,hxk⟩⟩
  exact hga.trans (hvm j).symm

/-- Strong local L¹ convergence on every nested strip rectangle to a
single measurable function, after subtraction of a common reference
mean. The pairwise Cauchy conditions on both coordinate gradients are
assumed on each actual rectangle. -/
theorem reference_normalized_strong_exhaustion (u : ℕ→OrbitPlane→ℝ)
    (hu : ∀ n,ContDiff ℝ ∞ (u n)) {ell : ℝ} (hell : 0<ell)
    {E : Set OrbitPlane} (_hEmeas : MeasurableSet E)
    (hER : E⊆rect (-1) 1 ell) (hE : 0<volume.real E)
    (hX : ∀ (k : ℕ) (eps : ℝ),0<eps→∃ N : ℕ,∀ n m,N≤n→N≤m→
      (∫p in rect (-(k:ℝ)-1) ((k:ℝ)+1) ell,
        |orbD 0 (u n) p-orbD 0 (u m) p|)<eps)
    (hY : ∀ (k : ℕ) (eps : ℝ),0<eps→∃ N : ℕ,∀ n m,N≤n→N≤m→
      (∫p in rect (-(k:ℝ)-1) ((k:ℝ)+1) ell,
        |orbD 1 (u n) p-orbD 1 (u m) p|)<eps) :
    ∃ v : OrbitPlane→ℝ,Measurable v ∧
      ∀ k : ℕ,IntegrableOn v (rect (-(k:ℝ)-1) ((k:ℝ)+1) ell) volume ∧
        (∀ n,IntegrableOn (fun p=>u n p-referenceMean E (u n))
          (rect (-(k:ℝ)-1) ((k:ℝ)+1) ell) volume) ∧
        Tendsto (fun n=>∫p in rect (-(k:ℝ)-1) ((k:ℝ)+1) ell,
          |u n p-referenceMean E (u n)-v p|) atTop (𝓝 0) := by
  classical
  let R (k : ℕ) := rect (-(k:ℝ)-1) ((k:ℝ)+1) ell
  let f (n : ℕ) (p : OrbitPlane) := u n p-referenceMean E (u n)
  have hR (k : ℕ) : MeasurableSet (R k) := measurableSet_Icc.prod measurableSet_Icc
  have hER' (k : ℕ) : E⊆R k := by
    intro p hp
    have H := hER hp
    change p∈Icc (-1:ℝ) 1×ˢ Icc 0 ell at H
    change p∈Icc (-(k:ℝ)-1) ((k:ℝ)+1)×ˢ Icc 0 ell
    have hkn : (0:ℝ)≤k := Nat.cast_nonneg _
    exact ⟨⟨by linarith [H.1.1],by linarith [H.1.2]⟩,H.2⟩
  have hLocal (k : ℕ) : ∃ v : OrbitPlane→ℝ,IntegrableOn v (R k) volume ∧
      (∀ n,IntegrableOn (f n) (R k) volume) ∧
      Tendsto (fun n=>∫p in R k,|f n p-v p|) atTop (𝓝 0) := by
    have ha : -(k:ℝ)-1<(k:ℝ)+1 := by
      have hkn : (0:ℝ)≤k := Nat.cast_nonneg _
      linarith
    exact reference_normalized_strong_limit u hu ha hell (hER' k) hE (hX k) (hY k)
  choose v hvi hfi hvL using hLocal
  have herr (k n : ℕ) : IntegrableOn (fun p=>|f n p-v k p|) (R k) volume :=
    ((hfi k n).sub (hvi k)).abs
  have agree (j k : ℕ) : v j=ᵐ[volume.restrict (R j∩R k)] v k := by
    let S := R j∩R k
    let μ : Measure OrbitPlane := volume.restrict S
    have sm : MeasurableSet S := (hR j).inter (hR k)
    have jL := LocalDisk.l1_integral_tendsto_subset sm inter_subset_left
      (Eventually.of_forall (herr j)) (hvL j)
    have kL := LocalDisk.l1_integral_tendsto_subset sm inter_subset_right
      (Eventually.of_forall (herr k)) (hvL k)
    have ji (n : ℕ) : Integrable (fun p=>f n p-v j p) μ :=
      ((hfi j n).sub (hvi j)).mono_set inter_subset_left
    have ki (n : ℕ) : Integrable (fun p=>f n p-v k p) μ :=
      ((hfi k n).sub (hvi k)).mono_set inter_subset_right
    exact tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_integral_abs f (v j) ji jL)
      (tendstoInMeasure_of_integral_abs f (v k) ki kL)
  obtain ⟨g,hgm,hga⟩ := measurable_scalar_glue R hR v hvi agree
  refine ⟨g,hgm,fun k=>⟨(hvi k).congr (hga k).symm,hfi k,?_⟩⟩
  refine (hvL k).congr fun n=>?_
  exact integral_congr_ae (by
    filter_upwards [hga k] with x hx
    change |f n x-v k x|=|f n x-g x|
    rw [hx])

end TruthMines.Results.KerrDeSitterUniqueness.NativeStrip
end
