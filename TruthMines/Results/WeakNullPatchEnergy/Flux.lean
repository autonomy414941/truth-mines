module

public import TruthMines.Results.WeakNullPatchEnergy.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The vertical integration-by-parts identity in source coordinates -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Chart

lemma integral_directional_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} (e : E)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun x => fderiv ℝ f x e) μ ∧ (∫ x, fderiv ℝ f x e ∂μ) = 0 := by
  have hi := ((contDiff_one_iff_fderiv.mp hf).2.clm_apply
    (continuous_const (y := e))).integrable_of_hasCompactSupport (μ := μ)
      ((hs.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L e) rfl)
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e) (μ := μ)
    (f := fun _ : E => (1 : ℝ)) (g := f)
    (by simp) (by simpa using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := μ) hs)
    (fun _ _ => differentiableAt_const _) (fun x _ => (contDiff_one_iff_fderiv.mp hf).1 x)
  simpa using h

lemma event_haar : (volume : Measure Event).IsAddHaarMeasure := by
  have : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have : (volume : Measure (Plane × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod Plane ℝ]
    infer_instance
  rw [Measure.volume_eq_prod ℝ (Plane × ℝ)]
  infer_instance

def flux (Y : Chart) (F : Event → ℝ) (p : Event) : ℝ :=
  |(J Y p).det| * fderiv ℝ F p (vertical Y p)

/-- Integrate the derivative along the pulled-back chart vertical. A compact
interior support is enough. There is no boundary integration at the null face. -/
lemma flux_zero {Y : Chart} (hY : Attached Y)
    {F : Event → ℝ} {B : Set Event} (hB : IsCompact B) (hBi : B ⊆ interior slab)
    (hf : ∀ p ∈ B, ContDiffAt ℝ 1 F p)
    (hz : ∀ p ∈ slab, p ∉ B → F =ᶠ[𝓝 p] fun _ => 0) :
    IntegrableOn (flux Y F) slab ∧ (∫ p in slab, flux Y F p) = 0 := by
  have : (volume : Measure Event).IsAddHaarMeasure := event_haar
  have hb : B ⊆ slab := hBi.trans interior_subset
  let T := (Y '' slab).indicator (F ∘ Y.symm)
  have ht : IsCompact (Y '' B) :=
    hB.image_of_continuousOn (hY.continuous.mono (hb.trans slab_capped))
  have hs : support T ⊆ Y '' B := by
    intro q hq
    by_cases hq' : q ∈ Y '' slab
    · obtain ⟨p, hp, rfl⟩ := hq'
      refine mem_image_of_mem _ ?_
      by_contra hm
      apply hq
      unfold T
      rw [indicator_of_mem (mem_image_of_mem Y hp),
        comp_apply, Y.left_inv (hY.source hp)]
      exact (hz _ hp hm).self_of_nhds
    · exact False.elim (hq (indicator_of_notMem hq' _))
  have hst : tsupport T ⊆ Y '' B := closure_minimal hs ht.isClosed
  have hTc : ContDiff ℝ 1 T := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ Y '' B
    · obtain ⟨p, hp, rfl⟩ := hq
      have hbs := hb hp
      have hy : ContDiffAt ℝ 1 F (Y.symm (Y p)) := by
        rw [Y.left_inv (hY.source hbs)]
        exact hf _ hp
      apply (hy.comp _ ((hY.inverse _ hbs).of_le (by simp))).congr_of_eventuallyEq
      filter_upwards [Y.image_mem_nhds (hY.source hbs)
        (mem_interior_iff_mem_nhds.mp (hBi hp))] with z hz'
      exact indicator_of_mem hz' _
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [ht.isClosed.isOpen_compl.mem_nhds hq] with z hz'
      exact notMem_support.mp (mt (@hs z) hz')
  let dT (q : Event) := fderiv ℝ T q (1, 0, 0)
  have hd := integral_directional_zero (μ := volume) (1, 0, 0) hTc
    (HasCompactSupport.of_support_subset_isCompact ht hs)
  have he : (∫ q in Y '' slab, dT q) = 0 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans hd.2
    intro q hq
    have h : q ∉ tsupport T := fun h => hq (image_mono hb (hst h))
    simp [dT, fderiv_of_notMem_tsupport ℝ h]
  have hF : ∀ p ∈ slab, |(J Y p).det| • dT (Y p) = flux Y F p := by
    intro p hp
    have h : T ∘ Y =ᶠ[𝓝 p] F := by
      by_cases hpb : p ∈ B
      · filter_upwards [mem_interior_iff_mem_nhds.mp (hBi hpb)] with z hz'
        simp [T, indicator_of_mem (mem_image_of_mem Y hz'), Y.left_inv (hY.source hz')]
      have hN : Y p ∉ Y '' B := by
        rintro ⟨z, hz', hzp⟩
        exact hpb (hY.injective (slab_capped (hb hz')) (slab_capped hp) hzp ▸ hz')
      filter_upwards [hz p hp hpb, (hY.smooth _ hp).continuousAt.preimage_mem_nhds
        (ht.isClosed.isOpen_compl.mem_nhds hN)] with z hz' hyn
      exact (notMem_support.mp (mt (@hs (Y z)) hyn)).trans hz'.symm
    have hj := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ ((contDiff_one_iff_fderiv.mp hTc).1 _)
      ((hY.smooth _ hp).differentiableAt (by simp))] at hj
    rw [flux, ← hj, ContinuousLinearMap.comp_apply, show fderiv ℝ Y p (vertical Y p) = _ from hY.vertical_id hp]
    rfl
  have hdev : ∀ p ∈ slab, HasFDerivWithinAt Y (J Y p) slab p :=
    fun p hp => ((hY.smooth _ hp).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hy := hY.injective.mono slab_capped
  have hint := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_slab hdev hy dT).mp hd.1.integrableOn
  refine ⟨hint.congr_fun hF measurableSet_slab, ?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_slab hdev hy dT] at he
  exact (setIntegral_congr_fun measurableSet_slab (fun p hp => (hF p hp).symm)).trans he
end TruthMines.Results.WeakNullPatchEnergy

